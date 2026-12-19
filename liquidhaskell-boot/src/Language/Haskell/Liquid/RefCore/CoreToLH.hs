{-# LANGUAGE OrPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Wall #-}

-- |
-- - Main module for the translation between GHC Core Haskell and RefCore Calculus
module Language.Haskell.Liquid.RefCore.CoreToLH (transBind, Def (..)) where

import Control.Exception (assert)
import Data.Bifunctor (first, second)
import Data.Char (isDigit)
import Data.Data (Data, showConstr, toConstr)
import qualified Data.HashMap.Strict as HM
import Data.List (find, intercalate, isPrefixOf)
import qualified Data.Map.Strict as M
import Data.Maybe (mapMaybe)
import qualified Data.Set as S
import qualified Data.Text as Text
import Text.PrettyPrint.HughesPJClass hiding (first)

import Debug.Trace (trace)
import GHC.Core
import GHC.Core.Predicate (isClassPred)
import GHC.Core.Type (splitTyConApp_maybe)
import GHC.Types.Literal
import GHC.Types.Name (getSrcSpan, isSystemName)
import GHC.Types.SrcLoc (noSrcSpan)
import GHC.Types.Var (Var, varName, varType)
import GHC.Utils.Outputable (ppr, showSDocUnsafe)
import           Language.Haskell.Liquid.GHC.Misc (isDataConId)
import           Language.Haskell.Liquid.Types.Errors (TError (ErrOther), uError)
import           Language.Haskell.Liquid.Types.RType (SpecType)
import           Language.Haskell.Liquid.Types.RefType (ofType)
import           Language.Haskell.Liquid.Types.Types (AnnInfo (..))
import qualified Language.Haskell.Liquid.Types.Types ()

import qualified Language.Haskell.Liquid.RefCore.SpecToLH as SLH
import           Language.Haskell.Liquid.RefCore.Misc
import           Language.Haskell.Liquid.RefCore.Simplify (typeAppMarker)
import           Language.Haskell.Liquid.RefCore.Names (Id, hashName)
import qualified Language.Haskell.Liquid.RefCore.Calculus as Calc

-- | A top-level definition extracted from GHC Core
data Def = Def
  { -- | the name of the definition
    defName :: Id,
    -- -- | the type variable arguments
    -- defTyArgs :: [Id],
    -- | the argument names and whether GHC generated them
    defArgs :: [(Id, Bool)],
    -- | the translated body
    defBody :: Calc.Expr,
    -- | whether the definition is recursive
    defIsRec :: Bool
  }
  deriving (Eq, Show)

-- | A case branch in Calculus format
type Branch = ((Id, [(Id, Bool)]), Maybe Calc.Expr)

-- | An argument in Calculus, either a type or a refinement
data CalcArg = TypeArg Calc.RefType | ReftArg Calc.Reft

instance Pretty CalcArg where
  pPrint (TypeArg tp) = pPrint tp
  pPrint (ReftArg r) = pPrint r

brCon :: Branch -> Id
brCon = fst . fst

brVarsWithInd :: Branch -> [(Id, Bool)]
brVarsWithInd = snd . fst

brVars :: Branch -> [Id]
brVars = map fst . brVarsWithInd

brBody :: Branch -> Maybe Calc.Expr
brBody = snd

modifyBrBody :: (Calc.Expr -> Calc.Expr) -> Branch -> Branch
modifyBrBody f ((c, xs), Just body) = ((c, xs), Just (f body))
modifyBrBody _ br = br

-- | Check if a variable occurs free in an expression
occursFreeIn :: Id -> Calc.Expr -> Bool
occursFreeIn x e = x `S.member` Calc.freeVars e

-- | Represent undefined/unreachable as a marker expression
undefinedReft :: Calc.Reft
undefinedReft = Calc.mkVar "undefined"

instance Show a => Show (AnnInfo a) where
  show (AI hm) = show (HM.toList hm)

data ExtractionTypes = ExtractionTypes SLH.PredicateTypes (AnnInfo SpecType) (M.Map Int (Either String [SpecType]))

predicateTypesOf :: ExtractionTypes -> SLH.PredicateTypes
predicateTypesOf (ExtractionTypes predicateTypes _ _) = predicateTypes

-- | Translate Haskell binders, with mutually recursive binders unsupported for now.
-- Entry point for the translations in this module
--
-- > transBind(NonRec f = e) = trans(f,e)
-- > transBind(Rec [f_1 = e_1, …, f_n = e_n]) = trans(f_1,e_1)
transBind :: SLH.PredicateTypes -> String -> AnnInfo SpecType -> M.Map Int (Either String [SpecType]) -> CoreBind -> Def
transBind predicateTypes modId annotations typeApps binds = case binds of
  NonRec b e -> mkDef b e
  Rec [(b, e)] -> mkDef b e
  Rec defs -> error $ "Mutually recursive definitions " ++ show (map fst defs) ++ " not yet supported."
  where
    infTypes = ExtractionTypes predicateTypes annotations typeApps
    mkDef b e =
      let (args, body) = flattenFun modId infTypes (f b) e
       in Def (f b) args body False
    f b = stripLegalName modId $ show b

-- | Classification of application head symbols.
data HeadSymbol
  = HLambda
  | HEqChain Calc.ProofOp
  | HCast
  | HQmark
  | HPatError
  | HConst Calc.Reft
  | HUnbox
  | HOperator Calc.Constant
  | HGeneric Id
  | HDC Id
  deriving (Show)

-- | Classify an application head name into a 'HeadSymbol'.
classifyHead :: Id -> HeadSymbol
classifyHead "not" = HOperator Calc.BooleanNot
classifyHead "lambda" = HLambda
classifyHead "===" = HEqChain Calc.PEq
classifyHead "=<=" = HEqChain Calc.PLeq
classifyHead "=>=" = HEqChain Calc.PGeq
classifyHead "***" = HCast
classifyHead "?" = HQmark
classifyHead "patError" = HPatError
classifyHead n
  | Just tm <- M.lookup n SLH.builtinDCs = HConst tm
  | n `elem` ["I#", "I"] = HUnbox
  | Just op <- M.lookup n SLH.bops = HOperator (Calc.BinaryOperator op)
  | otherwise = HGeneric n

-- | The head of a flattened Core application.
data AppHead
  = -- | a classified variable
    VarHead HeadSymbol
  | -- | a non-variable expression
    ReftHead Calc.Reft

instance Pretty AppHead where
  pPrint (VarHead sym) = text "VarHead" <+> text (show sym)
  pPrint (ReftHead r) = text "ReftHead" <+> pPrint r

-- | Flatten and translate an application, returning a structured head and
-- surrounding let-bindings used to extract expressions from refinements
flattenCoreApp :: Id -> ExtractionTypes -> Id -> CoreExpr -> (Calc.Expr -> Calc.Expr, (AppHead, [CalcArg]))
flattenCoreApp modId infTypes f e =
  let (hd, args) = apps e
      (letBindersArgs, sArgs) = first (foldr (.) id) . unzip $ map transArg (termArgs appHd args)
      (letBinderHd, appHd) =
        case hd of
          Var name -> (id, VarHead headSym)
            where
              headSym = case classifyHead . stripLegalName modId $ show name of
                HGeneric n | isDataConId name -> HDC n
                h -> h
          _ -> second ReftHead . extractLets $ trans modId infTypes f hd
   in (letBinderHd . letBindersArgs, (appHd, sArgs))
  where
    -- Calls use their implicit class context. Keep the type argument of an
    -- overloaded operator while dropping its dictionary.
    termArgs (VarHead (HGeneric _)) = filter (not . isClassEvidence)
    termArgs (VarHead (HDC _)) = filter (not . isClassEvidence)
    termArgs (VarHead (HOperator _)) = filter (not . isClassEvidence)
    termArgs (ReftHead _) = filter (not . isClassEvidence)
    termArgs _ = id
    -- Flattens an application
    apps :: CoreExpr -> (CoreExpr, [CoreExpr])
    apps (App tm1 tm2) = second (++ [tm2]) $ apps tm1
    apps tm = (tm, [])
    -- Translates an argument as a let-binding context and a CalcArg
    transArg :: CoreExpr -> (Calc.Expr -> Calc.Expr, CalcArg)
    transArg (Tick tick (Type _))
      | Just index <- typeAppMarker tick =
          let ExtractionTypes predicateTypes _ typeApps = infTypes
              translate = SLH.transType predicateTypes modId (SLH.ConstrArgsCtx Nothing [])
              typeArg = case M.lookup index typeApps of
                Just (Right (tp : rest))
                  | let translated = translate tp
                  , all ((== translated) . translate) rest -> translated
                  | otherwise -> error ("RefCore: conflicting solved types for argument " ++ show index ++ " in " ++ f)
                Just (Left err) -> error ("RefCore: " ++ err)
                _ -> error ("RefCore: missing metadata for type argument " ++ show index ++ " in " ++ f)
           in (id, TypeArg typeArg)
    transArg (Type _) = (id, TypeArg (error ("RefCore: unmarked type argument in " ++ f)))
    transArg tm = second ReftArg . extractLets $ trans modId infTypes f tm
    -- Extracts structural expressions into let-bindings
    extractLets :: Calc.Expr -> (Calc.Expr -> Calc.Expr, Calc.Reft)
    extractLets (Calc.Reft tm) = (id, tm)
    extractLets tm = (Calc.Let x Nothing tm, Calc.mkVar x)
      where
        x = "x_" ++ hashName tm

-- | Translate a flattened application to Calculus.
transFlattenedApp :: AppHead -> [CalcArg] -> Calc.Expr
transFlattenedApp (ReftHead h) args = Calc.Reft $ mkApp h args
transFlattenedApp (VarHead (HDC n)) args = Calc.Reft $ mkApp (Calc.DC n) args
transFlattenedApp (VarHead (HGeneric n)) args = Calc.Reft $ mkApp (Calc.mkVar n) args
transFlattenedApp (VarHead (HOperator constant)) args =
  let headTerm = Calc.Const constant
   in Calc.Reft $ case constant of
        Calc.BinaryOperator op | Calc.bopHasTypeArgs op -> case args of
          TypeArg _ : _ -> mkApp headTerm args
          [] -> headTerm
          _ -> uError $ ErrOther noSrcSpan $
            text ("RefCore: missing type argument for " ++ prettyShow (mkApp headTerm args))
        _ -> mkApp headTerm (dropWhile isTypeArgument args)
  where
    isTypeArgument (TypeArg _) = True
    isTypeArgument (ReftArg _) = False
transFlattenedApp (VarHead (HConst tm)) _ = Calc.Reft tm
transFlattenedApp (VarHead HUnbox) [ReftArg singleArg] = Calc.Reft singleArg
transFlattenedApp (VarHead HPatError) _ = Calc.Reft undefinedReft
transFlattenedApp (VarHead (HEqChain pop)) [_, ReftArg fstTerm, ReftArg lstTerm] = Calc.Reft $ Calc.Pop pop fstTerm lstTerm
transFlattenedApp (VarHead HCast) [TypeArg _, ReftArg tm, ReftArg (Calc.DC "QED")] =
  Calc.QMark (Calc.Reft Calc.unitTm) (Calc.Reft tm) Calc.unitTm
transFlattenedApp (VarHead HQmark) (_ : _ : ReftArg firstArg : ReftArg secondArg : _) =
  Calc.QMark (Calc.Reft firstArg) (Calc.Reft secondArg) Calc.ttTm
transFlattenedApp (VarHead HLambda) args = Calc.Reft $ unexpected "lambda" args
transFlattenedApp (VarHead (HEqChain pop)) args = Calc.Reft $ unexpected (prettyShow pop) args
transFlattenedApp (VarHead HCast) args = Calc.Reft $ unexpected "***" args
transFlattenedApp (VarHead HQmark) args = Calc.Reft $ unexpected "?" args
transFlattenedApp (VarHead HUnbox) args = Calc.Reft $ unexpected "unbox" args

unexpected :: Id -> [CalcArg] -> a
unexpected n as = error $ "transFlattenedApp: unexpected args for " ++ n ++ ": " ++ prettyShow as

-- | Creates an application containing potential term and type arguments
mkApp :: Calc.Reft -> [CalcArg] -> Calc.Reft
mkApp hd args = foldl (\acc arg -> case arg of ReftArg r -> Calc.App acc r; TypeArg tp -> Calc.TyApp acc tp) hd args

transName :: Id -> Calc.Reft
transName "?" = error "Impossible: '?'"
transName n = case classifyHead n of
  HConst tm -> tm
  HOperator constant -> Calc.Const constant
  _ -> Calc.mkVar n

toStr :: (Data a) => a -> String
toStr = showConstr . toConstr

-- | Translate Haskell expressions.
-- The first argument is the name of the top-level binder we are translating.
-- Unsupported: casts, coercions, mutually recursive lets
-- Ignored: ticks
trans :: Id -> ExtractionTypes -> Id -> CoreExpr -> Calc.Expr
trans modId _ _ (Var n)
  | M.member strippedName SLH.builtinDCs = Calc.Reft $ transName strippedName
  | isDataConId n = Calc.Reft $ Calc.DC strippedName
  | otherwise = Calc.Reft $ transName strippedName
  where
    strippedName = stripLegalName modId $ show n
trans modId infTypes f app@App {} = transApp modId infTypes f app
trans modId infTypes f (Case e binder _ alts) = transCase modId infTypes f e binder alts
trans modId infTypes f (Let bind e) = transLet modId infTypes f bind e
trans modId infTypes f (Tick _ e) = trans modId infTypes f e
trans _ _ _ (Lit lit) = Calc.Reft $ transLit lit
trans _ _ _ t@Type {} = error $ "found type Core expression that is not an argument: " ++ toStr t
trans _ _ _ c@Coercion {} = error $ "coercion expression not supported: " ++ toStr c
trans _ _ _ c@Cast {} = error $ "cast expression not supported: " ++ toStr c
trans _ _ _ l@(Lam {}) = error $ "lambda-abstraction outside of let-binding not supported: " ++ toStr l

-- | Translate applications by flattening them and translating the parsed application
transApp :: Id -> ExtractionTypes -> Id -> CoreExpr -> Calc.Expr
transApp modId infTypes f app = letBinders $ transFlattenedApp appHead sArgs
  where
    (letBinders, (appHead, sArgs)) = flattenCoreApp modId infTypes f app

-- | Translate case expressions
transCase :: Id -> ExtractionTypes -> Id -> CoreExpr -> Var -> [CoreAlt] -> Calc.Expr
transCase modId infTypes f e _ [] = trans modId infTypes f e
-- TODO: we now support match on simple terms, so change mkCase to support it
transCase modId infTypes f e binder alts = mkCaseExpr eT
  where
    mkCaseExpr (Calc.Reft (Calc.Var (Calc.TermVar x' _ _))) = mkCase f x' typeArgs branches
    mkCaseExpr (Calc.Reft {}) = Calc.Let y Nothing eT (mkCase f y typeArgs branches)
    mkCaseExpr _ = error $ "unexpected case: case " ++ prettyShow eT ++ " of \n" ++ intercalate "\n" (map show branches)
    eT = trans modId infTypes f e
    y = "x_" ++ hashName eT
    branches = map (altToClause modId infTypes f) alts
    typeArgs = case splitTyConApp_maybe (varType binder) of
      Just (_, args) -> map (SLH.transType mempty modId (SLH.ConstrArgsCtx Nothing []) . ofType) args
      Nothing -> []

-- | Translate let bindings
transLet :: Id -> ExtractionTypes -> Id -> CoreBind -> CoreExpr -> Calc.Expr
transLet modId infTypes f bind body =
  let (x, ex) = deconstructBind bind
   in case ex of
        _ | isClassPred (varType x) -> trans modId infTypes f body
        Lit {} -> trans modId infTypes f body -- ignore let lit (part of patError)
        _ ->
          -- Since λ-abstractions are encoded in lets, we simply rename the
          -- variables bound in the translated type using the names introduced
          -- by the λs in Core
          let (ys, ex') = collectLambdas ex
              tp = SLH.transType (predicateTypesOf infTypes) modId (SLH.ConstrArgsCtx Nothing []) <$> binderType infTypes x
           in Calc.Let
                (stripLegalName modId $ show x)
                (Calc.renameParams ys <$> tp)
                (trans modId infTypes f ex')
                (trans modId infTypes f body)
  where
    collectLambdas (Lam y e)
      | isTermBinder y = first ((stripLegalName modId $ show y) :) $ collectLambdas e
      | otherwise = error ("RefCore: local binding in " ++ f ++ " requires a monomorphic refinement type")
    collectLambdas e = ([], e)

-- | Trivial translation of literals
transLit :: Literal -> Calc.Reft
transLit (LitNumber _ n) = Calc.Const (Calc.IntegerConstant n)
transLit (LitString s) = Calc.Const (Calc.StringConstant (show s))
transLit (LitFloat x) = Calc.Const (Calc.FloatingConstant (fromRational x))
transLit (LitDouble x) = Calc.Const (Calc.FloatingConstant (fromRational x))
transLit other = error $ "Unsupported literal " ++ toStr other

-- | Fall back to non-mutually recursive binds
deconstructBind :: CoreBind -> (Var, CoreExpr)
deconstructBind (NonRec b e) = (b, e)
deconstructBind (Rec [(b, e)]) = (b, e)
deconstructBind (Rec (_ : _)) = error "Found list of mutually recursive binders while translating."
deconstructBind (Rec []) = error "Found empty list of mutually recursive binders while translating."

-- | Retrieves the type inferred by Liquid Haskell for a variable
binderType :: ExtractionTypes -> Var -> Maybe SpecType
binderType (ExtractionTypes _ (AI infTypes) _) x =
  case HM.lookup (getSrcSpan x) infTypes of
    Just [(Just qualifName, tp)] ->
      return $ assert (Text.unpack (snd $ Text.breakOnEnd (Text.singleton '.') qualifName) == show x) tp
    _ -> Nothing

-- | Straightforward translation of Haskell cases
altToClause :: Id -> ExtractionTypes -> Id -> CoreAlt -> Branch
altToClause modId infTypes f (Alt con bs e) =
  ((go con, [(stripLegalName modId (show b), False) | b <- bs, isTermBinder b]), Just (trans modId infTypes f e))
  where
    go :: AltCon -> String
    -- NOTE: was `show dc`, but no show instance for DataCon
    go (DataAlt dc) = stripLegalName modId $ showSDocUnsafe (ppr dc)
    go (LitAlt lit) = show (transLit lit)
    go DEFAULT = "_"

-- | Flattens and translate abstractions
--
-- > flattenFun(λx1. λx2.…λxn.e) = λx1…xn.trans(e)
flattenFun :: Id -> ExtractionTypes -> Id -> CoreExpr -> ([(Id, Bool)], Calc.Expr)
flattenFun modId infTypes f (Lam b e)
  | isId b && isClassPred (varType b) = flattenFun modId infTypes f e
  | otherwise = first ((name, isSystemName (varName b)) :) $ flattenFun modId infTypes f e
  where
    name = stripLegalName modId (show b)
flattenFun modId infTypes f e = ([], trans modId infTypes f e)

{- The following is based on code liquidhaskell-boot Transforms/CoreToLogic -}

-- | Cut redundant branches and matches and construct the given match
mkCase :: Id -> Id -> [Calc.RefType] -> [Branch] -> Calc.Expr
mkCase f x typeArgs = transCaseExpr (Just f) x False . map substitutePattern
  where
    -- Rebuild a matched value with the type arguments of its Core scrutinee.
    -- The substitution can also insert this application in a refinement.
    substitutePattern branch =
      let patternTerm = Calc.mkApplications (Calc.DC (brCon branch)) typeArgs (map Calc.mkVar (brVars branch))
       in modifyBrBody (Calc.subst (Calc.TermSub patternTerm) x) branch

collapseUnproductiveMatches :: Branch -> Branch
collapseUnproductiveMatches = modifyBrBody go
  where
    go (Calc.Case x branches b) = Calc.Case x (map collapseUnproductiveMatches branches) b
    go e = e

-- | remove redundant branches/matches from a pattern match
transCaseExpr :: Maybe Id -> Id -> Bool -> [Branch] -> Calc.Expr
transCaseExpr = recurse []
  where
    recurse :: [(Id, (Id, [Id]))] -> Maybe Id -> Id -> Bool -> [Branch] -> Calc.Expr
    recurse prevPats fO indVar _ cases' =
      {- traceFuncRet ["recurse", show prevPats, show fO, indVar, show isRec, show cases] $ -}
      Calc.substs (map (\(x, r) -> (Calc.TermSub r, x)) substs) res
      where
        res = caseOrInduct indVar branches
        (cutCases, substs) = cutRedundantBranches indVar prevPats cases'
        cleanedCases = map collapseUnproductiveMatches cutCases
        isRecursive :: Calc.Expr -> Bool
        isRecursive e = maybe False (`occursFreeIn` e) fO
        branches = map (modifyBrBody transBranchE) cleanedCases
        transBranchE :: Calc.Expr -> Calc.Expr
        transBranchE e@(Calc.Case (Calc.Var (Calc.TermVar x _ _)) css _) = recurse prevPats fO x (isRecursive e) css
        transBranchE   (Calc.Let x tpx def' tm) = Calc.Let x tpx (transBranchE def') (transBranchE tm)
        transBranchE e = e
        caseOrInduct :: Id -> [Branch] -> Calc.Expr
        caseOrInduct x brs = Calc.Case (Calc.mkVar x) brs Nothing

    -- \| Remove cases from nested matches whose patterns contradict the current branch's pattern in an ambient match
    cutRedundantBranches :: Id -> [(Id, (Id, [Id]))] -> [Branch] -> ([Branch], [(Id, Calc.Reft)])
    cutRedundantBranches n prevPats = second concat . unzip . cutBranches . filterBranches
      where
        filterBr br =
          ((n, (brCon br, brVars br)) `notElem` prevPats)
            || trace
              ( unwords
                  [ "cutting case: ",
                    show (brCon br, brVars br),
                    show (brBody br),
                    "from match on",
                    show n,
                    "due to redundancy with previous match patterns",
                    show prevPats
                  ]
              )
              False
        filterBranches = filter filterBr
        cutBranches :: [Branch] -> [(Branch, [(Id, Calc.Reft)])]
        cutBranches =
          mapMaybe
            ( \br -> case brBody br of
                Nothing -> Just (br, [])
                Just body ->
                  first (\body' -> ((brCon br, brVarsWithInd br), Just body'))
                    <$> cutRedundantMatches (prevPats ++ [(n, (brCon br, brVars br))]) body
            )

    -- \| Translate nested matches, replacing redundant matches with the translation of the only matching branch
    cutRedundantMatches :: [(Id, (Id, [Id]))] -> Calc.Expr -> Maybe (Calc.Expr, [(Id, Calc.Reft)])
    cutRedundantMatches prevPats (Calc.Case (Calc.Var (Calc.TermVar m _ _)) branches _) | m `elem` map fst prevPats = res
      where
        -- \| The previous pattern in which we already matched on the same variable as we do now, if any
        prevPat = find ((== m) . fst) prevPats
        -- \| Pattern and expression in the branch, in which the pattern matches the previous pattern, if any
        caseExpr = find ((== (fst . snd <$> prevPat)) . Just . brCon) branches
        caseVarSub = case (snd . snd <$> prevPat, brVars <$> caseExpr) of
          (Just args, Just args') -> newSubst
            where
              newSubst = mapMaybe mkSubstO (zip args args')
              mkSubstO (x, y) = case (unspecName x, unspecName y) of
                (True, False) -> Just (x, Calc.mkVar y) -- if variable is specified now, but not earlier use current name throughout
                (False, True) -> Just (y, Calc.mkVar x) -- if variable was specified before, but not now use previous name here as well
                (_, _) -> Nothing
              unspecName x = ("lq_anf" `isPrefixOf` x && all isDigit (removePrefix "lq_anf" x)) || "ds_d" `isPrefixOf` x
          _ -> []
        -- \| The translation of the only branch in which the pattern is consistent with the previously matched pattern matched against the same expression
        recO =
          ( \br -> case brBody br of
              Nothing -> Just (Calc.Reft undefinedReft, [])
              Just body -> cutRedundantMatches prevPats body
          )
            =<< caseExpr
        res = second (++ caseVarSub) <$> recO
    cutRedundantMatches prevPats (Calc.Case r@(Calc.Var (Calc.TermVar m _ _)) branches b) = Just (Calc.Case r branches' b, subs)
      where
        (branches', subs) = cutRedundantBranches m prevPats branches
    cutRedundantMatches _ tm = Just (tm, [])
