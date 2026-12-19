{-# LANGUAGE OrPatterns #-}
{-# OPTIONS_GHC -Wall #-}

module Language.Haskell.Liquid.RefCore.Parse
  ( -- ** type aliases for intermediate data
    SpecPair,
    PData (..),

    -- ** "parsers" for the specification data extracted from LH
    parseToSpecPair,
    parsePData,

    -- ** combine "parsed" LH specification data with GHC
    getImportFiles,
    combineDefsAndLemmas,

    -- ** utility function
    signatureToArgsRet,
  )
where

import Control.Monad (filterM)
import Data.Bifunctor (first)
import Data.Char (isDigit)
import Data.List (mapAccumL, nub, partition, sortOn, stripPrefix)
import Data.Maybe (fromMaybe)
import Data.Set (fromList, isSubsetOf)
import qualified Data.Set as Set
import Data.Tuple.Extra (snd3)
-- import Debug.Trace (trace)
import GHC.Types.Name (getOccString)
import GHC.Types.Var (Var, varName)
import qualified Language.Fixpoint.Types as F (Located (..), dummySymbol, symbolString)
import qualified Language.Haskell.Liquid.RefCore.Calculus as Calc
import Language.Haskell.Liquid.RefCore.CoreToLH (Def (..))
import Language.Haskell.Liquid.RefCore.Misc
import Language.Haskell.Liquid.RefCore.Names (Id, freshVar)
import qualified Language.Haskell.Liquid.RefCore.SpecToLH as SLH
import qualified Language.Haskell.Liquid.Types.RType as LhLib
import System.Directory (doesFileExist)
import System.FilePath (joinPath, (<.>), (</>))
-- import Text.PrettyPrint.Annotated.HughesPJClass hiding (first)

-- ** LH -> Calculus parsing

type SpecPair = (Id, LhLib.SpecType)

-- | Parsed data declarations extracted from Liquid Haskell
data PData = PData
  { -- | refined types of data constructors
    pdCtors :: [(Var, F.Located LhLib.SpecType)],
    -- | refined types of type constructors
    pdTyCons :: [LhLib.TyConP],
    -- | Class requirements of individual constructor refinements.
    pdCtorContexts :: [(Var, [Calc.ClassConstraint])]
  }

-- , [LhLib.Located DataCon], [F.DataDecl]) -- more data type info, in case they are needed
parseToSpecPair :: Id -> (Var, F.Located LhLib.SpecType) -> SpecPair
parseToSpecPair modId (v, F.Loc _ _ spec) = (stripLegalName modId $ show (varName v), spec)

-- | Parse refined type constructors into Calculus declarations
parsePData :: SLH.PredicateTypes -> Id -> PData -> [Calc.Decl]
parsePData predicateTypes modId (PData cs typConstrs contexts) =
  {- trace ("parsePData " ++ modId ++ "\n("++show constrs++", "++show typConstrs++")") $ -}
  map mkData (filter (not . isBuiltinDatatype . fst) typeNames)
  where
    -- translate each branch
    constrs :: [(Id, Calc.TypeScheme)]
    constrs = map (parseSpec . parseToSpecPair modId) cs
    parseSpec (c, sig) =
      let context = fromMaybe [] (lookup c byName)
          (αs, Calc.QualifiedType constraints tp) =
            Calc.splitScheme (SLH.transSig predicateTypes modId (Just c) context sig)
          (args', ret) = signatureToArgsRet tp
          args_ = map defaultBind args'
          args = mkDistinct args_
       in (c, Calc.mkScheme αs (Calc.QualifiedType constraints (Calc.mkArrows args ret)))
    mkDistinct [] = []
    mkDistinct ((x, xData) : tl) = (x, xData) : mkDistinct (map (first (\y -> if y == x then y ++ "_" else y)) tl)
    -- we translate every type constructor that is not already built-in
    typeNames =
      map
        (\(LhLib.TyConP _ con αs _ _ _ _) -> (SLH.showppStripped modId con, map (\(LhLib.RTV α) -> getOccString α) αs))
        typConstrs
    -- find the translated branches corresponding to typeName
    getConstrs :: Id -> [(Id, Calc.TypeScheme)]
    getConstrs typeName = filter (isConstrOf typeName . resultType . snd) constrs
    resultType scheme =
      let (_, Calc.QualifiedType _ tp) = Calc.splitScheme scheme
       in snd3 (snd (Calc.arrs tp))
    isConstrOf typeName (Calc.TC n _) = n == typeName
    isConstrOf _ (Calc.Builtin _; Calc.TyVar _) = False
    -- Assemble typeName and the corresponding translated branches
    byName = [(stripLegalName modId (show (varName v)), ctx) | (v, ctx) <- contexts]
    mkData (typeName, vars) = Calc.Data typeName vars (nub (concat contexts')) branches
      where
        (contexts', branches) = unzip (map splitContext (sortOn fst (getConstrs typeName)))
        splitContext (ctor, scheme) =
          let (αs, Calc.QualifiedType context tp) = Calc.splitScheme scheme
              (_, (_, result, _)) = Calc.arrs tp
              instantiation = case result of
                Calc.TC _ args ->
                  [(Calc.RenameType param, v) | (param, Calc.RefType _ (Calc.TyVar v) _) <- zip vars args]
                _ -> []
              -- The datatype context can bind only parameters of the result.
              mentionsOnlyParameters constraint =
                Calc.freeVars constraint `isSubsetOf` fromList (map snd instantiation)
              (datatypeContext, ctorContext) = partition mentionsOnlyParameters context
              scopedContext = filter (\constraint -> Calc.freeVars constraint `isSubsetOf` fromList αs) ctorContext
           in (map (Calc.substs instantiation) datatypeContext, (ctor, Calc.mkScheme αs (Calc.QualifiedType scopedContext tp)))

-- ** translating the intermediate data structures to 'Calc.Decl's

-- | combine the defs and lemmas into a list of 'Calc.Decl' and sort them in dependency order
combineDefsAndLemmas :: [(Def, Maybe Calc.TypeScheme, Bool)] -> [Calc.Decl]
combineDefsAndLemmas = map parseDef

-- | compute the file path of the module with given name
getImportFile :: FilePath -> String -> FilePath
getImportFile examplesFolder moduleName = examplesFolder </> joinPath (split '.' moduleName) <.> "hs"

-- | filter out only those imported module names that correspond to files in the lhExamples folder
filterImports :: String -> [String] -> IO [String]
filterImports examplesFolder =
  filterM (doesFileExist . getImportFile examplesFolder)

-- | Get the imported filenames and the import declarations for the specified module names
getImportFiles :: String -> [String] -> IO [String]
getImportFiles examplesFolder potentialImports =
  map (getImportFile examplesFolder) <$> filterImports examplesFolder potentialImports

isLemma :: Calc.RefType -> Bool
isLemma = (== "()") . typeName . snd3 . snd . Calc.arrs
  where
    typeName :: Calc.BaseType -> String
    typeName (Calc.Builtin c) = show c
    typeName (Calc.TC n _) = n
    typeName (Calc.TyVar α) = α

parseDef :: (Def, Maybe Calc.TypeScheme, Bool) -> Calc.Decl
parseDef (Def dname args body _, Just sig, b) =
  Calc.Definition dname fullTp bodyRenamed b
  where
    (originalTyArgs, Calc.QualifiedType _ originalTp) = Calc.splitScheme sig
    usedNames = Set.unions [fromList (map fst args), Calc.freeVars body, Calc.freeVars sig, localLetNames body]
    boundNames = Calc.boundVars body `Set.union` Calc.boundVars sig
    sigBinders = map (const Nothing) originalTyArgs ++ map (Just . fst) (fst (Calc.arrs originalTp))
    (_, argNames) = mapAccumL chooseName usedNames (zip args sigBinders)
    chooseName used ((coreName, generated), Just specName)
      | generated, hasSpecName specName, specName /= coreName =
          let name = if specName `Set.member` used then freshVar specName (used `Set.union` boundNames) else specName
           in (Set.insert name used, name)
    chooseName used ((coreName, _), _) = (used, coreName)
    hasSpecName name =
      name `notElem` ["", "_", removeIllegalCharacters (F.symbolString F.dummySymbol)]
        && not (maybe False (all isDigit . removePrefix "x") (stripPrefix "lq_tmp" name))
    (sigTyArgs, Calc.QualifiedType context sigRenamed) =
      Calc.splitScheme (Calc.renameSchemeParams argNames sig)
    bodyRenamed = Calc.substs
      [(eitherRename binder new, old) | ((old, _), binder, new) <- zip3 args sigBinders argNames, old /= new] body
    eitherRename Nothing = Calc.RenameType
    eitherRename (Just _) = Calc.Rename
    (sigArgs, sRes) = signatureToArgsRet sigRenamed
    termArgs = [name | (name, Just _) <- zip argNames sigBinders]
    fullTp = Calc.mkScheme sigTyArgs (Calc.QualifiedType context (Calc.mkArrows (zip termArgs sigArgs) retTp))
    retTp =
      if isLemma sigRenamed
        then case sRes of
          Calc.RefType _ _ reft -> Calc.RefType (dname ++ "_claim") Calc.unitTp reft
          _ -> error $ "Lemma " ++ dname ++ " has unexpected arrow return type"
        else sRes
parseDef (Def dname _ _ _, Nothing, _) = error $ "Top-level definition or lemma " ++ dname ++ " without signature is forbidden."

-- A local function's arguments are bound in its annotation and also scope
-- over its definition. Leave those names and recursive let binders available
-- to the local definition when choosing names for the outer parameters.
localLetNames :: Calc.Expr -> Set.Set Id
localLetNames (Calc.Reft _) = Set.empty
localLetNames (Calc.Let name tp def body) =
  Set.insert name (Set.unions [Calc.boundVars tp, localLetNames def, localLetNames body])
localLetNames (Calc.Case _ branches _) =
  Set.unions [localLetNames body | (_, Just body) <- branches]
localLetNames (Calc.QMark def body _) = localLetNames def `Set.union` localLetNames body

-- | replace the names of variables v in refinement types {v:A|p} of arguments x by x
signatureToArgsRet :: Calc.RefType -> ([Calc.RefType], Calc.RefType)
signatureToArgsRet sig = (args, ret)
  where
    (sigArgs, (v0, sResTp, sResReft)) = Calc.arrs sig
    names = map fst sigArgs
    v = freshVar v0 (fromList names)
    ret = Calc.RefType v sResTp $ Calc.subst (Calc.Rename v) v0 sResReft
    args = map renameArg sigArgs
    renameArg (n, Calc.RefType x tp reft) = Calc.RefType m tp (Calc.subst (Calc.Rename m) x reft)
      where
        m = if n /= "" then n else x
    renameArg (_, arr@Calc.ArrType {}) = arr

-- > defaultBind({x:A | r})  = (x, {x:A | r})
-- > defaultBind(x:Tx -> Y) = (x, (x: Tx -> Y))
defaultBind :: Calc.RefType -> (Id, Calc.RefType)
defaultBind r@(Calc.RefType nm _ _) = (nm, r)
defaultBind a@(Calc.ArrType nm _ _) = (nm, a)
