{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE OrPatterns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | Grammar, pretty printing and substitution for RefCore
module Language.Haskell.Liquid.RefCore.Calculus
  ( -- * Grammar
    Builtin (..),
    BaseType (..),
    RefType (..),
    QualifiedType (..),
    TypeScheme (..),
    Decl (..),
    ClassConstraint (..),
    Expr (..),
    Reft (.., StringLit, IntLit, FloatLit, Neg, Bop, BopWithTypes),
    Constant (..),
    TermVar (..),
    ProjKind (..),
    Localization (..),
    DesState (..),
    Bop (..),
    bopHasTypeArgs,
    ProofOp (..),

    -- * Builtin type and data constructors
    builtinDCs,
    builtinTCs,
    boolTp,
    ttTm,
    ffTm,
    unitTp,
    unitTm,
    listTp,
    consTm,
    nilTm,

    -- * Construction and destruction
    mkVar,
    mkAnd,
    isTrivial,
    arrs,
    mkArrows,
    splitScheme,
    mkScheme,
    apps,
    mkApplications,
    renameParams,
    renameSchemeParams,

    -- * Free variables and substitution
    Subable (..),
    subableFreeVars,
    HasVars (..),
    freeTermVars,
    freeTypeVars,
    freeVars,
    fresh,
    substs,
  )
where

import Data.Bifunctor (first)
import Data.Binary (Binary)
import Data.Data
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
-- import Debug.Trace (trace)

import Data.Maybe (isNothing)
import Data.Set (Set)
import qualified Data.Set as Set
import GHC.Generics (Generic)
import Language.Haskell.Liquid.RefCore.Names (Id, boolTpName, consTmName, ffTmName, freshVar, listTpName, nilTmName, ttTmName, unitTmName, unitTpName)
import Text.PrettyPrint
import Text.PrettyPrint.HughesPJClass hiding (first)
import Prelude hiding (lookup, (<>))

-- * The grammar

-- ** Types

-- | Builtin types
-- In Fixpoint, we have the Constant types Integer, Double and Text. There, from GHC.Core,
-- Floats are stored as Double, and Chars and Strings are converted to Text (we switch back to
-- Strings for simplicity). Other GHC.Core literals are not relevant for us
--
-- > B ::= Integer | Double | String
data Builtin = Integer | Double | String deriving (Data, Eq, Show, Generic, Binary)

-- | Base Types
--
-- > A ::= B | TC R* | α
data BaseType = Builtin Builtin | TC Id [RefType] | TyVar Id deriving (Data, Eq, Show, Generic, Binary)

-- | Refinement types
--
-- > R ::= {x: A | r} | x:Rx -> R
data RefType
  = RefType Id BaseType Reft
  | ArrType Id RefType RefType
  deriving (Data, Show, Generic, Binary)

-- | A refinement type with an optional class context (the empty list is unqualified).
--
-- > ρ ::= R | q* => R
data QualifiedType = QualifiedType [ClassConstraint] RefType
  deriving (Data, Eq, Show, Generic, Binary)

-- | A qualified type with prenex quantification.
--
-- > S ::= ρ | ∀α, S
data TypeScheme
  = Scheme QualifiedType
  | FAType Id TypeScheme
  deriving (Data, Show, Generic, Binary)

-- ** Declaration-level grammar

-- | Declarations
--
-- > D ::= data tc α* [constraints] := (C :: S)*
-- >     | (reflect)? def f :: S := e
data Decl
  = -- | Datatype name, parameters, class context, and constructor signatures.
    Data Id [Id] [ClassConstraint] [(Id, TypeScheme)]
  | -- | Function name, type scheme, body, and whether it is reflected.
    Definition Id TypeScheme Expr Bool
  | -- | imported module: module name and its declarations
    Import Id [Decl]
  deriving (Data, Eq, Show, Generic, Binary)

-- | A class applied to its arguments
data ClassConstraint = ClassConstraint Id [RefType]
  deriving (Data, Eq, Show, Generic, Binary)

-- TODO: make proof operators polymorphic

-- | Structural expressions
--
-- > e ::= r
-- >     | let x (:: R)? := e in e
-- >     | case r of (C [(x,bool)]* |-> (e | unreachable))*
-- >     | e ? (e proves r)
data Expr
  = -- | Refinement used as expression
    Reft Reft
  | -- | Let with type annotation. binds the dependent variables in R
    --   for lets in the code, we can always get an annotation, but we also create some for ANF
    Let Id (Maybe RefType) Expr Expr
  | -- | Pattern matching (includes conditionals), with Maybe for optional branches.
    --   The boolean in the list of parameters is true if the parameter is inductive
    --   and we are destructing one of the parameters of the function
    --   The last element indicates if the case must be translated to
    --   destruct (Nothing) or induction, in which case we have the list of variables to generalize
    Case Reft [((Id, [(Id, Bool)]), Maybe Expr)] (Maybe [Id])
  | QMark Expr Expr Reft
  deriving (Data, Show, Generic, Binary)

-- | Simple LH terms including formulas.
--   Terms of this type can occur as (sub)terms in refinements
--   Variables are annotated with their localization and,
--   if they are a function type, with their unrefined return type
--
-- > var ::= x/(A,loc)
-- > r ::= var
-- >     | constant
-- >     | C
-- >     | r r
-- >     | r [R]
-- >     | r `pop` r
-- >     | inj(v, R)
-- >     | proj(r)
-- >     | sub(r, R, R)
data Reft
  = Var TermVar
  | Const Constant
  | DC Id
  | App Reft Reft
  | TyApp Reft RefType
  | Pop ProofOp Reft Reft
  | Sub Reft RefType RefType
  | Inj TermVar RefType
  | Proj ProjKind Reft
  deriving (Data, Eq, Show, Generic, Binary)

-- | Primitive values and operations. Operators use the same application
-- nodes as other terms.
data Constant
  = StringConstant String
  | IntegerConstant Integer
  | FloatingConstant Double
  | BooleanNot
  | BinaryOperator Bop
  deriving (Data, Eq, Show, Generic, Binary)

-- Compatibility patterns for Lava consumers of the previous grammar.
pattern StringLit :: String -> Reft
pattern StringLit value = Const (StringConstant value)

pattern IntLit :: Integer -> Reft
pattern IntLit value = Const (IntegerConstant value)

pattern FloatLit :: Double -> Reft
pattern FloatLit value = Const (FloatingConstant value)

pattern Neg :: Reft -> Reft
pattern Neg operand = App (Const BooleanNot) operand

pattern Bop :: Bop -> Reft -> Reft -> Reft
pattern Bop op lhs rhs <- BopWithTypes op _ lhs rhs
  where Bop op lhs rhs = BopWithTypes op [] lhs rhs

pattern BopWithTypes :: Bop -> [RefType] -> Reft -> Reft -> Reft
pattern BopWithTypes op types lhs rhs <- App (App (binaryHead -> Just (op, types)) lhs) rhs
  where BopWithTypes op types lhs rhs = mkApplications (Const (BinaryOperator op)) types [lhs, rhs]

binaryHead :: Reft -> Maybe (Bop, [RefType])
binaryHead = go []
  where
    go types (TyApp headTerm tp) = go (tp : types) headTerm
    go types (Const (BinaryOperator op)) = Just (op, types)
    go _ _ = Nothing

-- | A term variable with its optional return base type and localization.
data TermVar = TermVar Id (Maybe BaseType) Localization
  deriving (Data, Eq, Show, Generic, Binary)

-- | The different kinds of projections:
-- `proj` from the generalized projections typeclass,
-- Rocq's `proj1_sig1` and `proj2_sig`
-- FIX: we shouldn't need this here, only in Rocq,
-- but Rocq cannot always find the correct instance
data ProjKind = GenProj | Sig1 | Sig2 deriving (Data, Eq, Show, Generic, Binary)

-- | Localization of the variables.
-- The recursive variables take the name of the induction variable
-- (this is used to clean up unused IHs) and the current branch pattern
--
-- loc ::= L | G | Y (x, σ)
data Localization = Local | Global | Recursive Id [DesState] deriving (Data, Eq, Show, Generic, Binary)

-- | State of the parameters: either intact (with name and arity) or destructed
-- This state is used to elaborate pattern matching and recursive variables, and to translate recursive calls
data DesState = Param Id Integer | Destructed deriving (Data, Eq, Show, Generic, Binary)

-- | Builtin binary operators (@op@)
data Bop
  = Plus
  | Minus
  | Times
  | Div
  | Mod
  | Eq
  | Neq
  | Leq
  | Geq
  | Lt
  | Gt
  | And
  | Or
  | Impl
  | Iff
  deriving (Data, Eq, Generic, Binary)

-- | Operators whose extracted applications carry type arguments.
-- TODO: Generalize division and modulo beyond Integer.
bopHasTypeArgs :: Bop -> Bool
bopHasTypeArgs op = op `elem` [Plus, Minus, Times, Eq, Neq, Leq, Geq, Lt, Gt]

-- | Binary proof operators
--
-- > pop ::= === | =<= | =>=
data ProofOp = PEq | PLeq | PGeq deriving (Data, Eq, Generic, Binary)

-- Builtin type and data constructors

-- TODO: add lists as builtin
builtinDCs :: [Reft]
builtinTCs :: [BaseType]
builtinDCs = [ttTm, ffTm, unitTm, consTm, nilTm]

builtinTCs = [boolTp, unitTp]

boolTp, unitTp :: BaseType
boolTp = TC boolTpName []
unitTp = TC unitTpName []

listTp :: RefType -> BaseType
listTp tp = TC listTpName [tp]

unitTm, ttTm, ffTm, consTm, nilTm :: Reft
ttTm = DC ttTmName
ffTm = DC ffTmName
unitTm = DC unitTmName
consTm = DC consTmName
nilTm = DC nilTmName

-- * Functions on the terms

-- | Make a local variable reference with a dummy type
mkVar :: Id -> Reft
mkVar x = Var (TermVar x Nothing Local)

-- | Wrapper for And, defined as TT for empty conjuncts list
mkAnd :: [Reft] -> Reft
mkAnd args = if null args' then ttTm else foldl1 (Bop And) args'
  where
    args' = filter (not . isTrivial) args

-- | Whether a term is superficially equivalent to True
isTrivial :: Reft -> Bool
isTrivial r | r == ttTm = True
isTrivial (Neg (Neg r)) = isTrivial r
isTrivial (Neg r) | r == ffTm = True
isTrivial (Bop And r1 r2) = isTrivial r1 && isTrivial r2
isTrivial (Bop Or r1 r2) = isTrivial r1 || isTrivial r2
isTrivial _ = False

-- | Split off the arguments of a refinement type.
arrs :: RefType -> ([(Id, RefType)], (Id, BaseType, Reft))
arrs (RefType x a r) = ([], (x, a, r))
arrs (ArrType x tpx tp) = first ((x, tpx) :) (arrs tp)

-- | Build a refinement type from its arguments and result.
mkArrows :: [(Id, RefType)] -> RefType -> RefType
mkArrows args ret = foldr (uncurry ArrType) ret args

-- | Split off the quantified type variables of a scheme, in binder order.
splitScheme :: TypeScheme -> ([Id], QualifiedType)
splitScheme (Scheme tp) = ([], tp)
splitScheme (FAType α tp) = first (α :) (splitScheme tp)

-- | Quantify a qualified type over the given type variables.
mkScheme :: [Id] -> QualifiedType -> TypeScheme
mkScheme αs tp = foldr FAType (Scheme tp) αs

-- | Flattens an application
apps :: Reft -> (Reft, [RefType], [Reft])
apps (App tm1 tm2) = let (hd, args, refts) = apps tm1 in (hd, args, refts ++ [tm2])
apps tm@(TyApp {}) = let (hd, tpArgs) = aux tm in (hd, tpArgs, [])
  where
    aux (TyApp tm1 tm2) = let (hd, tpArgs) = aux tm1 in (hd, tpArgs ++ [tm2])
    aux (App {}) = error "Calculus.apps: found term application before type application"
    aux tm' = (tm', [])
apps tm = (tm, [], [])

-- | Inversion operaton of apps
mkApplications :: Reft -> [RefType] -> [Reft] -> Reft
mkApplications hd tpArgs args = foldl App (foldl TyApp hd tpArgs) args

-- | Rename the arguments of a refinement type, including uses in later types.
renameParams :: [Id] -> RefType -> RefType
renameParams (y : ys) tp0@(ArrType x tpx tp)
  | x == y = ArrType x tpx (renameParams ys tp)
  | y `Set.member` freeTermVars tp =
      error . render $ "Name clash while renaming variable" <+> text x <+> "to" <+> text y <+> "in" <+> pPrint tp0
  | otherwise = ArrType y tpx (renameParams ys (subst (Rename y) x tp))
renameParams _ tp = tp

-- | Rename the quantified variables of a scheme, then its term parameters.
renameSchemeParams :: [Id] -> TypeScheme -> TypeScheme
renameSchemeParams [] tp = tp
renameSchemeParams (β : ys) tp0@(FAType α tp)
  | α == β = FAType α (renameSchemeParams ys tp)
  | β `Set.member` freeTypeVars tp =
      error . render $ "Name clash while renaming variable" <+> text α <+> "to" <+> text β <+> "in" <+> pPrint tp0
  | otherwise = FAType β (renameSchemeParams ys (subst (RenameType β) α tp))
renameSchemeParams ys (Scheme (QualifiedType context tp)) =
  Scheme (QualifiedType context (renameParams ys tp))

-- ** Substitution and free variables

data Subable
  = TypeSub RefType
  | TermSub Reft
  | ProjectedSub Reft -- The replacement already represents the projected value.
  | Rename Id
  | RenameType Id

termReplacement :: Subable -> Maybe Reft
termReplacement (TermSub r) = Just r
termReplacement (ProjectedSub r) = Just r
termReplacement _ = Nothing

-- | Free variables of a subable term
subableFreeVars :: Subable -> Set Id
subableFreeVars (TypeSub tp) = freeVars tp
subableFreeVars (TermSub r) = freeVars r
subableFreeVars (ProjectedSub r) = freeVars r
subableFreeVars (Rename x) = Set.singleton x
subableFreeVars (RenameType x) = Set.singleton x

typeSubstitution :: Subable -> Bool
typeSubstitution (TypeSub _) = True
typeSubstitution (RenameType _) = True
typeSubstitution _ = False

subableFreeTerms :: Subable -> Set Id
subableFreeTerms (TypeSub tp) = freeTermVars tp
subableFreeTerms (TermSub r) = freeTermVars r
subableFreeTerms (ProjectedSub r) = freeTermVars r
subableFreeTerms (Rename x) = Set.singleton x
subableFreeTerms (RenameType _) = Set.empty

subableFreeTypes :: Subable -> Set Id
subableFreeTypes (TypeSub tp) = freeTypeVars tp
subableFreeTypes (TermSub r) = freeTypeVars r
subableFreeTypes (ProjectedSub r) = freeTypeVars r
subableFreeTypes (Rename _) = Set.empty
subableFreeTypes (RenameType x) = Set.singleton x

-- * Typeclass related to free variables

class HasVars a where
  -- | Return the free variables
  -- `Nothing` for type variables and the return type and localization for term variables
  freeVarsMap :: a -> Map Id (Maybe (Maybe BaseType, Localization))

  -- | Return the bound variables with their type (they are all local)
  boundVars :: a -> Set Id

  -- | subst r x tm is {r/x}tm
  subst :: Subable -> Id -> a -> a

-- | Free term variables with return type and localization annotations
freeTermVarsAnnot :: (HasVars a) => a -> Map Id (Maybe BaseType, Localization)
freeTermVarsAnnot = Map.mapMaybe id . freeVarsMap

-- | Free term variables
freeTermVars :: (HasVars a) => a -> Set Id
freeTermVars = Map.keysSet . freeTermVarsAnnot

-- | Free type variables
freeTypeVars :: (HasVars a) => a -> Set Id
freeTypeVars = Map.keysSet . Map.filter isNothing . freeVarsMap

-- | Free term and type variables
freeVars :: (HasVars a) => a -> Set Id
freeVars = Map.keysSet . freeVarsMap

withoutTerm :: Id -> Map Id (Maybe a) -> Map Id (Maybe a)
withoutTerm x = Map.update (\var -> if isNothing var then Just var else Nothing) x

withoutType :: Id -> Map Id (Maybe a) -> Map Id (Maybe a)
withoutType x = Map.update (\var -> if isNothing var then Nothing else Just var) x

-- | return a variable fresh wrt to the free and bound variables in the second argument
fresh :: (HasVars a) => Id -> a -> Id
fresh x tm = freshVar x (freeVars tm `Set.union` boundVars tm)

-- | Apply a list of substitutions, starting from the right
substs :: (HasVars a) => [(Subable, Id)] -> a -> a
substs = flip (foldr (uncurry subst))

instance HasVars Reft where
  freeVarsMap (Var (TermVar x tp loc)) = Map.singleton x (Just (tp, loc))
  freeVarsMap (App hd arg) = freeVarsMap [hd, arg]
  freeVarsMap (TyApp r tp) = freeVarsMap r `Map.union` freeVarsMap tp
  freeVarsMap (Const _; DC _) = Map.empty
  freeVarsMap (Pop _ r1 r2) = freeVarsMap [r1, r2]
  freeVarsMap (Sub r from to) = freeVarsMap r `Map.union` freeVarsMap [from, to]
  freeVarsMap (Inj v tp) = freeVarsMap (Var v) `Map.union` freeVarsMap tp
  freeVarsMap (Proj _ r) = freeVarsMap r

  -- Empty on unelaborated refinements, but has the bound variables of the types in casts
  boundVars (Var {}; Const _; DC _) = Set.empty
  boundVars (App hd arg) = boundVars [hd, arg]
  boundVars (TyApp r tp) = boundVars r `Set.union` boundVars tp
  boundVars (Pop _ r1 r2) = boundVars [r1, r2]
  boundVars (Sub r from to) = boundVars r `Set.union` boundVars [from, to]
  boundVars (Inj _ tp) = boundVars tp
  boundVars (Proj _ r) = boundVars r

  subst replacement x (Var (TermVar y _ _))
    | y == x, Just r' <- termReplacement replacement = r'
  subst (Rename z) x (Var (TermVar y tp loc)) | y == x = Var (TermVar z tp loc)
  subst _ _ r0@(Var {}; Const _; DC _) = r0
  subst r' x (App h arg) = App (subst r' x h) (subst r' x arg)
  subst r' x (TyApp r tp) = TyApp (subst r' x r) (subst r' x tp)
  subst r' x (Pop pop r1 r2) = Pop pop (subst r' x r1) (subst r' x r2)
  subst r' x (Sub r tps tpt) = Sub (subst r' x r) (subst r' x tps) (subst r' x tpt)
  subst replacement x (Inj (TermVar y _ _) _)
    | x == y, Just r' <- termReplacement replacement = r'
  subst (Rename z) x (Inj (TermVar y tp loc) target)
    | x == y =
        Inj (TermVar z tp loc) (subst (Rename z) x target)
  subst s x (Inj v tp) = Inj v (subst s x tp)
  subst (ProjectedSub r') x (Proj kind (Var (TermVar y _ _)))
    | x == y, kind /= Sig2 = r'
  subst r' x (Proj kind r) = Proj kind (subst r' x r)

instance HasVars Expr where
  freeVarsMap (Reft r) = freeVarsMap r
  freeVarsMap (Let x tp ex e) =
    freeVarsMap tp `Map.union` withoutTerm x (freeVarsMap [ex, e])
  freeVarsMap (Case r branches _) =
    freeVarsMap r `Map.union` Map.unions (map fvBranch branches)
    where
      fvBranch ((_, ys), ebr) = foldr (withoutTerm . fst) (freeVarsMap ebr) ys
  freeVarsMap (QMark r rh rp) = freeVarsMap [r, rh, Reft rp]

  boundVars (Reft r) = boundVars r
  boundVars (Let x tp ex e) =
    Set.singleton x `Set.union` boundVars tp `Set.union` boundVars [ex, e]
  boundVars (Case r branches _) =
    boundVars r `Set.union` Set.unions (map bvBranch branches)
    where
      bvBranch ((_, ys), e) = Set.fromList (map fst ys) `Set.union` boundVars e
  boundVars (QMark r rh rp) = boundVars [r, rh, Reft rp]

  subst r x (Reft re) = Reft $ subst r x re
  subst r x (Let y tp ey e')
    | y == x, not (typeSubstitution r) = Let y (subst r x tp) (subst r x ey) e'
    | y `Set.member` subableFreeTerms r && x `Set.member` freeVars e' =
        Let z (subst r x tp) (subst r x ey) (substs [(r, x), (Rename z, y)] e')
    | otherwise = Let y (subst r x tp) (subst r x ey) (subst r x e')
    where
      z = freshVar y (Set.unions [subableFreeVars r, freeVars (Let y tp ey e'), boundVars (Let y tp ey e')])
  subst r x (Case r' branches genVars) =
    Case (subst r x r') (map substBranch branches) genVars
    where
      substBranch br@((_, ys), ebr)
        | (x `elem` map fst ys && not (typeSubstitution r)) || maybe True (notElem x . freeVars) ebr = br
      substBranch ((c, ys), ebr) = ((c, ys'), subst r x $ substs α ebr)
        where
          freshYs = foldr freshVars [] ys
          α = map (first Rename) . filter (uncurry (/=)) $ zipWith (\(y, _) z -> (z, y)) ys freshYs
          ys' = zipWith (\(_, b) z -> (z, b)) ys freshYs
          freshVars (y, _) vars =
            if y `elem` subableFreeTerms r
              then freshVar y (fvre `Set.union` Set.fromList vars) : vars
              else y : vars
          fvre = Set.unions [subableFreeVars r, freeVars (Case r' branches genVars), boundVars (Case r' branches genVars)]
  subst r x (QMark r' rh rp) = QMark (subst r x r') (subst r x rh) (subst r x rp)

instance HasVars RefType where
  freeVarsMap (RefType x tp r) = fvtp `Map.union` withoutTerm x (freeVarsMap r)
    where
      fvtp = case tp of
        Builtin _ -> Map.empty
        TC _ tps -> freeVarsMap tps
        TyVar α -> Map.singleton α Nothing
  freeVarsMap (ArrType x tpx tp) = freeVarsMap tpx `Map.union` withoutTerm x (freeVarsMap tp)

  boundVars (RefType x tp r) = Set.unions [Set.singleton x, bvtp, boundVars r]
    where
      bvtp = case tp of
        TC _ tps -> boundVars tps
        (Builtin _; TyVar _) -> Set.empty
  boundVars (ArrType x tpx tp) = Set.singleton x `Set.union` boundVars [tpx, tp]

  subst s α tp = substInType False s α tp

instance HasVars ClassConstraint where
  freeVarsMap (ClassConstraint _ args) = freeVarsMap args
  boundVars (ClassConstraint _ args) = boundVars args
  subst r x (ClassConstraint cls args) = ClassConstraint cls (subst r x args)

instance HasVars QualifiedType where
  freeVarsMap (QualifiedType context tp) = freeVarsMap context `Map.union` freeVarsMap tp
  boundVars (QualifiedType context tp) = boundVars context `Set.union` boundVars tp
  subst r x (QualifiedType context tp) = QualifiedType (subst r x context) (subst r x tp)

instance HasVars TypeScheme where
  freeVarsMap (Scheme tp) = freeVarsMap tp
  freeVarsMap (FAType α tp) = withoutType α (freeVarsMap tp)

  boundVars (Scheme tp) = boundVars tp
  boundVars (FAType α tp) = Set.insert α (boundVars tp)

  subst r x (Scheme tp) = Scheme (subst r x tp)
  subst r x scheme@(FAType α tp)
    | α == x, typeSubstitution r = scheme
    | α `Set.member` subableFreeTypes r =
        FAType β (substs [(r, x), (RenameType β, α)] tp)
    | otherwise = FAType α (subst r x tp)
    where
      β = freshVar α (Set.unions [subableFreeVars r, freeVars tp, boundVars tp])

-- Auxiliary function for substitution using a boolean to indicate whether we
-- are substitution the type argument of a type constructor
-- If so, we keep the refinement of the subable, even if equal to True
-- Otherwise, we eliminate superfluous True
-- The alternative is to never eliminate superfluous True, which just makes the output more heavy
substInType :: Bool -> Subable -> Id -> RefType -> RefType
substInType underTC replacement@(TypeSub tp) α tp0@(RefType x (TyVar α') rx) | α == α' =
  case tp of
    RefType y b ry ->
      let z
            | y `Set.member` freeTermVars tp || (x /= y && y `Set.member` freeTermVars rx) = fresh y [tp, tp0]
            | otherwise = y
          predicates = [subst (Rename z) y ry, subst replacement α (subst (Rename z) x rx)]
       in RefType z b (if keepTrue b then foldl1 (Bop And) predicates else mkAnd predicates)
    ArrType {} ->
      if rx == ttTm
        then tp
        else
          error
            ( render $
                "TODO: trying to replace type variable with non-trivial refinement for arrow type: {" <> pPrint tp <> "/" <> text α <> "}" <+> pPrint tp0
            )
  where
    keepTrue (Builtin _) = underTC
    keepTrue b = underTC && b `elem` builtinTCs
substInType _ r x (RefType y b reft)
  | y == x, not (typeSubstitution r) = RefType y bSubbed reft
  | y `Set.member` subableFreeTerms r && x `Set.member` freeVars reft =
      RefType z bSubbed (substs [(r, x), (Rename z, y)] reft)
  | otherwise = RefType y bSubbed (subst r x reft)
  where
    z = freshVar y (Set.unions [subableFreeVars r, freeVars reft, boundVars reft])
    bSubbed = case b of
      TC tc tps -> TC tc (map (substInType True r x) tps)
      TyVar α | α == x, RenameType β <- r -> TyVar β
      _ -> b
substInType underTC r x (ArrType y tpy tp')
  | y == x, not (typeSubstitution r) = ArrType y (substInType underTC r x tpy) tp'
  | y `Set.member` subableFreeTerms r && x `Set.member` freeVars tp' =
      ArrType z (substInType underTC r x tpy) (substs [(r, x), (Rename z, y)] tp')
  | otherwise = ArrType y (substInType underTC r x tpy) (substInType underTC r x tp')
  where
    z = freshVar y (Set.unions [subableFreeVars r, freeVars tp', boundVars tp'])

instance (HasVars a) => HasVars [a] where
  freeVarsMap tms = Map.unions $ map freeVarsMap tms
  boundVars tms = Set.unions $ map boundVars tms
  subst r x = fmap (subst r x)

instance (HasVars a) => HasVars (Maybe a) where
  freeVarsMap = maybe Map.empty freeVarsMap
  boundVars = maybe Set.empty boundVars
  subst r x = fmap (subst r x)

{- instance HasVars Subable where
  freeVarsMap (TypeSub tp) = freeVarsMap tp
  freeVarsMap (TermSub tm) = freeVarsMap tm
  freeVarsMap (Rename x) = Map.singleton
  boundVars =
  subst r x = -}

-- * Equality instance using α-renaming

instance Eq RefType where
  tp1@(RefType x tpx rx) == tp2@(RefType y tpy ry) =
    let z = fresh x [tp1, tp2]
        (α1, α2) = if x /= y then ([(Rename z, x)], [(Rename z, y)]) else ([], [])
     in tpx == tpy && substs α1 rx == substs α2 ry
  tp1@(ArrType x tpx tp1') == tp2@(ArrType y tpy tp2') =
    let z = fresh x [tp1, tp2]
        (α1, α2) = if x /= y then ([(Rename z, x)], [(Rename z, y)]) else ([], [])
     in tpx == tpy && substs α1 tp1' == substs α2 tp2'
  _ == _ = False

instance Eq TypeScheme where
  Scheme tp1 == Scheme tp2 = tp1 == tp2
  tp1@(FAType x tp1') == tp2@(FAType y tp2') =
    let z = fresh x [tp1, tp2]
        (α1, α2) = if x /= y then ([(RenameType z, x)], [(RenameType z, y)]) else ([], [])
     in substs α1 tp1' == substs α2 tp2'
  _ == _ = False

instance Eq Expr where
  Reft r1 == Reft r2 = r1 == r2
  e1@(Let x tpx ex e1') == e2@(Let y tpy ey e2') =
    let z = fresh x [e1, e2]
        (α1, α2) = if x /= y then ([(Rename z, x)], [(Rename z, y)]) else ([], [])
     in tpx == tpy && ex == ey && substs α1 e1' == substs α2 e2'
  e1@(Case r1 alts1 genVars1) == e2@(Case r2 alts2 genVars2) =
    -- Equality is sensitive to the order of the alternatives
    r1 == r2 && all eqBranch (zip alts1 alts2) && genVars1 == genVars2
    where
      eqBranch (((c1, ys1), ebr1), ((c2, ys2), ebr2)) =
        let freshYs = foldr freshVars [] (zip ys1 ys2)
            α ys = map (first Rename) . filter (uncurry (/=)) $ zipWith (\(y, _) z -> (z, y)) ys freshYs
         in c1 == c2 && substs (α ys1) ebr1 == substs (α ys2) ebr2
      freshVars ((y1, _), (y2, _)) vars =
        if y1 /= y2
          then freshVar y1 (freeVars [e1, e2] `Set.union` Set.fromList vars) : vars
          else y1 : vars
  _ == _ = False

-- * Printer for the grammar

-- | Number of spaces in the indentation
identNb :: Int
identNb = 2

-- ** Precedence levels

-- TODO: harmonize with Rocq for simplicity

arrPrec :: Rational
arrPrec = 0

appPrec :: Rational
appPrec = 10

bopPrec :: Bop -> Rational
bopPrec Mod = 7
bopPrec Plus = 6
bopPrec Minus = 6
bopPrec Times = 7
bopPrec Div = 7
bopPrec Eq = 4
bopPrec Neq = 4
bopPrec Leq = 4
bopPrec Geq = 4
bopPrec Lt = 4
bopPrec Gt = 4
bopPrec And = 3
bopPrec Or = 2
bopPrec Impl = 1
bopPrec Iff = 1

popPrec :: ProofOp -> Rational
popPrec _ = 4

-- ** Instances

instance Pretty Builtin where
  pPrint = text . show

instance Pretty BaseType where
  pPrint (Builtin b) = pPrint b
  pPrint (TC tc tps) = hsep $ text tc : map pPrint tps
  pPrint (TyVar α) = text α

instance Pretty RefType where
  pPrintPrec _ _ (RefType _ a r) | r == ttTm = braces $ pPrint a
  pPrintPrec _ _ (RefType _ a r) | a == unitTp = braces . braces $ pPrint r
  pPrintPrec _ _ (RefType x a r) =
    braces (text x <> colon <+> pPrint a <+> char '|' <+> pPrint r)
  pPrintPrec l p (ArrType x tpx tp) =
    maybeParens (p > arrPrec) $ sep [text x <> colon <+> pPrintPrec l (arrPrec + 1) tpx, "->" <+> pPrintPrec l arrPrec tp]

instance Pretty QualifiedType where
  pPrint (QualifiedType [] tp) = pPrint tp
  pPrint (QualifiedType context tp) = sep [ppClassContext context <+> "=>", pPrint tp]

instance Pretty TypeScheme where
  pPrint (Scheme tp) = pPrint tp
  pPrint (FAType α tp) = sep ["∀" <> text α <> comma, pPrint tp]

instance Pretty Decl where
  pPrint (Data tc αs context constrs) =
    sep [ppTC, nest identNb . sep $ map (\dc -> char '|' <+> ppConstr dc) constrs]
    where
      ppTC = "data" <+> hsep (map text (tc : αs)) <+> ppClassContext context <+> ":="
      ppConstr (c, tpc) = text c <+> "::" <+> pPrint tpc
  pPrint (Definition f tp e isRefl) =
    sep [ppRefl <+> ppF, nest identNb (pPrint e)]
    where
      ppRefl = if isRefl then "refl" else empty
      ppF = "def" <+> text f <+> "::" <+> pPrint tp <+> ":="
  pPrint (Import modName decls) =
    vcat $ ("import" <+> text modName) : map (nest identNb . pPrint) decls

ppClassContext :: [ClassConstraint] -> Doc
ppClassContext [] = empty
ppClassContext context = brackets (hsep (punctuate comma (map ppClass context)))
  where
    ppClass (ClassConstraint cls args) = hsep (text cls : map ppArgument args)
    ppArgument (RefType _ (TyVar name) reft) | isTrivial reft = text name
    ppArgument tp = pPrint tp

instance Pretty Expr where
  pPrint (Reft r) = pPrint r
  pPrint (Let x tpx ex e) = sep [sep [ppLet, pPrint ex], nest 1 ("in" <+> pPrint e)]
    where
      ppLet = "let" <+> ppTp <+> ":="
      ppTp = case tpx of
        Nothing -> text x
        Just tp -> parens (text x <> colon <+> pPrint tp)
  pPrint (Case r alts genVars) =
    vcat $ (des <+> pPrint r <+> "of") : map ppAlt alts
    where
      des = case genVars of Nothing -> "destruct"; Just _ -> "induct"
      -- des = case genVars of Nothing -> "destruct"; Just genvars' -> "induct" <+> pPrint genvars'
      ppAlt (pat, e) = sep [char '|' <+> ppPat pat <+> "->", nest identNb $ maybe "undefined" pPrint e]
      ppPat (c, ys) = text c <+> hsep (map (text . fst) ys)
  -- ppPat (c, ys) = text c <+> hsep (map pPrint ys)
  pPrint (QMark r rh rp) =
    pPrint r <+> char '?' <+> parens (pPrint rh <+> "proves" <+> pPrint rp)

instance Pretty Constant where
  pPrint (StringConstant s) = quotes $ text s
  pPrint (IntegerConstant i) = integer i
  pPrint (FloatingConstant f) = double f
  pPrint BooleanNot = "not"
  pPrint (BinaryOperator Mod) = "mod"
  pPrint (BinaryOperator op) = parens (pPrint op)

instance Pretty Reft where
  pPrintPrec _ _ (Var (TermVar x _ _)) = text x
  -- pPrintPrec _ _ (Var (TermVar x _ loc)) = text x <> "/" <> parens (pPrint loc)
  pPrintPrec _ _ (Const c) = pPrint c
  pPrintPrec _ _ (DC c) = text c
  pPrintPrec l p (Neg r) =
    maybeParens (p > appPrec) $ "not" <+> pPrintPrec l (appPrec + 1) r
  pPrintPrec l p (BopWithTypes bop tps r1 r2) =
    maybeParens (p > bopPrec bop) $
      pPrintPrec l (bopPrec bop) r1 <+> pPrint bop <+> hsep (map (brackets . pPrint) tps)
        <+> pPrintPrec l (bopPrec bop) r2
  pPrintPrec l p (App r1 r2) =
    maybeParens (p > appPrec) $ pPrintPrec l p r1 <+> pPrintPrec l (appPrec + 1) r2
  pPrintPrec l p (TyApp r tp) =
    maybeParens (p > appPrec) $ pPrintPrec l p r <+> pPrint tp
  pPrintPrec l p (Pop pop r1 r2) =
    maybeParens (p > popPrec pop) $ pPrintPrec l (popPrec pop) r1 <+> pPrint pop <+> pPrintPrec l (popPrec pop) r2
  pPrintPrec _ p (Sub r from to) =
    maybeParens (p > appPrec) $ "sub" <+> parens (hsep $ punctuate comma (pPrint r : map pPrint [from, to]))
  pPrintPrec _ p (Inj v tp) =
    maybeParens (p > appPrec) $ "inj" <+> parens (pPrint (Var v) <> comma <+> pPrint tp)
  pPrintPrec l p (Proj _ r) =
    maybeParens (p > appPrec) $ "proj" <+> pPrintPrec l (appPrec + 1) r

instance Pretty Localization where
  pPrint Local = char 'L'
  pPrint Global = char 'G'
  pPrint (Recursive indVar _) = char 'Y' <+> text indVar

instance Show Bop where
  show Mod = "`mod`"
  show Plus = "+"
  show Minus = "-"
  show Times = "*"
  show Div = "/"
  show Eq = "=="
  show Neq = "/="
  show Leq = "<="
  show Geq = ">="
  show Lt = "<"
  show Gt = ">"
  show And = "&&"
  show Or = "||"
  show Impl = "=>"
  show Iff = "<=>"

instance Pretty Bop where
  pPrint = text . show

instance Show ProofOp where
  show PEq = "==="
  show PLeq = "=<="
  show PGeq = "=>="

instance Pretty ProofOp where
  pPrint = text . show
