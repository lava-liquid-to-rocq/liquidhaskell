{-# LANGUAGE OrPatterns #-}
{-# OPTIONS_GHC -Wall #-}

-- | Extracts Calculus declarations out of LiquidHaskell's TargetInfo + GHC core
--   binds.
module Language.Haskell.Liquid.RefCore.Extract
  ( SrcInfo (..)
  , CalcMeta (..)
  , OUT (..)
  , extractCalculus
  , writeIlh
  , writeOut
  , writeIlhBin
  , outPath
  ) where

import Control.Exception (evaluate)
import Control.Monad (forM, forM_, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (runStateT)
import GHC.Tc.Utils.Monad (TcM)
import qualified Data.Binary as Bin
import Data.Bifunctor (bimap)
import qualified Data.ByteString.Lazy as BL
import Data.Char (isSpace)
import Data.List (intercalate, isPrefixOf, nub)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import System.Directory (createDirectoryIfMissing, getCurrentDirectory)
import System.FilePath (joinPath, splitDirectories, takeDirectory, (</>))
import qualified Text.PrettyPrint.HughesPJClass as PP

import GHC.Core
import GHC.Plugins hiding (Id, split)
import qualified Language.Fixpoint.Types as F (showpp, symbol, symbolString, val)
import           Language.Fixpoint.Utils.Files (tempDirectory)
import           Language.Haskell.Liquid.Types.RType (SpecType, TyConP (..))
import qualified Language.Haskell.Liquid.Types.Specs as Specs
import           Language.Haskell.Liquid.Types.Types (AnnInfo (..))
import           Language.Haskell.Liquid.RefCore.Misc (TypeApplications, isIgnoredBind, removeSuffix, split, stripLegalName)
import           Language.Haskell.Liquid.RefCore.Names (Id)
import qualified Language.Haskell.Liquid.RefCore.Calculus as Calc
import qualified Language.Haskell.Liquid.RefCore.CoreToLH as CLH
import           Language.Haskell.Liquid.RefCore.Parse
import           Language.Haskell.Liquid.RefCore.Simplify (localBinders, normalizeType, prepareBind)
import qualified Language.Haskell.Liquid.RefCore.SpecToLH as SLH
import           Language.Haskell.Liquid.UX.Config (dumpNormalizedCore, getConfig)

-- | Contains all information about the source Liquid Haskell file to translate
data SrcInfo = SrcInfo
  { s_moduleName :: ModuleName
  , s_summary    :: ModSummary
  , s_targetInfo :: Specs.TargetInfo
  , s_cbs        :: [CoreBind]
    -- ^ Pre-'?'-elimination ANF binds, saved before 'Specs.giCbs' strips '?' for constraint generation.
  , s_infTypes   :: AnnInfo SpecType
  , s_typeApps   :: TypeApplications
  , s_imports    :: [Module]
  }

-- | Metadata about the extracted Calculus independent of LH/GHC types.
data CalcMeta = CalcMeta
  { cmTarget     :: FilePath
  , cmModuleName :: String
  }

-- | Extract the Calculus declarations for a module.
extractCalculus :: SrcInfo -> TcM ([Calc.Decl], CalcMeta)
extractCalculus sinfo = do
    workingPath <- liftIO getCurrentDirectory
    let moduleId = takeWhile (not . isSpace) $ moduleNameString (s_moduleName sinfo)
        modulename = last $ split '.' moduleId
        examplesFolder = getSrcFolder moduleId filename workingPath
        target = workingPath </> filename
        pb = getBindsAndSpecs moduleId sinfo
        importNames = getModIdsAndImports sinfo
        localDecls = filterLocalPData (s_moduleName sinfo) (pb_decls pb)
        targetSpec = Specs.giSpec (s_targetInfo sinfo)
        specSig = Specs.gsSig targetSpec
        rawSpecs = Specs.gsTySigs specSig
        allSpecs = rawSpecs ++ Specs.gsAsmSigs specSig ++ Specs.gsRefSigs specSig
        source = Specs.giSrc (s_targetInfo sinfo)
        globals = Specs.giDefVars source ++ Specs.giImpVars source ++ Specs.giUseVars source
          ++ Specs.gsDataConIds (Specs.gsName targetSpec) ++ map fst allSpecs
        localTypes = M.fromList [(F.symbol v, varType v) | bind <- pb_binds pb, v <- localBinders bind, isNonCoVarId v]
        globalVars = M.fromList [(F.symbol v, v) | v <- globals]
        annotate = SLH.annotatePredicateTypes globalVars localTypes
        annotateFunction sig = do
          let (declared, body) = SLH.splitFunctionContext moduleId sig
          inferred <- lift $ SLH.inferPredicateContext moduleId globalVars body
          (,) (nub (declared ++ inferred)) <$> annotate body
        annotateData pd = do
          (ctors, contexts) <- fmap unzip $ forM (pdCtors pd) $ \(v, sig) -> do
            let (declared, body) = SLH.splitFunctionContext moduleId (F.val sig)
            inferred <- lift $ SLH.inferPredicateContext moduleId globalVars body
            ctor <- traverse (const (annotate body)) sig
            pure ((v, ctor), (v, nub (declared ++ inferred)))
          pure pd { pdCtors = ctors, pdCtorContexts = contexts }
        AI annotations = s_infTypes sinfo
        adts = Specs.gsADTs (Specs.gsName targetSpec)
    ((ctors, specs, imported, infTypes, preparedBinds), predicateTypes) <- flip runStateT mempty $ do
      ctors <- annotateData localDecls
      specs <- traverse (traverse annotateFunction) (pb_specs pb)
      imported <- forM importNames $ \modName -> do
        let pdata = filterPDataForModule modName (pb_decls pb)
        datatypes <- annotateData pdata
        signatures <- traverse (traverse (annotateFunction . F.val)) $ filter (varFromModule modName . fst) allSpecs
        pure (modName, datatypes, signatures)
      infTypes <- traverse (traverse (traverse (annotate . normalizeType adts M.empty))) annotations
      preparedBinds <- forM (filter (not . isIgnoredBind) (pb_binds pb)) $ \bind -> do
        let (prepared, typeApps) = prepareBind adts (s_typeApps sinfo) bind
        (,) prepared <$> traverse (traverse (traverse annotate)) typeApps
      pure (ctors, specs, imported, AI infTypes, preparedBinds)
    let dataDecls = parsePData predicateTypes moduleId ctors
        specMap = translateFunctionSig predicateTypes moduleId <$> M.fromList specs
        lhDefs = [CLH.transBind predicateTypes moduleId infTypes typeApps bind | (bind, typeApps) <- preparedBinds]
        defDecls = combineDefsAndLemmas $ pairLHDefsWithSigs moduleId lhDefs specMap (pb_vars pb)
        importDecls = [mkImportDecl predicateTypes moduleId pdata specs' modName | (modName, pdata, specs') <- imported]
        -- Note: declarations are emitted in source order.
        calcSource = qualifyDatatypeUses (importDecls ++ dataDecls ++ defDecls)
        meta = CalcMeta target modulename
    liftIO $ do
      importedSourceFiles <- getImportFiles examplesFolder importNames
      putStrLn $ "Input file: " ++ filename
      unless (null importNames) $
        putStrLn ("Imported external files: " ++ intercalate ", " importedSourceFiles)
      when (dumpNormalizedCore (getConfig (s_targetInfo sinfo))) $ do
        putStrLn "RefCore solved type arguments before normalization"
        forM_ (M.toAscList (s_typeApps sinfo)) $ \((binder, app), types) ->
          forM_ types $ \tp -> putStrLn (F.symbolString binder ++ " / " ++ app ++ " -> " ++ F.showpp tp)
    pure (calcSource, meta)
  where
    filename = Specs.giTarget $ Specs.giSrc $ s_targetInfo sinfo

-- | Referring to a refined datatype requires its class context at the type
-- arguments of the reference. Record that context in exported schemes and in
-- datatypes with fields that use other refined datatypes.
qualifyDatatypeUses :: [Calc.Decl] -> [Calc.Decl]
qualifyDatatypeUses decls = map qualify decls
  where
    datatypes = M.fromList (concatMap collect decls)

    collect (Calc.Data name params context constructors) =
      [(name, (params, context, map snd constructors))]
    collect (Calc.Import _ imported) = concatMap collect imported
    collect Calc.Definition {} = []

    qualify (Calc.Definition name scheme body reflected) =
      let (params, Calc.QualifiedType context tp) = Calc.splitScheme scheme
          inherited = typeContext S.empty tp
       in Calc.Definition name (Calc.mkScheme params (Calc.QualifiedType (nub (context ++ inherited)) tp)) body reflected
    qualify (Calc.Data name params context constructors) =
      Calc.Data name params (nub (context ++ fieldContext (S.singleton name) (map snd constructors))) constructors
    qualify (Calc.Import name imported) = Calc.Import name (map qualify imported)

    fieldContext seen constructors =
      [ instantiate renames constraint
      | scheme <- constructors
      , let (_, Calc.QualifiedType _ tp) = Calc.splitScheme scheme
            (fields, (_, result, _)) = Calc.arrs tp
            renames = case result of
              Calc.TC name args
                | Just (params, _, _) <- M.lookup name datatypes ->
                    M.fromList [(v, carrier (Calc.TyVar param)) | (param, Calc.RefType _ (Calc.TyVar v) _) <- zip params args]
              _ -> M.empty
      , (_, field) <- fields
      , constraint <- typeContext seen field
      ]

    typeContext seen (Calc.ArrType _ arg result) =
      typeContext seen arg ++ typeContext seen result
    typeContext seen (Calc.RefType _ (Calc.TC name args) _) =
      own ++ concatMap (typeContext seen) args
      where
        own = case M.lookup name datatypes of
          Just (params, context, constructors) ->
            let inherited
                  | name `S.member` seen = []
                  | otherwise = fieldContext (S.insert name seen) constructors
                env = M.fromList (zip params args)
             in filter (not . S.null . Calc.freeTypeVars) $
                  map (instantiate env) (context ++ inherited)
          Nothing -> []
    typeContext _ Calc.RefType {} = []

    -- Evidence is indexed by the carrier. Simultaneous instantiation also
    -- handles a datatype used at a permutation of its own parameters.
    instantiate env (Calc.ClassConstraint cls args) =
      Calc.ClassConstraint cls (map (go env) args)
    go env (Calc.RefType _ (Calc.TyVar v) _) =
      maybe (carrier (Calc.TyVar v)) (go M.empty) (M.lookup v env)
    go env (Calc.RefType _ (Calc.TC name args) _) =
      carrier (Calc.TC name (map (go env) args))
    go _ (Calc.RefType _ base _) = carrier base
    go env (Calc.ArrType _ arg result) = Calc.ArrType "_" (go env arg) (go env result)
    carrier base = Calc.RefType "_" base Calc.ttTm

-- | Output formats for the un-elaborated Calculus produced by extraction.
data OUT = Text | Bin
  deriving (Show)

outPostfix :: OUT -> String
outPostfix Text = ".ilh"
outPostfix Bin = ".ilhb"

-- | The .liquid folder for the .ilh/.ilhb files.
binFolder :: CalcMeta -> FilePath
binFolder = tempDirectory . cmTarget

-- | Write the un-elaborated Calculus declarations to the .ilh text file.
writeIlh :: CalcMeta -> [Calc.Decl] -> IO ()
writeIlh meta calcSource = do
    createDirectoryIfMissing True (binFolder meta)
    writeOut (binFolder meta) (cmModuleName meta) (outPostfix Text) PP.empty calcSource

-- | Path of .ilh/.ilhb in the .liquid folder.
outPath :: OUT -> CalcMeta -> FilePath
outPath out meta = binFolder meta </> (cmModuleName meta ++ outPostfix out)

writeIlhBin :: CalcMeta -> [Calc.Decl] -> IO ()
writeIlhBin meta calcSource = do
    let encoded = Bin.encode calcSource
    -- Force extraction before opening the output file.
    _ <- evaluate (BL.length encoded)
    createDirectoryIfMissing True (binFolder meta)
    let path = outPath Bin meta
    putStrLn ("Writing serialized Calculus to " ++ path)
    BL.writeFile path encoded

-- | Pretty-print a list of declarations to a file with the given filename
--   suffix.
writeOut :: (PP.Pretty a) => FilePath -> String -> String -> PP.Doc -> [a] -> IO ()
writeOut outputFolder modulename suffix pre decls = do
    let outputPath = outputFolder </> (modulename ++ suffix)
    putStrLn ("Writing output to file at " ++ outputPath)
    let body = PP.vcat (pre PP.<> PP.char '\n' : map ((PP.<> PP.char '\n') . PP.pPrint) decls)
        style = PP.Style {PP.mode = PP.PageMode, PP.lineLength = 120, PP.ribbonsPerLine = 1.2}
    writeFile outputPath (PP.renderStyle style body)
    putStrLn ""

-- | Parsed binds and specs extracted from LH.
data ParsedBinds = ParsedBinds
  { pb_src   :: Specs.TargetSrc
  , pb_vars  :: [Var]
  , pb_decls :: PData
  , pb_binds :: [CoreBind]
  , pb_specs :: [SpecPair]
  }

getBindsAndSpecs :: Id -> SrcInfo -> ParsedBinds
getBindsAndSpecs modId sinfo = ParsedBinds
        { pb_src = src
        , pb_vars = refls
        , pb_decls = getDataDecls (Specs.gsData specs, Specs.gsName specs)
        , pb_binds = s_cbs sinfo
        , pb_specs = getSpecPairs specs
        }
  where
    Specs.TargetInfo src specs = s_targetInfo sinfo
    refls = Specs.gsReflects $ Specs.gsRefl specs
    getSpecPairs = map (bimap (stripLegalName modId . show) F.val) . Specs.gsTySigs . Specs.gsSig
    getDataDecls (spdata, spnames) = PData (Specs.gsCtors spdata) (Specs.gsTconsP spnames) []

getSrcPath :: String -> String -> String -> [String]
getSrcPath moduleId filename workingPath = removeSuffix modulePrefixes folderPath where
    modulePrefixes = init $ split '.' moduleId
    folderPath = splitDirectories $ takeDirectory (workingPath </> filename)

getSrcFolder :: String -> String -> String -> FilePath
getSrcFolder moduleId filename workingPath = joinPath (getSrcPath moduleId filename workingPath)

getModIdsAndImports :: SrcInfo -> [String]
getModIdsAndImports sinfo = map modNameString $ filter (not . isStdLibModule) (s_imports sinfo)
  where
    modNameString = moduleNameString . moduleName
    isStdLibModule m = any (`isPrefixOf` modNameString m) stdLibPrefixes
    stdLibPrefixes = ["GHC.", "Data.", "Control.", "System.", "Prelude", "Foreign.", "Text.", "Numeric.", "Language."]

-- | The defining module name of a type constructor, if any.
tyConPModule :: TyConP -> Maybe ModuleName
tyConPModule tcp = moduleName <$> nameModule_maybe (tyConName (tcpCon tcp))

-- | The defining module name of a variable, if any.
varModule :: Var -> Maybe ModuleName
varModule v = moduleName <$> nameModule_maybe (varName v)

-- | Whether a type constructor is defined in the named module.
tyConPFromModule :: String -> TyConP -> Bool
tyConPFromModule modStr tcp = maybe False ((== modStr) . moduleNameString) (tyConPModule tcp)

-- | Whether a variable is defined in the named module.
varFromModule :: String -> Var -> Bool
varFromModule modStr v = maybe False ((== modStr) . moduleNameString) (varModule v)

filterLocalPData :: ModuleName -> PData -> PData
filterLocalPData modName pd = pd {pdTyCons = filteredTyCons, pdCtors = filteredCtors}
  where
    filteredTyCons = filter isLocalTC (pdTyCons pd)
    filteredCtors = filter (isLocalCtor . fst) (pdCtors pd)
    isLocalTC tcp = maybe True (== modName) (tyConPModule tcp)
    isLocalCtor v = maybe True (== modName) (varModule v)

filterPDataForModule :: String -> PData -> PData
filterPDataForModule modStr pd =
  pd {pdTyCons = filter (tyConPFromModule modStr) (pdTyCons pd), pdCtors = filter (varFromModule modStr . fst) (pdCtors pd)}

mkImportDecl :: SLH.PredicateTypes -> Id -> PData -> [(Var, ([Calc.ClassConstraint], SpecType))] -> String -> Calc.Decl
mkImportDecl predicateTypes moduleId pdata specs modName = Calc.Import modName (dataDs ++ defDs)
  where
    dataDs = parsePData predicateTypes moduleId pdata
    defDs = map mkDefStub specs
    mkDefStub (v, sig) =
      Calc.Definition
        (stripLegalName moduleId (show (varName v)))
        (translateFunctionSig predicateTypes moduleId sig)
        (Calc.Reft (Calc.Var (Calc.TermVar "imported" Nothing Calc.Global)))
        False

translateFunctionSig
  :: SLH.PredicateTypes -> Id -> ([Calc.ClassConstraint], SpecType)
  -> Calc.TypeScheme
translateFunctionSig predicateTypes moduleId (context, sig) =
  Calc.mkScheme params (Calc.QualifiedType (filter inScope constraints) tp)
  where
    (params, Calc.QualifiedType constraints tp) =
      Calc.splitScheme (SLH.transSig predicateTypes moduleId Nothing context sig)
    inScope constraint = Calc.freeVars constraint `S.isSubsetOf` S.fromList params

pairLHDefsWithSigs :: Id -> [CLH.Def] -> M.Map Id Calc.TypeScheme -> [Var] -> [(CLH.Def, Maybe Calc.TypeScheme, Bool)]
pairLHDefsWithSigs modId defs specMap reflectedDecls = map single defs
  where
    reflectedNames :: S.Set Id
    reflectedNames = S.fromList $ map (stripLegalName modId . show . varName) reflectedDecls
    single def = (def, M.lookup (CLH.defName def) specMap, CLH.defName def `S.member` reflectedNames)
