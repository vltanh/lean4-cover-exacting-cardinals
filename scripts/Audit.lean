module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all CoverExacting.Defs
import all CoverExacting.External.AguileraBagariaLuecke.Exacting
import all CoverExacting.External.BagariaMagidor.Embeddings
import all CoverExacting.External.Goldberg2026.Relative
import all CoverExacting.Section1
import all CoverExacting.Section2
import all CoverExacting.Section3
import all CoverExacting.Solution
import all CoverExacting.Witnesses
import all SetModel.Determinacy.AdmissibleNorm
import all SetModel.Determinacy.AxiomOfDeterminacy
import all SetModel.Determinacy.BranchContradiction
import all SetModel.Determinacy.BranchStages
import all SetModel.Determinacy.CodedModels
import all SetModel.Determinacy.CodingComplexity
import all SetModel.Determinacy.CodingLemma
import all SetModel.Determinacy.CodingStep
import all SetModel.Determinacy.CofinalEmbeddings
import all SetModel.Determinacy.ConeMeasure
import all SetModel.Determinacy.Cones
import all SetModel.Determinacy.Construction
import all SetModel.Determinacy.ContinuouslyIllfounded
import all SetModel.Determinacy.CopyMaps
import all SetModel.Determinacy.DefinableWitness
import all SetModel.Determinacy.DependentChoice
import all SetModel.Determinacy.Elastic
import all SetModel.Determinacy.ElementaryHulls
import all SetModel.Determinacy.ExistsPartitionCardinals
import all SetModel.Determinacy.ExtenderUltrapower
import all SetModel.Determinacy.Extenders
import all SetModel.Determinacy.FlipSets
import all SetModel.Determinacy.Games
import all SetModel.Determinacy.Heights
import all SetModel.Determinacy.HomogeneousUB
import all SetModel.Determinacy.HullsInV
import all SetModel.Determinacy.ImagesOfReals
import all SetModel.Determinacy.InductiveSets
import all SetModel.Determinacy.Interleaving
import all SetModel.Determinacy.Iterations
import all SetModel.Determinacy.KunenMeasures
import all SetModel.Determinacy.Ladders
import all SetModel.Determinacy.LevelUltrapowers
import all SetModel.Determinacy.LevelWitness
import all SetModel.Determinacy.Lipschitz
import all SetModel.Determinacy.MartinSteel
import all SetModel.Determinacy.MartinSteelInV
import all SetModel.Determinacy.MeasureChoice
import all SetModel.Determinacy.MeasureCoding
import all SetModel.Determinacy.ModelEmbeddings
import all SetModel.Determinacy.Models
import all SetModel.Determinacy.NormedTrees
import all SetModel.Determinacy.NotExists
import all SetModel.Determinacy.PartitionCardinals
import all SetModel.Determinacy.PartitionMeasures
import all SetModel.Determinacy.RealCodes
import all SetModel.Determinacy.RealFormulas
import all SetModel.Determinacy.RealizedCopies
import all SetModel.Determinacy.RepresentedOrdinals
import all SetModel.Determinacy.Rounds
import all SetModel.Determinacy.ScaleUniformization
import all SetModel.Determinacy.SeedMeasures
import all SetModel.Determinacy.SequenceRecursion
import all SetModel.Determinacy.Stretching
import all SetModel.Determinacy.SystemOperations
import all SetModel.Determinacy.Systems
import all SetModel.Determinacy.TallLevels
import all SetModel.Determinacy.Theta
import all SetModel.Determinacy.Types
import all SetModel.Determinacy.UltrapowerLos
import all SetModel.Determinacy.UltrapowerModel
import all SetModel.Determinacy.Wadge
import all SetModel.Determinacy.WadgeDeterminacy
import all SetModel.Determinacy.WadgeOrder
import all SetModel.Determinacy.WeakHomogeneity
import all SetModel.Embeddings.ClassEmbeddings
import all SetModel.Embeddings.Cofinality
import all SetModel.Embeddings.CompleteUltrapower
import all SetModel.Embeddings.ElementaryMaps
import all SetModel.Embeddings.InnerModels
import all SetModel.Embeddings.Jonsson
import all SetModel.Embeddings.KunenInconsistency
import all SetModel.Embeddings.PredicateSatisfaction
import all SetModel.Embeddings.Relativization
import all SetModel.Embeddings.SetEmbeddings
import all SetModel.Embeddings.SingularCardinals
import all SetModel.Embeddings.Splitting
import all SetModel.Embeddings.StationarySets
import all SetModel.Embeddings.StronglyCompact
import all SetModel.Embeddings.Transfer
import all SetModel.Forcing.Absorption
import all SetModel.Forcing.BethFixed
import all SetModel.Forcing.BoxExtension
import all SetModel.Forcing.Closed
import all SetModel.Forcing.Descent
import all SetModel.Forcing.Distributive
import all SetModel.Forcing.Evaluate
import all SetModel.Forcing.Extension
import all SetModel.Forcing.ExtensionAxioms
import all SetModel.Forcing.ExtensionZFC
import all SetModel.Forcing.Filter
import all SetModel.Forcing.GenericExtension
import all SetModel.Forcing.Iteration
import all SetModel.Forcing.LevyCollapse
import all SetModel.Forcing.NameRank
import all SetModel.Forcing.Names
import all SetModel.Forcing.Ordinals
import all SetModel.Forcing.Prikry
import all SetModel.Forcing.Quotient
import all SetModel.Forcing.Relation
import all SetModel.Forcing.SetExtension
import all SetModel.Forcing.SmallExtensions
import all SetModel.Forcing.SmallForcing
import all SetModel.Forcing.SymmetricChain
import all SetModel.Forcing.SymmetricCollapse
import all SetModel.Forcing.Transfer
import all SetModel.Forcing.UniformRelation
import all SetModel.HODWoodin.BoundedWoodin
import all SetModel.HODWoodin.ConeDeterminacy
import all SetModel.HODWoodin.ConeDichotomy
import all SetModel.HODWoodin.ConeExtender
import all SetModel.HODWoodin.ConeInaccessible
import all SetModel.HODWoodin.ConeWoodin
import all SetModel.HODWoodin.DegreeModels
import all SetModel.HODWoodin.DegreePrikry
import all SetModel.HODWoodin.GenericPreservation
import all SetModel.HODWoodin.LargeSets
import all SetModel.HODWoodin.LevelFacts
import all SetModel.HODWoodin.ReflectionCodes
import all SetModel.HODWoodin.ReflectionFunction
import all SetModel.HODWoodin.StrongNormality
import all SetModel.HODWoodin.StrongNormalityCore
import all SetModel.HODWoodin.SymmetricReals
import all SetModel.HODWoodin.Vopenka
import all SetModel.HODWoodin.WoodinModel
import all SetModel.OrdinalDefinability.BasisDefs
import all SetModel.OrdinalDefinability.BasisUB
import all SetModel.OrdinalDefinability.Defs
import all SetModel.OrdinalDefinability.HOD
import all SetModel.OrdinalDefinability.HODL
import all SetModel.OrdinalDefinability.Hulls
import all SetModel.OrdinalDefinability.InL
import all SetModel.OrdinalDefinability.MeasuresAboveTheta
import all SetModel.OrdinalDefinability.NoMeasure
import all SetModel.Reflection.CompareTrees
import all SetModel.Reflection.ConeBranches
import all SetModel.Reflection.ConeUltrapower
import all SetModel.Reflection.GenericBranches
import all SetModel.Reflection.HullLevel
import all SetModel.Reflection.HullStatement
import all SetModel.Reflection.LevelReduction
import all SetModel.Reflection.Main
import all SetModel.Reflection.PointedCodes
import all SetModel.Reflection.PointedReal
import all SetModel.Reflection.PrikryTrees
import all SetModel.Reflection.SectionTrees
import all SetModel.Reflection.Setting
import all SetModel.Reflection.StationaryMissedSets
import all SetModel.Reflection.SymmetricExtension
import all SetModel.Reflection.SymmetricLevel
import all SetModel.Reflection.UltrapowerTreeAbsoluteness
import all SetModel.Reflection.WoodinModelTrees
import all SetModel.SetTheory.Axioms
import all SetModel.SetTheory.BethFixed
import all SetModel.SetTheory.Bijections
import all SetModel.SetTheory.BrouwerKleene
import all SetModel.SetTheory.Cardinals
import all SetModel.SetTheory.Choice
import all SetModel.SetTheory.ClassReflection
import all SetModel.SetTheory.ClassStructure
import all SetModel.SetTheory.Closure
import all SetModel.SetTheory.Club
import all SetModel.SetTheory.Collapse
import all SetModel.SetTheory.Constructible
import all SetModel.SetTheory.ConstructibleChoice
import all SetModel.SetTheory.ConstructibleCodes
import all SetModel.SetTheory.ConstructibleModel
import all SetModel.SetTheory.Definability
import all SetModel.SetTheory.DefnAttr
import all SetModel.SetTheory.Delta0
import all SetModel.SetTheory.Delta0Embeddings
import all SetModel.SetTheory.DerivedMeasures
import all SetModel.SetTheory.Elementary
import all SetModel.SetTheory.EndEmbedding
import all SetModel.SetTheory.EndEmbeddingFactor
import all SetModel.SetTheory.FinSeqOrder
import all SetModel.SetTheory.Hessenberg
import all SetModel.SetTheory.InnerMeasures
import all SetModel.SetTheory.LargeCardinals
import all SetModel.SetTheory.LeastLevel
import all SetModel.SetTheory.Levy
import all SetModel.SetTheory.LevyAbsoluteness
import all SetModel.SetTheory.LevyLevels
import all SetModel.SetTheory.Lift
import all SetModel.SetTheory.Magidor
import all SetModel.SetTheory.Measures
import all SetModel.SetTheory.ModelsOfZFC
import all SetModel.SetTheory.ModerateMeasures
import all SetModel.SetTheory.Mostowski
import all SetModel.SetTheory.Naturals
import all SetModel.SetTheory.OrderType
import all SetModel.SetTheory.Ordinals
import all SetModel.SetTheory.RankAlgebra
import all SetModel.SetTheory.Recursion
import all SetModel.SetTheory.ReflectingExtension
import all SetModel.SetTheory.Reflection
import all SetModel.SetTheory.Satisfaction
import all SetModel.SetTheory.SetModels
import all SetModel.SetTheory.Sets
import all SetModel.SetTheory.Skolem
import all SetModel.SetTheory.SmallSets
import all SetModel.SetTheory.Stationary
import all SetModel.SetTheory.Submodel
import all SetModel.SetTheory.Supercompact
import all SetModel.SetTheory.Uniform
import all SetModel.SetTheory.UniformAttr
import all SetModel.SetTheory.UniformRecursion
import all SetModel.SetTheory.UniformTerms
import all SetModel.SetTheory.WoodinEmbeddings
import all SetModel.SetTheory.WoodinLimit
import all SetModel.StationaryTower.CaptureChain
import all SetModel.StationaryTower.Defs
import all SetModel.StationaryTower.EndExtension
import all SetModel.StationaryTower.ExistsCollapse
import all SetModel.StationaryTower.GenericUltrapower
import all SetModel.StationaryTower.HullOrdinals
import all SetModel.StationaryTower.HullPair
import all SetModel.StationaryTower.ImageOfTrees
import all SetModel.StationaryTower.InternalCollapse
import all SetModel.StationaryTower.MeasureTransfer
import all SetModel.StationaryTower.Normality
import all SetModel.StationaryTower.OmegaClosed
import all SetModel.StationaryTower.Ordinals
import all SetModel.StationaryTower.SmallTowers
import all SetModel.StationaryTower.SymmetricExtension
import all SetModel.StationaryTower.Transfer
import all SetModel.StationaryTower.WellFounded
import all SetModel.StationaryTower.WoodinCapturing
import all SetModel.Suslin.BoundingLemma
import all SetModel.Suslin.Captured
import all SetModel.Suslin.ClassRelations
import all SetModel.Suslin.CodeClasses
import all SetModel.Suslin.CodeParts
import all SetModel.Suslin.CodedRelations
import all SetModel.Suslin.CodesOfTypes
import all SetModel.Suslin.ConeGame
import all SetModel.Suslin.CriticalCodes
import all SetModel.Suslin.EvaluatedCodes
import all SetModel.Suslin.GoodClasses
import all SetModel.Suslin.GoodTree
import all SetModel.Suslin.GoodTreeDefs
import all SetModel.Suslin.InfinitaryCodes
import all SetModel.Suslin.LargerModel
import all SetModel.Suslin.LargestSuslin
import all SetModel.Suslin.LocalConditions
import all SetModel.Suslin.NoDivergence
import all SetModel.Suslin.NotCoSuslin
import all SetModel.Suslin.OrdinalDeterminacy
import all SetModel.Suslin.PointedFunctions
import all SetModel.Suslin.PointedTrees
import all SetModel.Suslin.SecondPeriodicity
import all SetModel.Suslin.SmallTrees
import all SetModel.Suslin.StrongCodes
import all SetModel.Suslin.SuslinCoreDefs
import all SetModel.Suslin.SuslinDescent
import all SetModel.Suslin.SuslinOfCodes
import all SetModel.Suslin.SuslinStructure
import all SetModel.Suslin.SuslinTopDefs
import all SetModel.Suslin.SuslinTrees
import all SetModel.Suslin.SuslinTypes
import all SetModel.Suslin.TraceList
import all SetModel.Suslin.TraceRelations
import all SetModel.Suslin.TreeScale
import all SetModel.Suslin.TreeSections
import all SetModel.Suslin.TreeTypes
import all SetModel.Suslin.TypeClassBound
import all SetModel.Suslin.TypeCodeLength
import all SetModel.Suslin.TypeSemiscale
import all SetModel.Suslin.WellorderedUnions
import all SetModel.Ultrapower.Los
import all SetModel.UniversallyBaire.Absoluteness
import all SetModel.UniversallyBaire.Agreement
import all SetModel.UniversallyBaire.BelowLimit
import all SetModel.UniversallyBaire.BranchMeasures
import all SetModel.UniversallyBaire.ClosedForcing
import all SetModel.UniversallyBaire.Closure
import all SetModel.UniversallyBaire.CollapseReduction
import all SetModel.UniversallyBaire.CountableSystem
import all SetModel.UniversallyBaire.Defs
import all SetModel.UniversallyBaire.ExistsTrees
import all SetModel.UniversallyBaire.Flip
import all SetModel.UniversallyBaire.FlipOfChoice
import all SetModel.UniversallyBaire.GenericPoints
import all SetModel.UniversallyBaire.HomogeneousRanks
import all SetModel.UniversallyBaire.HomogeneousTrees
import all SetModel.UniversallyBaire.InitialTrees
import all SetModel.UniversallyBaire.MartinSolovay
import all SetModel.UniversallyBaire.MeasureSystem
import all SetModel.UniversallyBaire.MissedNames
import all SetModel.UniversallyBaire.MissedSets
import all SetModel.UniversallyBaire.OfTrees
import all SetModel.UniversallyBaire.Pi2
import all SetModel.UniversallyBaire.Preservation
import all SetModel.UniversallyBaire.RealQuantifiers
import all SetModel.UniversallyBaire.Semiscales
import all SetModel.UniversallyBaire.SmallExtensionMeasures
import all SetModel.UniversallyBaire.SuslinSets
import all SetModel.UniversallyBaire.SystemTrees
import all SetModel.UniversallyBaire.Threads
import all SetModel.UniversallyBaire.TreeAbsoluteness
import all SetModel.UniversallyBaire.Trees

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work that it uses, which `External/` and the package `SetModel` prove. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks, or that `packageLabels` gives. `scripts/route_check.py` compares these routes
with the results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the library and of the package `SetModel`
(`scripts/gen_imports.sh --solution` prints them): a module that is missing is still imported
through the others, but without its proofs, and the audit then misses the axioms and the routes
inside them. The CI checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work that `External/` and the package `SetModel` prove, with a short
label. The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Goldberg, Proposition 3.4, forward", ``CoverExacting.IsCoverExacting.exists_isExactingRel),
   ("Goldberg, Proposition 3.4, backward", ``CoverExacting.isCoverExacting_of_isExactingRel),
   ("Aguilera, Bagaria and Lücke, cofinality", ``CoverExacting.IsExacting.isSing),
   ("Aguilera, Bagaria and Lücke, critical points", ``CoverExacting.IsExacting.exists_witness_above),
   ("Kunen, inconsistency", ``SetModel.kunen_inconsistency),
   ("Bagaria and Magidor, ultrapower", ``SetModel.IsFineUltrafilter.exists_isEmbedding),
   ("Bagaria and Magidor, derived ultrafilter", ``SetModel.IsEmbedding.exists_isFineUltrafilter),
   ("Solovay, splitting", ``SetModel.solovay_splitting)]

/-- The results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Theorem 1.1", ``CoverExacting.theorem1_1),
   ("Main theorem", ``CoverExacting.main_theorem),
   ("Goldberg's question", ``CoverExacting.answer_to_question),
   ("Exacting from cover exacting", ``CoverExacting.IsCoverExacting.isExacting),
   ("Goldberg, Proposition 3.4, forward", ``CoverExacting.IsCoverExacting.exists_isExactingRel),
   ("Goldberg, Proposition 3.4, backward", ``CoverExacting.isCoverExacting_of_isExactingRel),
   ("Lemma 2.4", ``CoverExacting.lemma2_4),
   ("Kunen, inconsistency", ``SetModel.kunen_inconsistency),
   ("Aguilera, Bagaria and Lücke, cofinality", ``CoverExacting.IsExacting.isSing),
   ("Aguilera, Bagaria and Lücke, critical points", ``CoverExacting.IsExacting.exists_witness_above),
   ("Proposition 2.5(1)", ``CoverExacting.proposition2_5_1),
   ("Proposition 2.5(2)", ``CoverExacting.proposition2_5_2),
   ("Exacting cardinals in HOD", ``CoverExacting.IsExacting.isRegIn_HOD),
   ("Exacting cardinals and V = HOD", ``CoverExacting.IsExacting.exists_not_HOD),
   ("Bagaria and Magidor, ultrapower", ``SetModel.IsFineUltrafilter.exists_isEmbedding),
   ("Bagaria and Magidor, derived ultrafilter", ``SetModel.IsEmbedding.exists_isFineUltrafilter),
   ("Embedding characterization", ``CoverExacting.isOmega1StronglyCompact_iff),
   ("Strongly compact cardinals", ``SetModel.IsStronglyCompact.isOmega1StronglyCompact),
   ("Proposition 3.1, cofinality of the supremum", ``CoverExacting.proposition3_1_cofinality),
   ("Proposition 3.1, the supremum", ``CoverExacting.proposition3_1_deltaStar),
   ("Proposition 3.1, the ω-club", ``CoverExacting.proposition3_1_omegaClub),
   ("Proposition 3.1, first claim", ``CoverExacting.proposition3_1_claim1),
   ("Proposition 3.1, second claim", ``CoverExacting.proposition3_1_claim2),
   ("Proposition 3.1", ``CoverExacting.proposition3_1),
   ("Theorem 3.2, first claim", ``CoverExacting.theorem3_2_claim1),
   ("Theorem 3.2, second claim", ``CoverExacting.theorem3_2_claim2),
   ("Solovay, splitting", ``SetModel.solovay_splitting),
   ("Theorem 3.2, first part", ``CoverExacting.theorem3_2),
   ("Theorem 3.2, lifted ultrafilter", ``SetModel.IsFineUltrafilter.lift),
   ("Theorem 3.2, second part", ``CoverExacting.theorem3_2_second),
   ("Corollary 3.3", ``CoverExacting.corollary3_3)]

/-- TeX labels of the results that the package `SetModel` proves. -/
meta def packageLabels : List (Name × String) :=
  [(``SetModel.kunen_inconsistency, "kunen:inconsistency"),
   (``SetModel.solovay_splitting, "fact:Solovay")]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/CoverExacting/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``CoverExactingChallenge.main_theorem, ``CoverExactingChallenge.answer_to_question,
    ``CoverExactingChallenge.lemma2_4, ``CoverExactingChallenge.proposition2_5_1,
    ``CoverExactingChallenge.proposition2_5_2, ``CoverExactingChallenge.isOmega1StronglyCompact_iff,
    ``CoverExactingChallenge.proposition3_1, ``CoverExactingChallenge.solovay_splitting,
    ``CoverExactingChallenge.theorem3_2, ``CoverExactingChallenge.corollary3_3]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `SetModel`, the package of set theory,
or under the root `CoverExacting` (`External/`, the paper's library and the Solution), but not the
Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`SetModel).isPrefixOf m || (`CoverExacting).isPrefixOf m && m != `CoverExacting.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no comma, and no space unless they begin like a
label of the paper: the candidates for its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    let spaces : Bool := part.toList.any (·.isWhitespace) && !("thm:".isPrefixOf part)
    if inside && !part.isEmpty && !part.toList.contains ',' && !spaces then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← match packageLabels.lookup n with
      | some l => pure #[l]
      | none => docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
