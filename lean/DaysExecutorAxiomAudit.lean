import DaysExecutor
import Lean.Elab.Command
import Lean.Util.FoldConsts
import Lean.Util.Path

/-!
Audit every kernel declaration from the DaysExecutor modules, including private proofs and
declarations outside the DaysExecutor namespace. Keep the five original closure sizes separately.
THEOREM_ROOT gives each non-private theorem's type and transitive axioms. PREDICATE gives the
bodies of named propositions so premises packaged inside definitions such as RunComposition
and AcceptedModel are visible alongside the signatures.
-/

open Lean Lean.Elab

namespace DaysExecutorAxiomAudit

def familyRoots : Array Name := #[
  ``DaysExecutor.remoteLowerBound_proved,
  ``DaysExecutor.roundSerializability_proved,
  ``DaysExecutor.runComposition_proved,
  ``DaysExecutor.decisionPointScope_proved,
  ``DaysExecutor.intraRoundReordering_proved
]

/-- A source added without an import must fail the audit, even if no audited theorem uses it. -/
def projectDeclarations (env : Environment) : Command.CommandElabM NameSet := do
  let mut modules := NameSet.empty
  let mut declarations := NameSet.empty
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.getRoot == `DaysExecutor then
      modules := modules.insert modName
      declarations := data.constNames.foldl NameSet.insert declarations
  forEachModuleInDir "DaysExecutor" fun path => do
    let modName := `DaysExecutor ++ path
    unless modules.contains modName do
      throwError m!"UNIMPORTED_MODULE name={modName}"
  let sortedModules := modules.toArray.qsort Name.lt
  logInfo m!"MODULE_COUNT modules={sortedModules.size}"
  logInfo m!"MODULES {sortedModules.toList}"
  return declarations

def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"
  | .quotInfo _ => "quotient"

private structure DependencyGraph where
  edges : Std.HashMap Name NameSet := {}
  axioms : NameSet := {}
  deriving Inhabited

/-- Imported axiom summaries can omit dependencies through recursive constructors.
Read the direct edges once from checked types, bodies and constructors. -/
private partial def DependencyGraph.add (graph : DependencyGraph) (env : Kernel.Environment)
    (name : Name) : Except Name DependencyGraph := do
  if graph.edges.contains name then return graph
  let some info := env.find? name | throw name
  let deps := info.getUsedConstantsAsSet
  let mut graph := { graph with edges := graph.edges.insert name deps }
  if info.isAxiom then graph := { graph with axioms := graph.axioms.insert name }
  for dep in deps do
    graph ← graph.add env dep
  return graph

private partial def DependencyGraph.closure (graph : DependencyGraph) (name : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains name then return seen
  let mut seen := seen.insert name
  for dep in graph.edges[name]! do
    seen := graph.closure dep seen
  return seen

run_cmd do
  let env ← getEnv
  let declarations ← projectDeclarations env
  let mut graph : DependencyGraph := {}
  for name in declarations do
    match graph.add env.checked.get name with
    | .ok next => graph := next
    | .error dep => throwError m!"MISSING_DEPENDENCY declaration={name} dependency={dep}"

  let mut familyClosure := NameSet.empty
  for root in familyRoots do
    unless declarations.contains root do
      throwError m!"MISSING_ROOT name={root}"
    let closure := declarations ∩ graph.closure root
    familyClosure := familyClosure ∪ closure
    logInfo m!"ROOT_COUNT root={root} declarations={closure.toArray.size}"
  logInfo m!"FIVE_ROOT_UNION declarations={familyClosure.toArray.size}"

  let allowed := NameSet.ofList [``propext, ``Quot.sound, ``Classical.choice]
  let mut axiomUnion := NameSet.empty
  let mut axiomDecls : Nat := 0
  let mut defDecls : Nat := 0
  let mut theoremDecls : Nat := 0
  let mut publicRoots : Nat := 0
  let mut opaqueDecls : Nat := 0
  let mut constructorDecls : Nat := 0
  let mut recursorDecls : Nat := 0
  let mut inductiveDecls : Nat := 0
  let mut quotientDecls : Nat := 0
  let sortedDeclarations := declarations.toArray.qsort Name.lt
  for name in sortedDeclarations do
    let some info := env.checked.get.find? name
      | throwError m!"MISSING_DECLARATION name={name}"
    let axioms := (graph.axioms ∩ graph.closure name).toArray.qsort Name.lt
    for usedAxiom in axioms do
      unless allowed.contains usedAxiom do
        throwError m!"FORBIDDEN_AXIOM declaration={name} axiom={usedAxiom}; \
          allowed=[propext, Quot.sound, Classical.choice]"
      axiomUnion := axiomUnion.insert usedAxiom
    logInfo m!"DECLARATION kind={declarationKind info} name={name} axioms={axioms.toList}"
    match info with
    | .axiomInfo _ => axiomDecls := axiomDecls + 1
    | .defnInfo value =>
      defDecls := defDecls + 1
      if value.type.getForallBody.isProp then
        logInfo m!"PREDICATE name={name} body={value.value}"
    | .thmInfo value =>
      theoremDecls := theoremDecls + 1
      unless isPrivateName name do
        publicRoots := publicRoots + 1
        logInfo m!"THEOREM_ROOT name={name} axioms={axioms.toList} type={value.type}"
    | .opaqueInfo _ => opaqueDecls := opaqueDecls + 1
    | .ctorInfo _ => constructorDecls := constructorDecls + 1
    | .recInfo _ => recursorDecls := recursorDecls + 1
    | .inductInfo _ => inductiveDecls := inductiveDecls + 1
    | .quotInfo _ => quotientDecls := quotientDecls + 1

  logInfo m!"KIND_COUNTS theorem={theoremDecls} def={defDecls} inductive={inductiveDecls} \
    constructor={constructorDecls} recursor={recursorDecls} axiom={axiomDecls} \
    opaque={opaqueDecls} quotient={quotientDecls} missing=0"
  logInfo m!"THEOREM_ROOT_COUNT roots={publicRoots}"
  let sortedAxiomUnion := axiomUnion.toArray.qsort Name.lt
  logInfo m!"AXIOM_UNION {sortedAxiomUnion.toList}"
  logInfo m!"PASS audited_declarations={sortedDeclarations.size}"

end DaysExecutorAxiomAudit
