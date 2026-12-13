import DaysExecutor
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
Audit every kernel declaration from the DaysExecutor modules, including private proofs and
declarations outside the DaysExecutor namespace. Keep the five original closure sizes separately.
THEOREM_ROOT gives each non-private theorem's type and transitive axioms. PREDICATE gives the
bodies of named propositions so premises packaged inside definitions such as F3RunComposition
and AcceptedModel are visible alongside the signatures.
-/

open Lean Lean.Elab

namespace DaysExecutorAxiomAudit

def familyRoots : Array Name := #[
  ``DaysExecutor.f1RemoteLowerBound_proved,
  ``DaysExecutor.f2RoundSerializability_proved,
  ``DaysExecutor.f3RunComposition_proved,
  ``DaysExecutor.f4DecisionPointScope_proved,
  ``DaysExecutor.f5IntraRoundReordering_proved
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

run_cmd do
  let env ← getEnv
  let declarations ← projectDeclarations env

  -- Use the same kernel traversal as #print axioms for both the old counts and the full audit.
  let mut familyClosure := NameSet.empty
  for root in familyRoots do
    unless declarations.contains root do
      throwError m!"MISSING_ROOT name={root}"
    let (_, state) := ((CollectAxioms.collect root).run env).run {}
    let closure := declarations ∩ state.visited
    familyClosure := familyClosure ∪ closure
    logInfo m!"ROOT_COUNT root={root} declarations={closure.toArray.size}"
  logInfo m!"FIVE_ROOT_UNION declarations={familyClosure.toArray.size}"

  let allowed := NameSet.ofList [``propext, ``Quot.sound, ``Classical.choice]
  let mut axiomUnion := NameSet.empty
  let mut axiomDecls := 0
  let mut defDecls := 0
  let mut theoremDecls := 0
  let mut publicRoots := 0
  let mut opaqueDecls := 0
  let mut constructorDecls := 0
  let mut recursorDecls := 0
  let mut inductiveDecls := 0
  let mut quotientDecls := 0
  let sortedDeclarations := declarations.toArray.qsort Name.lt
  for name in sortedDeclarations do
    let some info := env.checked.get.find? name
      | throwError m!"MISSING_DECLARATION name={name}"
    let axioms := (← collectAxioms name).qsort Name.lt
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
