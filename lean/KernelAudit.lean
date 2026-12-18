import Lean.Elab.Command
import Lean.Util.FoldConsts

open Lean Lean.Elab

namespace KernelAudit

def allowed := NameSet.ofList [``propext, ``Quot.sound, ``Classical.choice]

structure DependencyGraph where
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

partial def DependencyGraph.closure (graph : DependencyGraph) (name : Name)
    (seen : Std.HashSet Name := {}) : Std.HashSet Name := Id.run do
  if seen.contains name then return seen
  let mut seen := seen.insert name
  for dep in graph.edges[name]! do
    seen := graph.closure dep seen
  return seen

def collect (env : Environment) (declarations : NameSet) :
    Command.CommandElabM DependencyGraph := do
  let mut graph : DependencyGraph := {}
  for name in declarations do
    match graph.add env.checked.get name with
    | .ok next => graph := next
    | .error dep => throwError m!"MISSING_DEPENDENCY declaration={name} dependency={dep}"
  return graph

end KernelAudit
