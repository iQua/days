import Proof.Accept.Literal
import Proof.Dispatch.Evaluate
import Proof.Dispatch.PairLookup

/-! # Tactics for the premises about one compiled image

A file about an image opens the namespace of its lists. `look` decides a fact about these lists, and
`compute` runs an extracted function on them, as `evaluate` does ([Evaluate.lean](../Dispatch/Evaluate.lean)). -/

open Aeneas Aeneas.Std Result RustTime

namespace DispatchProof.Accept

open DispatchProof.Small

set_option hygiene false in
/-- Decide a fact about the lists of the image. -/
macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {maxSteps := 1000000, decide := true, failIfUnchanged := false}) [compiled, vec_val, slice_val', nodes,
    hosts, switches, flows, packets, links, channels, events, roce_selective.HostSelectiveRoceState.receivers,
    roce_selective.HostSelectiveRoceState.senders, SelectiveProof.rowsOf, $ls,*] $[$loc]?)

open Lean Meta in
/-- The extracted functions that `e` calls, directly or not: first those with a loop, then the others.
    The lists of an image count as functions. This is `Small.callees` for the images of this folder. -/
def callees (e : Expr) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let fromTime (n : Name) := (env.getModuleIdxFor? n).any fun i => timeFunctions env.header.moduleNames[i.toNat]!
  let image (n : Name) := (env.getModuleIdxFor? n).any fun i =>
    [`Proof.Accept.Images, `Proof.Dispatch.SmallImage, `Proof.Dispatch.SmallSwiftImage].any
      (·.isPrefixOf env.header.moduleNames[i.toNat]!)
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut loops := #[]
  let mut others := #[]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | continue
    if n.isInternal || isMatcherCore env n || d.type.isSort then continue
    if image n && !d.type.isForall then
      others := others.push n
      todo := d.value.getUsedConstants.toList ++ todo
    if fromTime n then
      unless (n.toString.splitOn "CoreCloneClone").length == 1 && !(`RustTime.alloc).isPrefixOf n do continue
      let used := d.value.getUsedConstants
      let loop := used.any fun m => m == ``Lean.Order.fix || (m matches .str _ "mutual")
      if loop then loops := loops.push n else others := others.push n
      -- The equation of a loop names its callees.
      if loop then
        let some equation := (← getUnfoldEqnFor? n) | continue
        todo := (← inferType (mkConst equation (d.levelParams.map mkLevelParam))).getUsedConstants.toList ++ todo
      else todo := used.toList ++ todo
  return (loops, others)

open Lean Meta Elab in
/-- The function that a given equation is about. `compute` uses the equation and does not unfold the function. -/
def subject (equation : TSyntax `Lean.Parser.Tactic.simpLemma) : MetaM (Option Name) := do
  let some (constant, _) := (← resolveGlobalName equation.raw[2].getId)[0]? | return none
  let some info := (← getEnv).find? constant | return none
  forallTelescope info.type fun _ statement => return do (← statement.eq?).2.1.getAppFn.constName?

open Lean Elab Tactic in
/-- **Evaluate the extracted program in the goal.** It unfolds each function that the program calls, and
    takes the loops one turn at a time. The list gives other definitions to unfold, and equations to use. -/
elab "compute" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let (loops, others) ← callees (← instantiateMVars (← getMainTarget))
  let given ← ls.getElems.filterMapM fun e => (subject e : TacticM _)
  -- Readers can project either branch of the selective table.
  let base := #[``roce_selective.HostSelectiveRoceState.receivers,
    ``roce_selective.HostSelectiveRoceState.senders, ``SelectiveProof.rowsOf, ``image.RoceCongestionControl.read_discriminant]
  let names ← ((base ++ others).filter (!given.contains ·)).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let all := ls.getElems ++ names
  let turns := loops.map mkIdent
  if turns.isEmpty then evalTactic (← `(tactic| ev [$all,*]))
  else evalTactic (← `(tactic| run [$turns,*] [$all,*]))
macro "compute" : tactic => `(tactic| compute [])

set_option hygiene false in
/-- The sender of a flow is one of the first two of one of the first four hosts. -/
macro "sender_found" "(" done':term ")" : tactic => `(tactic| first
  | exact ⟨hosts[0], List.mem_of_getElem? (i := 0) rfl, _, List.mem_of_getElem? (i := 0) rfl, $done'⟩
  | exact ⟨hosts[0], List.mem_of_getElem? (i := 0) rfl, _, List.mem_of_getElem? (i := 1) rfl, $done'⟩
  | exact ⟨hosts[1], List.mem_of_getElem? (i := 1) rfl, _, List.mem_of_getElem? (i := 0) rfl, $done'⟩
  | exact ⟨hosts[1], List.mem_of_getElem? (i := 1) rfl, _, List.mem_of_getElem? (i := 1) rfl, $done'⟩
  | exact ⟨hosts[2], List.mem_of_getElem? (i := 2) rfl, _, List.mem_of_getElem? (i := 0) rfl, $done'⟩
  | exact ⟨hosts[2], List.mem_of_getElem? (i := 2) rfl, _, List.mem_of_getElem? (i := 1) rfl, $done'⟩
  | exact ⟨hosts[3], List.mem_of_getElem? (i := 3) rfl, _, List.mem_of_getElem? (i := 0) rfl, $done'⟩
  | exact ⟨hosts[3], List.mem_of_getElem? (i := 3) rfl, _, List.mem_of_getElem? (i := 1) rfl, $done'⟩)

set_option hygiene false in
/-- One goal for each member of a list of the image. -/
macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [compiled, vec_val, slice_val', nodes, hosts, switches, flows, packets, events, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_and, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, roce_selective.HostSelectiveRoceState.receivers,
    roce_selective.HostSelectiveRoceState.senders, SelectiveProof.rowsOf, $ls,*]
  repeat' with_reducible apply And.intro))

end DispatchProof.Accept
