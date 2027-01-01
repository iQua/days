import Proof.Accept.Concrete
import Proof.Accept.Images.SprayShort
import Proof.Dispatch.Cloned

/-! # The image of the sprayed run

The tables of the image `SprayTcp` with an earlier stop ([SprayShort.lean](../../Accept/Images/SprayShort.lean)), and what the library returns for its sprayer. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The operations on bits in the hash that draws a choice. The evaluation has no other rule for them. -/
simproc_decl closedXor (HXor.hXor (_ : UScalar _) (_ : UScalar _)) := Accept.closed
simproc_decl closedAnd (HAnd.hAnd (_ : UScalar _) (_ : UScalar _)) := Accept.closed
open Lean Meta Simp in
simproc_decl closedNe (bne (_ : UScalar _) (_ : UScalar _)) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let v ← withTransparency .all (whnf e)
  unless v.isConstOf ``true || v.isConstOf ``false do return .continue
  return .done { expr := v, proof? := ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq e v) }
attribute [scoped simproc] closedXor closedAnd closedNe

theorem stop_is : compiled.stop_time_ns = 499#u64 := rfl
theorem nodes_is : compiled.nodes = vec nodes := rfl
theorem hosts_is : compiled.host_states = vec hosts := rfl
theorem switches_is : compiled.switch_states = vec switches := rfl
theorem flows_is : compiled.flows = vec flows := rfl
theorem packets_is : compiled.initial_packets = vec packets := rfl
theorem links_is : compiled.links = vec links := rfl
theorem channels_is : compiled.channels = vec channels := rfl
theorem events_is : compiled.initial_events = vec events := rfl
theorem spray_is : compiled.spray = some
  { config := { mode := .Permute , entropy_count := #0, saturated_pct := #0, hold_ns := #0 }, fabric := { kind := .Rail , param_a := #2, param_b := #2, host_switch := list![#0, #1], host_uplink := list![#0, #1], host_downlink := list![#2, #5], link_a := list![#3, #4, #6, #7], link_b := list![#8, #9, #10, #11], link_c := list![], link_d := list![] }, flows := list![{ flow_key := #8877935141253032688, src_slot := #0, dst_slot := #1, send_ordinal := #0, feedback := #none, plb := #none }], packet_choices := list![], switches := list![] } := rfl
theorem joins_is : compiled.stage_joins = vec [] := rfl
theorem streams_is : compiled.stage_streams = slice [] := rfl

/-- The caches of a new sprayer. -/
theorem caches_lit (e o b v) (n : Usize) : alloc.vec.from_elem_global spray.SprayEpochCache.Insts.CoreCloneClone ⟨e, o, b, v⟩ n = ok ⟨lit (List.replicate n.val ⟨e, o, b, v⟩)⟩ := by
  rw [clones _ _ (by simp [spray.SprayEpochCache.Insts.CoreCloneClone.clone]), vslice]
theorem flows_lit (v : alloc.vec.Vec spray.SprayFlowState) : alloc.vec.CloneVec.clone spray.SprayFlowState.Insts.CoreCloneClone v = ok v := Cloned.vec Cloned.flows_copied v
theorem memory_lit (v : alloc.vec.Vec adaptive.AdaptiveState) : alloc.vec.CloneVec.clone adaptive.AdaptiveState.Insts.CoreCloneClone v = ok v := Cloned.vec (fun _ => rfl) v

end DispatchProof.Accept.SprayTcp.Whole
