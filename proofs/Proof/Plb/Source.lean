import Proof.Plb.Label
import Proof.Spray.Path

/-!
# Source-local PLB state and immutable packet labels

The flow store can be dense or local to a CPU worker. Its mutable lookup
returns a write-back function. The equations below show the exact row
returned to that function and the value supplied to the packet store.
-/

namespace PlbProof

open Aeneas Aeneas.Std Result RustTime RustTime.event
open RustTime.scalar.SprayPacketEntry.Insts

variable {self : scalar.TransitionState} {runtime : scalar.SprayRuntime} {flow : FlowId}
  {sf : spray.SprayFlowState} {cache : spray.SprayEpochCache} {row : plb.PlbFlow}
  {write : Option (spray.SprayFlowState × spray.SprayEpochCache) → scalar.SprayFlowStore}

/-- Only the counters of the selected flow are changed. The packets already
in flight, the flow keys, the spray ordinal and the epoch cache stay intact. -/
theorem plb_ack_writes {event : plb.AckEvent} {next : plb.PlbState} {moved : Bool}
    (has : self.spray = some runtime) (read : runtime.flows.flow_mut flow = ok (some (sf, cache), write))
    (labelled : sf.plb = some row) (update : plb.compute_plb row.config row.state event = ok (next, moved)) :
    self.plb_ack flow event = ok (.Ok (), { self with spray := some { runtime with
      flows := write (some ({ sf with plb := some { row with state := next } }, cache)) } }) := by
  simp only [scalar.TransitionState.plb_ack, has, read, bind_ok, uncurry, labelled, update]

/-- The same call on a plain Swift neighbor returns its original row. -/
theorem plb_ack_plain (event : plb.AckEvent)
    (has : self.spray = some runtime) (read : runtime.flows.flow_mut flow = ok (some (sf, cache), write))
    (plain : sf.plb = none) :
    self.plb_ack flow event =
      ok (.Ok (), { self with spray := some { runtime with flows := write (some (sf, cache)) } }) := by
  simp only [scalar.TransitionState.plb_ack, has, read, bind_ok, uncurry, plain]

variable {plan : spray.SprayImage} {payload : PayloadId}

/-- A checkpointed payload keeps its first choice even if the flow has moved. -/
theorem injection_keeps (now : U64) {prior : scalar.SprayPacketEntry}
    (paths : self.image.spray = some plan) (has : self.spray = some runtime)
    (live : packet_store.PacketStore.get Days_executorPacket_storeResident CoreMarkerCopy
      runtime.packets payload = ok (some prior)) :
    self.spray_commit_injection flow payload now = ok (.Ok (), self) := by
  simp only [scalar.TransitionState.spray_commit_injection, paths, has, live, bind_ok,
    core.option.Option.is_some, Option.isSome_some, ite_true]

/-- A fresh payload gets the label of the current move count, once. -/
theorem injection_label (now : U64)
    (paths : self.image.spray = some plan) (has : self.spray = some runtime)
    (fresh : packet_store.PacketStore.get Days_executorPacket_storeResident CoreMarkerCopy
      runtime.packets payload = ok none)
    (read : runtime.flows.flow_mut flow = ok (some (sf, cache), write))
    (distinct : sf.src_slot ≠ sf.dst_slot) (labelled : sf.plb = some row) :
    ∃ value : U32, value.val = PlbSpec.labelOf self.image.seed.val sf.flow_key.val row.state.moves.val ∧
      self.spray_commit_injection flow payload now = (do
        let (_, packets) ← packet_store.PacketStore.insert Days_executorPacket_storeResident CoreMarkerCopy
          runtime.packets { payload, value }
        ok (.Ok (), { self with spray := some { runtime with flows := write (some (sf, cache)), packets } })) := by
  obtain ⟨value, computed, same⟩ := label_of_refines self.image.seed sf.flow_key row.state.moves
  refine ⟨value, same, ?_⟩
  have routed := (SprayProof.routed_iff sf).mpr distinct
  simp only [scalar.TransitionState.spray_commit_injection, paths, has, fresh, bind_ok,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, read, uncurry, routed, ite_true,
    labelled, computed]

end PlbProof
