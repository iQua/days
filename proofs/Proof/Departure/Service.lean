import Proof.Departure.Step
import Proof.Queue.Service
import Proof.PacketStore.Store
import Proof.Pfc.ValidatedTable

/-! # The decision at transmission start

The payload of a ready event can differ from the selected payload. The
draw and the trace both name the selected packet. The bytes read from the
port are those left after the charge was removed. -/

namespace DepartureProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open QueueSpec QueueRole QueueProof
open PfcControl.Validated (bound)

private abbrev draw :=
  scalar.switch.TransitionState.mark_leaving.closure.Insts.CoreOpsFunctionFnOnceTupleU64

def chosen (img : SimulationImage) (node : NodeId) (slot behind : U64)
    (pkt : PacketDescriptor) (p : model.EcnRampPolicy) : QueueSpec.Action :=
  (ramp (EcnProof.cfg p)).leaving (EcnProof.data pkt.kind) behind.val
    (variate img.seed.val node.val slot.val pkt.id.val)

/-- The shipped closure draws with the selected payload, including when
another packet triggered the ready event. -/
theorem service_decision (img : SimulationImage) (node : NodeId) (slot behind : U64)
    (pkt : PacketDescriptor) (p : model.EcnRampPolicy)
    (valid : (ramp (EcnProof.cfg p)).admissible)
    (fits : behind.val ≤ p.capacity_bytes.val) :
    mark_point.leaving draw p behind (EcnProof.data pkt.kind) (img, node, slot, pkt.id) =
      ok (EcnProof.action (toAqm (chosen img node slot behind pkt p))) ∧
    chosen img node slot behind pkt p ≠ .drop := by
  obtain ⟨u, run, hu⟩ := EcnProof.callback_refines img.seed node slot pkt.id
  obtain ⟨action, kept⟩ := leaving_refines draw p valid behind (EcnProof.data pkt.kind)
    (img, node, slot, pkt.id) u (fun _ => run)
  rw [sample_eq] at hu
  rw [hu] at action kept
  exact ⟨action, kept fits⟩

private abbrev sink := scalar.TransitionState.Insts.Days_executorScalarRecordSink

open StoreProof (StoreInv payloadOf storeView packet_store_ops)

/-- The selected resident gets the wire descriptor and all other
entries, including their transmission counts, stay unchanged. -/
def Stored (before after : packet_store.PacketStore ResidentPacket) (pkt wire : PacketDescriptor) : Prop :=
  ∀ r, StoreInv payloadOf before → storeView before pkt.id.val = some r → r.descriptor = pkt →
    StoreInv payloadOf after ∧
      storeView after = (storeView before).put pkt.id.val { r with descriptor := wire }

private theorem unchanged (store : packet_store.PacketStore ResidentPacket) (pkt : PacketDescriptor) :
    Stored store store pkt pkt := by
  intro r inv found desc
  refine ⟨inv, ?_⟩
  funext id
  unfold StoreSpec.Map.put
  split
  · rename_i eq
    rw [eq, found, ← desc]
  · rfl

private theorem marked {s t : scalar.TransitionState} {p w : PacketDescriptor}
    (run : scalar.record.marked sink s p.id p = ok (.Ok w, t)) :
    w = { p with ecn_marked := true } ∧ t.observation_mode = s.observation_mode ∧
      t.aqm_transitions = s.aqm_transitions ∧ Stored s.packets t.packets p w := by
  unfold scalar.record.marked at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.resident] at read
  obtain ⟨⟨value, write⟩, lookup, eq⟩ := bound read
  simp only [uncurry, ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  cases value <;> simp only [uncurry, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  · cases run.1
  · obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro r inv found desc
    obtain ⟨back, call, _, saved⟩ := packet_store_ops.get_mut s.packets p.id inv
    change packet_store.PacketStore.get_mut StoreProof.residentInst StoreProof.copyInst s.packets p.id =
      ok (storeView s.packets p.id.val, back) at call
    rw [found, lookup] at call
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    dsimp only
    rw [desc]
    exact saved _ rfl (by simp [found])

private theorem observed {s t : scalar.TransitionState} {p : PacketDescriptor}
    (run : scalar.record.observe sink s p = ok (.Ok (), t)) :
    t.aqm_transitions = s.aqm_transitions ∧ t.packets = s.packets := by
  unfold scalar.record.observe at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.retained] at read
  obtain ⟨⟨_, _⟩, _, eq⟩ := bound read
  simp only [uncurry, ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨_, rfl⟩ := eq
  simp only [uncurry] at run
  cases o with
  | none =>
    obtain ⟨_, store, done⟩ := bound run
    simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.retain] at store
    obtain ⟨⟨_, _⟩, _, eq⟩ := bound store
    simp only [uncurry, ok.injEq] at eq
    subst_vars
    simp only [ok.injEq, Prod.mk.injEq] at done
    obtain ⟨_, rfl⟩ := done
    exact ⟨rfl, rfl⟩
  | some old =>
    obtain ⟨⟨_, _⟩, _, done⟩ := bound run
    simp only [uncurry, ok.injEq, Prod.mk.injEq] at done
    obtain ⟨_, rfl⟩ := done
    exact ⟨rfl, rfl⟩

private theorem pushed {v w : alloc.vec.Vec AqmTransitionRecord} {r : AqmTransitionRecord}
    (run : alloc.vec.Vec.push v r = ok w) : w.val = v.val ++ [r] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [ok.injEq] at run; cases run; simp
  · simp at run

/-- An exact result for both recording modes. In full observation the
renderer gets the incoming descriptor for the row and the marked one
for the wire. In summary observation it writes no row. -/
def Sent (s t : scalar.TransitionState) (e : Event) (slot behind : U64)
    (pkt wire : PacketDescriptor) (p : model.EcnRampPolicy) (fresh : Bool) : Prop :=
  let a := chosen s.image e.target slot behind pkt p
  let result := MarkPoint.departure.leave (.ramp (ramp (EcnProof.cfg p))) behind.val (packetOf pkt)
    (variate s.image.seed.val e.target.val slot.val pkt.id.val)
  fresh = decide (a = .mark) ∧
    wire = (if fresh then { pkt with ecn_marked := true } else pkt) ∧
    packetOf wire = result.1 ∧ Stored s.packets t.packets pkt wire ∧
  match s.observation_mode with
  | .Summary => t.aqm_transitions = s.aqm_transitions
  | .Full => ∃ r, t.aqm_transitions.val = s.aqm_transitions.val ++ [r] ∧
      r.key = e.key ∧ r.node = e.target ∧ r.queue_id = slot ∧ r.payload = pkt.id ∧
      r.policy = p ∧ r.action = QueueRole.traceAction a ∧
      result.2 = some ⟨r.queued_bytes_before.val, r.packet_size_bytes.val, r.ecn_before, r.ecn_after, a⟩

private theorem recording (m : ObservationMode) :
    ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq m .Full =
      ok (match m with | .Full => true | .Summary => false) := by
  cases m <;> simp [ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq,
    ObservationMode.read_discriminant]

private theorem flag (a : ecn_ramp.EcnRampAction) :
    ecn_ramp.EcnRampAction.Insts.CoreCmpPartialEqEcnRampAction.eq a .Mark =
      ok (match a with | .Mark => true | _ => false) := by
  cases a <;> simp [ecn_ramp.EcnRampAction.Insts.CoreCmpPartialEqEcnRampAction.eq,
    ecn_ramp.EcnRampAction.read_discriminant]

set_option maxHeartbeats 1000000 in
/-- Refine the service adapter on each successful transmission. The
two reads locate the post-selection bytes in the caller's state. -/
theorem service_refines (s t : scalar.TransitionState) (e : Event) (port : scalar.switch.SwitchPort)
    (v : alloc.vec.Vec U64) (behind : U64) (pkt wire : PacketDescriptor) (p : model.EcnRampPolicy)
    (fresh : Bool) (valid : (ramp (EcnProof.cfg p)).admissible)
    (which : Slice.index_usize s.switch_queue_bytes port.state_slot = ok v)
    (depth : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v port.queue_slot = ok behind)
    (fits : behind.val ≤ p.capacity_bytes.val)
    (run : scalar.switch.TransitionState.mark_leaving s e port pkt p = ok (.Ok fresh, t, wire)) :
    Sent s t e (UScalar.cast .U64 port.queue_slot) behind pkt wire p fresh := by
  let slot := UScalar.cast .U64 port.queue_slot
  obtain ⟨decided, safe⟩ := service_decision s.image e.target slot behind pkt p valid fits
  unfold draw at decided
  simp only [scalar.switch.TransitionState.mark_leaving, which, depth, lift, bind_ok,
    (EcnProof.packet_kind_refines pkt.kind).2] at run
  rw [decided, bind_ok] at run
  change Sent s t e slot behind pkt wire p fresh
  unfold Sent
  simp only [MarkPoint.leave, packetOf]
  generalize ha : chosen s.image e.target slot behind pkt p = a at safe run ⊢
  obtain ⟨r, row, key, node, index, id, policy, action, fields⟩ := aqm_record_spec e slot behind pkt p a
  unfold packetOf at fields
  have service := ha
  unfold chosen at service
  rw [service]
  cases a with
  | drop => exact (safe rfl).elim
  | enqueue =>
    cases mode : s.observation_mode <;>
      simp only [EcnProof.action, toAqm, mode, recording, flag, bind_ok, Bool.false_eq_true, ite_false, ite_true] at run
    · have eq : ok (core.result.Result.Ok false, s, pkt) = ok (core.result.Result.Ok fresh, t, wire) := run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨rfl, rfl, rfl, unchanged _ _, rfl⟩
    · obtain ⟨⟨status, seen⟩, obs, run⟩ := bound run
      cases status with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
        obtain ⟨same, packets⟩ := observed obs
        simp only [answer, slot] at row
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, row] at run
        obtain ⟨next, push, eq⟩ := bound run
        have extra := pushed push
        rw [same] at extra
        have eq' : ok (core.result.Result.Ok false, { seen with aqm_transitions := next }, pkt) =
            ok (core.result.Result.Ok fresh, t, wire) := eq
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at eq'
        obtain ⟨rfl, rfl, rfl⟩ := eq'
        refine ⟨rfl, rfl, rfl, ?_, r, extra, key, node, index, id, policy, action, fields⟩
        exact packets.symm ▸ unchanged s.packets pkt
  | mark =>
    simp only [EcnProof.action, toAqm] at run
    obtain ⟨⟨status, written⟩, set, run⟩ := bound run
    cases status with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok w =>
      obtain ⟨rfl, recordMode, prior, stored⟩ := marked set
      cases mode : s.observation_mode <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, recordMode, mode,
          recording, flag,
          Bool.false_eq_true, ite_false, ite_true] at run
      · have eq : ok (core.result.Result.Ok true, written, { pkt with ecn_marked := true }) =
            ok (core.result.Result.Ok fresh, t, wire) := run
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        exact ⟨rfl, rfl, rfl, stored, prior⟩
      · obtain ⟨⟨status, seen⟩, obs, run⟩ := bound run
        cases status with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok u =>
          obtain ⟨same, packets⟩ := observed obs
          simp only [answer, slot] at row
          simp only [bind_ok, uncurry, row] at run
          obtain ⟨next, push, eq⟩ := bound run
          have extra := pushed push
          rw [same, prior] at extra
          have eq' : ok (core.result.Result.Ok true, { seen with aqm_transitions := next },
              { pkt with ecn_marked := true }) = ok (core.result.Result.Ok fresh, t, wire) := eq
          simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at eq'
          obtain ⟨rfl, rfl, rfl⟩ := eq'
          refine ⟨rfl, rfl, rfl, ?_, r, extra, key, node, index, id, policy, action, fields⟩
          exact packets.symm ▸ stored

/-- Composition with the audited queue step. The discipline determines
the selected packet before CE is computed, using the remaining charge. -/
theorem serve_agrees {s t : scalar.TransitionState} {e : Event} {slot behind : U64}
    {pkt wire : PacketDescriptor} {p : model.EcnRampPolicy} {fresh : Bool}
    (step : Sent s t e slot behind pkt wire p fresh)
    {before after : QueueSpec.Port} {eligible : QueueSpec.Packet → Bool}
    (selected : before.serve eligible = some (after, some (packetOf pkt)))
    (depth : after.depth = behind.val) :
    MarkPoint.departure.serve (.ramp (ramp (EcnProof.cfg p))) before eligible
        (variate s.image.seed.val e.target.val slot.val) =
      some ({ after with busy := some (packetOf wire) }, some (packetOf wire),
        (MarkPoint.departure.leave (.ramp (ramp (EcnProof.cfg p))) behind.val (packetOf pkt)
          (variate s.image.seed.val e.target.val slot.val pkt.id.val)).2) := by
  obtain ⟨_, _, sent, _⟩ := step
  simp only [MarkPoint.serve, selected, Option.map_some, depth, sent]
  rfl

end DepartureProof
