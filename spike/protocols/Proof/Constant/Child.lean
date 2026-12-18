import Proof.Constant.Witness

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar
open LeanGuard.Days.Semantics LeanGuard.Days.Sources
open private Source Sender Source.packet Source.step Sender.active Sender.count Sender.bytes Sender.time
  Sender.status Sender.payload Sender.credit from LeanGuard.Days.Sources
open LeanGuard.Shared.Witness (Stamp)

abbrev Children := alloc.vec.Vec Event

/-- The timer passed by the caller to insert_child at scalar.rs:6654.
    The caller's origin cursor has already supplied seq. -/
def timer (node : NodeId) (e : ScheduledEmission) (seq : U64) : Event :=
  ⟨⟨e.departure_time_ns, 0#u16, node, seq⟩, node, .PacketArrival, e.payload⟩

theorem child_after (parent child : Event) (children : Children)
    (later : parent.key.time_ns.val < child.key.time_ns.val)
    (room : children.val.length < Usize.max) :
    ∃ out, TransitionState.insert_child parent child children = ok (.Ok (), out) ∧
      out.val = children.val ++ [child] := by
  have cmp : EventKey.Insts.CoreCmpOrd.cmp child.key parent.key = ok .gt := by
    simp only [EventKey.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp, lift, bind_ok,
      Nat.compare_eq_gt.mpr later]
  obtain ⟨out, push, val⟩ := Protocols.success (alloc.vec.Vec.push_spec children child room)
  refine ⟨out, ?_, val⟩
  simp only [TransitionState.insert_child, core.cmp.PartialOrd.le.trait_default,
    core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body,
    EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp, cmp, bind_tc_ok, bind_ok,
    push]
  rfl

theorem scheduled (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (active : due i c (live i g c)) :
    let a := out.generator.next_emission
    a.status = .Scheduled ∧ a.departure_time_ns.val = deadline i c ∧
      a.departure_time_ns.val ≤ i.stop.val ∧ a.payload.val = payload i ∧
      allocate_payload_id i.node i.nodeCount i.sequence = ok (some a.payload) ∧
      out.sequence.val = i.sequence.val + 1 ∧ out.packet = some (successor i c a.payload) := by
  obtain ⟨_, fits, rfl⟩ := (assembled_iff i g c _).mp run
  have good : i.sequence.val < U64.max ∧ payload i ≤ U64.max :=
    of_decide_eq_true (fits.allocation active)
  obtain ⟨l, early⟩ := Bool.and_eq_true_iff.mp active
  have time : deadline i c ≤ U64.max := next_fits c _ _ fits.clock l
  have seq : i.sequence.val + 1 ≤ U64.max := good.1
  have before := of_decide_eq_true early
  simp only [expected, update, planned, l, before, ite_true, word_eq time, word_eq seq,
    word_eq good.2, allocated, show i.node.val + i.nodeCount.val * i.sequence.val = payload i from rfl,
    good, and_self]

theorem stopped (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (remaining : live i g c)
    (beyond : i.stop.val < deadline i c) :
    let a := out.generator.next_emission
    a.status = .Stopped ∧ a.departure_time_ns.val = deadline i c ∧
      a.payload = g.next_emission.payload ∧ out.sequence = i.sequence ∧ out.packet = none := by
  obtain ⟨_, fits, rfl⟩ := (assembled_iff i g c _).mp run
  have time : deadline i c ≤ U64.max := next_fits c _ _ fits.clock remaining
  simp [expected, update, planned, remaining, Nat.not_le_of_gt beyond, word_eq time]

theorem finished (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (done : ¬ live i g c) :
    out.generator.next_emission = {g.next_emission with status := .Finished} ∧
      out.sequence = i.sequence ∧ out.packet = none := by
  obtain ⟨_, _, rfl⟩ := (assembled_iff i g c _).mp run
  simp [expected, update, planned, done]

/-- Positive interval makes the next actual child strictly later even
    with arbitrary origin sequence and parent phase. -/
theorem child_refines (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (active : Sender.active (sender out.generator))
    (interval : 0 < c.interval_ns.val) (seq : U64) (children : Children)
    (room : children.val.length < Usize.max) (stamp : Stamp) :
    let a := out.generator.next_emission
    let e := timer i.node a seq
    ∃ p appended, out.packet = some p ∧ p.id = e.payload ∧ p.flow = i.packet.flow ∧
      p.kind = .Data ∧ event_phase e.kind = ok e.key.phase ∧
      TransitionState.insert_child i.trigger e children = ok (.Ok (), appended) ∧
      appended.val = children.val ++ [e] ∧
      tick (sender out.generator) i.node c (arrival e) (data stamp p) = true ∧
      (∃ h₁ h₂, certificate_capture.witnesses.event_kind e.kind = ok (toStr (arrival e).kind h₁) ∧
        certificate_capture.packet_kind_name p.kind = ok (toStr (data stamp p).kind h₂)) := by
  rw [(active_iff i g c out run).1] at active
  obtain ⟨tag, time, _, _, _, _, packet⟩ := scheduled i g c out run active
  let e := timer i.node out.generator.next_emission seq
  have later : i.trigger.key.time_ns.val < e.key.time_ns.val := by
    change _ < out.generator.next_emission.departure_time_ns.val
    rw [time, deadline]
    omega
  obtain ⟨after, added, appended⟩ := child_after i.trigger e children later room
  refine ⟨_, after, packet, rfl, rfl, rfl, rfl, added, appended, ?_,
    labels _ _ stamp rfl rfl⟩
  simp [tick, sender, arrival, data, timer, successor, Sender.active, status, tag,
    Source.packet, source, show (0#u16).val = 0 from rfl]

end ConstantProof
