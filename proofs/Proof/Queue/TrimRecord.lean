import Proof.Queue.Record

/-! The two uses of the trim disposition. The switch counts the admitted
header once. A receiver records the header without counting a delivery.
The original packet remains visible when the trace contains both copies. -/

namespace QueueRecord

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

variable {T B : Type} {ops : scalar.record.Sink T} {view : T → Records B}
  {sched : Moment → Records B → Status}

def Records.header {B : Type} (r : Records B) (p : PacketDescriptor) (k : EventKey) : Records B :=
  if r.full then (r.observe p).arrived p k .Trimmed else r

/-- The header at the receiver has no effect on any packet or byte total. -/
theorem header_refines (lib : SinkOps ops view sched) (t : T) (n : NodeId)
    (p : PacketDescriptor) (k : EventKey) (valid : (view t).full → Compatible (view t) p) :
    ∃ u, scalar.record.arrival ops t n p k .Trimmed = ok (.Ok (), u) ∧
      view u = (view t).header p k ∧ (view u).totals = (view t).totals := by
  cases mode : (view t).full with
  | false =>
    obtain ⟨back, tot, saved⟩ := lib.totals t
    refine ⟨back (view t).totals, ?_, ?_, ?_⟩
    · simp [scalar.record.arrival, lib.full, mode, tot]
    · rw [saved, Records.header, ite_eq_right (by simp [mode])]
    · rw [saved]
  | true =>
    obtain ⟨s, obs, shown⟩ := observe_spec lib t p (valid mode)
    obtain ⟨back, tot, saved⟩ := lib.totals s
    obtain ⟨u, row, result⟩ := arrived_spec lib (back (view s).totals) n p k .Trimmed
    have exactRow : view u = (view t).header p k := by
      simpa [saved, shown, Records.header, mode] using result
    refine ⟨u, ?_, exactRow, ?_⟩
    · simp [scalar.record.arrival, lib.full, mode, obs, tot, row, core.result.Result.Insts.CoreOpsTry.branch]
    · rw [exactRow]
      simp [Records.header, mode, Records.arrived, Records.observe]

/-- A switch that cut a packet charges the header length, logs the *original*
descriptor under full observation and reports the actual scheduler status. -/
theorem trimmed_refines (lib : SinkOps ops view sched) (t : T) (n : NodeId)
    (p : PacketDescriptor) (k : EventKey) (size : U64)
    (valid : (view t).full → Compatible (view t) p) :
    match (totalsOf (view t).totals).receive .admitted size.val with
    | none => ∃ out, scalar.record.trimmed ops t n p k size = ok (.Err (.CounterOverflow n), out)
    | some c => ∃ s out st, totalsOf s = c ∧
        scalar.record.trimmed ops t n p k size = ok (st, out) ∧
        let r := { (view t).header p k with totals := s }
        if (view t).full then
          st = sched (.enqueue n k p) r ∧ view out = r.schedule st (.enqueue n k p)
        else st = .Ok () ∧ view out = r := by
  obtain ⟨back, tot, saved⟩ := lib.totals t
  have hc := count_spec (view t).totals.admitted_packets (view t).totals.admitted_bytes size n
  rcases h : QueueSpec.count ((view t).totals.admitted_packets.val,
      (view t).totals.admitted_bytes.val) size.val with _ | c
  · rw [h] at hc
    obtain ⟨a, b, call⟩ := hc
    rw [receive_none _ .admitted _ h]
    exact ⟨back { (view t).totals with admitted_packets := a, admitted_bytes := b }, by
      simp [scalar.record.trimmed, tot, call, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  · rw [h] at hc
    obtain ⟨a, b, rfl, call⟩ := hc
    rw [receive_some _ .admitted _ _ _ h]
    let s := upd (view t).totals a b .admitted
    have held : (view (back s)).full → Compatible (view (back s)) p := by
      rw [saved]; exact valid
    obtain ⟨u, arrive, seen, _⟩ := header_refines lib (back s) n p k held
    rw [saved] at seen
    have mode : (view u).full = (view t).full := by
      rw [seen]; unfold Records.header; split <;> rfl
    have result : view u = { (view t).header p k with totals := s } := by
      rw [seen]; unfold Records.header; split <;> rfl
    dsimp only [s, upd] at arrive
    cases hf : (view t).full
    · refine ⟨s, u, .Ok (), rfl, ?_, ?_⟩
      · simp [scalar.record.trimmed, tot, call, arrive, lib.full, mode, hf,
          core.result.Result.Insts.CoreOpsTry.branch]
      · simpa using result
    · obtain ⟨out, row, write⟩ := lib.enqueued u n k p
      refine ⟨s, out, sched (.enqueue n k p) (view u), rfl, ?_, ?_⟩
      · simp only [scalar.record.trimmed, tot, call, arrive, lib.full, mode, hf,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok, ite_true, row]
        cases sched (.enqueue n k p) (view u) <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp [write, result]

/-- The switch charges exactly the size in the updated packet store and
hands the unmodified incoming packet to full observation. -/
theorem record_cut (s : TransitionState) (node : NodeId) (e : Event) (p x : PacketDescriptor)
    (a : pfc.egress.Admission) (cut : a.choice = some .Trim)
    (stored : s.packet p.id = ok (.Ok x)) :
    scalar.switch.TransitionState.record_admission true s node e p a =
      scalar.record.trimmed TransitionState.Insts.Days_executorScalarRecordSink s node p e.key x.size_bytes := by
  simp [scalar.switch.TransitionState.record_admission, cut, stored, core.result.Result.Insts.CoreOpsTry.branch]

end QueueRecord
