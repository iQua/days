import Proof.Roce.Transport

/-! Arrival counting precedes the snapshot, including on a stale reply.
A NACK at the frontier is a live replay request. An old copy's ACK
can advance the cursor beyond a rewind. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def note (g : FlowGeneratorState) (n : U64) :=
  {g with feedback := {g.feedback with arrivals := n}}

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem note_refines (g : FlowGeneratorState) (node : NodeId) :
    if g.feedback.arrivals.val < maxU64 then
      ∃ n, qp.note_feedback g node = ok (.Ok (), note g n) ∧ n.val = g.feedback.arrivals.val + 1
    else qp.note_feedback g node = ok (.Err (.CounterOverflow node), g) := by
  have h := increment g.feedback.arrivals
  split at h
  · rename_i room
    obtain ⟨n, hn, vn⟩ := h
    rw [ite_eq_left room]
    exact ⟨n, by simp [qp.note_feedback, hn, note], vn⟩
  · rename_i bad
    simp [qp.note_feedback, bad, h]

theorem fresh_test (s : SenderState) (ack : Nat) (nack : Bool) :
    RoceSpec.fresh s.sndUna ack nack = true ↔ freshAck s ack nack := by
  cases nack <;> simp [RoceSpec.fresh, freshAck]
  omega

theorem choose_ack {α : Type} (una ack : U64) (nack : Bool) (advance stale : α) :
    (if ack > una then advance else
      if nack then if ack = una then advance else stale else stale) =
    (if RoceSpec.fresh una.val ack.val nack then advance else stale) := by
  cases nack <;> simp [RoceSpec.fresh, UScalar.eq_equiv]
  split_ifs <;> first | rfl | omega

def ackCursor (r : RoceGenerator) (ack : U64) (nack : Bool) : RoceGenerator :=
  let una := core.cmp.impls.OrdU64.max r.snd_una ack
  let pos := if nack then una else core.cmp.impls.OrdU64.max r.next_psn una
  {r with snd_una := una, next_psn := pos}

theorem cursor_una (r : RoceGenerator) (ack : U64) (nack : Bool) :
    (ackCursor r ack nack).snd_una.val = max r.snd_una.val ack.val :=
  core.cmp.impls.OrdU64.max_val _ _

theorem cursor_position (r : RoceGenerator) (ack : U64) (nack : Bool) :
    (ackCursor r ack nack).next_psn.val =
      if nack then max r.snd_una.val ack.val
      else max r.next_psn.val (max r.snd_una.val ack.val) := by
  cases nack <;> simp [ackCursor, core.cmp.impls.OrdU64.max_val]

abbrev AckReturn := core.result.Result qp.Timers ExecutionError ×
  FlowGeneratorState × RoceGenerator

def noTimers : qp.Timers := ⟨none, none, none⟩

def oldTimer (g : FlowGeneratorState) (r : RoceGenerator) : Option U64 :=
  if r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val then some r.rto_deadline_ns else none

def resumeAck (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (old new : Option U64) : Result AckReturn := do
  if r.pacer_armed then ok (.Ok ⟨old, new, none⟩, g, r)
  else if r.next_psn < r.pacer.total_bytes then
    if r.snd_una < r.pacer.total_bytes then
      let (res, j, a) ← restart_roce_pacer g r now stop true
      let cf ← core.result.Result.Insts.CoreOpsTry.branch res
      match cf with
      | .Continue t => ok (.Ok ⟨old, new, t⟩, j, a)
      | .Break rem =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          qp.Timers (core.convert.FromSame ExecutionError) rem
        ok (err, j, a)
    else ok (.Ok ⟨old, new, none⟩, g, {r with window_parked := false})
  else ok (.Ok ⟨old, new, none⟩, g, {r with window_parked := false})

def setTimer (r : RoceGenerator) (d : U64) := {r with rto_deadline_ns := d}

def renew (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (ack : U64) (nack : Bool) (now stop : U64) : Result AckReturn := do
  let a := ackCursor r ack nack
  if r.rto_ns != 0#u64 then
    let old ← if r.snd_una < g.bytes_emitted then ok (some r.rto_deadline_ns) else ok none
    if a.snd_una < g.bytes_emitted then
      let endTime ← lift (U64.checked_add now r.rto_ns)
      let x ← core.option.Option.ok_or endTime (ExecutionError.GeneratorTimeOverflow p.flow)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch x
      match cf with
      | .Continue t => resumeAck g (setTimer a t) now stop old (some t)
      | .Break rem =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          qp.Timers (core.convert.FromSame ExecutionError) rem
        ok (err, g, a)
    else resumeAck g (setTimer a 0#u64) now stop old none
  else resumeAck g a now stop none none

theorem acknowledge_cases (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (ack : U64) (nack : Bool) (now stop : U64) :
    qp.acknowledge g r p ack nack now stop =
      if g.bytes_emitted.val < ack.val then
        ok (.Err (.InconsistentRocePacket p.flow p.id), g, r)
      else if RoceSpec.fresh r.snd_una.val ack.val nack then renew g r p ack nack now stop
      else ok (.Ok noTimers, g, r) := by
  unfold qp.acknowledge
  rw [choose_ack]
  by_cases wrong : g.bytes_emitted.val < ack.val
  · rw [ite_eq_left (show ack > g.bytes_emitted from wrong), ite_eq_left wrong]
  rw [ite_eq_right (show ¬ack > g.bytes_emitted from wrong), ite_eq_right wrong]
  split
  · cases nack <;> simp only [renew, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true] <;> rfl
  · rfl

end RoceProof
