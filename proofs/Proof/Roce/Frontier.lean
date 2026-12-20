import Proof.Roce.Renew

/-! Restart on a genuine ACK or NACK. The real caller bypasses the
helper when armed or out of data. This is extensionally the same call
under the admission invariant that an armed pacer has no window floor. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def carryTimers (old new : Option U64) : core.result.Result (Option U64) ExecutionError →
    core.result.Result qp.Timers ExecutionError
  | .Ok tick => .Ok ⟨old, new, tick⟩
  | .Err e => .Err e

theorem resume_ack_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (now stop : U64) (old new : Option U64)
    (coherent : r.pacer_armed = true → r.window_parked = false)
    {res : core.result.Result (Option U64) ExecutionError} {j : FlowGeneratorState}
    {a : RoceGenerator} (run : restart_roce_pacer g r now stop true = ok (res, j, a)) :
    resumeAck g r now stop old new = ok (carryTimers old new res, j, a) := by
  by_cases start : canRestart r
  · obtain ⟨off, pending, live⟩ := start
    cases res <;> simp [resumeAck, off, pending, live, run, carryTimers,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [pacer_idle g r now stop true start] at run
    simp only [ok.injEq, Prod.mk.injEq] at run
    rcases run with ⟨rfl, rfl, rfl⟩
    by_cases armed : r.pacer_armed = true
    · have fixed : {r with window_parked := false} = r := by rw [← coherent armed]
      rw [fixed]
      simp [resumeAck, armed, carryTimers]
    · have off := Bool.eq_false_iff.mpr armed
      by_cases pending : r.next_psn.val < r.pacer.total_bytes.val
      · have done : ¬r.snd_una.val < r.pacer.total_bytes.val := fun h => start ⟨off, pending, h⟩
        simp [resumeAck, off, pending, done, carryTimers]
      · simp [resumeAck, off, pending, carryTimers]

def reaction (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64)
    (nack : Bool) (now stop : U64) : Result PacerReturn :=
  if RoceSpec.fresh r.snd_una.val ack.val nack then
    restart_roce_pacer g (updated g r ack nack now) now stop true
  else ok (.Ok none, g, r)

def removeTime (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64)
    (nack : Bool) : Option U64 :=
  if RoceSpec.fresh r.snd_una.val ack.val nack then oldTimer g r else none

def installTime (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64)
    (nack : Bool) (now : U64) : Option U64 :=
  if RoceSpec.fresh r.snd_una.val ack.val nack then replacement g r ack now else none

def delta (t : qp.Timers) : RoceSpec.Replacement :=
  ⟨t.superseded_ns.map UScalar.val, t.timer_ns.map UScalar.val⟩

def changes (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64) (nack : Bool)
    (now : U64) (tick : Option U64) : qp.Timers :=
  ⟨removeTime g r ack nack, installTime g r ack nack now, tick⟩

def ackFits (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64) (nack : Bool)
    (now : U64) : Prop :=
  freshAck (senderState g r) ack.val nack → deadlineFits g r ack now

theorem changes_refine (g : FlowGeneratorState) (r : RoceGenerator)
    (ack : U64) (nack : Bool) (now : U64) (tick : Option U64)
    (fits : ackFits g r ack nack now) :
    delta (changes g r ack nack now tick) =
      RoceSpec.replace (senderConfig r) (senderState g r) ack.val now.val nack := by
  simp only [delta, changes, removeTime, installTime, RoceSpec.replace,
    show (senderState g r).sndUna = r.snd_una.val from rfl]
  by_cases fresh : freshAck (senderState g r) ack.val nack
  · have hf := (fresh_test (senderState g r) ack.val nack).mpr fresh
    change RoceSpec.fresh r.snd_una.val ack.val nack = true at hf
    simp only [hf, ite_true, old_timer, replacement_time g r ack now (fits fresh)]
    rfl
  · have stale := mt (fresh_test (senderState g r) ack.val nack).mp fresh
    change ¬RoceSpec.fresh r.snd_una.val ack.val nack = true at stale
    simp only [stale, Bool.false_eq_true, ite_false]
    rfl

theorem acknowledge_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (p : PacketDescriptor) (ack : U64) (nack : Bool) (now stop : U64)
    (coherent : r.pacer_armed = true → r.window_parked = false)
    (bound : ack.val ≤ g.bytes_emitted.val) (fits : ackFits g r ack nack now)
    {res : core.result.Result (Option U64) ExecutionError} {j : FlowGeneratorState}
    {a : RoceGenerator} (run : reaction g r ack nack now stop = ok (res, j, a)) :
    qp.acknowledge g r p ack nack now stop =
      ok (carryTimers (removeTime g r ack nack) (installTime g r ack nack now) res, j, a) := by
  rw [acknowledge_cases, ite_eq_right (Nat.not_lt.mpr bound)]
  unfold reaction at run
  unfold removeTime installTime
  split at run
  · rename_i active
    have hf := (fresh_test (senderState g r) ack.val nack).mp active
    simp only [active, ite_true, renew_refines g r p ack nack now stop hf (fits hf)]
    exact resume_ack_refines g (updated g r ack nack now) now stop _ _ coherent run
  · rename_i stale
    simp only [ok.injEq, Prod.mk.injEq] at run
    rcases run with ⟨rfl, rfl, rfl⟩
    simp only [stale]
    rfl

end RoceProof
