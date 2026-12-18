import Proof.RoceTick.Floor

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

structure Logged (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (key : event.EventKey)
    (dataClass : U8) (o : Output) (line : Nat) (w : SenderRow) : Prop where
  fields : w = row i g r key dataClass o line
  checked : Local w r.controller.current_rate_bps.val i.stop.val
  floor : r.window_parked = false → restartFloor w = storedFloor o.landing
  update : ∀ p d f ctrl, Context p w d f r.controller.current_rate_bps.val ctrl →
    ∃ q, checkSenderItem (some i.stop.val) p w d = .ok q ∧
      Saved p w f r.controller.current_rate_bps.val ctrl q

/-- A successful word-level tick gives the actual extracted record and a
    LeanGuard tracker update under the independently supplied stream conditions. -/
theorem tick_record (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (old : dcqcn.DcqcnController) (key : event.EventKey) (dataClass : U8)
    (paused : Bool) (ready : Ready i g r key) (o : Output)
    (run : tick i g r paused = ok (.Ok o)) :
    Faithful i g r paused o ∧
    ∃ rec, record i g r old key dataClass o = ok (.Roce (.Sender rec)) ∧
      ∀ line, Logged i g r key dataClass o line (senderRow rec line) := by
  cases tick_refines i g r paused (domain_valid _ _ ready.config ready.state) with
  | error err hc he => simp [run] at he
  | success a hc he h =>
    simp [run] at he
    subst a
    obtain ⟨rec, hr, proj⟩ := record_refines i g r old key dataClass paused o h
    refine ⟨h, rec, hr, ?_⟩
    intro line
    rw [proj]
    have localStep := record_local i g r key dataClass paused o line ready h hc
    refine ⟨rfl, localStep, record_floor _ _ _ _ _ _ _ _ ready h, ?_⟩
    intro p d f ctrl ctx
    refine check_tick p _ d f _ _ ctrl localStep ?_ ctx
    simp only [row, rowKey, ready.clock, ready.next.2]

/-- Exact errors are the alternative to the trace theorem. -/
theorem tick_error_iff (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (paused : Bool) (h : Domain (senderConfig r) (senderState g r))
    (err : scalar.ExecutionError) :
    tick i g r paused = ok (.Err err) ↔ tickCheck i g r (reason g r paused) = some err := by
  unfold reason
  cases tick_refines i g r paused h with
  | success a hc he => simp [hc, he]
  | error e hc he => simp [hc, he]

end RoceTickProof
