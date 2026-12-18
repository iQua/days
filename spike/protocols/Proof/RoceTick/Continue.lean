import Proof.RoceTick.Start

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- A passive tick alone can neither carry an echo nor acknowledge new
    bytes. Only an enabled, incomplete flow at a due instant needs a row. -/
def Quiet (w : SenderRow) (ctrl : Option Dcqcn.State) : Prop :=
  w.config.congestionControl = .none ∨ w.config.totalBytes ≤ w.before.sndUna ∨
    ∀ d, ctrl = some d → w.key.timeNs + w.key.phase ≤ min (Dcqcn.increaseDue d) (Dcqcn.decreaseDue d)

theorem quiet_iff (w : SenderRow) (rate stopNs : Nat) (h : Local w rate stopNs)
    (ctrl : Option Dcqcn.State) (known : Option Nat) (low : Nat) (high : Option Nat)
    (v : Option Nat × Option Dcqcn.State) :
    checkControllerJoin w none ctrl known low high = .ok v ↔ Quiet w ctrl ∧ v = (known, ctrl) := by
  have pure_ok {α : Type} (x y : α) : pure x = (Except.ok y : Except String α) ↔ y = x := by
    change Except.ok x = (Except.ok y : Except String α) ↔ y = x
    simp [eq_comm]
  have req (b : Bool) (msg : String) : (∃ x, requireAt "sender" w.srcLine b msg = .ok x) ↔ b := by
    cases b <;> simp [requireAt, pure_ok]
  cases mode : w.config.congestionControl <;> cases ctrl <;>
    simp [Quiet, checkControllerJoin, mode, h.tag, passive_row h, require_at_iff, req, pure_ok]

/-- Observable flow and stream conditions. They do not presume the result
    of any controller join, shape check, or sender checker call. -/
structure Follows (p : SenderTrack) (f : FlowTrack) (w : SenderRow) (rate : Nat) : Prop where
  prior : continuity p w f
  pending : w.before.rtoDeadlineNs.all (w.key.timeNs ≤ ·)
  quiet : Quiet w f.controller
  rate_known : available w f rate f.rateBps
  due : w.controllerDueNs = dueTime f.controller
  initial : f.controller = none → rate = w.config.initialRateBps
  headroom : w.key.timeNs + w.config.rtoNs ≤ maxU64
  payload : payloadOrder p w

theorem quiet_context {p : SenderTrack} {f : FlowTrack} {w : SenderRow} {rate stopNs : Nat}
    (h : Local w rate stopNs) (a : Follows p f w rate) :
    Context p w none f rate f.controller :=
  ⟨a.prior, a.pending,
    ⟨_, (quiet_iff _ _ _ h _ _ _ _ _).mpr ⟨a.quiet, rfl⟩, a.rate_known⟩,
    a.due, a.initial, a.headroom, a.payload⟩

/-- Every succeeding tick without a controller row, including a fixed-rate
    flow for its entire lifetime. No controller-join hypothesis. -/
theorem continuing_tick (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (old : dcqcn.DcqcnController) (key : event.EventKey) (dataClass : U8)
    (paused : Bool) (ready : Ready i g r key) (o : Output)
    (run : tick i g r paused = ok (.Ok o)) :
    ∃ rec, record i g r old key dataClass o = ok (.Roce (.Sender rec)) ∧
      ∀ line,
        let w := senderRow rec line
        Logged i g r key dataClass o line w ∧
        ∀ p f, Follows p f w r.controller.current_rate_bps.val →
          ∃ q, checkSenderItem (some i.stop.val) p w none = .ok q ∧
            Saved p w f r.controller.current_rate_bps.val f.controller q := by
  obtain ⟨_, rec, actual, rows⟩ := tick_record i g r old key dataClass paused ready o run
  refine ⟨rec, actual, fun line => ⟨rows line, ?_⟩⟩
  intro p f a
  exact (rows line).update p none f _ (quiet_context (rows line).checked a)

end RoceTickProof
