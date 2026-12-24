import Proof.Tcp.Demand

/-! Local resource transitions. The indexes are the attempted packets and
requested installations, including a possible next operation for which the
caller still needs to show space. Ignored events need no resources. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std RustTime TcpHost Host

set_option maxHeartbeats 900000

inductive Cause
  | start
  | ack
  | timeout
deriving DecidableEq

def opening : Cause → ℕ
  | .start => 1
  | _ => 0

def feedbackCount : Cause → ℕ
  | .ack => 1
  | _ => 0

def initial (s : Sender) (first : ℕ) : Point :=
  ⟨first + remaining s, none, true, false⟩

def afterLoss (s : Sender) (time rto : ℕ) : Point :=
  ⟨remaining s, some (time + rto), false, false⟩

/-- The actual ACK action determines retry, fill and cancellation. A
scheduled send prepends one reserved packet. A stage starts without it.
Only a matching expiry contributes work and its lone packet is a retry. -/
inductive Move : ℕ → Cause → Point → Point → ℕ → ℕ → Prop
  | start (s : Sender) (time first : ℕ) (v : Valid s) (noTimer : s.active_timer = none)
      (positive : 0 < s.rto_ns.val) :
      Move time .start (initial s first) (finish time s true false)
        (first + (chosen true s).length) (wants s true false).toNat
  | ack (s t : Sender) (a : Action) (time : U64) (h : AckHeader) (held : Bool) (r : Request)
      (v : Valid s) (p : ActionResult s t a time.val (onAck s h time))
      (plan : request a held = some r) (positive : 0 < t.rto_ns.val) :
      Move time.val .ack (point s held) (finish time.val t r.fill held)
        (packets t r.fill r.retry) (wants t r.fill held).toNat
  | quiet (s t : Sender) (a : Action) (time : U64) (h : AckHeader) (held : Bool)
      (v : Valid s) (p : ActionResult s t a time.val (onAck s h time))
      (nonePlanned : request a held = none) :
      Move time.val .ack (point s held) (point t held) 0 0
  | loss (s : Sender) (time rto : ℕ) (v : Valid s)
      (live : s.highest_ack.val < s.next_sequence.val) (hit : due (point s false) time)
      (positive : 0 < rto) :
      Move time .timeout (point s false) (afterLoss s time rto) 1 1

theorem before_reserved {s t : Sender} (v : Valid s) (lt : s.next_sequence.val < s.total_bytes.val)
    (timer : s.active_timer = none)
    (total : t.total_bytes = s.total_bytes) (mss : t.mss_bytes = s.mss_bytes)
    (seq : t.next_sequence.val = s.next_sequence.val + min s.mss_bytes.val (left s)) :
    point s true = initial t 1 := by
  have ne : ¬s.total_bytes.val ≤ s.highest_ack.val := by have := v.ack; omega
  simp only [point, initial, reserve_cost v lt total mss seq, timer, Option.map_none, ne, decide_false]

theorem before_release {s : Sender} (timer : s.active_timer = none)
    (openFlow : s.highest_ack.val < s.total_bytes.val) : point s true = initial s 0 := by
  simp [point, initial, timer, openFlow.not_ge]

theorem loss_intent (s : Sender) (time : ℕ) (c : Controller) (rto : U64)
    (v : Valid s) (live : s.highest_ack.val < s.next_sequence.val) :
    finish time (expired s c rto) false false = afterLoss s time rto.val ∧
    wants (expired s c rto) false false = true ∧
    packets (expired s c rto) false (some s.highest_ack) = 1 := by
  have openFlow := live.trans_le v.sent
  simp [finish, expired, chosen, wants, live, point, openFlow.not_ge, afterLoss, packets, remaining, left]

theorem no_ack_at_end {s t : Sender} {a : Action} {time : U64} {h : AckHeader}
    (v : Valid s) (p : ActionResult s t a time.val (onAck s h time))
    (closed : s.total_bytes.val ≤ s.highest_ack.val) (held : Bool) :
    t = s ∧ request a held = none := by
  have ack := v.ack
  have sent := v.sent
  have off : onAck s h time = none := by
    simp only [onAck, TcpHost.feedback]
    split_ifs <;> first | rfl | omega
  have d := p.detail
  have row := p.row
  rw [off] at d row
  rw [Option.map_eq_none_iff] at row
  exact ⟨d, by simp [request,row]⟩

theorem charge_unchanged {s t : Sender} (f : Frame s t) : remaining t = remaining s := by
  simp only [remaining, left, f.mss, f.next, f.total]

theorem retry_cancels {s t : Sender} {a : Action} {time : U64} {h : AckHeader}
    (p : ActionResult s t a time.val (onAck s h time)) (live : t.active_timer ≠ none) :
    t.active_timer = s.active_timer ∧ a.retry = none := by
  have cancel := p.timer
  have r := p.retry
  suffices (response s time.val (onAck s h time)).cancel = false by
    refine ⟨by simpa [this] using cancel, ?_⟩
    have no := this
    unfold onAck TcpHost.feedback at no r
    dsimp only at no r
    split_ifs at no r <;> simp only [response, update, reaction, respond, again] at no r
    · contradiction
    · simpa [no] using r
    · simpa using r
  split at cancel
  · contradiction
  exact Bool.eq_false_iff.mpr (by assumption)

end TcpProof.Runtime
