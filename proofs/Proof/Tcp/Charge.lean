import Proof.Tcp.Move

/-! The extra packet charged to a window split and the retry are separate.
If a timer is still due at this instant, no retry or installation took
place. This is the case needed for a duplicate just before an expiry. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std RustTime TcpHost Host

set_option maxHeartbeats 950000

structure Charge (now : ℕ) (tag : Cause) (p q : Point) (sent installed : ℕ) : Prop where
  openingOnce : p.held.toNat = q.held.toNat + opening tag
  held : q.held → installed = 0
  closed : p.closed → q.closed ∧ sent = 0 ∧ installed = 0
  attempts : sent + q.remaining ≤ p.remaining + 2
  timer : installed ≤ 1
  expires : tag = .timeout →
    due p now ∧ ¬due q now ∧ sent + q.remaining ≤ p.remaining + 1
  same : due q now →
    due p now ∧ installed = 0 ∧ sent + q.remaining ≤ p.remaining + 1

theorem kept {s t : Sender} {a : Action} {now : U64} {h : AckHeader} {held : Bool}
    (p : ActionResult s t a now.val (onAck s h now)) (d : due (point t held) now.val) :
    due (point s held) now.val ∧ a.retry = none := by
  obtain ⟨off, old⟩ := d
  have ne : t.active_timer ≠ none := by
    intro none
    simp [point,none] at old
  obtain ⟨eq, no⟩ := retry_cancels p ne
  exact ⟨⟨off, by simpa only [point, eq] using old⟩, no⟩

theorem due_after {s : Sender} {time : ℕ} {enable held : Bool} (positive : 0 < s.rto_ns.val)
    (d : due (finish time s enable held) time) :
    due (point s held) time ∧ wants s enable held = false := by
  obtain ⟨off, eq⟩ := d
  simp only [finish] at eq
  split at eq
  · simp only [Option.some.injEq] at eq
    omega
  · exact ⟨⟨off,eq⟩, Bool.eq_false_iff.mpr (by assumption)⟩

theorem at_most_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem ack_charge (s t : Sender) (a : Action) (now : U64) (h : AckHeader)
    (held : Bool) (r : Request) (v : Valid s)
    (p : ActionResult s t a now.val (onAck s h now))
    (plan : request a held = some r) (positive : 0 < t.rto_ns.val) :
    Charge now.val .ack (point s held) (finish now.val t r.fill held)
      (packets t r.fill r.retry) (wants t r.fill held).toNat := by
  have cost := window_cost t p.state r.fill held now.val
  rw [charge_unchanged p.frame] at cost
  have retry : r.retry = a.retry := by
    unfold request at plan
    split at plan
    · cases plan; rfl
    · contradiction
  refine ⟨rfl, ?_, ?_, ?_, at_most_one _, by simp, ?_⟩
  · intro held'
    change held = true at held'
    simp [wants, held']
  · intro closed
    have off := (no_ack_at_end v p (of_decide_eq_true closed) held).2
    rw [off] at plan
    contradiction
  · change packets t r.fill r.retry + _ ≤ remaining s + 2
    have n : r.retry.toList.length ≤ 1 := by cases r.retry <;> simp
    unfold packets
    omega
  · intro d
    obtain ⟨prior, none⟩ := due_after positive d
    obtain ⟨same, no⟩ := kept p prior
    refine ⟨same, by rw [none]; rfl, ?_⟩
    rw [packets, retry, no, Option.toList_none, List.length_nil, Nat.zero_add]
    exact cost

theorem charge {now : ℕ} {tag : Cause} {p q : Point} {sent installed : ℕ}
    (move : Move now tag p q sent installed) : Charge now tag p q sent installed := by
  cases move with
  | ack s t a time h held r v p plan pos => exact ack_charge s t a time h held r v p plan pos
  | quiet s t a time h held v p _ =>
    have same : (point t held).remaining = (point s held).remaining := charge_unchanged p.frame
    refine ⟨rfl, fun _ => rfl, ?_, by omega, by decide, by simp, fun d => ⟨(kept p d).1,rfl,by omega⟩⟩
    intro closed
    have eq := (no_ack_at_end v p (of_decide_eq_true closed) held).1
    rw [eq]
    exact ⟨closed,rfl,rfl⟩
  | start s time first v old positive =>
    have cost := window_cost s v true false now
    refine ⟨rfl, by simp [finish], by simp [initial], ?_, at_most_one _, by simp, ?_⟩
    · change _ ≤ first + remaining s + 2
      omega
    · intro d
      have prior := (due_after positive d).1
      simp [due, point, old] at prior
  | loss s time rto v live hit positive =>
    have off : ¬due (afterLoss s now rto) now := by simp [due, afterLoss]; omega
    have openFlow := live.trans_le v.sent
    exact ⟨rfl, by simp [afterLoss], by simp [point,openFlow.not_ge],
      by change 1 + remaining s ≤ remaining s + 2; omega, by decide,
      fun _ => ⟨hit,off,by change 1 + remaining s ≤ remaining s + 1; omega⟩,
      fun d => False.elim (off d)⟩

end TcpProof.Runtime
