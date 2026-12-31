import Proof.Bbr.Joined

/-!
# Who supplies `Whole.Ack`

The theorems about an ACK have the premise that its Acknowledgment Number and its blocks are boundaries of packets. The receiver of the
same flow supplies it: it starts with nothing, and each packet that arrives runs from one boundary to another. The edges of its ranges are
always edges of what has arrived.
-/

namespace BbrProof

open SackSpec (Receiver touches joined Range)

variable {m t : ℕ}

/-- The frontier and the held blocks of a receiver are boundaries of packets. -/
structure Received (m t : ℕ) (r : Receiver) : Prop where
  frontier : Edge m t r.frontier
  held : ∀ b ∈ r.held, Edge m t b.1 ∧ Edge m t b.2

theorem Received.initial : Received m t Receiver.initial := ⟨.inl ⟨0, rfl⟩, by simp [Receiver.initial]⟩

/-- **Packet `k` arrives.** -/
theorem Received.receive {r : Receiver} (h : Received m t r) (k : ℕ) : Received m t (r.receive (k * m) (min (k * m + m) t)) := by
  have left : Edge m t (k * m) := .inl ⟨k, Nat.mul_comm k m⟩
  have right : Edge m t (min (k * m + m) t) := Edge.stop
  generalize k * m = start at left right
  generalize min (start + m) t = stop at right
  have both : Edge m t (joined start stop r.held).1 ∧ Edge m t (joined start stop r.held).2 := by
    unfold joined
    have all : ∀ b ∈ r.held.filter (touches start stop), Edge m t b.1 ∧ Edge m t b.2 := fun b mem => h.held b (List.mem_filter.mp mem).1
    have both : Edge m t (start, stop).1 ∧ Edge m t (start, stop).2 := ⟨left, right⟩
    generalize (start, stop) = j at both
    generalize r.held.filter (touches start stop) = rs at all
    induction rs generalizing j with
    | nil => exact both
    | cons b rs ih =>
      have one := all b List.mem_cons_self
      refine ih _ ⟨?_, ?_⟩ fun c mem => all c (List.mem_cons_of_mem _ mem)
      · rcases min_choice j.1 b.1 with e | e <;> dsimp only <;> rw [e]
        exacts [both.1, one.1]
      · rcases max_choice j.2 b.2 with e | e <;> dsimp only <;> rw [e]
        exacts [both.2, one.2]
  unfold Receiver.receive
  dsimp only
  split_ifs
  · exact h
  · exact ⟨both.2, fun b mem => h.held b (List.mem_filter.mp mem).1⟩
  · refine ⟨h.frontier, fun b mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact both
    · exact h.held b (List.mem_filter.mp mem).1

/-- **Each ACK of the receiver satisfies the premise.** -/
theorem Received.ack {r : Receiver} {s : BbrSpec.Sender} (h : Received s.smss s.tcp.total r) (base sent : ℕ) (ce : Bool) :
    Whole.Ack s (r.reply base sent ce) :=
  ⟨h.frontier, fun b mem => h.held b (List.mem_of_mem_take mem)⟩

end BbrProof
