import Proof.Tcp.Bound

/-! Close the loop with the values returned by both checked operations
in V. Retain the caller's early return of zero on a finished stream. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std Result RustTime Admit Host

set_option maxHeartbeats 850000

def attemptAnswer (s : Sender) (e : Emit) (r : Option U64) :=
  if done e.status ∨ s.total_bytes.val ≤ s.highest_ack.val then some 0#u64 else r

theorem checked {T : Type} (get : core.ops.function.FnOnce T event.FlowId Acks)
    (arg : T) (g : Gen) (s : Sender) (a : Acks) (stop : U64) (f : Option U64)
    (imp : List Arrival) (held : Bool) (q : Point) (n k : ℕ)
    (entry : Entry g s held a) (v : Valid s)
    (read : get.call_once arg g.flow = ok a) (counts_eq : counts a = index stop.val imp)
    (order : ordered imp) (within : Within stop f)
    (run : Run stop g.next_emission imp (point s held) f q n k) :
    ∃ triggers cap left answer, validate.tcp.triggers get stop f g arg = ok triggers ∧
      validate.tcp.capacity s g.next_emission stop triggers = ok cap ∧
      validate.tcp.remaining s.total_bytes s.next_sequence s.mss_bytes = ok left ∧
      validate.tcp.attempt_bound left triggers = ok answer ∧
      (cap = .Ok () → s.timer_generation.val + k ≤ word) ∧
      (∀ b ∈ attemptAnswer s g.next_emission answer, n ≤ b.val) := by
  have valid := (index_valid stop.val imp).1
  rw [← counts_eq] at valid
  obtain ⟨trig, cap, m, ans, call, time, okCap, rem, tx, val⟩ :=
    limits get arg stop f g a read within valid.1 s s.mss_bytes v.sent v.mss
  obtain ⟨send,arm⟩ := runtime_bound entry counts_eq order within run
  refine ⟨_,_,_,_,call,time,rem,tx,
    fun yes => (Nat.add_le_add_left arm _).trans (okCap.mp yes),?_⟩
  intro b mem
  unfold attemptAnswer at mem
  unfold attemptLimit at send
  split at mem
  · rename_i off
    rw [ite_eq_left off] at send
    exact send.trans (Nat.zero_le _)
  · rename_i on
    rw [ite_eq_right on] at send
    change ans = some b at mem
    rw [mem, Option.map_some] at val
    unfold bounded at val
    split at val
    · exact send.trans (le_of_eq (Option.some.inj val).symm)
    · cases val

/-- The current batch still fits when the accepted prefix includes its
demand. In particular, asking to arm implies a strict generation gap. -/
theorem generation_room {s t : Sender} {used : ℕ} {fill held : Bool}
    (gen : t.timer_generation.val = s.timer_generation.val + used)
    (covered : s.timer_generation.val + (used + (wants t fill held).toNat) ≤ word)
    (need : Needs t fill held) : t.timer_generation.val < word := by
  rw [(wants_iff _ _ _).mpr need, Bool.toNat_true] at covered
  omega

theorem attempt_room {initial current used batch limit : ℕ}
    (before : current ≤ initial + used) (reserved : initial + limit ≤ word)
    (covered : used + batch ≤ limit) : current + batch ≤ word := by omega

end TcpProof.Runtime
