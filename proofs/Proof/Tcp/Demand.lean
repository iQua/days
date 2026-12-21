import Proof.Tcp.ImportValid

/-! Resource demand *before* checked additions. A point remembers the
nominal segments left, the single timer deadline, whether the first send
is still held, and whether all bytes have been acknowledged. Projection
of a successful batch realizes the same demand and generation change. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std RustTime TcpHost Host

set_option maxHeartbeats 850000

def remaining (s : Sender) : ℕ := nominal (left s) s.mss_bytes.val

structure Point where
  remaining : ℕ
  deadline : Option ℕ
  held : Bool
  closed : Bool

def due (p : Point) (time : ℕ) : Prop := p.held = false ∧ p.deadline = some time

def point (s : Sender) (held : Bool) : Point :=
  ⟨remaining s, s.active_timer.map (fun tm => tm.deadline_ns.val), held,
    decide (s.total_bytes.val ≤ s.highest_ack.val)⟩

def wants (s : Sender) (fill held : Bool) : Bool :=
  !held && s.active_timer.isNone &&
    decide (s.highest_ack.val < s.next_sequence.val + (chosen fill s).sum)

theorem wants_iff (s : Sender) (fill held : Bool) :
    wants s fill held = true ↔ Needs s fill held := by
  simp [wants, Needs, and_assoc]

def finish (time : ℕ) (s : Sender) (fill held : Bool) : Point :=
  ⟨nominal (left s - (chosen fill s).sum) s.mss_bytes.val,
    if wants s fill held then some (time + s.rto_ns.val) else (point s held).deadline,
    held, (point s held).closed⟩

def packets (s : Sender) (fill : Bool) (retry : Option U64) : ℕ :=
  retry.toList.length + (chosen fill s).length

theorem selected_cost (s : Sender) (r : Retry) (fill : Bool) :
    attempts s r fill = packets s fill (r.map Prod.fst) := by
  cases r <;> rfl

theorem window_cost (s : Sender) (v : Valid s) (fill : Bool) (held : Bool) (time : ℕ) :
    (chosen fill s).length + (finish time s fill held).remaining ≤ remaining s + 1 :=
  (chosen_fits s v fill).cost

theorem reserve_cost {s t : Sender} (v : Valid s) (lt : s.next_sequence.val < s.total_bytes.val)
    (total : t.total_bytes = s.total_bytes) (mss : t.mss_bytes = s.mss_bytes)
    (seq : t.next_sequence.val = s.next_sequence.val + min s.mss_bytes.val (left s)) :
    remaining s = 1 + remaining t := by
  have pos : 0 < left s := Nat.sub_pos_of_lt lt
  have r : left t = left s - min s.mss_bytes.val (left s) := by
    unfold left at *
    rw [total, seq, Nat.sub_sub]
  rw [remaining, remaining, mss, r, Window.nominal_packet v.mss pos]

theorem batch_point {x : Source} {s t : Sender} {c a c' a' : U64} {ps : Packets}
    {r : Retry} {fill held : Bool} {tm : Option Host.Timer}
    (b : BatchResult x s c a r fill t c' a' ps) (installed : tm.map clock = install x t held) :
    point (armed t tm) held = finish x.now.val s fill held ∧
    (armed t tm).timer_generation.val = s.timer_generation.val + (wants s fill held).toNat ∧
    ps.val.length = packets s fill (r.map Prod.fst) := by
  have m : t.mss_bytes = s.mss_bytes := by rw [b.frame]; rfl
  have total : t.total_bytes = s.total_bytes := by rw [b.frame]; rfl
  have high : t.highest_ack = s.highest_ack := by rw [b.frame]; rfl
  have old : t.active_timer = s.active_timer := by rw [b.frame]; rfl
  have rto : t.rto_ns = s.rto_ns := by rw [b.frame]; rfl
  have gen : t.timer_generation = s.timer_generation := by rw [b.frame]; rfl
  have bytes : left t = left s - (chosen fill s).sum := by
    simp only [left, total, b.seq, Nat.sub_sub]
  refine ⟨?_, ?_, (batch_count b).trans (selected_cost _ _ _)⟩
  all_goals
    have need' : (install x t held).isSome = wants s fill held := by
      apply Bool.eq_iff_iff.mpr
      rw [installs_iff, need b, wants_iff]
    rw [← installed, Option.isSome_map] at need'
    cases tm with
    | none =>
      simp only [point, finish, armed, remaining, bytes, total, high, m, old, gen, ← need',
        Option.isSome, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
    | some timer =>
      have act := (need b (reserved := held)).mpr ((wants_iff _ _ _).mp need'.symm)
      rw [install_eq x t held act] at installed
      simp only [clock, Option.map_some, Option.some.injEq, TcpHost.Timer.mk.injEq] at installed
      obtain ⟨_,_,deadline,generation,_⟩ := installed
      simp only [point, finish, armed, remaining, left, b.seq, total, high, m, gen, ← need',
        Option.isSome, Option.map_some, ↓reduceIte, deadline, generation, rto, Nat.sub_sub,
        Bool.toNat_true]

end TcpProof.Runtime
