import Proof.Tcp.ControllerCheck
import Proof.Tcp.Admission
import Proof.Dispatch.Route
import Proof.Hpcc.Arith
import Proof.Sack.Steps

/-! # What `validate::sack` says about the rows of an image

* `ranges`: the check of a ring returned `true`, so its ranges are separate and ascending.
* `scoreboard`: the check of a sender returned `true`, so its row is a state of the specification (`SackProof.Rep`). -/

namespace DispatchProof.Accept.SackRows

open Aeneas Aeneas.Std Result RustTime SackProof SackSpec
open DispatchProof.Completion
open DispatchProof.Route (next_step)

/-! ## Octets that were sent again -/

private theorem free (h : ℕ) {rs : List Range} {a b : ℕ} (none' : ∀ s, a ≤ s → s < b → ¬ isSacked rs s) :
    bare h rs a b = min h b - a := by
  have : ∀ s ∈ Finset.Ico a b, (if isSacked rs s then 0 else if s < h then 1 else 0) = if s < h then 1 else 0 := by
    intro s hs
    have := Finset.mem_Ico.mp hs
    exact ite_eq_right (none' s this.1 this.2)
  rw [bare, Finset.sum_congr rfl this, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [show (Finset.Ico a b).filter (· < h) = Finset.Ico a (min h b) by ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Nat.card_Ico]

/-- **The octets below `h` that no range has**: those of all ranges are taken away. -/
theorem bare_rest {h nxt : ℕ} (hn : h ≤ nxt) : ∀ {rs : List Range} {una : ℕ}, Within una nxt rs → una ≤ nxt →
    bare h rs una nxt + (rs.map fun r => min r.2 h - r.1).sum = h - una
  | [], una, _, le => by rw [free h (by simp [isSacked])]; simp; omega
  | r :: rs, una, w, le => by
    have apart := (List.pairwise_cons.mp w.sep.1).1
    have low := w.low r List.mem_cons_self
    have high := w.high r List.mem_cons_self
    have pos : r.1 < r.2 := w.sep.2 r List.mem_cons_self
    have ih := bare_rest hn (rs := rs) (una := r.2) ⟨w.sep.tail, fun q hq => (apart q hq).le, fun q hq => w.high q (List.mem_cons_of_mem _ hq)⟩ high
    rw [bare_split h (r :: rs) low (pos.le.trans high), bare_split h (r :: rs) pos.le high]
    have first : bare h (r :: rs) una r.1 = min h r.1 - una := free h fun s _ lt => by
      rintro ⟨q, hq, l, _⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := apart q hq; omega
    have inside : bare h (r :: rs) r.1 r.2 = 0 :=
      Finset.sum_eq_zero fun s hs => ite_eq_left ⟨r, List.mem_cons_self, Finset.mem_Ico.mp hs⟩
    have rest : bare h (r :: rs) r.2 nxt = bare h rs r.2 nxt := bare_congr fun s low _ => by
      constructor
      · rintro ⟨q, hq, l, u⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact ⟨q, hq, l, u⟩
      · rintro ⟨q, hq, in'⟩; exact ⟨q, List.mem_cons_of_mem _ hq, in'⟩
    rw [first, inside, rest, List.map_cons, List.sum_cons]
    omega

/-- A subtraction that returned. -/
theorem minus {ty : UScalarTy} {x y z : UScalar ty} (run : x - y = ok z) : z.val + y.val = x.val := by
  have := UScalar.sub_equiv x y
  rw [run] at this
  have := this.2.1
  omega

/-! ## A ring -/

theorem ring_valid {r : Ring} (run : sack.ring.RangeRing.valid r = ok true) : Ring.Good r := by
  unfold sack.ring.RangeRing.valid at run
  dsimp only at run
  split at run
  · rename_i fits
    have fits : r.len.val ≤ r.cells.length := by simpa [alloc.vec.Vec.len_val] using (UScalar.le_equiv _ _).mp fits
    split at run
    · rename_i lt
      exact ⟨.inl (by simpa [alloc.vec.Vec.len_val] using (UScalar.lt_equiv _ _).mp lt), fits⟩
    · rename_i lt
      have zero : r.head = 0#usize := by simpa using run
      have none' : r.cells.length = 0 := by
        have : ¬ r.head.val < r.cells.length := by simpa [alloc.vec.Vec.len_val] using fun h => lt ((UScalar.lt_equiv _ _).mpr h)
        rw [zero] at this; simpa using this
      exact ⟨.inr ⟨by rw [zero]; rfl, none'⟩, fits⟩
  · simp at run

theorem suffix (r : Ring) {i : ℕ} (lt : i < r.len.val) : (Ring.view r).drop i = Ring.seat r i :: (Ring.view r).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using lt), Ring.view_get]

/-- `saturating_add` leaves a gap: no range starts at the greatest number. -/
theorem beyond {e a b : ℕ} (low : TcpSpec.sat (e + 1) ≤ a) (pos : a < b) (high : b ≤ 18446744073709551615) : e < a := by
  unfold TcpSpec.sat TcpSpec.word at low
  norm_num at low
  omega

private theorem ordered_run {r : Ring} (g : Ring.Good r) (high : U64) : ∀ (n : ℕ) (i : Usize) (low : U64), r.len.val - i.val = n →
    validate.sack.ordered_loop r low high i = ok true → Within low.val high.val ((Ring.view r).drop i.val) := by
  intro n
  induction n with
  | zero =>
    intro i low hn _
    rw [List.drop_eq_nil_of_le (by simpa using by omega)]
    exact ⟨⟨.nil, by simp⟩, by simp, by simp⟩
  | succ n ih =>
    intro i low hn run
    have lt : i.val < r.len.val := by omega
    rw [validate.sack.ordered_loop] at run
    simp only [sack.ring.RangeRing.impl.len, bind_ok, (UScalar.lt_equiv i r.len).mpr lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Ring.get_spec g i (by have := g.fits; omega)
    rw [get, bind_ok] at run
    split at run
    · simp at run
    split at run
    · simp at run
    split at run
    · simp at run
    rename_i a b c
    simp only [lift, bind_ok] at run
    obtain ⟨j, step, run⟩ := bound run
    have jv := next_step step
    have rest := ih j _ (by omega) run
    rw [jv, sat_add_val, show (1#u64).val = 1 from rfl] at rest
    have a : low.val ≤ x.start.val := by simpa [UScalar.lt_equiv] using a
    have b : x.start.val < x.end.val := by simpa [UScalar.le_equiv] using b
    have c : x.end.val ≤ high.val := by simpa [UScalar.lt_equiv] using c
    have apart : ∀ q ∈ (Ring.view r).drop (i.val + 1), x.end.val < q.1 := fun q hq => by
      have l := rest.low q hq
      have h := rest.high q hq
      have p := rest.sep.2 q hq
      exact beyond l p (h.trans (by scalar_tac))
    rw [suffix r lt, ← xv]
    refine ⟨⟨List.pairwise_cons.mpr ⟨apart, rest.sep.1⟩, ?_⟩, ?_, ?_⟩ <;>
      intro q hq <;> rcases List.mem_cons.mp hq with rfl | hq
    · exact b
    · exact rest.sep.2 q hq
    · exact a
    · have := apart q hq; show low.val ≤ q.1; omega
    · exact c
    · exact rest.high q hq

/-- **The ranges of a ring that passes the check** are separate, ascending and between both limits. -/
theorem ranges {r : Ring} {low high : U64} (run : validate.sack.ordered r low high = ok true) :
    Ring.Good r ∧ Within low.val high.val (Ring.view r) := by
  unfold validate.sack.ordered at run
  obtain ⟨b, valid, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
    have g := ring_valid valid
    exact ⟨g, by simpa using ordered_run g high _ 0#usize low rfl (by simpa using run)⟩

private theorem resent_run {r : Ring} (g : Ring.Good r) (h : U64) : ∀ (n : ℕ) (i : Usize) (again out : U64), r.len.val - i.val = n →
    validate.sack.resent_loop r h again i = ok out →
    out.val + (((Ring.view r).drop i.val).map fun q => min q.2 h.val - q.1).sum = again.val := by
  intro n
  induction n with
  | zero =>
    intro i again out hn run
    have ge : ¬ i < r.len := by simpa [UScalar.lt_equiv] using by omega
    rw [validate.sack.resent_loop] at run
    simp only [sack.ring.RangeRing.impl.len, bind_ok, ge, ↓reduceIte] at run
    rw [List.drop_eq_nil_of_le (by simpa using by omega), same run]
    simp
  | succ n ih =>
    intro i again out hn run
    have lt : i.val < r.len.val := by omega
    rw [validate.sack.resent_loop] at run
    simp only [sack.ring.RangeRing.impl.len, bind_ok, (UScalar.lt_equiv i r.len).mpr lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Ring.get_spec g i (by have := g.fits; omega)
    rw [get, bind_ok] at run
    simp only [lift, bind_ok] at run
    obtain ⟨less, sub, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have jv := next_step step
    have rest := ih j less out (by omega) run
    have sv := HpccProof.u64_saturating_sub_val (core.cmp.impls.OrdU64.min x.end h) x.start
    have mv : (core.cmp.impls.OrdU64.min x.end h).val = min x.end.val h.val := core.cmp.impls.OrdU64.min_val _ _
    have away : less.val + (min x.end.val h.val - x.start.val) = again.val := by
      have := minus sub
      rw [sv, mv] at this; omega
    rw [suffix r lt, ← xv, List.map_cons, List.sum_cons, ← jv]
    show _ + (min x.end.val h.val - x.start.val + _) = _
    omega

/-! ## A sender -/

theorem passed {c : Prop} [Decidable c] {m : Result Bool} (run : (if c then ok false else m) = ok true) : ¬ c ∧ m = ok true := by
  split at run
  · simp at run
  · exact ⟨‹_›, run⟩

/-- The checks after those of a sender that waits for its start. -/
private theorem board_checked {g : Gen} {b : Board} {point : U64} (run : (do
      let on ← validate.sack.timed g
      if on then
        let i ← g.next_sequence - g.highest_ack
        if b.limited > i then ok false
        else
          let o ← validate.sack.ordered b.ranges g.highest_ack g.next_sequence
          if o then
            let m ← sack.mode g
            match m with
            | sack.Mode.Ordinary => ok (b.again = 0#u64)
            | sack.Mode.Recovery =>
              if g.highest_ack >= point then ok false
              else if b.high_rxt <= g.next_sequence then
                let i5 ← validate.sack.resent b g.highest_ack
                ok (b.again = i5)
              else ok false
            | sack.Mode.AfterTimeout =>
              if b.high_rxt > point then ok false
              else if b.high_rxt <= g.next_sequence then
                let i5 ← validate.sack.resent b g.highest_ack
                ok (b.again = i5)
              else ok false
          else ok false
      else ok false : Result Bool) = ok true)
    (sent : g.next_sequence.val ≤ g.total_bytes.val) (ready : Ready (controlOf g.control)) (mss : g.mss_bytes.val = (controlOf g.control).smss)
    (at' : point.val = (controlOf g.control).recover) (room : g.total_bytes.val + 5 ≤ Usize.max) (timer : Option ℕ) :
    Rep g b timer ∧ ∀ t, g.active_timer = some t → t.rto_ns = g.rto_ns := by
  obtain ⟨on, timed, run⟩ := bound run
  cases on with
  | false => simp at run
  | true =>
  simp only [↓reduceIte] at run
  obtain ⟨way, sub, run⟩ := bound run
  have away := minus sub
  obtain ⟨limited, run⟩ := passed run
  obtain ⟨o, order, run⟩ := bound run
  cases o with
  | false => simp at run
  | true =>
  simp only [↓reduceIte] at run
  obtain ⟨good, within⟩ := ranges order
  obtain ⟨m, hm, mv⟩ := mode_spec g b timer
  rw [hm, bind_ok] at run
  have limited : b.limited.val ≤ way.val := by simpa [UScalar.lt_equiv] using limited
  have una : g.highest_ack.val ≤ g.next_sequence.val := by omega
  have positive : 0 < (controlOf g.control).smss := by
    cases h : controlOf g.control with
    | reno s | cubic s | dctcp s =>
      rw [h] at ready
      first | exact ready | exact ready.1
  have clock : ∀ t, g.active_timer = some t → t.rto_ns = g.rto_ns := fun t is => by
    unfold validate.sack.timed at timed; rw [is] at timed; simpa using timed
  have counted : ∀ {i5}, validate.sack.resent b g.highest_ack = ok i5 → b.high_rxt.val ≤ g.next_sequence.val →
      i5.val = bare b.high_rxt.val (Ring.view b.ranges) g.highest_ack.val g.next_sequence.val := fun {i5} run le => by
    unfold validate.sack.resent at run
    simp only [lift, bind_ok] at run
    have a := resent_run good _ _ 0#usize _ _ rfl run
    have c := bare_rest le within una
    rw [HpccProof.u64_saturating_sub_val] at a
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at a
    omega
  have made : ((senderOf g b timer).control.phase = .recovery → g.highest_ack.val < (controlOf g.control).recover) →
      ((senderOf g b timer).mode ≠ .ordinary → b.high_rxt.val ≤ g.next_sequence.val) →
      ((senderOf g b timer).mode = .afterTimeout → b.high_rxt.val ≤ (controlOf g.control).recover) →
      (b.again.val = if (senderOf g b timer).mode = .ordinary then 0 else
        bare b.high_rxt.val (Ring.view b.ranges) g.highest_ack.val g.next_sequence.val) → Rep g b timer :=
    fun point high below again => ⟨good, ⟨una, sent, within, by show b.limited.val ≤ g.next_sequence.val - g.highest_ack.val; omega, positive, point, high, below⟩, ready, mss, room, again⟩
  have phase : (senderOf g b timer).control.phase = .recovery → (senderOf g b timer).mode = .recovery := fun h => by
    unfold Sender.mode; simp [h]
  refine ⟨?_, clock⟩
  cases m with
  | Ordinary =>
    have mv : (senderOf g b timer).mode = .ordinary := mv.symm
    refine made (fun h => by simp [phase h] at mv) (fun h => absurd mv h) (fun h => by simp [h] at mv) ?_
    rw [ite_eq_left mv]
    have : b.again = 0#u64 := by simpa using run
    rw [this]; rfl
  | Recovery =>
    have mv : (senderOf g b timer).mode = .recovery := mv.symm
    obtain ⟨low, run⟩ := passed run
    split at run
    · rename_i le
      have le : b.high_rxt.val ≤ g.next_sequence.val := (UScalar.le_equiv _ _).mp le
      obtain ⟨i5, count, run⟩ := bound run
      have low : g.highest_ack.val < point.val := by simpa [UScalar.le_equiv] using low
      refine made (fun _ => at' ▸ low) (fun _ => le) (fun h => by simp [h] at mv) ?_
      rw [mv, ite_eq_right (by simp), ← counted count le]
      have : b.again = i5 := by simpa using run
      rw [this]
    · simp at run
  | AfterTimeout =>
    have mv : (senderOf g b timer).mode = .afterTimeout := mv.symm
    obtain ⟨low, run⟩ := passed run
    split at run
    · rename_i le
      have le : b.high_rxt.val ≤ g.next_sequence.val := (UScalar.le_equiv _ _).mp le
      obtain ⟨i5, count, run⟩ := bound run
      have low : b.high_rxt.val ≤ point.val := by simpa [UScalar.lt_equiv] using low
      refine made (fun h => by simp [phase h] at mv) (fun _ => le) (fun _ => at' ▸ low) ?_
      rw [mv, ite_eq_right (by simp), ← counted count le]
      have : b.again = i5 := by simpa using run
      rw [this]
    · simp at run

/-- **The row of a sender that passes the check** is a state of the specification. The other
premises are what `validate::tcp` checks of the same sender. -/
theorem scoreboard {g : Gen} {b : Board} {status : image.GeneratorStatus} (run : validate.sack.sender b g status = ok true)
    (sent : g.next_sequence.val ≤ g.total_bytes.val) (ready : Ready (controlOf g.control)) (mss : g.mss_bytes.val = (controlOf g.control).smss)
    (timer : Option ℕ) :
    Rep g b timer ∧ 2 * g.total_bytes.val + 3 ≤ Usize.max ∧ (∀ t, g.active_timer = some t → t.rto_ns = g.rto_ns) ∧
      (status = .Scheduled → g.next_sequence = 0#u64) := by
  obtain ⟨point, hp, pv⟩ := recover_spec g.control
  unfold validate.sack.sender at run
  rw [hp, bind_ok] at run
  obtain ⟨top, wide, run⟩ := bound run
  obtain ⟨less, hless, run⟩ := bound run
  obtain ⟨half, hhalf, run⟩ := bound run
  obtain ⟨room, run⟩ := passed run
  obtain ⟨four, _, run⟩ := bound run
  obtain ⟨sum, _, run⟩ := bound run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨waits, is, run⟩ := bound run
  have most : top.val ≤ Usize.max := by
    have : UScalar.cast .U64 core.num.Usize.MAX = top := by simpa [lift] using ‹lift _ = ok top›
    rw [← this, UScalar.cast_val_eq]; exact (Nat.mod_le _ _).trans (by scalar_tac)
  have total : 2 * g.total_bytes.val + 3 ≤ Usize.max := by
    have a := minus hless
    obtain ⟨h, div, hv⟩ := UScalar.div_spec less (y := 2#u64) (by simp)
    have e : h = half := same (div.symm.trans hhalf)
    subst e
    have room : g.total_bytes.val ≤ h.val := by simpa [UScalar.lt_equiv] using room
    simp only [UScalar.ofNatCore_val_eq] at a hv
    omega
  have large : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  cases waits with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨first, run⟩ := passed run
    obtain ⟨rep, clock⟩ := board_checked run sent ready mss pv (by omega) timer
    exact ⟨rep, total, clock, fun _ => not_not.mp (by simpa using first)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨rep, clock⟩ := board_checked run sent ready mss pv (by omega) timer
    exact ⟨rep, total, clock, fun h => by subst h; simp [validate.sack.scheduled] at is⟩

end DispatchProof.Accept.SackRows
