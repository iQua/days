import Proof.Bbr.Loss
import Proof.Bbr.Aggregate

/-!
# The whole state between two calls, and the losses

`Whole` is what holds between two calls of the module: the record of BBR and the store of the packets stand for one state
of the specification. The theorems about the functions that the sender calls go from `Whole` to `Whole`.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}

structure Whole (b : bbr.Bbr) (f : bbr.Flow) (ps : bbr.packets.Packets) (first last : ℕ) (s : Sender) : Prop where
  stands : ∃ l : Kept, l.Good ∧ Stands b f l s
  records : Records ps b f first last
  packets : s.packets = window f ps first last
  /-- Below `examined`, a packet in flight was sent again: the scoreboard says nothing new about it. -/
  below : b.examined.val ≤ last
  examined : ∀ i, first ≤ i → i < last → i < b.examined.val → (packetAt f ps i).inFlight = true → (packetAt f ps i).again = true

theorem Kept.Good.rest (good : l.Good) (x : Others) : ({ l with rest := x } : Kept).Good := ⟨good.fits, good.extra⟩

theorem Stands.same_rest (st : Stands b f l s) : Stands b f { l with rest := ⟨b.waiting, b.examined, f.smss, f.total, s.packets⟩ } s :=
  ⟨st.seed, st.key, st.tcp, st.conn, st.model, st.ring, st.extra, rfl, st.round, st.full⟩

theorem Whole.waiting (w : Whole b f ps first last s) :
    b.waiting.val = 0 ↔ (s.packets.any fun p => p.isLost && !p.isDelivered) = false := by
  rw [w.records.waiting, w.packets, List.countP_eq_zero, List.any_eq_false]
  rfl

/-- The common loop of `lose_below` and `on_timeout`: `new` says which packets are lost. -/
theorem lose_loop (g : bbr.Bbr → bbr.packets.Packets → U64 → Result (bbr.Bbr × bbr.packets.Packets)) (new : BbrSpec.Packet → Bool)
    («end» now : U64) (flying : ∀ p, new p = true → p.inFlight = true) (hnow : now.val ≤ lastTime) (hend : «end».val ≤ last)
    (more : ∀ b ps index k, Slots ps k → index.val < «end».val → g b ps index = (do
      let q ← if new (packetAt f ps index.val) then bbr.Bbr.lose b f ps index now else ok (b, ps)
      let i ← index + 1#u64
      g q.1 q.2 i))
    (stop : ∀ b ps index, ¬ index.val < «end».val → g b ps index = ok (b, ps)) :
    ∀ (m : ℕ) (b : bbr.Bbr) (l : Kept) (s : Sender) (ps : bbr.packets.Packets) (n : ℕ) (index : U64), m = «end».val - index.val →
      first ≤ index.val → Stands b f l s → Room n p a s → n + m * (f.smss.val + 2) ≤ topBudget → Records ps b f first last →
      g b ps index ⦃ q =>
        let s' := (((List.range' index.val m).map (packetAt f ps)).filter new).foldl (BbrSpec.Sender.handleLostPacket now.val) s
        Stands q.1 f { l with rest := ⟨q.1.waiting, b.examined, f.smss, f.total, s.packets⟩ } s' ∧ Records q.2 q.1 f first last ∧
        Room (n + (((List.range' index.val m).map (packetAt f ps)).filter new).length * (f.smss.val + 2)) p a s' ∧
        ∀ j, first ≤ j → j < last → packetAt f q.2 j =
          if index.val ≤ j ∧ j < «end».val ∧ new (packetAt f ps j) = true then { packetAt f ps j with isLost := true }
          else packetAt f ps j ⦄ := by
  intro m
  induction m with
  | zero =>
    intro b l s ps n index hm hi st h hn r
    rw [stop _ _ _ (by omega), WP.spec_ok]
    refine ⟨st.same_rest, r, by simpa using h, fun j _ _ => ?_⟩
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro b l s ps n index hm hi st h hn r
    have hi' : index.val < last := by omega
    obtain ⟨k, slots, room⟩ := r.slots hi hi'
    have word := u64_lt «end»
    obtain ⟨i, r1, v1⟩ := add64 (x := index) (y := 1#u64) (by show _ + 1 < _; omega)
    have v1 : i.val = index.val + 1 := v1
    have budget : n + (f.smss.val + 2) + m * (f.smss.val + 2) = n + (m + 1) * (f.smss.val + 2) := by
      rw [Nat.succ_mul]; omega
    rw [more b ps index k slots (by omega)]
    have one : (if new (packetAt f ps index.val) then bbr.Bbr.lose b f ps index now else ok (b, ps)) ⦃ q =>
        Stands q.1 f { l with rest := ⟨q.1.waiting, b.examined, f.smss, f.total, s.packets⟩ }
          (if new (packetAt f ps index.val) then s.handleLostPacket now.val (packetAt f ps index.val) else s) ∧
        Room (n + (if new (packetAt f ps index.val) then 1 else 0) * (f.smss.val + 2)) p a
          (if new (packetAt f ps index.val) then s.handleLostPacket now.val (packetAt f ps index.val) else s) ∧
        Records q.2 q.1 f first last ∧
        packetAt f q.2 index.val = (if new (packetAt f ps index.val) then { packetAt f ps index.val with isLost := true }
          else packetAt f ps index.val) ∧
        ∀ j, first ≤ j → j < last → j ≠ index.val → packetAt f q.2 j = packetAt f ps j ⦄ := by
      by_cases yes : new (packetAt f ps index.val) = true
      · simp only [yes, ↓reduceIte]
        have size : (packetAt f ps index.val).size ≤ f.smss.val := by
          unfold packetAt; rw [packetOf_size]; exact Nat.min_le_left _ _
        obtain ⟨tx, _, v2, small2⟩ := tx_in_flight_eq f index.val (view ps index.val)
        have h1 := room_handleLostPacket (q := packetAt f ps index.val) h (by omega)
          (by unfold packetAt; rw [← v2]; exact small2) hnow
        refine WP.spec_mono (lose_spec st h (by omega) r index hi hi' (flying _ yes) now) fun q hq => ?_
        exact ⟨hq.1, h1.mono (by omega), hq.2⟩
      · simp only [yes, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨st.same_rest, by rw [Nat.zero_mul]; exact h, r, trivial, fun _ _ _ _ => trivial⟩
    refine WP.spec_bind one ?_
    rintro ⟨b1, ps1⟩ ⟨st1, h1, records1, here, other⟩
    rw [r1, bind_ok]
    dsimp only at st1 records1 here other ⊢
    have step_le : (if new (packetAt f ps index.val) then 1 else 0) * (f.smss.val + 2) ≤ f.smss.val + 2 := by split <;> omega
    refine WP.spec_mono (ih b1 _ _ ps1 _ i (by omega) (by omega) st1 h1 (by omega) records1) ?_
    rintro ⟨b2, ps2⟩ ⟨st2, records2, h2, marks⟩
    dsimp only at st2 records2 h2 marks ⊢
    have examined : b1.examined = b.examined := congrArg Others.examined st1.rest
    have list := congrArg Others.packets st1.rest
    dsimp only at list
    rw [list] at st2
    have tail : (List.range' i.val m).map (packetAt f ps1) = (List.range' (index.val + 1) m).map (packetAt f ps) := by
      rw [v1]
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range'_1] at hj
      exact other j (by omega) (by omega) (by omega)
    have fold : (((List.range' index.val (m + 1)).map (packetAt f ps)).filter new).foldl
        (BbrSpec.Sender.handleLostPacket now.val) s = (((List.range' i.val m).map (packetAt f ps1)).filter new).foldl
        (BbrSpec.Sender.handleLostPacket now.val)
          (if new (packetAt f ps index.val) then s.handleLostPacket now.val (packetAt f ps index.val) else s) := by
      rw [tail, List.range'_succ, List.map_cons, List.filter_cons]
      split <;> rfl
    have length : (((List.range' index.val (m + 1)).map (packetAt f ps)).filter new).length =
        (if new (packetAt f ps index.val) then 1 else 0) + (((List.range' i.val m).map (packetAt f ps1)).filter new).length := by
      rw [tail, List.range'_succ, List.map_cons, List.filter_cons]
      split
      · rw [List.length_cons, Nat.add_comm]
      · rw [Nat.zero_add]
    rw [fold, length, Nat.add_mul, ← Nat.add_assoc]
    refine ⟨by rw [← examined]; exact st2, records2, h2, fun j hj hj' => ?_⟩
    rw [marks j hj hj', v1]
    by_cases e : j = index.val
    · rw [ite_eq_right (by omega), e, here]
      by_cases yes : new (packetAt f ps index.val) = true
      · rw [ite_eq_left yes, ite_eq_left ⟨Nat.le_refl _, by omega, yes⟩]
      · rw [ite_eq_right yes, ite_eq_right (fun x => yes x.2.2)]
    · rw [other j hj hj' e]
      by_cases yes : index.val + 1 ≤ j ∧ j < «end».val ∧ new (packetAt f ps j) = true
      · rw [ite_eq_left yes, ite_eq_left ⟨by omega, yes.2⟩]
      · rw [ite_eq_right yes, ite_eq_right (fun x => yes ⟨by omega, x.2⟩)]

theorem list_down (now : ℕ) (s : Sender) (list : List BbrSpec.Packet) :
    (if ({ s with packets := list } : Sender).model.phase = .up then ({ s with packets := list } : Sender).startDown now
      else { s with packets := list }) = { (if s.model.phase = .up then s.startDown now else s) with packets := list } := by
  by_cases up : s.model.phase = .up
  · rw [ite_eq_left (show ({ s with packets := list } : Sender).model.phase = .up from up), ite_eq_left up]; rfl
  · rw [ite_eq_right (show ¬ ({ s with packets := list } : Sender).model.phase = .up from up), ite_eq_right up]

/-- The steps for a lost packet do not look at the list. -/
theorem list_handleLostPacket (now : ℕ) (s : Sender) (p : BbrSpec.Packet) (list : List BbrSpec.Packet) :
    ({ s with packets := list } : Sender).handleLostPacket now p = { s.handleLostPacket now p with packets := list } := by
  have noted : ∀ s : Sender, ({ s with packets := list } : Sender).noteLoss = { s.noteLoss with packets := list } := by
    intro s; unfold BbrSpec.Sender.noteLoss; dsimp only; split <;> rfl
  have high : ∀ (s : Sender) t x, ({ s with packets := list } : Sender).handleInflightTooHigh t x now =
      { s.handleInflightTooHigh t x now with packets := list } := by
    intro s t x
    cases x
    · exact list_down now { s with
        model.prevProbeTooHigh := true, model.checkProbeLoss := false, model.inflightLongterm := max t (7 * s.targetInflight / 10) } list
    · exact list_down now { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false } list
  have start : ({ s with packets := list } : Sender).handleLostPacket now p =
      (let s1 := ({ { s with conn.lost := s.conn.lost + p.size, conn.inflight := s.conn.inflight - p.size } with packets := list }
        : Sender).noteLoss
      if !s1.model.checkProbeLoss then s1
      else if BbrSpec.Sender.isInflightTooHigh (s1.conn.lost - p.lost) p.txInFlight then
        s1.handleInflightTooHigh (BbrSpec.Sender.inflightAtLoss p.txInFlight (s1.conn.lost - p.lost) p.size) p.appLimited now
      else s1) := rfl
  rw [start, noted]
  unfold BbrSpec.Sender.handleLostPacket
  dsimp only
  split
  · rfl
  · split
    · exact high _ _ _
    · rfl

theorem list_fold (now : ℕ) (list : List BbrSpec.Packet) (all : List BbrSpec.Packet) : ∀ s : Sender,
    all.foldl (BbrSpec.Sender.handleLostPacket now) { s with packets := list } =
      { all.foldl (BbrSpec.Sender.handleLostPacket now) s with packets := list } := by
  induction all with
  | nil => intro s; rfl
  | cons p all ih => intro s; rw [List.foldl_cons, List.foldl_cons, list_handleLostPacket, ih]

/-- The packets that `markLost` marks. -/
def victims (s : Sender) (q : BbrSpec.Packet → Bool) : List BbrSpec.Packet := s.packets.filter fun p => p.inFlight && q p

/-- `markLost` after a loop from `from'` on that marks what is `new`. -/
theorem lost_whole (w : Whole b f ps first last s) {ps' : bbr.packets.Packets} {new : BbrSpec.Packet → Bool}
    {q : BbrSpec.Packet → Bool} {from' m : ℕ} {now : ℕ} (hf : first ≤ from') (hm : from' + m ≤ last ∨ m = 0) (hl : from' ≤ last ∨ m = 0)
    (picks : ∀ i, first ≤ i → i < last → ((packetAt f ps i).inFlight && q (packetAt f ps i)) =
      (decide (from' ≤ i ∧ i < from' + m) && new (packetAt f ps i)))
    (marks : ∀ j, first ≤ j → j < last → packetAt f ps' j =
      if from' ≤ j ∧ j < from' + m ∧ new (packetAt f ps j) = true then { packetAt f ps j with isLost := true } else packetAt f ps j) :
    s.markLost q now = { (((List.range' from' m).map (packetAt f ps)).filter new).foldl (BbrSpec.Sender.handleLostPacket now) s with
      packets := window f ps' first last } ∧
      victims s q = ((List.range' from' m).map (packetAt f ps)).filter new := by
  have all : (window f ps first last).filter (fun p => p.inFlight && q p) =
      ((List.range' from' m).map (packetAt f ps)).filter new := by
    have inner : ∀ i, from' ≤ i → i < from' + m → first ≤ i ∧ i < last := by intro i _ _; omega
    by_cases zero : m = 0
    · subst zero
      rw [List.range'_zero, List.map_nil, List.filter_nil, List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨i, h1, h2, rfl⟩ := mem_window hp
      rw [picks i h1 h2, decide_eq_false (by omega)]; simp
    · rw [filter_window (from' := from') (to' := from' + m) hf (by omega) (by omega)
        (fun i h1 h2 out => by rw [picks i h1 h2, decide_eq_false (by omega)]; rfl)]
      have : from' + m - from' = m := by omega
      rw [this]
      refine List.filter_congr fun p hp => ?_
      obtain ⟨i, inside, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range'_1] at inside
      obtain ⟨h1, h2⟩ := inner i inside.1 inside.2
      rw [picks i h1 h2, decide_eq_true inside, Bool.true_and]
  have after : (window f ps first last).map (fun p => if (p.inFlight && q p) = true then { p with isLost := true } else p) =
      window f ps' first last := by
    unfold window
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    have h2 : i < last := by omega
    show (if ((packetAt f ps i).inFlight && q (packetAt f ps i)) = true then _ else _) = _
    rw [marks i hi.1 h2, picks i hi.1 h2]
    by_cases inside : from' ≤ i ∧ i < from' + m
    · rw [decide_eq_true inside, Bool.true_and]
      by_cases yes : new (packetAt f ps i) = true
      · rw [ite_eq_left yes, ite_eq_left ⟨inside.1, inside.2, yes⟩]
      · rw [ite_eq_right yes, ite_eq_right (fun x => yes x.2.2)]
    · rw [decide_eq_false inside, Bool.false_and, ite_eq_right (by decide), ite_eq_right (fun x => inside ⟨x.1, x.2.1⟩)]
  constructor
  · unfold BbrSpec.Sender.markLost
    dsimp only
    rw [w.packets, all, after, list_fold]
  · unfold victims
    rw [w.packets, all]

end BbrProof
