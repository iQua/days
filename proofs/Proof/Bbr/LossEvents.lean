import Proof.Bbr.Whole

/-!
# `lose_below` and `on_timeout`
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}

theorem add_one {index : U64} {bound : ℕ} (h : index.val < bound) (h' : bound < 18446744073709551616) :
    ∃ i : U64, index + 1#u64 = ok i ∧ i.val = index.val + 1 := by
  obtain ⟨i, r, v⟩ := add64 (x := index) (y := 1#u64) (by show _ + 1 < _; omega)
  exact ⟨i, r, v⟩

/-- A packet that was not sent again and is lost now, or is in flight and stays so. -/
def fresh (p : BbrSpec.Packet) : Bool := p.inFlight && !p.again

/-- **The losses that the scoreboard finds.** `q` is `IsLost` for the first octet of a packet: it holds for the packets below
`end` and for no other. -/
theorem lose_below_spec (w : Whole b f ps first last s) (h : Room n p a s)
    (hn : n + (last - first) * (f.smss.val + 2) ≤ topBudget) (first' «end» now : U64) (hfirst : first'.val = first)
    (hend : «end».val ≤ last) (hnow : now.val ≤ lastTime) (q : BbrSpec.Packet → Bool)
    (covers : ∀ i, first ≤ i → i < last → q (packetAt f ps i) = (!(packetAt f ps i).again && decide (i < «end».val))) :
    bbr.Bbr.lose_below b f ps first' «end» now ⦃ r => Whole r.1 f r.2 first last (s.markLost q now.val) ∧
      Room (n + (victims s q).length * (f.smss.val + 2)) p a (s.markLost q now.val) ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  unfold bbr.Bbr.lose_below
  simp only [lift, bind_ok]
  have hx := max_word b.examined first'
  generalize core.cmp.impls.OrdU64.max b.examined first' = x at hx ⊢
  rw [hfirst] at hx
  have le : first ≤ x.val := by omega
  have few : «end».val - x.val ≤ last - first := by omega
  have budget : («end».val - x.val) * (f.smss.val + 2) ≤ (last - first) * (f.smss.val + 2) := Nat.mul_le_mul_right _ few
  have loop := lose_loop (p := p) (a := a) (f := f) (first := first) (last := last)
    (fun b ps index => bbr.Bbr.lose_below_loop b f ps «end» now index) fresh «end» now
    (fun p hp => by unfold fresh at hp; rw [Bool.and_eq_true] at hp; exact hp.1) hnow hend
    (fun b ps index k slots less => by
      rw [bbr.Bbr.lose_below_loop.eq_def, ite_eq_left ((lt_word _ _).mpr less), get_eq slots, bind_ok, in_flight_eq f index.val,
        bind_ok]
      unfold fresh packetAt
      cases (packetOf f index.val (view ps index.val)).inFlight
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and, uncurry_apply_pair]
      · simp only [↓reduceIte, again_eq f index.val, bind_ok, Bool.true_and]
        cases (packetOf f index.val (view ps index.val)).again
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          rfl
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, bind_ok, uncurry_apply_pair])
    (fun b ps index no => by
      rw [bbr.Bbr.lose_below_loop.eq_def, ite_eq_right (fun e => no ((lt_word _ _).mp e))])
    _ b l s ps n x rfl le st h (by omega) w.records
  refine WP.spec_bind loop ?_
  rintro ⟨b1, ps1⟩ ⟨st1, records, room, marks⟩
  rw [uncurry_apply_pair]
  dsimp only at st1 records marks
  rw [WP.spec_ok]
  have examined : b1.examined = b.examined := congrArg Others.examined st1.rest
  have old : ∀ i, first ≤ i → i < last → i < x.val → fresh (packetAt f ps i) = false := by
    intro i h1 h2 below
    unfold fresh
    cases flying : (packetAt f ps i).inFlight
    · rfl
    · rw [w.examined i h1 h2 (by omega) flying]; rfl
  obtain ⟨whole, all⟩ := lost_whole w (ps' := ps1) (new := fresh) (q := q) (now := now.val) (from' := x.val) (m := «end».val - x.val) le
    (by omega) (by omega)
    (fun i h1 h2 => by
      rw [covers i h1 h2, ← Bool.and_assoc]
      show (fresh (packetAt f ps i) && _) = _
      by_cases below : i < x.val
      · rw [old i h1 h2 below, Bool.and_false, Bool.false_and]
      · rw [Bool.and_comm]
        refine congrArg (· && _) (decide_eq_decide.mpr ?_)
        omega)
    (fun j h1 h2 => by
      rw [marks j h1 h2]
      refine if_congr ?_ rfl rfl
      constructor <;> rintro ⟨x1, x2, x3⟩ <;> exact ⟨x1, by omega, x3⟩)
  rw [← all] at room st1 whole
  generalize (victims s q).foldl (BbrSpec.Sender.handleLostPacket now.val) s = s1 at st1 room whole
  rw [whole]
  have after := max_word b1.examined «end»
  generalize core.cmp.impls.OrdU64.max b1.examined «end» = y at after ⊢
  rw [examined] at after
  refine ⟨⟨⟨{ l with rest := ⟨b1.waiting, y, f.smss, f.total, window f ps1 first last⟩ }, good.rest _, ?_⟩, records.congr rfl, rfl,
    by have := w.below; show y.val ≤ last; omega, ?_⟩, ?_⟩
  · exact ⟨st1.seed, st1.key, st1.tcp, st1.conn, st1.model, st1.ring, st1.extra, rfl, st1.round, st1.full⟩
  · intro i h1 h2 below flying
    dsimp only at below
    rw [marks i h1 h2] at flying ⊢
    by_cases now' : x.val ≤ i ∧ i < «end».val ∧ fresh (packetAt f ps i) = true
    · rw [ite_eq_left now'] at flying
      unfold BbrSpec.Packet.inFlight at flying
      simp at flying
    · rw [ite_eq_right now'] at flying ⊢
      by_cases before : i < x.val
      · exact w.examined i h1 h2 (by omega) flying
      · have : ¬ fresh (packetAt f ps i) = true := fun yes => now' ⟨by omega, by omega, yes⟩
        unfold fresh at this
        rw [flying] at this
        simpa using this
  · exact room.packets _

/-- **A timeout**: every packet in flight is lost, the window is saved, and it lets one segment out. -/
theorem on_timeout_spec (w : Whole b f ps first last s) (h : Room n p a s)
    (hn : n + (last - first) * (f.smss.val + 2) + f.smss.val ≤ topBudget) (first' «end» now : U64) (hfirst : first'.val = first)
    (hend : «end».val = last) (hnow : now.val ≤ lastTime) :
    bbr.Bbr.on_timeout b f ps first' «end» now ⦃ r =>
      let s1 := (s.markLost (fun _ => true) now.val).saveCwnd
      Whole r.1 r.2.1 r.2.2 first last (s1.setCwnd (s1.conn.inflight + s1.smss)) ∧
      Room (n + (victims s fun _ => true).length * (f.smss.val + 2) + f.smss.val) p a (s1.setCwnd (s1.conn.inflight + s1.smss)) ∧
      r.2.1 = { f with cwnd := r.2.1.cwnd } ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  have loop := lose_loop (p := p) (a := a) (f := f) (first := first) (last := last)
    (fun b ps index => bbr.Bbr.on_timeout_loop b f ps «end» now index) (fun p => p.inFlight) «end» now
    (fun p hp => hp) hnow (Nat.le_of_eq hend)
    (fun b ps index k slots less => by
      rw [bbr.Bbr.on_timeout_loop.eq_def, ite_eq_left ((lt_word _ _).mpr less), get_eq slots, bind_ok, in_flight_eq f index.val,
        bind_ok]
      rfl)
    (fun b ps index no => by
      rw [bbr.Bbr.on_timeout_loop.eq_def, ite_eq_right (fun e => no ((lt_word _ _).mp e))])
    _ b l s ps n first' rfl (Nat.le_of_eq hfirst.symm) st h (by rw [hfirst, hend]; omega) w.records
  unfold bbr.Bbr.on_timeout
  refine WP.spec_bind loop ?_
  rintro ⟨b1, ps1⟩ ⟨st1, records, room, marks⟩
  rw [uncurry_apply_pair]
  dsimp only at st1 records marks
  have examined : b1.examined = b.examined := congrArg Others.examined st1.rest
  obtain ⟨whole, all⟩ := lost_whole w (ps' := ps1) (new := fun p => p.inFlight) (q := fun _ => true) (now := now.val)
    (from' := first'.val) (m := «end».val - first'.val) (Nat.le_of_eq hfirst.symm) (by omega) (by omega)
    (fun i h1 h2 => by rw [Bool.and_true, decide_eq_true (by omega), Bool.true_and])
    (fun j h1 h2 => by
      rw [marks j h1 h2]
      refine if_congr ?_ rfl rfl
      constructor <;> rintro ⟨x1, x2, x3⟩ <;> exact ⟨x1, by omega, x3⟩)
  have list := congrArg BbrSpec.Sender.packets whole
  rw [← all] at room st1 whole
  have room : Room (n + (victims s fun _ => true).length * (f.smss.val + 2)) p a (s.markLost (fun _ => true) now.val) := by
    rw [whole]; exact room.packets _
  have few : (victims s fun _ => true).length ≤ last - first := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [w.packets]; unfold window
    rw [List.length_map, List.length_range']
  have few := Nat.mul_le_mul_right (f.smss.val + 2) few
  have st1 : Stands b1 f { l with rest := ⟨b1.waiting, b1.examined, f.smss, f.total, window f ps1 first last⟩ } (s.markLost (fun _ => true) now.val) := by
    rw [whole]; exact st1.packets _
  dsimp only at list
  generalize s.markLost (fun _ => true) now.val = s1 at list room st1 ⊢
  step with (save_cwnd_spec st1) as ⟨b2, st2⟩
  have room := room_saveCwnd room
  have list : s1.saveCwnd.packets = window f ps1 first last := list
  generalize s1.saveCwnd = s2 at list room st2 ⊢
  have w2 := small st2 room (by omega)
  have b2_inflight := w2.inflight
  have most := w2.most
  have budget := w2.budget
  have e1 : s2.conn.inflight = b2.inflight.val := by rw [st2.conn]; rfl
  obtain ⟨x, r, v⟩ := add64 (x := b2.inflight) (y := f.smss) (by omega)
  rw [r, bind_ok, WP.spec_ok]
  dsimp only
  have rest := st2.rest
  have same : (s2.setCwnd (s2.conn.inflight + s2.smss)).packets = s2.packets := by
    obtain ⟨t, eq, _⟩ := setCwnd_eq s2 (s2.conn.inflight + s2.smss)
    rw [eq]
  refine ⟨⟨⟨_, good.rest _, set_cwnd_stands st2 (by rw [v, e1, st2.smss])⟩, ?_, by rw [same]; exact list,
    by rw [show b2.examined = b1.examined from congrArg Others.examined rest, examined]; exact w.below, ?_⟩, ?_, rfl⟩
  · have := records.congr (b' := b2) (congrArg Others.waiting rest)
    exact ⟨this.ring, this.waiting, this.inside, this.total, this.few⟩
  · intro i h1 h2 below flying
    have e : packetAt f ps1 i = _ := marks i h1 h2
    have flying : (packetAt f ps1 i).inFlight = true := flying
    show (packetAt f ps1 i).again = true
    rw [e] at flying ⊢
    by_cases now' : first'.val ≤ i ∧ i < «end».val ∧ (packetAt f ps i).inFlight = true
    · rw [ite_eq_left now'] at flying
      unfold BbrSpec.Packet.inFlight at flying
      simp at flying
    · rw [ite_eq_right now'] at flying
      exact absurd ⟨by omega, by omega, flying⟩ now'
  · refine room_setCwnd (room.mono (Nat.le_add_right _ _)) ?_
    rw [e1, st2.smss]
    omega

end BbrProof
