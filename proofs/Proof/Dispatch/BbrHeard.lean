import Proof.Dispatch.BbrKept

/-! # What an ACK at a BBR sender keeps, on every successful call

The packets that it delivers and the losses that it finds change the state of BBR alone. The scoreboard takes the blocks of the ACK, a
recovery ends or begins, and at most one packet leaves. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open Sizes (Holds)
open SackProof (Gen Board Rep senderOf controlOf segmentOf)
open BbrProof (Row Edge)

variable {g g' : Gen} {b b' : Board} {row row' : Row} {flow flow' : bbr.Flow} {sample : bbr.Sample} {now : U64} {out out' : alloc.vec.Vec sack.Segment}

/-- Only the state of BBR and its packets differ. -/
def Beside (row row' : Row) : Prop := row' = { row with state := row'.state, packets := row'.packets }

theorem Beside.refl (row : Row) : Beside row row := rfl

theorem Beside.trans {row1 row2 row3 : Row} (one : Beside row1 row2) (two : Beside row2 row3) : Beside row1 row3 := by
  unfold Beside at *; rw [two, one]

theorem delivered {start stop : U64} {sample' : bbr.Sample} (run : sack.bbr.deliver row flow sample start stop now = ok (row', sample')) :
    Beside row row' := by
  have all : Holds (sack.bbr.deliver row flow sample start stop now) fun r => Beside row r.1 := by
    unfold sack.bbr.deliver; unwind; rfl
  exact all _ run

private theorem inner (flow : bbr.Flow) (board : Board) (now i : U64) : ∀ (row : Row) (sample : bbr.Sample) (start : U64),
    Holds (sack.bbr.deliver_reported_loop0_loop0 row flow board sample now start i) fun r => Beside row r.1 := by
  refine sack.bbr.deliver_reported_loop0_loop0.fixpoint_induct flow board now i
    (fun loop => ∀ row sample start, Holds (loop row sample start) fun r => Beside row r.1) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih row sample start
    dsimp only
    split
    · refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.pair (Holds.bind fun x run => Holds.pair ?_)
      exact fun r call => (delivered run).trans (ih _ _ _ r call)
    · exact Holds.pure (Beside.refl row)

private theorem outer (flow : bbr.Flow) (board : Board) (blocks : sack.SackBlocks) (now : U64) : ∀ (row : Row) (sample : bbr.Sample) (start : U64) (index : Usize),
    Holds (sack.bbr.deliver_reported_loop0 row flow board blocks sample now start index) fun r => Beside row r.1 := by
  refine sack.bbr.deliver_reported_loop0.fixpoint_induct flow board blocks now
    (fun loop => ∀ row sample start index, Holds (loop row sample start index) fun r => Beside row r.1) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih row sample start index
    dsimp only
    split
    · split
      · refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun x run => Holds.pair (Holds.pair (Holds.bind fun _ _ => ?_))
        exact fun r call => (inner flow board now _ _ _ _ _ run).trans (ih _ _ _ _ r call)
      · exact Holds.pure (Beside.refl row)
    · exact Holds.pure (Beside.refl row)

theorem reported {board : Board} {blocks : sack.SackBlocks} {sample' : bbr.Sample}
    (run : sack.bbr.deliver_reported row flow board blocks sample now = ok (row', sample')) : Beside row row' := by
  unfold sack.bbr.deliver_reported at run
  exact outer flow board blocks now _ _ _ _ _ run

/-- **A recovery begins.** -/
theorem entered (k : Kept g b) (more : g.highest_ack.val < g.next_sequence.val) (run : sack.bbr.enter g b = ok (g', b')) :
    Kept g' b' ∧ g' = { g with control := g'.control } := by
  obtain ⟨r, reno, point⟩ := k.reno
  unfold sack.bbr.enter at run
  obtain ⟨o, -, run⟩ := Completion.bound run
  obtain ⟨hole, -, run⟩ := Completion.bound run
  simp only [sack.bbr.set_phase, reno, tcp.TcpCongestionControl.set_recovery_high_sequence, bind_ok] at run
  obtain ⟨i, -, run⟩ := Completion.bound run
  obtain ⟨i1, -, run⟩ := Completion.bound run
  obtain ⟨j, -, run⟩ := Completion.bound run
  cases Completion.same run
  exact ⟨⟨fun tm => BbrProof.rep_entered (k.rep tm) k.limited reno more j, ⟨_, rfl, le_rfl⟩, k.limited, k.edge⟩, rfl⟩

/-- **An ACK.** SND.UNA goes to its edge, which is at most SND.NXT. -/
theorem ack_kept {action : sack.TimerAction} {ack : sack.SackAck} (k : Kept g b) (empty : out.val = [])
    (run : sack.bbr.on_ack g b row ack now out = ok (action, g', b', row', out')) :
    action = turned g' (decide (g.highest_ack < g'.highest_ack)) out'.val ∧ Acted g row g' b' row' out'.val ∧
      g'.highest_ack.val = max g.highest_ack.val (min ack.edge.val g.next_sequence.val) := by
  obtain ⟨r, reno, point⟩ := k.reno
  have so := (k.rep none).sound
  have le : g.highest_ack.val ≤ g.next_sequence.val := so.una
  unfold sack.bbr.on_ack at run
  rw [k.reads, bind_ok] at run
  obtain ⟨st1, -, run⟩ := Completion.bound run
  obtain ⟨m, before, is⟩ := SackProof.mode_spec g b none
  rw [before, bind_ok] at run
  simp only [reno, tcp.TcpCongestionControl.recovery_high_sequence, bind_ok, lift] at run
  have value : (core.cmp.impls.OrdU64.max g.highest_ack (core.cmp.impls.OrdU64.min ack.edge g.next_sequence)).val =
      max g.highest_ack.val (min ack.edge.val g.next_sequence.val) := by rw [BbrProof.max_word, BbrProof.min_word]
  generalize core.cmp.impls.OrdU64.max g.highest_ack (core.cmp.impls.OrdU64.min ack.edge g.next_sequence) = una at value run
  have low : g.highest_ack.val ≤ una.val := by omega
  have high : una.val ≤ g.next_sequence.val := by omega
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨⟨row1, _⟩, one, run⟩ := Completion.bound run
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨⟨row2, _⟩, two, run⟩ := Completion.bound run
  have beside : Beside { row with state := st1 } row2 := (delivered one).trans (reported two)
  obtain ⟨⟨st3, _⟩, -, run⟩ := Completion.bound run
  obtain ⟨fresh, q, a, takes, stands, again, less, flag⟩ := SackProof.update_spec (k.rep none).stands low high ack.blocks
  simp only [takes, bind_ok, uncurry] at run
  have within := stands.within
  rw [← stands.view] at within again less
  -- The estimator and SND.UNA.
  obtain ⟨⟨u, srtt, var, rto, i6, f1⟩, moves, run⟩ := Completion.bound run
  obtain ⟨rfl, rfl, grows⟩ : una = u ∧ f1 = BbrProof.flowOf g row ∧ (0 < g.rto_ns.val → 0 < rto.val) := by
    split at moves
    · obtain ⟨x, s, v, est, _, e⟩ := SackProof.Controller.estimate g.srtt_ns g.rtt_var_ns _
      rw [est, bind_ok] at moves
      obtain ⟨_, -, moves⟩ := Completion.bound moves
      cases Completion.same moves
      exact ⟨rfl, rfl, fun _ => by rw [e]; unfold TcpSpec.Estimator.rto TcpSpec.minRto TcpSpec.maxRto; omega⟩
    · rename_i no
      cases Completion.same moves
      exact ⟨UScalar.eq_of_val_eq (by have : ¬ g.highest_ack.val < una.val := no; omega), rfl, id⟩ 
  -- A recovery ends, or it goes on.
  obtain ⟨plain, which, run⟩ := Completion.bound run
  obtain ⟨⟨c2, b2, f2⟩, ends, run⟩ := Completion.bound run
  have mode : ∀ tm, SackProof.modeOf m = (senderOf g b tm).mode := fun tm => is.trans (SackSpec.Sender.mode_congr rfl rfl)
  have told : ∀ (p : tcp.TcpPhase) (a2 : U64), ((p = r.phase ∧ a2 = a ∧ ((senderOf g b none).mode = .ordinary ∨ una.val < r.recovery_high_sequence.val)) ∨
      (p = .CongestionAvoidance ∧ a2 = 0#u64 ∧ r.recovery_high_sequence.val ≤ una.val)) →
      Kept { g with highest_ack := una, srtt_ns := srtt, rtt_var_ns := var, rto_ns := rto, control := .Reno { r with phase := p } }
        { b with ranges := q, again := a2 } := fun p a2 way =>
    ⟨fun tm => BbrProof.rep_told (k.rep tm) k.limited reno stands.good within low high again less p a2
      (way.imp_left fun ⟨x, y, z⟩ => ⟨x, y, z.imp_left fun e => (mode tm).symm.trans ((mode none).trans e)⟩),
      ⟨_, rfl, point⟩, k.limited, k.edge⟩
  obtain ⟨p, a2, rfl, rfl, k2, smss2⟩ : ∃ p a2, c2 = .Reno { r with phase := p } ∧ b2 = { b with ranges := q, again := a2 } ∧
      Kept { g with highest_ack := una, srtt_ns := srtt, rtt_var_ns := var, rto_ns := rto, control := .Reno { r with phase := p } }
        { b with ranges := q, again := a2 } ∧ f2.smss = g.mss_bytes := by
    split at ends
    · rename_i yes
      cases Completion.same ends
      have ordinary : (senderOf g b none).mode = .ordinary := by
        rw [← is]
        cases m <;> cases Completion.same which <;> first | rfl | cases yes
      exact ⟨r.phase, a, rfl, rfl, told _ _ (.inl ⟨rfl, rfl, .inl ordinary⟩), rfl⟩
    · split at ends
      · rename_i reached
        simp only [sack.bbr.set_phase, bind_ok] at ends
        obtain ⟨f3, restore, ends⟩ := Completion.bound ends
        cases Completion.same ends
        exact ⟨.CongestionAvoidance, 0#u64, rfl, rfl, told _ _ (.inr ⟨rfl, rfl, reached⟩), restored restore⟩
      · rename_i open'
        cases Completion.same ends
        have open' : ¬ r.recovery_high_sequence.val ≤ una.val := open'
        exact ⟨r.phase, a, rfl, rfl, told _ _ (.inl ⟨rfl, rfl, .inr (by omega)⟩), rfl⟩
  obtain ⟨last, -, run⟩ := Completion.bound run
  obtain ⟨⟨st5, ps5⟩, -, run⟩ := Completion.bound run
  -- A recovery begins, or none does.
  obtain ⟨⟨g3, b3, st6, f3⟩, starts, run⟩ := Completion.bound run
  try dsimp only at starts run
  obtain ⟨k3, frame3, smss3⟩ : Kept g3 b3 ∧ g3 = { g with highest_ack := una, srtt_ns := srtt, rtt_var_ns := var, rto_ns := rto, control := g3.control } ∧
      f3.smss = g.mss_bytes := by
    split at starts
    swap
    · cases Completion.same starts; exact ⟨k2, rfl, smss2⟩
    rename_i new
    have more : una.val < g.next_sequence.val := by
      by_contra over
      have none' : SackSpec.update una.val g.next_sequence.val (SackProof.Ring.view b.ranges) (SackProof.blocksOf ack.blocks) = [] := by
        rw [← stands.view]
        refine List.eq_nil_iff_forall_not_mem.mpr fun x mem => ?_
        have := within.low x mem
        have := within.high x mem
        have := within.sep.2 x mem
        omega
      have := flag.mp new
      rw [none'] at this
      exact absurd this (Nat.not_lt_zero _)
    obtain ⟨b5, -, starts⟩ := Completion.bound starts
    split at starts
    · cases Completion.same starts; exact ⟨k2, rfl, smss2⟩
    obtain ⟨m', -, starts⟩ := Completion.bound starts
    obtain ⟨b6, -, starts⟩ := Completion.bound starts
    split at starts
    swap
    · cases Completion.same starts; exact ⟨k2, rfl, smss2⟩
    obtain ⟨b7, -, starts⟩ := Completion.bound starts
    obtain ⟨⟨g4, b4, st7, b9⟩, enters, starts⟩ := Completion.bound starts
    cases Completion.same starts
    split at enters
    · obtain ⟨_, -, enters⟩ := Completion.bound enters
      obtain ⟨⟨g4, b4⟩, enter, enters⟩ := Completion.bound enters
      cases Completion.same enters
      obtain ⟨k3, frame⟩ := entered k2 more enter
      exact ⟨k3, frame, smss2⟩
    · cases Completion.same enters; exact ⟨k2, rfl, smss2⟩
  obtain ⟨⟨st8, f4, _⟩, model, run⟩ := Completion.bound run
  obtain ⟨⟨g5, b5, row5, out5⟩, acts, run⟩ := Completion.bound run
  simp only [uncurry] at run
  rw [timer_eq, bind_ok] at run
  cases Completion.same run
  obtain ⟨⟨kept, ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una', few, fits, sent, rto', runs⟩, same'⟩ := act_kept k3 ((updated model).trans (smss3.trans (by rw [frame3]))) empty acts
  have is' : g'.highest_ack = una := by rw [same', frame3]
  rw [frame3] at a1 a2 a3 a4 a5 a6 sent rto'
  refine ⟨by rw [is'], ⟨kept, ⟨a1, a2, a3, a4, a5, a6, ?_⟩, flight, by rw [is']; exact low, few, fun x mem => ?_, sent, fun pos => rto' (grows pos), runs⟩, by rw [is']; exact value⟩
  · rw [a7]
    unfold Beside at beside
    rw [beside]
  · obtain ⟨b1, b2, b3, b4⟩ := fits x mem
    rw [frame3] at b2 b4
    exact ⟨b1, b2, b3, b4⟩

end DispatchProof.BbrCall
