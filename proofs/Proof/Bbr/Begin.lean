import Proof.Bbr.Sent

/-!
# The start of a flow, and the departure events

`begin_spec` and `on_tick_spec` say that `begin` and `on_tick` of `executor/src/sack/bbr.rs` are those of
[Spec](Spec.lean). `depart_spec` and `arm_spec` say when the next packet leaves and which event is set for it.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf segmentOf timerAfter)
open SackSpec (Segment)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {flow : bbr.Flow} {tm : Option ℕ} {n : ℕ} {s : Sender}

/-! ## Is there a segment? -/

theorem has_next_spec (r : Rep g b tm) : sack.bbr.has_next g b = ok (pick (senderOf g b tm)).isSome := by
  obtain ⟨m, run, is⟩ := SackProof.mode_spec g b tm
  obtain ⟨recover, r1, v1⟩ := SackProof.recover_spec g.control
  obtain ⟨c, r2, v2⟩ := SackProof.candidate_spec r
  obtain ⟨l, r3, v3⟩ := SackProof.last_hole_spec (b := b) (una := g.highest_ack) (nxt := g.next_sequence) r.stands
  obtain ⟨h, r4, v4⟩ := SackProof.unsacked_spec r b.high_rxt
  have new : (senderOf g b tm).sendNew.isSome = decide (g.next_sequence.val < g.total_bytes.val) := by
    unfold SackSpec.Sender.sendNew senderOf
    dsimp only
    split <;> simp [*]
  unfold sack.bbr.has_next pick
  rw [← is]
  by_cases more : g.next_sequence < g.total_bytes
  · rw [ite_eq_left more]
    have some' : (senderOf g b tm).sendNew.isSome = true := by rw [new]; exact decide_eq_true more
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp some'
    cases m
    · simp only [SackProof.modeOf, e, Option.isSome_some]
    · simp only [SackProof.modeOf]
      rw [SackSpec.Sender.nextSeg_eq, e]
      split
      · split <;> rfl
      · rfl
    · simp only [SackProof.modeOf]
      unfold SackSpec.Sender.nextHole
      split
      · split
        · rfl
        · rw [e]; rfl
      · rw [e]; rfl
  · rw [ite_eq_right more, run, bind_ok]
    have none' : (senderOf g b tm).sendNew = none := by
      have : (senderOf g b tm).sendNew.isSome = false := by rw [new]; exact decide_eq_false more
      simpa using this
    cases m
    · simp only [SackProof.modeOf, none', Option.isSome_none]
    · simp only [SackProof.modeOf, r2, bind_ok]
      rw [SackSpec.Sender.nextSeg_eq, none', ← v2]
      cases c with
      | some x =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, Option.map_some]
        split <;> rfl
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        unfold SackSpec.Sender.rescueLast
        rw [show (senderOf g b tm).rescue = b.rescue.val from rfl, show (senderOf g b tm).una = g.highest_ack.val from rfl,
          show (senderOf g b tm).nxt = g.next_sequence.val from rfl, show (senderOf g b tm).sacked = SackProof.Ring.view b.ranges from rfl, ← v3]
        by_cases c1 : b.rescue < g.highest_ack
        · have c1' : b.rescue.val < g.highest_ack.val := c1
          rw [ite_eq_left c1, ite_eq_left c1', r3, bind_ok]
          cases l <;> rfl
        · have c1' : ¬ b.rescue.val < g.highest_ack.val := c1
          rw [ite_eq_right c1, ite_eq_right c1']
          rfl
    · simp only [SackProof.modeOf, lift, bind_ok, r4]
      unfold SackSpec.Sender.nextHole
      rw [show (senderOf g b tm).highRxt = b.high_rxt.val from rfl, ← v4]
      cases h with
      | none => simp only [Option.map_none, none', Option.isSome_none]
      | some x =>
        simp only [Option.map_some, r1, bind_ok]
        have e : (x.start < recover) ↔ (SackProof.pair x).1 < (senderOf g b tm).control.recover := by
          rw [show (senderOf g b tm).control.recover = recover.val from v1.symm]; rfl
        by_cases c1 : x.start < recover
        · rw [ite_eq_left (e.mp c1), decide_eq_true c1]; rfl
        · rw [ite_eq_right (fun c => c1 (e.mpr c)), decide_eq_false c1, none']; rfl

/-! ## The next departure -/

/-- **The time of the next departure** is that of the specification. -/
theorem depart_spec (h : Holds g b row tm n s) (hn : n ≤ topBudget) : ∃ o, sack.bbr.departure g b row = ok o ∧ o.map (·.val) = s.departure := by
  obtain ⟨l, good, st⟩ := h.whole.stands
  have free := has_room_eq st (small st h.room hn)
  obtain ⟨due, r1, v1⟩ := success (departure_spec st)
  have next : s.next.isSome = (pick (senderOf g b tm)).isSome := by rw [next_eq, h.tcp, Option.isSome_map]
  unfold sack.bbr.departure BbrSpec.Sender.departure
  rw [flow_of_eq g row h.reno, bind_ok, free, bind_ok, has_next_spec h.rep, next]
  cases s.room <;> cases (pick (senderOf g b tm)).isSome
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨none, by simp, rfl⟩
  · exact ⟨some due, by simp [r1], by simp [v1]⟩

/-- **The event for the next departure.** A new one is set if and only if the time differs from the last one that was set. -/
theorem arm_spec (h : Holds g b row tm n s) (hn : n ≤ topBudget) : ∃ o row', sack.bbr.arm g b row = ok (o, row') ∧
    row' = { row with armed_ns := row'.armed_ns } ∧ o.map (·.val) = s.departure.filter (fun d => decide (d ≠ row.armed_ns.val)) ∧
    row'.armed_ns = o.getD row.armed_ns := by
  obtain ⟨o, run, e⟩ := depart_spec h hn
  unfold sack.bbr.arm
  rw [run, bind_ok, ← e]
  cases o with
  | none => exact ⟨none, row, rfl, rfl, rfl, rfl⟩
  | some due =>
    dsimp only
    by_cases c : due = row.armed_ns
    · refine ⟨none, row, by simp [c], rfl, ?_, rfl⟩
      have c' : decide (due.val ≠ row.armed_ns.val) = false := by simp [c]
      rw [Option.map_some, Option.filter, c']; rfl
    · have c' : due.val ≠ row.armed_ns.val := fun x => c (UScalar.eq_of_val_eq x)
      refine ⟨some due, { row with armed_ns := due }, by simp only [bne_iff_ne, ne_eq, c, not_false_eq_true, ↓reduceIte], rfl, ?_, rfl⟩
      rw [Option.map_some, Option.filter, decide_eq_true c']; rfl

/-- The place of the last event is not part of the sender. -/
theorem Holds.armed (h : Holds g b row tm n s) (t : U64) : Holds g b { row with armed_ns := t } tm n s :=
  ⟨⟨h.rep, h.reno, h.tcp, h.whole, h.room, h.first, h.last, h.una, h.nxt, h.high, h.point, h.ranges, h.held, h.limited⟩, h.flight⟩

/-! ## The retransmission timer -/

theorem Core.timer (h : Core g b row tm n s) (tm' : Option ℕ) : Core g b row tm' n { s with tcp.timer := tm' } := by
  have w : ∀ {l}, Stands row.state (flowOf g row) l s → Stands row.state (flowOf g row) l { s with tcp.timer := tm' } := fun st =>
    ⟨st.seed, st.key, ⟨st.tcp.control, st.tcp.smss, st.tcp.cwnd, st.tcp.recovering⟩, st.conn, st.model, st.ring, st.extra, st.rest, st.round, st.full⟩
  obtain ⟨⟨l, good, st⟩, records, packets, examined, clear⟩ := h.whole
  exact ⟨h.rep.timer tm', h.reno, by rw [h.tcp]; rfl, ⟨⟨l, good, w st⟩, records, packets, examined, clear⟩, (by have q := h.room; cases q; constructor <;> assumption), h.first, h.last,
    h.una, h.nxt, h.high, h.point, h.ranges, h.held, h.limited⟩

theorem Holds.timer (h : Holds g b row tm n s) (tm' : Option ℕ) : Holds g b row tm' n { s with tcp.timer := tm' } :=
  ⟨h.toCore.timer tm', h.flight⟩

/-- **The timer after a step.** -/
theorem timer_after_spec (h : Holds g b row tm n s) (restart : Bool) (out : alloc.vec.Vec sack.Segment) (now : ℕ) :
    ∃ a, sack.bbr.timer_after g restart (alloc.vec.Vec.deref out) = ok a ∧
      s.tcp.setTimer now restart (out.val.map segmentOf) = { s.tcp with timer := timerAfter a (now + g.rto_ns.val) tm } := by
  have run := SackProof.sends_spec g.highest_ack (alloc.vec.Vec.deref out) out.val.length 0#usize (by simp [alloc.vec.Vec.deref])
  have list : (out.val.map segmentOf).any (fun x => x.start == g.highest_ack.val) = out.val.any fun x => x.start.val == g.highest_ack.val := by
    rw [List.any_map]; rfl
  rw [show ((alloc.vec.Vec.deref out).val.drop (0#usize : Usize).val) = out.val by simp [alloc.vec.Vec.deref], ← list] at run
  unfold sack.bbr.timer_after SackSpec.Sender.setTimer sack.sends
  rw [h.tcp]
  simp only [show (senderOf g b tm).nxt = g.next_sequence.val from rfl, show (senderOf g b tm).una = g.highest_ack.val from rfl,
    show (senderOf g b tm).rto = g.rto_ns.val from rfl, show (senderOf g b tm).timer = tm from rfl]
  by_cases c1 : g.next_sequence ≤ g.highest_ack
  · have c1' : g.next_sequence.val ≤ g.highest_ack.val := c1
    exact ⟨.Stop, by rw [ite_eq_left c1], by rw [ite_eq_left c1']; rfl⟩
  have c1' : ¬ g.next_sequence.val ≤ g.highest_ack.val := c1
  rw [ite_eq_right c1, ite_eq_right c1']
  cases restart
  · simp only [Bool.false_eq_true, ↓reduceIte, run, bind_ok, Bool.false_or]
    cases (out.val.map segmentOf).any fun x => x.start == g.highest_ack.val
    · exact ⟨.Keep, rfl, rfl⟩
    · exact ⟨.Restart, rfl, rfl⟩
  · exact ⟨.Restart, rfl, rfl⟩

/-! ## The event of a departure -/

theorem Holds.mid (h : Holds g b row tm n s) : Mid g b row (flowOf g row) tm n s := by
  obtain ⟨r, reno⟩ := h.reno
  have e : pour g (flowOf g row).cwnd = g := by
    rw [pour_reno reno]
    show { g with control := .Reno { r with cwnd_bytes := windowIn g.control } } = g
    rw [reno]
    show { g with control := .Reno r } = g
    rw [← reno]
  exact ⟨by rw [e]; exact h.toCore, by rw [e]⟩

/-- **An event at the time of the next departure sends the packet. At any other time nothing changes.** -/
theorem on_tick_spec (h : Holds g b row tm n s) (now : U64) (fits : Within s n (sendCost s) now.val) (pace : Paces s now.val)
    (out : alloc.vec.Vec sack.Segment) (empty : out.val = []) :
    ∃ a g' b' row' out', sack.bbr.on_tick g b row now out = ok (a, g', b', row', out') ∧
      out'.val.map segmentOf = (s.onTick now.val).2 ∧ Still g g' row row' ∧
      (s.departure = some now.val → Holds g' b' row' (timerAfter a (now.val + g'.rto_ns.val) tm) (n + sendCost s) (s.onTick now.val).1) ∧
      (s.departure ≠ some now.val → a = .Keep ∧ g' = g ∧ b' = b ∧ row' = row ∧ out' = out ∧ s.onTick now.val = (s, [])) := by
  obtain ⟨o, run, e⟩ := depart_spec h (by have := fits.budget; omega)
  have test : (core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) o (some now)) =
      ok (decide (s.departure ≠ some now.val)) := by
    rw [← e]
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    cases o with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    | some x =>
      by_cases c : x = now
      · simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU64, c]
      · have c' : x.val ≠ now.val := fun y => c (UScalar.eq_of_val_eq y)
        simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU64, c, c']
  unfold sack.bbr.on_tick BbrSpec.Sender.onTick
  rw [run, bind_ok, test, bind_ok]
  by_cases c : s.departure = some now.val
  · obtain ⟨g', b', row', out', r1, holds, list, still⟩ := act_spec h.mid fits.budget now fits.early fits.few pace out (by rw [empty]; simp; scalar_tac)
    obtain ⟨a, r2, timer⟩ := timer_after_spec holds false out' now.val
    rw [empty, List.map_nil, List.nil_append] at list
    rw [list] at timer
    refine ⟨a, g', b', row', out', ?_, ?_, still, fun _ => ?_, fun x => absurd c x⟩
    · simp only [c, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, flow_of_eq g row h.reno, bind_ok, r1, uncurry_apply_pair, r2]
    · rw [ite_eq_left c, list]; rfl
    · rw [ite_eq_left c]
      show Holds g' b' row' _ _ { (s.act now.val).1 with tcp := (s.act now.val).1.tcp.setTimer now.val false (s.act now.val).2 }
      rw [timer]
      exact holds.timer _
  · refine ⟨.Keep, g, b, row, out, ?_, ?_, .refl g row, fun x => absurd x c, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ite_eq_right c⟩⟩
    · simp only [c, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    · rw [ite_eq_right c, empty]; rfl

end BbrProof
