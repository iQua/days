import Proof.Dispatch.BbrTables

/-! # What a start of a sender with BBR claims, whatever its scoreboard is

A stage can start several senders in one event. Which attempt a later sender still claims has to hold without what
[BbrBoards](BbrBoards.lean) says of the rows. It needs only the bytes in flight of the sender. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open RustTime.image (HostState TcpAckHeader)
open RustTime.scalar.host.bbr (Step)
open SackProof (Gen segmentOf)
open BbrProof BbrProof.Host

/-- `leave` writes the window and the copies of three fields. -/
private theorem leaves {g g' : Gen} {row row' : BbrProof.Row} {flow : bbr.Flow} (run : sack.bbr.leave g row flow = ok (g', row')) :
    Frame g g' row row' ∧ g'.highest_ack.val + g'.bytes_in_flight.val = g'.next_sequence.val ∧ g'.highest_ack = g.highest_ack ∧
      g'.next_sequence = g.next_sequence := by
  unfold sack.bbr.leave sack.settle at run
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨g1, settle, run⟩ := Completion.bound run
  obtain ⟨i, minus, settle⟩ := Completion.bound settle
  obtain ⟨_, -, settle⟩ := Completion.bound settle
  obtain ⟨_, -, settle⟩ := Completion.bound settle
  cases Completion.same settle
  cases Completion.same run
  obtain ⟨le, value⟩ := Sizes.minus minus
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by dsimp only at le value ⊢; omega, rfl, rfl⟩

private theorem new_rests {g g' : Gen} (run : sack.send_new g = ok (none, g')) : g' = g := by
  unfold sack.send_new at run
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, -, run⟩ := Completion.bound run
    obtain ⟨_, -, run⟩ := Completion.bound run
    obtain ⟨_, -, run⟩ := Completion.bound run
    cases Completion.same run

/-- **A sender without a segment to send stays as it is.** -/
theorem take_rests {g g' : Gen} {b b' : SackProof.Board} (run : sack.bbr.take_next g b = ok (none, g', b')) : g' = g := by
  unfold sack.bbr.take_next at run
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨m, -, run⟩ := Completion.bound run
  cases m with
  | Ordinary =>
    obtain ⟨⟨o, g1⟩, new, run⟩ := Completion.bound run
    cases Completion.same run
    exact new_rests new
  | Recovery =>
    obtain ⟨⟨o, b1, g1⟩, next, run⟩ := Completion.bound run
    cases Completion.same run
    unfold sack.SackSender.next_in_recovery at next
    obtain ⟨c, -, next⟩ := Completion.bound next
    cases c with
    | none =>
      obtain ⟨⟨o, g2⟩, new, next⟩ := Completion.bound next
      cases o with
      | some => cases Completion.same next
      | none =>
        obtain ⟨⟨_, _⟩, -, next⟩ := Completion.bound next
        cases Completion.same next
        exact new_rests new
    | some hole =>
      obtain ⟨lost, -, next⟩ := Completion.bound next
      split at next
      · obtain ⟨⟨_, _⟩, -, next⟩ := Completion.bound next
        cases Completion.same next
      · obtain ⟨⟨o, g2⟩, new, next⟩ := Completion.bound next
        cases o with
        | some => cases Completion.same next
        | none =>
          obtain ⟨⟨_, _⟩, -, next⟩ := Completion.bound next
          cases Completion.same next
  | AfterTimeout =>
    obtain ⟨⟨o, b1, g1⟩, next, run⟩ := Completion.bound run
    cases Completion.same run
    unfold sack.SackSender.next_after_timeout at next
    obtain ⟨_, -, next⟩ := Completion.bound next
    obtain ⟨c, -, next⟩ := Completion.bound next
    have last : ∀ {b1 : SackProof.Board} {g' : Gen}, (do let (o1, sender1) ← sack.send_new g; ok (o1, b, sender1)) = ok (none, b1, g') → g' = g := by
      intro b1 g' next
      obtain ⟨⟨o, g2⟩, new, next⟩ := Completion.bound next
      cases Completion.same next
      exact new_rests new
    cases c with
    | none => exact last next
    | some hole =>
      dsimp only at next
      split at next
      · obtain ⟨_, -, next⟩ := Completion.bound next
        obtain ⟨⟨_, _⟩, -, next⟩ := Completion.bound next
        cases Completion.same next
      · exact last next

private theorem acts {g g' : Gen} {b b' : SackProof.Board} {row row' : BbrProof.Row} {flow : bbr.Flow} {now : U64} {out out' : alloc.vec.Vec sack.Segment}
    (run : sack.bbr.act g b row flow now out = ok (g', b', row', out')) :
    Frame g g' row row' ∧ g'.highest_ack.val + g'.bytes_in_flight.val = g'.next_sequence.val ∧ g'.highest_ack = g.highest_ack ∧
      (out'.val = [] → g'.next_sequence = g.next_sequence) := by
  unfold sack.bbr.act at run
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨⟨g1, b1, row1, flow1, out1⟩, choose, run⟩ := Completion.bound run
  obtain ⟨⟨g2, row2⟩, left', run⟩ := Completion.bound run
  cases Completion.same run
  obtain ⟨F, flight, una, nxt⟩ := leaves left'
  have none' : (g1, b', row1, flow1, out') = (g, b, row, flow, out) → Frame g g' row row' ∧
      g'.highest_ack.val + g'.bytes_in_flight.val = g'.next_sequence.val ∧ g'.highest_ack = g.highest_ack ∧ (out'.val = [] → g'.next_sequence = g.next_sequence) := fun e => by
    cases e; exact ⟨F, flight, una, fun _ => nxt⟩
  split at choose
  swap
  · exact none' (Completion.same choose).symm
  obtain ⟨_, -, choose⟩ := Completion.bound choose
  split at choose
  swap
  · exact none' (Completion.same choose).symm
  obtain ⟨⟨o, g3, b3⟩, take, choose⟩ := Completion.bound choose
  obtain ⟨⟨r5, f5, o5⟩, sends, choose⟩ := Completion.bound choose
  cases Completion.same choose
  obtain ⟨n, rfl⟩ := BbrProof.take_next_frame take
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := F
  cases o with
  | none =>
    cases Completion.same sends
    have same' := congrArg (·.next_sequence) (take_rests take)
    exact ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, flight, una, fun _ => nxt.trans same'⟩
  | some x =>
    obtain ⟨⟨_, _⟩, -, sends⟩ := Completion.bound sends
    obtain ⟨⟨_, _⟩, note, sends⟩ := Completion.bound sends
    obtain ⟨_, -, sends⟩ := Completion.bound sends
    obtain ⟨_, push, sends⟩ := Completion.bound sends
    cases Completion.same sends
    obtain ⟨-, still⟩ := noted note
    refine ⟨⟨f1, f2, f3, f4, f5, f6, by rw [f7, still]⟩, flight, una, fun empty => ?_⟩
    have := Route.pushed push
    rw [this] at empty; simp at empty

/-- **What `begin` does**, whatever the scoreboard is. -/
private theorem begins {g g' : Gen} {b b' : SackProof.Board} {row row' : BbrProof.Row} {now : U64} {out out' : alloc.vec.Vec sack.Segment}
    (run : sack.bbr.begin g b row now out = ok (g', b', row', out')) :
    Frame g g' row row' ∧ g'.highest_ack.val + g'.bytes_in_flight.val = g'.next_sequence.val ∧ g'.highest_ack = g.highest_ack ∧
      (out'.val = [] → g'.next_sequence = g.next_sequence) := by
  unfold sack.bbr.begin at run
  obtain ⟨_, -, run⟩ := Completion.bound run
  obtain ⟨_, -, run⟩ := Completion.bound run
  split at run
  · obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, rest⟩ := acts run
    exact ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, rest⟩
  · obtain ⟨⟨_, _⟩, note, run⟩ := Completion.bound run
    obtain ⟨⟨_, _⟩, left', run⟩ := Completion.bound run
    cases Completion.same run
    obtain ⟨-, still⟩ := noted note
    obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, flight, una, nxt⟩ := leaves left'
    exact ⟨⟨f1, f2, f3, f4, f5, f6, by rw [f7, still]⟩, flight, una, fun _ => nxt⟩

/-- **A start claims only an old attempt or a packet that it sends.** `s` and `u` are the counters before and after it. -/
theorem start_claims {src : Source} {g g' : Generator} {s : Tcp} {next next' sourced sourced' : U64} {o o' : HostArm.Scores} {step : Step}
    (own : g.flow = src.flow) (kind : g.kind = .Tcp s) (before : s.highest_ack.val + s.bytes_in_flight.val = s.next_sequence.val)
    (run : scalar.host.bbr.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    ∃ u, g'.kind = .Tcp u ∧ u.highest_ack.val + u.bytes_in_flight.val = u.next_sequence.val ∧
      (u.bytes_in_flight.val ≠ 0 → (s.bytes_in_flight.val ≠ 0 ∧ u.last_attempt = s.last_attempt) ∨ ∃ q ∈ step.plan.packets.val, q.id = u.last_attempt) ∧
      ∀ e, u.active_timer = some e → s.active_timer = some e ∨ (e.attempt = u.last_attempt ∧ u.bytes_in_flight.val ≠ 0) := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran (by simp [TcpTimeout.lone]) own kind run
  rw [start_eq at'] at run
  obtain ⟨⟨t, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, flight, una, nxt⟩ := begins rule
  obtain ⟨c, _, L, time, shape, -, -, -⟩ := closing_left (a := a) (old := a.tcp.active_timer) (arrivals := 0) (by omega) (.inl ⟨f6, rfl⟩)
    ⟨f1, f2, f3⟩ f4 f5 f7 rfl rfl run
  have gens := congrArg (fun h : HostState => h.generators.val) L.frame
  obtain rfl : g' = c.gen := by simpa [TcpTimeout.lone, place, alloc.vec.Vec.set_val_eq] using gens
  have e1 : c.tcp.highest_ack = t.highest_ack := by rw [shape]
  have e2 : c.tcp.next_sequence = t.next_sequence := by rw [shape]
  have e3 : c.tcp.bytes_in_flight = t.bytes_in_flight := by rw [shape]
  refine ⟨c.tcp, by rw [L.gen]; rfl, by rw [e1, e2, e3]; exact flight, fun some' => ?_, fun e is => ?_⟩
  · rw [L.last]
    unfold lastAttempt
    cases top : step.plan.packets.val.getLast? with
    | some p => exact .inr ⟨p, List.mem_of_getLast? top, rfl⟩
    | none =>
      have none' : out.val = [] := by
        have := L.length
        rw [List.getLast?_eq_none_iff.mp top] at this
        simpa using this.symm
      have := congrArg UScalar.val (nxt none')
      have := congrArg UScalar.val una
      rw [e3] at some'
      exact .inl ⟨by omega, rfl⟩
  · rcases L.timer with ⟨same', _⟩ | ⟨same', over⟩
    · exact .inl (same'.symm.trans is)
    · have new := L.new e (same'.trans is)
      rw [closing_superseded run] at over
      have was : t.active_timer = none := by
        rw [f6]
        cases old : a.tcp.active_timer with
        | none => rfl
        | some => rw [old] at over; cases over
      have full : ¬t.next_sequence.val ≤ t.highest_ack.val := fun empty => by
        simp [requested, deadline, is, was, empty] at time
      exact .inr ⟨UScalar.eq_of_val_eq (congrArg TcpHost.Timer.attempt new), by rw [e3]; omega⟩

open HostArm (tickersOf scores) in
/-- **The senders with BBR and the packets of their departure events stay at a start**, and the start asks for no departure event but that of its
    own flow. -/
theorem start_tickers {src : Source} {g g' : Generator} {s : Tcp} {next next' sourced sourced' : U64} {o o' : HostArm.Scores} {step : Step}
    (own : g.flow = src.flow) (kind : g.kind = .Tcp s) (before : s.highest_ack.val + s.bytes_in_flight.val = s.next_sequence.val)
    (run : scalar.host.bbr.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    tickersOf o' = tickersOf o ∧ ∀ c ∈ step.departure, (src.flow, c.payload) ∈ tickersOf o := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran (by simp [TcpTimeout.lone]) own kind run
  rw [start_eq at'] at run
  obtain ⟨⟨t, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, flight, -, -⟩ := begins rule
  obtain ⟨c, _, L, -⟩ := closing_left (a := a) (old := a.tcp.active_timer) (arrivals := 0) (by omega) (.inl ⟨f6, rfl⟩)
    ⟨f1, f2, f3⟩ f4 f5 f7 rfl rfl run
  obtain ⟨u, bbr, entries⟩ := at'.bbr
  have token : c.row.token = a.row.token := by rw [L.row]
  have first : tickersOf o = tickersOf (scores (TcpTimeout.lone a.gen next sourced o).tcp_receivers) := by simp [TcpTimeout.lone]
  have last : tickersOf o' = tickersOf (scores (TcpTimeout.lone g' next' sourced' o').tcp_receivers) := by simp [TcpTimeout.lone]
  rw [first, last]
  constructor
  · rw [L.frame, at'.mode]
    simp [tickersOf, scores, BbrProof.Host.place, BbrProof.Host.tableOf, bbr, entries, token]
  · intro x mem
    rw [L.event x mem, at'.mode]
    simp [tickersOf, scores, bbr, entries]

end DispatchProof.BbrCall
