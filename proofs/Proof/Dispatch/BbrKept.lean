import Proof.Dispatch.BbrFlow
import Proof.Dispatch.BbrRow

/-! # What each step of a BBR sender keeps, on every successful call

`OnSpec/BbrSteps.lean` says which step of the specification a call takes, within the limits of `Proof/Bbr`. The facts here need no limit:
the scoreboard still describes the sender, at most one packet leaves, it lies within the flow, and new data starts at SND.NXT. The model of
BBR decides when a packet leaves and how large the window is, and nothing here reads either. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open Sizes (Holds)
open SackProof (Gen Board Rep senderOf controlOf segmentOf)
open BbrProof (Row Edge)
open BbrProof.Host (freshBytes)

variable {g g' : Gen} {b b' : Board} {row row' : Row} {flow flow' : bbr.Flow} {now : U64} {out out' : alloc.vec.Vec sack.Segment}

/-- The segment leaves whole and new data starts at SND.NXT. `n` is SND.NXT after it. -/
structure Fits (g : Gen) (n : ℕ) (x : sack.Segment) : Prop where
  least : 1 ≤ x.size.val
  most : x.size.val ≤ g.mss_bytes.val
  within : x.start.val + x.size.val ≤ n
  fresh : x.again = false → x.start = g.next_sequence

/-- What a rule leaves alone. -/
structure Frame (g g' : Gen) (row row' : Row) : Prop where
  total : g'.total_bytes = g.total_bytes
  mss : g'.mss_bytes = g.mss_bytes
  ack : g'.ack_size_bytes = g.ack_size_bytes
  last : g'.last_attempt = g.last_attempt
  generation : g'.timer_generation = g.timer_generation
  active : g'.active_timer = g.active_timer
  row : row' = { row with state := row'.state, first := row'.first, «end» := row'.end, packets := row'.packets }

/-- **What a rule does.** -/
structure Acted (g : Gen) (row : Row) (g' : Gen) (b' : Board) (row' : Row) (out : List sack.Segment) : Prop where
  kept : Kept g' b'
  frame : Frame g g' row row'
  flight : g'.bytes_in_flight.val = g'.next_sequence.val - g'.highest_ack.val
  una : g.highest_ack.val ≤ g'.highest_ack.val
  few : out.length ≤ 1
  fits : ∀ x ∈ out, Fits g g'.next_sequence.val x
  sent : g'.next_sequence.val = g.next_sequence.val + freshBytes (out.map segmentOf)
  rto : 0 < g.rto_ns.val → 0 < g'.rto_ns.val
  /-- After a packet some data is in flight. -/
  runs : out ≠ [] → g'.highest_ack.val < g'.next_sequence.val

/-! ## The choice of SACK -/

open SackSpec.Sender in
/-- A segment ends below the new SND.NXT. New data starts at the old one. -/
theorem picked_within {t t' : SackSpec.Sender} {x : SackSpec.Segment} (sound : t.Sound) (e : BbrProof.pick t = some (t', x)) :
    Step t t' x ∧ x.start + x.size ≤ t'.nxt ∧ t.una < t'.nxt ∧ t'.limited = t.limited ∧
      ((x.again = false ∧ x.start = t.nxt ∧ t.nxt < t.total ∧ t'.nxt = min (t.nxt + t.smss) t.total ∧ x.start + x.size = t'.nxt) ∨ (x.again = true ∧ t'.nxt = t.nxt)) := by
  have pos := sound.smss
  have una := sound.una
  have fresh : ∀ {q}, t.sendNew = some q → Step t q.1 q.2 ∧ q.2.start + q.2.size ≤ q.1.nxt ∧ t.una < q.1.nxt ∧ q.1.limited = t.limited ∧
      ((q.2.again = false ∧ q.2.start = t.nxt ∧ t.nxt < t.total ∧ q.1.nxt = min (t.nxt + t.smss) t.total ∧ q.2.start + q.2.size = q.1.nxt) ∨ (q.2.again = true ∧ q.1.nxt = t.nxt)) := by
    rintro ⟨q1, q2⟩ n
    obtain ⟨step, rfl, rfl⟩ := sendNew_step sound n
    have more : t.nxt < t.total := by
      unfold sendNew at n
      split at n
      · assumption
      · cases n
    refine ⟨step, ?_, by show t.una < min (t.nxt + t.smss) t.total; omega, rfl, .inl ⟨rfl, rfl, more, rfl, by
      show t.nxt + (min (t.nxt + t.smss) t.total - t.nxt) = min (t.nxt + t.smss) t.total; omega⟩⟩
    show t.nxt + (min (t.nxt + t.smss) t.total - t.nxt) ≤ min (t.nxt + t.smss) t.total
    omega
  have again : ∀ {r : SackSpec.Range}, t.una ≤ r.1 → t.highRxt ≤ r.1 → r.1 < r.2 → r.2 ≤ t.nxt → (t.mode = .afterTimeout → r.2 ≤ t.control.recover) →
      let q := t.resend (t.upTo r)
      Step t q.1 q.2 ∧ q.2.start + q.2.size ≤ q.1.nxt ∧ t.una < q.1.nxt ∧ q.1.limited = t.limited ∧
        ((q.2.again = false ∧ q.2.start = t.nxt ∧ t.nxt < t.total ∧ q.1.nxt = min (t.nxt + t.smss) t.total ∧ q.2.start + q.2.size = q.1.nxt) ∨ (q.2.again = true ∧ q.1.nxt = t.nxt)) := by
    intro r low beyond inner high after
    refine ⟨resend_step sound low beyond inner high after, ?_, by show t.una < t.nxt; omega, rfl, .inr ⟨rfl, rfl⟩⟩
    show r.1 + (min (r.1 + t.smss) r.2 - r.1) ≤ t.nxt
    omega
  unfold BbrProof.pick at e
  split at e
  · rename_i mode
    have inRec := mode_recovery.mp mode
    have hole : ∀ {r}, t.candidate = some r → some (t.resend (t.upTo r)) = some (t', x) → _ := fun {r} c (e : some (t.resend (t.upTo r)) = some (t', x)) => by
      have w := unsacked_bounds sound (candidate_some c)
      have q := again w.1 w.2.1 w.2.2.1 w.2.2.2.1 (by rw [mode]; simp)
      rw [Option.some.inj e] at q
      exact q
    rw [nextSeg_eq] at e
    split at e
    · rename_i c
      split at e
      · exact hole c e
      · split at e
        · rename_i n; exact fresh (n.trans e)
        · exact hole c e
    · split at e
      · rename_i n; exact fresh (n.trans e)
      · refine ⟨rescue_step sound inRec e, ?_⟩
        unfold rescueLast at e
        split at e
        swap
        · cases e
        obtain ⟨q, found, eq⟩ := Option.map_eq_some_iff.mp e
        injection eq with e1 e2
        subst e1 e2
        have w := SackSpec.holes_bounds sound.asc q (List.mem_of_getLast? found)
        refine ⟨?_, by show t.una < t.nxt; omega, rfl, .inr ⟨rfl, rfl⟩⟩
        show max q.1 (q.2 - t.smss) + (q.2 - max q.1 (q.2 - t.smss)) ≤ t.nxt
        omega
  · unfold nextHole at e
    split at e
    · rename_i r c
      have w := unsacked_bounds sound c
      split at e
      · have q := again (r := (r.1, min r.2 t.control.recover)) w.1 w.2.1 (by dsimp only; omega) (by dsimp only; omega) fun _ => min_le_right _ _
        rw [Option.some.inj e] at q
        exact q
      · exact fresh e
    · exact fresh e
  · exact fresh e

/-! ## One departure -/

theorem Kept.window (k : Kept g b) (w : U64) : ∃ r, g.control = .Reno r ∧
    ∀ tm, Rep { g with control := .Reno { r with cwnd_bytes := w } } b tm := by
  obtain ⟨r, reno, -⟩ := k.reno
  refine ⟨r, reno, fun tm => BbrProof.Rep.window (k.rep tm) (by rw [reno]; rfl) (by rw [reno]; rfl) (by rw [reno]; rfl) ?_⟩
  have := (k.rep tm).ready
  rw [reno] at this
  exact this

/-- `leave` writes the window and the copies of three fields. -/
theorem left (k : Kept g b) (run : sack.bbr.leave g row flow = ok (g', row')) :
    Kept g' b ∧ Frame g g' row row' ∧ g'.bytes_in_flight.val = g'.next_sequence.val - g'.highest_ack.val ∧ g'.highest_ack = g.highest_ack ∧
      g'.next_sequence = g.next_sequence ∧ g'.rto_ns = g.rto_ns := by
  obtain ⟨r, reno, rep⟩ := k.window flow.cwnd
  obtain ⟨r', reno', recover⟩ := k.reno
  cases reno.symm.trans reno'
  unfold sack.bbr.leave sack.set_window sack.settle tcp.TcpCongestionControl.duplicate_acks tcp.TcpCongestionControl.recovery_high_sequence at run
  obtain ⟨q, -, run⟩ := Completion.bound run
  rw [reno] at run
  simp only [bind_ok] at run
  obtain ⟨g1, settle, run⟩ := Completion.bound run
  obtain ⟨i, minus, settle⟩ := Completion.bound settle
  cases Completion.same settle
  cases Completion.same run
  have value := (Sizes.minus minus).2
  refine ⟨⟨fun tm => ?_, ⟨_, rfl, recover⟩, k.limited, k.edge⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, value, rfl, rfl, rfl⟩
  obtain ⟨good, sound, ready, mss, room, again⟩ := rep tm
  exact ⟨good, sound, ready, mss, room, again⟩

/-- **`act` sends at most one packet.** -/
theorem act_kept (k : Kept g b) (smss : flow.smss = g.mss_bytes) (empty : out.val = [])
    (run : sack.bbr.act g b row flow now out = ok (g', b', row', out')) :
    Acted g row g' b' row' out'.val ∧ g'.highest_ack = g.highest_ack := by
  unfold sack.bbr.act at run
  obtain ⟨open', -, run⟩ := Completion.bound run
  obtain ⟨⟨g1, b1, row1, flow1, out1⟩, choose, run⟩ := Completion.bound run
  obtain ⟨⟨g2, row2⟩, leaves, run⟩ := Completion.bound run
  cases Completion.same run
  -- Without a packet only `leave` runs.
  have none' : (g1, b', row1, flow1, out') = (g, b, row, flow, out) →
      Acted g row g' b' row' out'.val ∧ g'.highest_ack = g.highest_ack := by
    intro e
    cases e
    obtain ⟨kept, frame, flight, una, nxt, rto⟩ := left k leaves
    refine ⟨⟨kept, frame, flight, by rw [una], by rw [empty]; simp, by rw [empty]; simp, by rw [empty, nxt]; rfl, by rw [rto]; exact id, fun some' => absurd empty some'⟩, una⟩
  split at choose
  swap
  · exact none' (Completion.same choose).symm
  obtain ⟨due, -, choose⟩ := Completion.bound choose
  split at choose
  swap
  · exact none' (Completion.same choose).symm
  obtain ⟨⟨o, g3, b3⟩, take, choose⟩ := Completion.bound choose
  obtain ⟨o', g4, b4, take', picks, -, stay⟩ := BbrProof.take_next_spec (k.rep none)
  cases Completion.same (take.symm.trans take')
  cases o with
  | none =>
    obtain ⟨⟨r5, f5, o5⟩, same', choose⟩ := Completion.bound choose
    cases Completion.same same'
    have final := (Completion.same choose).symm
    obtain ⟨rfl, rfl⟩ := stay rfl
    exact none' final
  | some x =>
  have rep3 : ∀ tm, Rep g3 b3 tm := fun tm => by
    obtain ⟨o', g4, b4, take', -, rep, -⟩ := BbrProof.take_next_spec (k.rep tm)
    cases Completion.same (take.symm.trans take')
    exact rep
  obtain ⟨n, frame3⟩ := BbrProof.take_next_frame take
  obtain ⟨step, within, ahead, limited, how⟩ := picked_within (k.rep none).sound picks
  have t1 : (senderOf g3 b3 none).nxt = n.val := by rw [frame3]; rfl
  have t2 : (senderOf g b none).nxt = g.next_sequence.val := rfl
  have t3 : (senderOf g b none).total = g.total_bytes.val := rfl
  have t4 : (senderOf g b none).smss = g.mss_bytes.val := (k.rep none).mss.symm
  rw [t1, t2, t3, t4] at how
  rw [t1] at within ahead
  have size := step.size
  have most := step.most
  rw [t4] at most
  have pos : 0 < g.mss_bytes.val := by have := (k.rep none).sound.smss; rwa [t4] at this
  have top : n.val ≤ g.total_bytes.val := by have := (rep3 none).sound.nxt; rw [t1] at this; rw [frame3] at this; exact this
  change x.start.val + x.size.val ≤ n.val at within
  change 1 ≤ x.size.val at size
  change x.size.val ≤ g.mss_bytes.val at most
  -- The packet that ends with the segment.
  obtain ⟨⟨r5, f5, o5⟩, sends, choose⟩ := Completion.bound choose
  obtain ⟨⟨index, whole⟩, packet, sends⟩ := Completion.bound sends
  obtain ⟨⟨r6, f6⟩, note, sends⟩ := Completion.bound sends
  obtain ⟨i1, times, sends⟩ := Completion.bound sends
  obtain ⟨o6, push, sends⟩ := Completion.bound sends
  cases Completion.same sends
  cases Completion.same choose
  obtain ⟨f6s, r6s⟩ := noted note
  have below : g.total_bytes.val < 18446744073709551616 := BbrProof.u64_lt _
  have w := BbrProof.whole_packet_spec x.start x.size flow.smss size (by rw [smss]; omega) (lt_of_le_of_lt (within.trans top) below)
  rw [packet] at w
  obtain ⟨v1, v2⟩ := (WP.spec_ok _).mp w
  dsimp only at v1 v2
  rw [smss] at v1 v2
  have start : i1.val = index.val * g.mss_bytes.val := by
    have v := UScalar.mul_equiv index flow1.smss
    rw [show UScalar.mul index flow1.smss = ok i1 from times] at v
    change _ ∧ i1.val = _ ∧ _ at v
    rw [v.2.1, f6s, smss]
  have div := Nat.div_add_mod (x.start.val + x.size.val - 1) g.mss_bytes.val
  have mod := Nat.mod_lt (x.start.val + x.size.val - 1) pos
  rw [Nat.mul_comm, ← v1] at div
  rw [← v1] at v2
  have pushed : out'.val = [{ x with start := i1, size := whole }] := by rw [Route.pushed push, empty]; rfl
  have k3 : Kept g1 b' := by
    obtain ⟨r, reno, recover⟩ := k.reno
    have grows : g.next_sequence.val ≤ n.val := by rcases how with ⟨-, -, less, e, -⟩ | ⟨-, e⟩ <;> omega
    refine ⟨rep3, ⟨r, by rw [frame3]; exact reno, by rw [frame3]; exact recover.trans grows⟩, ?_, ?_⟩
    · exact Eq.trans limited k.limited
    · rw [frame3]
      show Edge g.mss_bytes.val g.total_bytes.val n.val
      rcases how with ⟨-, -, less, e, -⟩ | ⟨-, e⟩
      · obtain ⟨m, at'⟩ := k.edge.start less
        rw [e, at']; exact Edge.stop
      · rw [e]; exact k.edge
  obtain ⟨kept, frame, flight, una, nxt, rto⟩ := left k3 leaves
  have nxt' : g'.next_sequence.val = n.val := by rw [nxt, frame3]
  have first : x.again = false → i1.val = g.next_sequence.val ∧ n.val = g.next_sequence.val + whole.val := by
    intro new
    rcases how with ⟨-, at', less, e, whole'⟩ | ⟨old, -⟩
    · change x.start.val = _ at at'
      obtain ⟨m, mul⟩ := k.edge.start less
      have eq : index.val = m := by
        rw [v1, Nat.div_eq_iff pos]
        rw [at', mul]
        generalize m * g.mss_bytes.val = base
        have s1 : 1 ≤ x.size.val := size
        have s2 : x.size.val ≤ g.mss_bytes.val := most
        clear * - s1 s2
        constructor <;> omega
      rw [start, eq, ← mul]
      refine ⟨rfl, ?_⟩
      rw [v2, eq, ← mul]
      have : x.start.val + x.size.val = n.val := whole'
      omega
    · change x.again = true at old
      rw [new] at old; cases old
  refine ⟨⟨kept, ?_, flight, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := frame
    rw [frame3] at a1 a2 a3 a4 a5 a6
    refine ⟨a1, a2, a3, a4, a5, a6, a7.trans ?_⟩
    rw [r6s]
  · rw [una, frame3]
  · rw [pushed]; simp
  · rw [pushed]
    intro y mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨?_, ?_, ?_, fun new => UScalar.eq_of_val_eq (first new).1⟩
    · show 1 ≤ whole.val; omega
    · show whole.val ≤ _; omega
    · show i1.val + whole.val ≤ _; omega
  · rw [pushed, nxt']
    show n.val = _ + (if x.again then 0 else whole.val) + 0
    cases again : x.again with
    | false => rw [(first again).2]; simp
    | true =>
      rcases how with ⟨new, -⟩ | ⟨-, e⟩
      · change x.again = false at new
        rw [again] at new; cases new
      · rw [e]; simp
  · rw [rto, frame3]; exact id
  · rw [una, frame3, nxt']; exact ahead
  · rw [una, frame3]

/-! ## The four events -/

theorem Kept.reads (k : Kept g b) (row : Row) : sack.bbr.flow_of g row = ok (BbrProof.flowOf g row) := by
  obtain ⟨r, reno, -⟩ := k.reno
  exact BbrProof.flow_of_eq g row ⟨r, reno⟩

/-- The timer after a step. `restart` is set if the ACK moved SND.UNA. -/
def turned (g : Gen) (restart : Bool) (out : List sack.Segment) : sack.TimerAction :=
  if g.next_sequence ≤ g.highest_ack then .Stop else if restart ∨ ∃ x ∈ out, x.start = g.highest_ack then .Restart else .Keep

theorem timer_eq (g : Gen) (restart : Bool) (out : alloc.vec.Vec sack.Segment) :
    sack.bbr.timer_after g restart (alloc.vec.Vec.deref out) = ok (turned g restart out.val) := by
  unfold sack.bbr.timer_after turned sack.sends
  by_cases c : g.next_sequence ≤ g.highest_ack
  · simp only [c, ↓reduceIte]
  · simp only [c, ↓reduceIte]
    cases restart with
    | true => simp
    | false =>
      have loop := SackProof.sends_spec g.highest_ack (alloc.vec.Vec.deref out) out.val.length 0#usize (by simp [alloc.vec.Vec.deref])
      rw [loop, bind_ok]
      have zero : (0#usize).val = 0 := rfl
      rw [zero, List.drop_zero, show (alloc.vec.Vec.deref out).val = out.val by simp [alloc.vec.Vec.deref]]
      by_cases d : ∃ x ∈ out.val, x.start = g.highest_ack
      · have : (out.val.any fun x => x.start.val == g.highest_ack.val) = true := by
          obtain ⟨x, mem, e⟩ := d
          exact List.any_eq_true.mpr ⟨x, mem, by simp [e]⟩
        simp [this, d]
      · have : (out.val.any fun x => x.start.val == g.highest_ack.val) = false := by
          rw [Bool.eq_false_iff]
          intro e
          obtain ⟨x, mem, e⟩ := List.any_eq_true.mp e
          exact d ⟨x, mem, UScalar.eq_of_val_eq (by simpa using e)⟩
        simp [this, d]

/-- **The flow begins**, or its first packet has left already. -/
theorem begin_kept (k : Kept g b) (empty : out.val = []) (run : sack.bbr.begin g b row now out = ok (g', b', row', out')) :
    Acted g row g' b' row' out'.val ∧ g'.highest_ack = g.highest_ack := by
  unfold sack.bbr.begin at run
  obtain ⟨st, -, run⟩ := Completion.bound run
  rw [k.reads, bind_ok] at run
  split at run
  · obtain ⟨⟨kept, ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una, few, fits, sent, rto, runs⟩, same'⟩ := act_kept k rfl empty run
    exact ⟨⟨kept, ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una, few, fits, sent, rto, runs⟩, same'⟩
  · obtain ⟨⟨r1, f1⟩, note, run⟩ := Completion.bound run
    obtain ⟨⟨g1, r2⟩, leaves, run⟩ := Completion.bound run
    cases Completion.same run
    obtain ⟨-, frame1⟩ := noted note
    obtain ⟨kept, ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una, nxt, rto⟩ := left k leaves
    refine ⟨⟨kept, ⟨a1, a2, a3, a4, a5, a6, ?_⟩, flight, by rw [una], by rw [empty]; simp, by rw [empty]; simp, by rw [empty, nxt]; rfl, by rw [rto]; exact id, fun some' => absurd empty some'⟩, una⟩
    rw [a7, frame1]

/-- **A departure event.** It is late or the time is right. -/
theorem tick_kept {action : sack.TimerAction} (k : Kept g b) (empty : out.val = [])
    (run : sack.bbr.on_tick g b row now out = ok (action, g', b', row', out')) :
    (action = .Keep ∧ g' = g ∧ b' = b ∧ row' = row ∧ out' = out) ∨
      (action = turned g' false out'.val ∧ Acted g row g' b' row' out'.val ∧ g'.highest_ack = g.highest_ack) := by
  unfold sack.bbr.on_tick at run
  obtain ⟨o, -, run⟩ := Completion.bound run
  obtain ⟨q, -, run⟩ := Completion.bound run
  split at run
  · cases Completion.same run
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [k.reads, bind_ok] at run
    obtain ⟨⟨g1, b1, r1, o1⟩, acts, run⟩ := Completion.bound run
    simp only [uncurry] at run
    rw [timer_eq, bind_ok] at run
    cases Completion.same run
    exact .inr ⟨rfl, act_kept k rfl empty acts⟩

/-- **The resend timer runs out.** -/
theorem timeout_kept (k : Kept g b) (empty : out.val = []) (run : sack.bbr.on_timeout g b row now out = ok (g', b', row', out')) :
    Acted g row g' b' row' out'.val ∧ g'.highest_ack = g.highest_ack := by
  obtain ⟨r, reno, recover⟩ := k.reno
  unfold sack.bbr.on_timeout at run
  rw [k.reads, bind_ok] at run
  obtain ⟨st1, -, run⟩ := Completion.bound run
  obtain ⟨⟨st2, f2, ps⟩, model, run⟩ := Completion.bound run
  obtain ⟨rr, clear, good, void⟩ := SackProof.clear_spec b.ranges (k.rep none).good
  simp only [sack.bbr.set_phase, reno, tcp.TcpCongestionControl.set_recovery_high_sequence, bind_ok, clear, lift] at run
  have rto := BbrProof.backoff_run g.rto_ns
  generalize core.cmp.impls.OrdU64.min (core.num.U64.saturating_add g.rto_ns g.rto_ns) tcp.MAX_RTO_NS = i at rto run
  have k1 : Kept { g with rto_ns := i, control := .Reno { r with phase := .SlowStart, recovery_high_sequence := g.next_sequence } }
      { b with ranges := rr, again := 0#u64, high_rxt := g.highest_ack } := by
    refine ⟨fun tm => ?_, ⟨_, rfl, le_rfl⟩, k.limited, k.edge⟩
    have rep := k.rep tm
    have so := rep.sound
    have ready := rep.ready
    rw [reno] at ready
    have mss := rep.mss
    rw [reno] at mss
    have mode := BbrProof.busy_iff { g with rto_ns := i, control := .Reno { r with phase := .SlowStart, recovery_high_sequence := g.next_sequence } }
      { b with ranges := rr, again := 0#u64, high_rxt := g.highest_ack } tm
    refine ⟨good, ⟨so.una, so.nxt, ?_, ?_, ?_, fun e => ?_, fun _ => so.una, fun _ => so.una⟩, ready, mss, rep.room, ?_⟩
    · show SackSpec.Within _ _ (SackProof.Ring.view rr)
      rw [void]; exact .nil _ _
    · show b.limited.val ≤ _; rw [k.limited]; exact Nat.zero_le _
    · have := so.smss
      rw [show (senderOf g b tm).smss = r.mss_bytes.val by show (controlOf g.control).smss = _; rw [reno]; rfl] at this
      exact this
    · cases e
    · show (0#u64).val = _
      split
      · rfl
      · show 0 = SackSpec.bare g.highest_ack.val _ g.highest_ack.val g.next_sequence.val
        rw [SackSpec.bare_above le_rfl]
  simp only [uncurry] at run
  obtain ⟨⟨kept, ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una, few, fits, sent, grows, runs⟩, same'⟩ :=
    act_kept (flow := { f2 with recovering := true }) k1 (timed_out model) empty run
  refine ⟨⟨kept, ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una, few, fun x mem => ?_, sent, fun pos => grows ?_, runs⟩, same'⟩
  · obtain ⟨b1, b2, b3, b4⟩ := fits x mem
    exact ⟨b1, b2, b3, b4⟩
  · show 0 < i.val
    rw [rto]; unfold TcpSpec.backoff TcpSpec.maxRto; omega

end DispatchProof.BbrCall
