import Proof.Bbr.Begin

/-!
# The first step of a flow

`begin_spec` says that `begin` of `executor/src/sack/bbr.rs` is that of [Spec](Spec.lean). The first packet of most flows has left with
the event that starts them. Then `begin` only writes the record of that packet. The first packet of a stage waits for `begin`.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf segmentOf)
open SackSpec (Segment)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {sent : Bool}

/-- The RTT that is known before the first packet. -/
def knownOf (row : Row) : Option ℕ := row.initial_rtt_ns.map (·.val)

/-- The sender of `begin` before its first packet. -/
def opens (g : Gen) (row : Row) (now : ℕ) : Sender :=
  ((opened row.seed.val row.key.val g.mss_bytes.val g.total_bytes.val (knownOf row) now).initPacingRate
    ((knownOf row).getD BbrSpec.milli)).setSendQuantum

theorem begin_opens (g : Gen) (row : Row) (now : ℕ) :
    BbrSpec.Sender.begin row.seed.val row.key.val g.mss_bytes.val g.total_bytes.val (knownOf row) now =
      (opens g row now).finish now false := begin_eq _ _ _ _ _ _

/-- The budget with which a flow starts. -/
def startBudget (smss : ℕ) : ℕ := max (10 * smss) 14600

/-- The generator before the first packet. -/
def unsent (g : Gen) : Gen := { g with next_sequence := 0#u64 }

/-- **The first state of BBR**, and that of the specification. -/
theorem opens_core (o : Opens g b row sent) (now : U64) (early : now.val ≤ lastTime) :
    ∃ st, bbr.Bbr.new g.mss_bytes row.initial_rtt_ns now = ok st ∧
      sack.bbr.flow_of g { row with state := st } = ok (flowOf (unsent g) { row with state := st }) ∧
      Mid (unsent g) b { row with state := st } (flowOf (unsent g) { row with state := st }) none (startBudget g.mss_bytes.val) (opens g row now.val) := by
  obtain ⟨r, reno, value⟩ : ∃ r, g.control = .Reno r ∧ TcpProof.renoOf r = { TcpSpec.Reno.initial g.mss_bytes.val with
      phase := .avoidance, cwnd := min (10 * g.mss_bytes.val) (max (2 * g.mss_bytes.val) 14600) } := by
    have c := o.control
    cases e : g.control with
    | Reno r => rw [e] at c; exact ⟨r, rfl, by injection c⟩
    | Cubic r => rw [e] at c; cases c
    | Dctcp r w => rw [e] at c; cases c
  have cwnd : r.cwnd_bytes.val = min (10 * g.mss_bytes.val) (max (2 * g.mss_bytes.val) 14600) := congrArg TcpSpec.Reno.cwnd value
  have phase : (controlOf g.control).phase = .avoidance := by rw [o.control]; rfl
  have recover : (controlOf g.control).recover = 0 := by rw [o.control]; rfl
  have smss : (controlOf g.control).smss = g.mss_bytes.val := by rw [o.control]; rfl
  have ordinary : ∀ row : Row, (flowOf (unsent g) row).recovering = false := by
    intro row
    refine decide_eq_false ?_
    show ¬ ((controlOf g.control).phase = .recovery ∨ g.highest_ack.val < (controlOf g.control).recover)
    rw [phase, recover]
    rintro (c | c)
    · cases c
    · omega
  obtain ⟨least, most, total, known⟩ := o.admitted
  obtain ⟨st, run, w, room⟩ := success (new_spec (flowOf (unsent g) row) row.initial_rtt_ns now ⟨least, most, total, known⟩ early (by
    show (windowIn g.control).val = _; rw [reno]; exact cwnd) (ordinary row))
  have mode : (senderOf (unsent g) b none).mode = .ordinary := by
    by_contra c
    rcases (busy_iff (unsent g) b none).mp c with c | c
    · have c : (controlOf g.control).phase = .recovery := c
      rw [phase] at c; cases c
    · have c : g.highest_ack.val < (controlOf g.control).recover := c
      omega
  have zero : (0#u64 : U64).val = 0 := rfl
  have una := o.una
  have rep : Rep (unsent g) b none := by
    refine ⟨o.good, ⟨?_, Nat.zero_le _, ?_, ?_, ?_, ?_, fun c => absurd mode c, fun c => ?_⟩, ?_, smss.symm, o.memory, ?_⟩
    · show g.highest_ack.val ≤ 0; omega
    · rw [show (senderOf (unsent g) b none).sacked = [] from o.empty]; exact .nil _ _
    · show b.limited.val ≤ _; rw [o.zero.2.2.2.1]; exact Nat.zero_le _
    · show 0 < (controlOf g.control).smss; rw [smss]; omega
    · intro c
      have c : (controlOf g.control).phase = .recovery := c
      rw [phase] at c; cases c
    · rw [mode] at c; cases c
    · show SackProof.Ready (controlOf g.control)
      rw [o.control]; show 0 < g.mss_bytes.val; omega
    · rw [ite_eq_left mode]; exact o.zero.2.2.1
  have tcp : (opens g row now.val).tcp = senderOf (unsent g) b none := by
    show { SackSpec.Sender.mk g.total_bytes.val 0 0 [] 0 0 0 0 0 (.reno { TcpSpec.Reno.initial g.mss_bytes.val with
        phase := .avoidance }) ⟨0, 0⟩ TcpSpec.initialRto none with
      control := .reno { TcpSpec.Reno.initial g.mss_bytes.val with
        phase := .avoidance, cwnd := min (10 * g.mss_bytes.val) (max (2 * g.mss_bytes.val) 14600) } } = _
    unfold senderOf unsent
    simp only [o.control, una, o.empty, o.zero.1, o.zero.2.1, o.zero.2.2.2.1, o.zero.2.2.2.2.1, o.zero.2.2.2.2.2, o.estimate.1, o.estimate.2,
      o.rto, zero]
  have start0 : divUp 0 g.mss_bytes.val = 0 := by unfold divUp; exact Nat.div_eq_of_lt (by omega)
  have holds : Core (unsent g) b { row with state := st } none (startBudget g.mss_bytes.val) (opens g row now.val) := by
    refine ⟨rep, ⟨r, reno⟩, tcp, ?_, room, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, o.zero.2.2.2.1⟩
    · show Whole st (flowOf (unsent g) row) row.packets row.first.val row.end.val _
      rw [o.first.1, o.first.2]
      exact ⟨w.stands, ⟨o.store, by rw [w.records.waiting]; rfl, w.records.inside, w.records.total, w.records.few⟩, by simp [window, show (opens g row now.val).packets = [] from rfl],
        w.below, fun i _ less => by omega⟩
    · show row.first.val = divUp g.highest_ack.val g.mss_bytes.val
      rw [o.first.1, una, start0]
    · show row.end.val = divUp 0 g.mss_bytes.val
      rw [o.first.2, start0]
    · show Edge _ _ g.highest_ack.val; rw [una]; exact .inl (Nat.dvd_zero _)
    · exact .inl (Nat.dvd_zero _)
    · show Edge _ _ b.high_rxt.val; rw [o.zero.1]; exact .inl (Nat.dvd_zero _)
    · show Edge _ _ (controlOf g.control).recover; rw [recover]; exact .inl (Nat.dvd_zero _)
    · intro x hx; rw [o.empty] at hx; cases hx
    · intro x _ hx
      obtain ⟨y, hy, -⟩ := hx
      rw [tcp, show (senderOf (unsent g) b none).sacked = [] from o.empty] at hy; cases hy
  refine ⟨st, run, flow_of_eq g _ ⟨r, reno⟩, ?_⟩
  have e : pour (unsent g) (flowOf (unsent g) { row with state := st }).cwnd = unsent g := by
    unfold pour unsent flowOf windowIn
    simp only [reno]
  exact ⟨by rw [e]; exact holds, by rw [e]⟩

/-- **The first packet always leaves with the first step.** -/
theorem opens_sends (o : Opens g b row sent) (now : U64) (early : now.val ≤ lastTime) :
    (opens g row now.val).room = true ∧ (opens g row now.val).due ≤ now.val ∧
      ∃ t, (opens g row now.val).next = some (t, ⟨0, min g.mss_bytes.val g.total_bytes.val, false⟩) ∧
        t.nxt = min g.mss_bytes.val g.total_bytes.val := by
  obtain ⟨st, -, -, mid⟩ := opens_core o now early
  have least := o.admitted.1
  have octets := o.octets
  refine ⟨?_, ?_, ?_⟩
  · refine decide_eq_true ?_
    show 0 + g.mss_bytes.val ≤ min (10 * g.mss_bytes.val) (max (2 * g.mss_bytes.val) 14600)
    omega
  · show divUp 0 BbrSpec.tick ≤ now.val
    exact Nat.zero_le _
  · have pickNew : pick (opens g row now.val).tcp = (opens g row now.val).tcp.sendNew := by
      unfold pick
      have : (opens g row now.val).tcp.mode = .ordinary := by
        have total : (opens g row now.val).tcp.control = .reno { TcpSpec.Reno.initial g.mss_bytes.val with
            phase := .avoidance, cwnd := min (10 * g.mss_bytes.val) (max (2 * g.mss_bytes.val) 14600) } := rfl
        exact SackSpec.Sender.mode_ordinary.mpr ⟨by rw [total]; exact fun c => (by cases c), by rw [total]; exact Nat.lt_irrefl 0⟩
      rw [this]
    rw [next_eq, pickNew]
    unfold SackSpec.Sender.sendNew
    rw [ite_eq_left (show (opens g row now.val).tcp.nxt < (opens g row now.val).tcp.total from octets)]
    refine ⟨_, congrArg some (Prod.ext rfl ?_), by show min (0 + g.mss_bytes.val) g.total_bytes.val = _; rw [Nat.zero_add]⟩
    show wholeOf g.mss_bytes.val ⟨0, min (0 + g.mss_bytes.val) g.total_bytes.val - 0, false⟩ = _
    unfold wholeOf
    have : (0 + (min (0 + g.mss_bytes.val) g.total_bytes.val - 0) - 1) / g.mss_bytes.val = 0 := Nat.div_eq_of_lt (by omega)
    simp only [this]
    simp

/-- **The start of a flow is that of the specification.** `out'` are the packets that `begin` sends. With the first packet that left
already they are those of the specification. The old state of BBR in the row has no effect (`begin_state`). -/
theorem begin_spec (o : Opens g b row sent) (now : U64) (early : now.val ≤ lastTime) (pace : Paces (opens g row now.val) now.val)
    (out : alloc.vec.Vec sack.Segment) (empty : out.val = []) :
    let s := BbrSpec.Sender.begin row.seed.val row.key.val g.mss_bytes.val g.total_bytes.val (knownOf row) now.val
    ∃ g' b' row' out', sack.bbr.begin g b row now out = ok (g', b', row', out') ∧
      Holds g' b' row' (some (now.val + g'.rto_ns.val)) (startBudget g.mss_bytes.val + g.mss_bytes.val + 1) s.1 ∧
      before g sent ++ out'.val.map segmentOf = s.2 ∧ s.2 = [⟨0, min g.mss_bytes.val g.total_bytes.val, false⟩] ∧ Still g g' row row' := by
  dsimp only
  obtain ⟨st, r1, r2, mid⟩ := opens_core o now early
  obtain ⟨room, due, t, next, moves⟩ := opens_sends o now early
  have least := o.admitted.1
  have most := o.admitted.2.1
  have octets := o.octets
  have m : (opens g row now.val).smss = g.mss_bytes.val := rfl
  have none' : (opens g row now.val).packets = [] := rfl
  have budget : startBudget g.mss_bytes.val + sendCost (opens g row now.val) ≤ topBudget := by
    unfold startBudget sendCost topBudget; rw [m]; omega
  have few : (opens g row now.val).packets.length + 1 ≤ 1073741823 := by rw [none']; decide
  have sends : (opens g row now.val).act now.val = (filled ((opens g row now.val).transmit t ⟨0, min g.mss_bytes.val g.total_bytes.val, false⟩ now.val),
      [⟨0, min g.mss_bytes.val g.total_bytes.val, false⟩]) := by
    unfold BbrSpec.Sender.act filled
    rw [next]
    dsimp only
    rw [ite_eq_left (show (opens g row now.val).room = true ∧ (opens g row now.val).due ≤ now.val from ⟨room, due⟩)]
  -- the timer
  have close : ∀ {g' b' row'}, Holds g' b' row' none (startBudget g.mss_bytes.val + sendCost (opens g row now.val)) ((opens g row now.val).act now.val).1 →
      g'.highest_ack = g.highest_ack → g.highest_ack.val < g'.next_sequence.val →
      Holds g' b' row' (some (now.val + g'.rto_ns.val)) (startBudget g.mss_bytes.val + g.mss_bytes.val + 1)
        ((opens g row now.val).finish now.val false).1 := by
    intro g' b' row' holds una more
    have timer : ((opens g row now.val).act now.val).1.tcp.setTimer now.val false ((opens g row now.val).act now.val).2 =
        { ((opens g row now.val).act now.val).1.tcp with timer := some (now.val + g'.rto_ns.val) } := by
      rw [holds.tcp]
      unfold SackSpec.Sender.setTimer
      have no : ¬ (senderOf g' b' none).nxt ≤ (senderOf g' b' none).una := by
        show ¬ g'.next_sequence.val ≤ g'.highest_ack.val; rw [una]; omega
      simp only [no, ↓reduceIte]
      split <;> rfl
    show Holds g' b' row' _ _ { ((opens g row now.val).act now.val).1 with
      tcp := ((opens g row now.val).act now.val).1.tcp.setTimer now.val false ((opens g row now.val).act now.val).2 }
    rw [timer]
    exact (holds.timer _).budget (by unfold sendCost; rw [m]; omega)
  have una := o.una
  rw [begin_opens]
  have moved : ((opens g row now.val).act now.val).1.tcp.nxt = min g.mss_bytes.val g.total_bytes.val := by
    rw [sends]
    show (filled _).tcp.nxt = _
    rw [(filled_same _).1]
    exact moves
  cases sent with
  | false =>
    have same' : unsent g = g := by
      unfold unsent
      rw [show (0#u64 : U64) = g.next_sequence from (UScalar.eq_of_val_eq (by rw [o.nxt]; rfl)).symm]
    rw [same'] at mid r2
    obtain ⟨g', b', row', out', run, holds, list, still⟩ := act_spec mid budget now early few pace out (by rw [empty]; simp; scalar_tac)
    rw [empty, List.map_nil, List.nil_append] at list
    have nxt0 : g.next_sequence = 0#u64 := UScalar.eq_of_val_eq (by rw [o.nxt]; rfl)
    refine ⟨g', b', row', out', ?_, close holds (by rw [still.gen]) ?_, ?_, ?_, ⟨still.gen, still.row⟩⟩
    · unfold sack.bbr.begin
      rw [r1, bind_ok, r2, bind_ok, ite_eq_left nxt0]
      exact run
    · have : g'.next_sequence.val = min g.mss_bytes.val g.total_bytes.val := by rw [← moved, holds.tcp]; rfl
      omega
    · show [] ++ _ = _
      rw [List.nil_append, list]; rfl
    · show ((opens g row now.val).act now.val).2 = _
      rw [sends]
  | true =>
    have nxt : g.next_sequence.val = min g.mss_bytes.val g.total_bytes.val := o.nxt
    have least1 : (1#u64 : U64).val = 1 := rfl
    have more : g.next_sequence ≠ 0#u64 := fun c => by
      have : g.next_sequence.val = 0 := congrArg UScalar.val c
      omega
    -- NextSeg () names the packet that has left
    have rep := mid.core.unpoured
    have taken : sack.bbr.take_next (unsent g) b = ok (some ⟨0#u64, g.next_sequence, false⟩, g, b) := by
      obtain ⟨k, run, is⟩ := SackProof.mode_spec (unsent g) b none
      obtain ⟨recover, r3, -⟩ := SackProof.recover_spec (unsent g).control
      have mode : (senderOf (unsent g) b none).mode = .ordinary := by
        have c := o.control
        exact SackSpec.Sender.mode_ordinary.mpr ⟨by
          show (controlOf g.control).phase ≠ _; rw [c]; exact fun x => (by cases x), by
          show ¬ g.highest_ack.val < (controlOf g.control).recover; rw [c, una]; exact Nat.lt_irrefl 0⟩
      have k' : k = .Ordinary := by
        rw [mode] at is
        cases k <;> first | rfl | cases is
      obtain ⟨i, r4, v4⟩ := sub64 (x := g.total_bytes) (y := 0#u64) (Nat.zero_le _)
      have zero : (0#u64 : U64).val = 0 := rfl
      have size : core.cmp.impls.OrdU64.min g.mss_bytes i = g.next_sequence := UScalar.eq_of_val_eq (by rw [min_word, v4, nxt, zero]; omega)
      obtain ⟨j, r5, v5⟩ := add64 (x := 0#u64) (y := g.next_sequence) (by have := u64_lt g.next_sequence; omega)
      have j' : j = g.next_sequence := UScalar.eq_of_val_eq (by rw [v5, zero]; omega)
      have some' : ¬ (0#u64 : U64) ≥ g.total_bytes := by rw [ge_word, zero]; omega
      have new : sack.send_new (unsent g) = ok (some ⟨0#u64, g.next_sequence, false⟩, g) := by
        have r4' : (unsent g).total_bytes - (unsent g).next_sequence = ok i := r4
        have r5' : (unsent g).next_sequence + g.next_sequence = ok j := r5
        have size' : core.cmp.impls.OrdU64.min (unsent g).mss_bytes i = g.next_sequence := size
        unfold sack.send_new
        rw [ite_eq_right (show ¬ (unsent g).next_sequence ≥ (unsent g).total_bytes from some'), r4', bind_ok]
        simp only [lift, bind_ok, size', r5', j']
        rfl
      unfold sack.bbr.take_next
      rw [r3, bind_ok, run, bind_ok, k']
      simp only [new, bind_ok, uncurry_apply_pair]
    obtain ⟨t', G, index, size, row1, flow1, next', r3, r4, -, -, G', mid1, still1⟩ := sent_spec mid budget now early few pace room due taken
    rw [next] at next'
    obtain ⟨rfl, same'⟩ := Prod.mk.inj (Option.some.inj next')
    have at0 : index = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have : 0 = index.val * g.mss_bytes.val := congrArg Segment.start (same'.trans G')
      rcases Nat.mul_eq_zero.mp this.symm with x | x
      · exact x
      · omega
    obtain ⟨g', row', r5, holds, still2⟩ := leave_spec mid1 budget
    rw [← same'] at holds
    have still : Still g g' row row' := ⟨by rw [still2.gen], by rw [still2.row, still1.row]⟩
    refine ⟨g', b, row', out, ?_, close (by rw [sends]; exact holds) (by rw [still.gen]) ?_, ?_, ?_, still⟩
    · unfold sack.bbr.begin
      rw [r1, bind_ok, r2, bind_ok, ite_eq_right more]
      rw [at0] at r4
      simp only [r4, bind_ok, uncurry_apply_pair, r5]
    · have : g'.next_sequence.val = min g.mss_bytes.val g.total_bytes.val := by
        rw [← moved, sends]; show _ = (filled _).tcp.nxt; rw [holds.tcp]; rfl
      omega
    · show _ = ((opens g row now.val).act now.val).2
      rw [sends, empty]; rfl
    · show ((opens g row now.val).act now.val).2 = _
      rw [sends]

/-- The state of BBR in the row before `begin` has no effect. -/
theorem begin_state (g : Gen) (b : Board) (row : Row) (st : bbr.Bbr) (now : U64) (out : alloc.vec.Vec sack.Segment) :
    sack.bbr.begin g b { row with state := st } now out = sack.bbr.begin g b row now out := rfl

end BbrProof
