import Proof.Sack.Witness

/-! Initial SACK rows. The caller connects each row to a validated TCP
flow. The bounds here leave room for both a fill and the ACK output. -/

namespace DispatchProof.OnSpec.Sack

open Aeneas Aeneas.Std Result RustTime SackProof

structure InitialReceiverInputs (total : ℕ) : Prop where
  /-- The validated TCP byte bound leaves room for the receiver rings. -/
  capacity : 2 * total + 3 ≤ Usize.max

private theorem ringRoom {total : ℕ} (cap : 2 * total + 3 ≤ Usize.max) :
    total + 5 ≤ Usize.max := by
  have : 8 ≤ Usize.max := by scalar_tac
  omega

/-- The three receiver rows in the configured incast start empty. -/
theorem receiver_initial_witness :
    InitialReceiverInputs 100000 ∧
    ∃ r, sack.SackReceiver.new = ok r ∧ Holds r 0 100000 .initial :=
  ⟨⟨by scalar_tac⟩, receiver_new_spec 100000 (by scalar_tac)⟩

theorem receiver_initial_spec {r : sack.SackReceiver} {total : ℕ}
    (input : InitialReceiverInputs total) (run : sack.SackReceiver.new = ok r) :
    Holds r 0 total .initial := by
  obtain ⟨r', init, holds⟩ := receiver_new_spec total (ringRoom input.capacity)
  rw [run, ok.injEq] at init
  exact init.symm ▸ holds

structure InitialSenderInputs (g : Gen) : Prop where
  /-- The compiled TCP generator starts at byte zero. -/
  initial : g.highest_ack.val = 0 ∧ g.next_sequence.val = 0
  /-- TCP initialization has sent no bytes. -/
  flight : g.bytes_in_flight.val = 0
  /-- The initial host has no armed timer for this generator. -/
  inactive : g.active_timer = none
  /-- TCP initialization has not sampled the RTT. -/
  estimate : g.srtt_ns.val = 0 ∧ g.rtt_var_ns.val = 0
  /-- The TCP constructor sets the initial retransmission interval. -/
  interval : g.rto_ns.val = TcpSpec.initialRto
  /-- Validation supplies the bounds for the selected controller. -/
  ready : Ready (controlOf g.control)
  /-- Validation matches the TCP segment size to the controller. -/
  mss : g.mss_bytes.val = (controlOf g.control).smss
  /-- Validation requires a positive segment size. -/
  positive : 0 < g.mss_bytes.val
  /-- The compiled controller starts outside recovery. -/
  phase : (controlOf g.control).phase ≠ .recovery
  /-- The compiled controller has no recovery point. -/
  recover : (controlOf g.control).recover = 0
  /-- The validated total leaves room for the longest ACK output. -/
  capacity : 2 * g.total_bytes.val + 3 ≤ Usize.max

structure InitialSender (g : Gen) (b : Board) : Prop where
  rep : Rep g b none
  inactive : g.active_timer = none
  flight : g.bytes_in_flight.val = g.next_sequence.val - g.highest_ack.val
  projection : senderOf g b none = fresh g.total_bytes.val (controlOf g.control)
  fill : (alloc.vec.Vec.new sack.Segment).length + (senderOf g b none).left ≤ Usize.max
  capacity : 2 * g.total_bytes.val + 3 ≤ Usize.max
  ack : ∀ g' : Gen, g'.total_bytes = g.total_bytes →
    (alloc.vec.Vec.new sack.Segment).length + 2 * g'.total_bytes.val + 3 ≤ Usize.max

/-- The TCP constructor applied to the Reno flow of `configs/tcp_sack.toml`. -/
def initialReno : Gen :=
  { total_bytes := 100000#u64, mss_bytes := 1000#u64, ack_size_bytes := 40#u64
    next_sequence := 0#u64, highest_ack := 0#u64, bytes_in_flight := 0#u64
    duplicate_acks := 0#u64, recovery_high_sequence := 0#u64
    last_attempt := 0#u64, timer_generation := 0#u64, active_timer := none
    srtt_ns := 0#u64, rtt_var_ns := 0#u64, rto_ns := 1000000000#u64
    control := .Reno ⟨1000#u64, 2000#u64, 65535#u64, .SlowStart, 0#u64, 0#u64, 0#u64⟩ }

theorem sender_initial_witness :
    InitialSenderInputs initialReno ∧
    ∃ b, sack.SackSender.new = ok b ∧ InitialSender initialReno b ∧
      (senderOf initialReno b none).left = 200000 := by
  have cap : 200003 ≤ Usize.max := by scalar_tac
  have input : InitialSenderInputs initialReno :=
    ⟨⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl, by change 0 < 1000; decide, rfl,
      by decide, (by intro h; cases h), rfl, cap⟩
  obtain ⟨b, call, rep, projection⟩ := new_refines input.initial input.estimate input.interval
    input.ready input.mss input.positive input.phase input.recover (ringRoom input.capacity)
  have budget : (senderOf initialReno b none).left = 200000 := by rw [projection]; rfl
  refine ⟨input, b, call, ⟨rep, rfl, rfl, projection, ?_, cap, ?_⟩, budget⟩
  · rw [budget]
    exact le_trans (by change 200000 ≤ 200003; decide) cap
  · intro g' same
    rw [same]
    exact cap

theorem sender_initial_spec {g : Gen} {b : Board}
    (input : InitialSenderInputs g) (run : sack.SackSender.new = ok b) :
    InitialSender g b := by
  obtain ⟨b', init, rep, projection⟩ := new_refines input.initial input.estimate input.interval
    input.ready input.mss input.positive input.phase input.recover (ringRoom input.capacity)
  rw [run, ok.injEq] at init
  subst b'
  refine ⟨rep, input.inactive, ?_, projection, ?_, input.capacity, ?_⟩
  · rw [input.flight, input.initial.2]
    exact (Nat.zero_sub _).symm
  · rw [projection]
    change 0 + (fresh g.total_bytes.val (controlOf g.control)).left ≤ Usize.max
    simp only [SackSpec.Sender.left, fresh, Nat.sub_zero, Nat.zero_add, max_self,
      lt_self_iff_false, ↓reduceIte, Nat.add_zero]
    have := input.capacity
    omega
  · intro g' same
    rw [same]
    change 0 + 2 * g.total_bytes.val + 3 ≤ Usize.max
    rw [Nat.zero_add]
    exact input.capacity

end DispatchProof.OnSpec.Sack
