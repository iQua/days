import Proof.Fel.Sequence

/-! # The 1 ns cut of the TCP loss fingerprint case

The live capture covers all seven shipped event fields, the exclusive cut,
the inclusive stop and the first sender's armed attempt. CE resides outside
the Rust event. The general refinement quantifies over its transported value.
-/

namespace FelProof.Witness

open DaysExecutor Aeneas Aeneas.Std Result RustTime EventProof

structure Capture where
  cut : Nat
  stop : Nat
  source : Nat
  attempt : Nat
  deadline : Nat
  pending : List (List Nat)
  deriving DecidableEq, Repr

def fields (e : DaysExecutor.Event) : List Nat :=
  [e.key.timeNs, e.key.phase, e.key.originNode, e.key.originSeq, e.target,
    match e.kind with
    | .packetArrival => 0 | .txReady => 1 | .txComplete => 2
    | .remoteArrival => 3 | .retransmissionTimeout => 4 | .pacingTimer => 5,
    e.payload]

def tx (i : Nat) : DaysExecutor.Event := ⟨⟨117, 1, i, 3⟩, i, .txComplete, i, false⟩

def routes := [19,23,27,31,35,38,43,47,18,23,26,30,35,38,42,47]

def remote (i : Nat) : DaysExecutor.Event :=
  ⟨⟨1117, 0, i, 4⟩, routes[i]?.getD 0, .remoteArrival, i, false⟩

def timeout (i : Nat) : DaysExecutor.Event :=
  ⟨⟨1000000000, 1, i, 1⟩, i, .retransmissionTimeout, 96 + i, false⟩

def pending := (List.range 16).map tx ++ (List.range 16).map remote ++ (List.range 16).map timeout

def captured : Capture := ⟨1, 3000000000, 0, 96, 1000000000, pending.map fields⟩

def timer : ArmedTimer := ⟨.tcp captured.attempt, captured.deadline⟩

def request : scalar.SupersededTimer :=
  { target := 0#u64, payload := 96#u64, deadline_ns := 1000000000#u64 }

def word (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

def recordedTimers : List Recorded := (List.range 16).map fun i =>
  { event := {
      key := { time_ns := 1000000000#u64, phase := 1#u16, origin_node := word i, origin_seq := 1#u64 }
      target := word i, kind := .RetransmissionTimeout, payload := word (96+i) }
    hop := none, marked := false }

def rawTx (i : Nat) : event.Event :=
  { key := { time_ns := 117#u64, phase := 1#u16, origin_node := word i, origin_seq := 3#u64 }
    target := word i, kind := .TxComplete, payload := word i }

/-- Two same-time completions exercise the live heap comparator. The first
    also exercises the extracted index above a zero radix floor. -/
theorem live_primitives :
    captured.pending.take 2 = [fields (wire (rawTx 0) false), fields (wire (rawTx 1) false)] ∧
    fel.Pending.Insts.CoreCmpOrd.cmp (rawTx 0) (rawTx 1) = ok .gt ∧
    ∃ b, fel.bucket_index (rawTx 0).key.time_ns 0#u64 = ok b ∧ b.val = 6 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [pending_order]; apply congrArg ok; decide +kernel
  · obtain ⟨b, call, idx, _⟩ := bucket_index (rawTx 0).key.time_ns 0#u64 (by decide +kernel)
    have lo : ¬ bucket 0 117 < 6 := mt (bucket_lt (by decide : 0 < 117) 6).mp (by decide)
    have hi : bucket 0 117 < 7 := (bucket_lt (by decide : 0 < 117) 7).mpr (by decide)
    exact ⟨b, call, idx.trans (show bucket 0 117 = 6 by omega)⟩

set_option maxRecDepth 4096 in
private theorem ordered : CanonicalPending pending := by
  unfold CanonicalPending
  decide +kernel

private theorem fits : ∀ a ∈ pending, a.key.timeNs < 2^64 := by
  intro a ha
  simp only [pending, List.mem_append, List.mem_map] at ha
  rcases ha with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩ <;> simp [tx, remote, timeout]

/-- The complete real cut can be loaded and is stopped at the requested
    horizon. The next eligible head is the transmission at host zero. -/
theorem live_cut :
    captured.pending = pending.map fields ∧
    ∃ q after, load pending = .ok q ∧ Rep q pending ∧
      step q captured.stop (some captured.cut) = .ok (none, q) ∧
      step q captured.stop (some 118) = .ok (some (tx 0), after) ∧
      Rep after pending.tail ∧ IsLeastEligible (FelSpec.Eligible captured.stop (some 118))
        (tx 0) pending := by
  obtain ⟨q, loaded, rep⟩ := load_sorted ordered fits
  have first : pending = tx 0 :: pending.tail := rfl
  have r : Rep q (tx 0 :: pending.tail) := first ▸ rep
  obtain ⟨pe, after, popped, rest, _⟩ := pop_refines r
  refine ⟨rfl, q, after, loaded, rep, ?_, ?_, rest, ?_⟩
  · rw [step, pe]; rfl
  · rw [step, pe, popped]; rfl
  · have eligible : FelSpec.Next captured.stop (some 118) (tx 0 :: pending.tail)
        (some (tx 0)) pending.tail := eligible_head r.valid captured.stop (some 118)
    exact eligible.1

/-- The actual sender identity hits the first of sixteen map entries.
    This checks a cancellation request against the contents at the cut.
    It does not require that the next dispatch issue that request. -/
theorem live_carrier :
    captured.source = request.target.val ∧ captured.attempt = request.payload.val ∧
    captured.deadline = request.deadline_ns.val ∧
    ∃ q, Rep q pending ∧ recordedTimers.map Recorded.wire = q.timers ∧
      scan request recordedTimers = ok (some (timeout 0)) ∧
      cancel q (tx 0) timer = some (timeout 0, removeTimer q (timeout 0)) ∧
      Rep (removeTimer q (timeout 0)) (pending.erase (timeout 0)) := by
  obtain ⟨q, _, rep⟩ := load_sorted ordered fits
  have entries : recordedTimers.map Recorded.wire = q.timers := by rw [timers_eq rep]; rfl
  have found : cancelledTimer (tx 0) (some timer) pending = some (timeout 0) := by
    decide +kernel
  have lookupHit := (lookup_eq rep (tx 0) timer).trans found
  exact ⟨rfl, rfl, rfl, q, rep, entries,
    (scan_cancelledTimer rep request (tx 0) timer recordedTimers entries rfl rfl rfl).trans
      (congrArg ok found),
    by rw [cancel, lookupHit]; rfl, (remove_rep rep (List.mem_of_find?_eq_some lookupHit)).1⟩

end FelProof.Witness
