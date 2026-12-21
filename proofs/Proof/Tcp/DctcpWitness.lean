import Proof.Tcp.Witness

/-!
Every progress ACK of two Scalar transfers in `tests/dctcp_witness.rs`.
At K = 1000, all eight full segments are marked and the 500-byte tail is
clear. At K = 128000, all nine ACKs are clear. Keep the full sequences so
that a missing, repeated or reordered ACK changes the witness.
-/

namespace DctcpWitness

open Aeneas Aeneas.Std Result RustTime TcpSpec TcpProof

structure Capture where
  marked : List (List Nat)
  unmarked : List (List Nat)
  deriving Repr, DecidableEq

/-- Time, newly acknowledged bytes, RTT, flight, cumulative ACK, ECE, then
the seven Reno words and four observation words, both before and after. -/
def captured : Capture where
  marked := [
    [30960, 1000, 30960, 2000, 1000, 1, 1000, 2000, 65535, 0, 0, 0, 0, 65536, 0, 0, 0, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 2000, 0, 0],
    [38960, 1000, 38960, 1000, 2000, 1, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 2000, 0, 0, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 2000, 1000, 1000],
    [69920, 1000, 30960, 2000, 3000, 1, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 2000, 1000, 1000, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 4000, 0, 0],
    [77920, 1000, 38960, 1000, 4000, 1, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 4000, 0, 0, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 4000, 1000, 1000],
    [108880, 1000, 30960, 2000, 5000, 1, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 4000, 1000, 1000, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 6000, 0, 0],
    [116880, 1000, 38960, 1000, 6000, 1, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 6000, 0, 0, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 6000, 1000, 1000],
    [147840, 1000, 30960, 2000, 7000, 1, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 6000, 1000, 1000, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 8000, 0, 0],
    [155840, 1000, 38960, 1000, 8000, 1, 1000, 1000, 1000, 1, 0, 0, 0, 65536, 8000, 0, 0, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 8000, 1000, 1000],
    [174800, 500, 18960, 500, 8500, 0, 1000, 2000, 1000, 1, 0, 0, 0, 65536, 8000, 1000, 1000, 1000, 1020, 1020, 1, 0, 0, 0, 64170, 8500, 0, 0]]
  unmarked := [
    [30960, 1000, 30960, 2000, 1000, 0, 1000, 2000, 65535, 0, 0, 0, 0, 65536, 0, 0, 0, 1000, 3000, 65535, 0, 0, 0, 0, 61440, 2000, 0, 0],
    [38960, 1000, 38960, 3000, 2000, 0, 1000, 3000, 65535, 0, 0, 0, 0, 61440, 2000, 0, 0, 1000, 4000, 65535, 0, 0, 0, 0, 61440, 2000, 1000, 0],
    [61920, 1000, 30960, 4000, 3000, 0, 1000, 4000, 65535, 0, 0, 0, 0, 61440, 2000, 1000, 0, 1000, 5000, 65535, 0, 0, 0, 0, 57600, 6000, 0, 0],
    [69920, 1000, 38960, 5000, 4000, 0, 1000, 5000, 65535, 0, 0, 0, 0, 57600, 6000, 0, 0, 1000, 6000, 65535, 0, 0, 0, 0, 57600, 6000, 1000, 0],
    [77920, 1000, 38960, 4500, 5000, 0, 1000, 6000, 65535, 0, 0, 0, 0, 57600, 6000, 1000, 0, 1000, 7000, 65535, 0, 0, 0, 0, 57600, 6000, 2000, 0],
    [85920, 1000, 46960, 3500, 6000, 0, 1000, 7000, 65535, 0, 0, 0, 0, 57600, 6000, 2000, 0, 1000, 8000, 65535, 0, 0, 0, 0, 57600, 6000, 3000, 0],
    [93920, 1000, 32000, 2500, 7000, 0, 1000, 8000, 65535, 0, 0, 0, 0, 57600, 6000, 3000, 0, 1000, 9000, 65535, 0, 0, 0, 0, 54000, 8500, 0, 0],
    [101920, 1000, 40000, 1500, 8000, 0, 1000, 9000, 65535, 0, 0, 0, 0, 54000, 8500, 0, 0, 1000, 10000, 65535, 0, 0, 0, 0, 54000, 8500, 1000, 0],
    [105920, 500, 36000, 500, 8500, 0, 1000, 10000, 65535, 0, 0, 0, 0, 54000, 8500, 1000, 0, 1000, 10500, 65535, 0, 0, 0, 0, 54000, 8500, 1500, 0]]

def asWord (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

def controller (r : List Nat) : tcp.TcpCongestionControl :=
  let s := r.extract 6 17
  let phase : tcp.TcpPhase := match s[3]! with
    | 0 => .SlowStart
    | 1 => .CongestionAvoidance
    | _ => .FastRecovery
  .Dctcp
    { mss_bytes := asWord s[0]!, cwnd_bytes := asWord s[1]!, ssthresh_bytes := asWord s[2]!,
      phase, duplicate_acks := asWord s[4]!, recovery_high_sequence := asWord s[5]!,
      ca_credit := asWord s[6]! }
    { alpha := asWord s[7]!, window_end := asWord s[8]!, bytes_acked := asWord s[9]!,
      bytes_marked := asWord s[10]! }

def state (s : List Nat) : Dctcp.State :=
  ⟨⟨s[0]!, s[1]!, s[2]!, TcpWitness.phaseOfCode s[3]!, s[4]!, s[5]!, s[6]!⟩,
   ⟨s[7]!, s[8]!, s[9]!, s[10]!⟩⟩

def before (r : List Nat) := state (r.extract 6 17)
def after (r : List Nat) := state (r.extract 17 28)

def step (r : List Nat) : Result tcp.TcpCongestionControl :=
  tcp.TcpCongestionControl.on_ack_mode true (controller r) (asWord r[1]!) (asWord r[0]!)
    (asWord r[2]!) (asWord r[3]!) (asWord r[4]!) (r[5]! == 1)

def expected (r : List Nat) : Control :=
  (controlOf (controller r)).newAck (asWord r[1]!).val (asWord r[0]!).val (asWord r[2]!).val
    (asWord r[3]!).val (asWord r[4]!).val (r[5]! == 1)

private instance (w : Dctcp.Window) (una nxt : Nat) : Decidable (w.Valid una nxt) := by
  unfold Dctcp.Window.Valid
  infer_instance

def checked (r : List Nat) : Bool :=
  let una := r[4]! - r[1]!
  let nxt := una + r[3]!
  r.length == 28 && r.all (· < 2 ^ 64) && decide (0 < r[1]! ∧ r[1]! ≤ r[3]!) &&
    decide (r[9]! < 3 ∧ r[20]! < 3) &&
    decide ((before r).window.Valid una nxt ∧ (after r).window.Valid r[4]! nxt) &&
    decide (controlOf (controller r) = .dctcp (before r)) &&
    TcpWitness.admittedB (.dctcp (after r)) &&
    TcpWitness.admittedB (controlOf (controller r)) &&
    decide (expected r = .dctcp (after r))

def continuous (marked : Bool) (prev : Dctcp.State) (una : Nat) : List (List Nat) → Bool
  | [] => una == 8500
  | r :: rs =>
    decide (before r = prev) && una + r[1]! == r[4]! &&
      r[5]! == (if marked && r[1]! == 1000 then 1 else 0) &&
      continuous marked (after r) r[4]! rs

/-- Instantiate the shipped controller theorem and identify its result with
the recorded raw after-state through the RFC 8257 progress specification. -/
theorem row_refines (r : List Nat) (h : checked r = true) :
    ∃ x, step r = ok x ∧ controlOf x = .dctcp (after r) := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, call, result⟩ := new_ack_mode_refines (controller r) (asWord r[1]!) (asWord r[0]!)
    (asWord r[2]!) (asWord r[3]!) (asWord r[4]!) (r[5]! == 1)
    ((TcpWitness.admittedB_iff _).mp h.1.2)
  exact ⟨x, call, result.trans h.2⟩

def Realized (c : Capture) : Prop :=
  c.marked.length = 9 ∧ c.unmarked.length = 9 ∧
  continuous true (Dctcp.initial 1000) 0 c.marked = true ∧
  continuous false (Dctcp.initial 1000) 0 c.unmarked = true ∧
  ∀ r ∈ c.marked ++ c.unmarked, checked r = true ∧
    ∃ x, step r = ok x ∧ controlOf x = .dctcp (after r)

set_option maxHeartbeats 1000000 in
theorem applies : Realized captured := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, ?_⟩
  have all : (captured.marked ++ captured.unmarked).all checked = true := by decide +kernel
  intro r member
  have h := List.all_eq_true.mp all r member
  exact ⟨h, row_refines r h⟩

end DctcpWitness
