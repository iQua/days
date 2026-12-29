import Proof.Tcp.Control

/-! `tests/tcp_witness.rs` captures 20 classes of (algorithm, event, phase before, phase
after) from the Reno loss fixture, the k = 16 Reno benchmark and a CUBIC loss fixture with
100 kB flows. Six small incasts add ten transitions. For each controller they exercise
a timeout in fast recovery, one below the recovery point, another on the same segment,
and a flight above the window at fast retransmit and at an ordinary timeout.

`applies` proves that every recorded state, before and after, is in the admitted domain of
`TcpProof.new_ack_refines`, `dup_ack_refines` and `timeout_refines`, and every word fits in
64 bits. `CheckTcp.lean` also replays each row through the extracted controller. -/

namespace TcpWitness

open Aeneas Aeneas.Std Result RustTime TcpSpec TcpProof

structure Capture where
  rows : List (List Nat)
  deriving Repr, DecidableEq

/-- Algorithm (0 Reno, 1 CUBIC), event (0 new ACK, 1 duplicate ACK, 2 timeout), time, acknowledged
bytes, RTT, flight, acknowledgment, recovery point, then twelve state words before and after:
MSS, window, threshold, phase (0 slow start, 1 avoidance, 2 recovery), duplicate ACKs, recover,
then the Reno counter or CUBIC's W_max, cwnd_prior, W_est, epoch, SRTT and K. -/
def captured : Capture where
  rows := [
    [0, 0, 12726, 1460, 12726, 2920, 1460, 0, 1460, 2920, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1460, 4380, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 25149, 0, 0, 2040, 0, 3500, 1460, 4380, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1460, 4380, 65535, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 1000000000, 0, 0, 2920, 0, 2920, 1460, 2920, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1460, 1460, 2920, 0, 0, 2920, 0, 0, 0, 0, 0, 0],
    [0, 0, 1000012726, 1460, 12726, 2920, 1460, 0, 1460, 1460, 2920, 0, 0, 2920, 0, 0, 0, 0, 0, 0, 1460, 2920, 2920, 1, 0, 2920, 0, 0, 0, 0, 0, 0],
    [0, 0, 1000025452, 1460, 12726, 2040, 2920, 0, 1460, 2920, 2920, 1, 0, 2920, 0, 0, 0, 0, 0, 0, 1460, 2920, 2920, 1, 0, 2920, 1460, 0, 0, 0, 0, 0],
    [0, 1, 46431, 0, 0, 8760, 0, 14600, 1460, 8760, 65535, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1460, 8760, 4380, 2, 3, 14600, 0, 0, 0, 0, 0, 0],
    [0, 1, 47492, 0, 0, 8760, 0, 14600, 1460, 8760, 4380, 2, 3, 14600, 0, 0, 0, 0, 0, 0, 1460, 10220, 4380, 2, 4, 14600, 0, 0, 0, 0, 0, 0],
    [0, 0, 63996, 8760, 17565, 11680, 14600, 0, 1460, 11680, 4380, 2, 5, 14600, 0, 0, 0, 0, 0, 0, 1460, 4380, 4380, 1, 0, 14600, 0, 0, 0, 0, 0, 0],
    [0, 0, 64133, 7300, 16879, 12410, 14600, 0, 1460, 12410, 5110, 2, 5, 17520, 0, 0, 0, 0, 0, 0, 1460, 6570, 5110, 2, 0, 17520, 0, 0, 0, 0, 0, 0],
    [0, 1, 83234, 0, 0, 5110, 0, 22630, 1460, 5110, 5110, 1, 0, 17520, 0, 0, 0, 0, 0, 0, 1460, 5110, 5110, 1, 1, 17520, 0, 0, 0, 0, 0, 0],
    [1, 0, 12726, 1460, 12726, 1460, 1460, 0, 1460, 1000000000, 44886986301, 0, 0, 0, 0, 0, 0, 18446744073709551615, 0, 0, 1460, 2000000000, 44886986301, 0, 0, 0, 0, 0, 0, 18446744073709551615, 12726, 0],
    [1, 1, 38763, 0, 0, 7300, 0, 13140, 1460, 5000000000, 44886986301, 0, 0, 0, 0, 0, 0, 18446744073709551615, 12855, 0, 1460, 5000000000, 44886986301, 0, 1, 0, 0, 0, 0, 18446744073709551615, 12855, 0],
    [1, 1, 51372, 0, 0, 7300, 0, 13140, 1460, 5000000000, 44886986301, 0, 2, 0, 0, 0, 0, 18446744073709551615, 12855, 0, 1460, 6500000000, 3500000000, 2, 3, 13140, 5000000000, 5000000000, 0, 18446744073709551615, 12855, 0],
    [1, 1, 51723, 0, 0, 7300, 0, 13140, 1460, 6500000000, 3500000000, 2, 3, 13140, 5000000000, 5000000000, 0, 18446744073709551615, 12972, 0, 1460, 7500000000, 3500000000, 2, 4, 13140, 5000000000, 5000000000, 0, 18446744073709551615, 12972, 0],
    [1, 0, 64215, 5840, 12843, 7300, 11680, 0, 1460, 6500000000, 3500000000, 2, 3, 13140, 5000000000, 5000000000, 0, 18446744073709551615, 12855, 0, 1460, 3500000000, 3500000000, 2, 0, 13140, 5000000000, 5000000000, 0, 18446744073709551615, 12853, 0],
    [1, 0, 64332, 7300, 12726, 8760, 13140, 0, 1460, 7500000000, 3500000000, 2, 4, 13140, 5000000000, 5000000000, 0, 18446744073709551615, 12972, 0, 1460, 3500000000, 3500000000, 1, 0, 13140, 5000000000, 5000000000, 3500000000, 64332, 12941, 1553616252],
    [1, 0, 64449, 1460, 12726, 4380, 14600, 0, 1460, 3500000000, 3500000000, 1, 0, 13140, 5000000000, 5000000000, 3500000000, 64332, 12941, 1553616252, 1460, 3651260504, 3500000000, 1, 0, 0, 5000000000, 5000000000, 3651260504, 64332, 12914, 1553616252],
    [1, 0, 77760, 1460, 13428, 37220, 64240, 0, 1460, 44000000000, 44886986301, 0, 0, 0, 0, 0, 0, 18446744073709551615, 13191, 0, 1460, 45000000000, 44886986301, 1, 0, 0, 45000000000, 45000000000, 45000000000, 77760, 13220, 0],
    [1, 1, 89784, 0, 0, 4380, 0, 17520, 1460, 3500000000, 3500000000, 1, 0, 13140, 5000000000, 5000000000, 3500000000, 77058, 12851, 1553616252, 1460, 3500000000, 3500000000, 1, 1, 13140, 5000000000, 5000000000, 3500000000, 77058, 12851, 1553616252],
    [1, 2, 1000077058, 0, 0, 4380, 0, 17520, 1460, 3500000000, 3500000000, 1, 2, 13140, 5000000000, 5000000000, 3500000000, 77058, 12851, 1553616252, 1460, 1000000000, 2100000000, 0, 0, 17520, 0, 3500000000, 0, 18446744073709551615, 12851, 0],
    [0, 2, 3000012446, 0, 0, 8030, 0, 53290, 1460, 8030, 5110, 2, 2, 46720, 0, 0, 0, 0, 0, 0, 1460, 1460, 2920, 0, 0, 53290, 0, 0, 0, 0, 0, 0],
    [0, 2, 4000013710, 0, 0, 6570, 0, 53290, 1460, 2920, 2920, 1, 0, 53290, 0, 0, 0, 0, 0, 0, 1460, 1460, 2920, 0, 0, 53290, 0, 0, 0, 0, 0, 0],
    [0, 2, 5000008579, 0, 0, 6812, 0, 49152, 1460, 1460, 3406, 0, 0, 49152, 0, 0, 0, 0, 0, 0, 1460, 1460, 3406, 0, 0, 49152, 0, 0, 0, 0, 0, 0],
    [0, 1, 3000022426, 0, 0, 13140, 0, 130670, 1460, 8030, 8030, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1460, 8395, 4015, 2, 3, 130670, 0, 0, 0, 0, 0, 0],
    [0, 2, 1000054249, 0, 0, 11680, 0, 43800, 1460, 8760, 8760, 1, 4, 32120, 0, 0, 0, 0, 0, 0, 1460, 1460, 4380, 0, 0, 43800, 0, 0, 0, 0, 0, 0],
    [1, 2, 3000007629, 0, 0, 16464, 0, 57344, 1460, 14200000000, 4200000000, 2, 10, 42340, 6154390451, 6154390451, 0, 18446744073709551615, 754, 0, 1460, 1000000000, 2940000000, 0, 0, 57344, 0, 4200000000, 0, 18446744073709551615, 754, 0],
    [1, 2, 4000008538, 0, 0, 12084, 0, 57344, 1460, 2000000000, 2940000000, 0, 0, 57344, 0, 4200000000, 0, 18446744073709551615, 773, 0, 1460, 1000000000, 2000000000, 0, 0, 57344, 0, 2000000000, 0, 18446744073709551615, 773, 0],
    [1, 1, 14426, 0, 0, 8760, 0, 33580, 1460, 5600000000, 5600000000, 1, 2, 0, 8000000000, 8000000000, 5600000000, 13958, 1432, 1817120592, 1460, 6920000000, 3920000000, 2, 3, 33580, 4760000000, 5600000000, 0, 18446744073709551615, 1432, 0],
    [1, 2, 1000014543, 0, 0, 10220, 0, 32120, 1460, 5600000000, 5600000000, 1, 3, 21900, 8000000000, 8000000000, 5600000000, 14543, 1540, 1817120592, 1460, 1000000000, 3920000000, 0, 0, 32120, 0, 5600000000, 0, 18446744073709551615, 1540, 0],
    [1, 2, 3000014543, 0, 0, 10220, 0, 32120, 1460, 1000000000, 3920000000, 0, 0, 32120, 0, 5600000000, 0, 18446744073709551615, 1540, 0, 1460, 1000000000, 3920000000, 0, 0, 32120, 0, 5600000000, 0, 18446744073709551615, 1540, 0]]

def phaseOfCode : Nat → Phase
  | 0 => .slowStart
  | 1 => .avoidance
  | _ => .recovery

/-- The specification's view of twelve recorded state words. -/
def specOf (algorithm : Nat) (w : List Nat) : Control :=
  if algorithm = 0 then
    .reno ⟨w[0]!, w[1]!, w[2]!, phaseOfCode w[3]!, w[4]!, w[5]!, w[6]!⟩
  else
    .cubic ⟨w[0]!, w[1]!, w[2]!, phaseOfCode w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, w[8]!, w[9]!,
      w[10]!, w[11]!⟩

def before (r : List Nat) : Control := specOf r[0]! (r.extract 8 20)
def after (r : List Nat) : Control := specOf r[0]! (r.extract 20 32)

/-- A decision procedure for `Control.Admitted`. -/
def admittedB : Control → Bool
  | .reno s => decide (0 < s.smss)
  | .cubic s => decide (0 < s.smss ∧ seg ≤ s.cwnd ∧ s.cwnd ≤ maxWindow ∧ s.ssthresh ≤ maxWindow ∧
      s.west ≤ maxWindow ∧ s.wmax ≤ maxWindow ∧ s.prior ≤ maxWindow)
  | .dctcp s => decide (0 < s.reno.smss ∧ s.window.alpha ≤ Dctcp.scale)

theorem admittedB_iff (c : Control) : admittedB c = true ↔ c.Admitted := by
  cases c with
  | reno s => simp [admittedB, Control.Admitted]
  | dctcp s => simp [admittedB, Control.Admitted]
  | cubic s =>
    simp only [admittedB, Control.Admitted, decide_eq_true_eq]
    constructor
    · intro ⟨m, f, c, t, w, x, p⟩; exact ⟨m, f, c, t, w, x, p⟩
    · intro ⟨m, f, c, t, w, x, p⟩; exact ⟨m, f, c, t, w, x, p⟩

def holds (r : List Nat) : Bool :=
  r.length == 32 && r.all (· < 2 ^ 64) && admittedB (before r) && admittedB (after r)

def Realized (c : Capture) : Prop :=
  c.rows.length = 30 ∧ c.rows.all holds = true

theorem applies : Realized captured := ⟨rfl, by decide +kernel⟩

/-- Every recorded state satisfies the premise of the refinement theorems. -/
theorem admitted (r : List Nat) (h : r ∈ captured.rows) :
    (before r).Admitted ∧ (after r).Admitted := by
  have := List.all_eq_true.mp applies.2 r h
  simp only [holds, Bool.and_eq_true] at this
  exact ⟨(admittedB_iff _).mp this.1.2, (admittedB_iff _).mp this.2⟩

/-- **An ACK of new data below the recovery point, in slow start after a timeout**, is one of the rows.
So the premises of `Host.hole_asked` occur in a real run outside fast recovery. -/
theorem hole_after_timeout : ∃ r ∈ captured.rows,
    r[1]! = 0 ∧ 0 < r[3]! ∧ phaseOfCode r[11]! = .slowStart ∧ r[6]! < r[13]! :=
  ⟨captured.rows[3]!, by decide, by decide⟩

end TcpWitness
