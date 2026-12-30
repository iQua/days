import Proof.Local.Network
import Proof.Local.Returns

/-! # Two calls on concrete states

The case for [Witness.lean](Witness.lean).

Two hosts and two switches in a row. Packet 7 is on the wire from switch 2 to switch 3: switch 2 still
transmits it, and it arrives at switch 3 in the same nanosecond. The port of switch 3 marks each packet, so
the serial entry of packet 7 gets the congestion bit while switch 2 holds its own copy. In two other calls,
switch 2 completes packet 7, and host 0 completes packet 8. Each call returns, on the serial state and on the
state of its worker, in `Full`. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof DispatchProof.Small

/-! ## The states -/

def h₀ := host 0#u64 [9#u64] (some 8#u64) 3#u64
def h₁ := host 9#u64 [] none 0#u64
def s₂ := switch 1#u64 (some 7#u64)
def s₃ := switch 2#u64 none

variable (mode : scalar.ObservationMode)

/-- The serial state, and the states of the workers of host 0 and of the switches 2 and 3. -/
def g : scalar.TransitionState := state mode none (.Table ⟨vec [h₀, h₁], vec [seat, seat]⟩) [s₂, s₃] [vec [0#u64], vec [0#u64]]
  [held 7#u64 0#u64 1#u64, held 8#u64 1000#u64 1#u64, held 9#u64 2000#u64 0#u64] (by decide) (by decide) (by decide)
def l₀ : scalar.TransitionState := state mode (some n₀) (.Local ⟨h₀, seat⟩) [] [] [held 8#u64 1000#u64 1#u64, held 9#u64 2000#u64 0#u64] (by decide) (by decide) (by decide)
def l₂ : scalar.TransitionState := state mode (some n₂) .Empty [s₂] [vec [0#u64]] [held 7#u64 0#u64 1#u64] (by decide) (by decide) (by decide)
def l₃ : scalar.TransitionState := state mode (some n₃) .Empty [s₃] [vec [0#u64]] [⟨segment 7#u64 0#u64, none, 0#u64, 0#u32, false⟩] (by decide) (by decide) (by decide)

def arrives : event.Event := ⟨⟨5#u64, 0#u16, 2#u64, 4#u64⟩, 3#u64, .RemoteArrival, 7#u64⟩
def leaves : event.Event := ⟨⟨5#u64, 1#u16, 2#u64, 4#u64⟩, 2#u64, .TxComplete, 7#u64⟩
def completes : event.Event := ⟨⟨5#u64, 1#u16, 0#u64, 2#u64⟩, 0#u64, .TxComplete, 8#u64⟩

/-! ## The runs -/

scoped notation "G" => g scalar.ObservationMode.Full
scoped notation "L₀" => l₀ scalar.ObservationMode.Full
scoped notation "L₂" => l₂ scalar.ObservationMode.Full
scoped notation "L₃" => l₃ scalar.ObservationMode.Full
scoped notation "arrival" => scalar.switch.TransitionState.switch_remote_arrival false false false
scoped notation "departure" => scalar.switch.TransitionState.switch_tx_complete false
scoped notation "completion" => scalar.host.TransitionState.host_tx_complete false

theorem arrival_local : ∃ l' c, arrival L₃ n₃ arrives (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by runs []⟩
theorem arrival_serial : ∃ g' c, arrival G n₃ arrives (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by runs []⟩
theorem departure_local : ∃ l' c, departure L₂ n₂ leaves (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by runs []⟩
theorem departure_serial : ∃ g' c, departure G n₂ leaves (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by runs []⟩
theorem completion_local : ∃ l' c, completion L₀ n₀ completes (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by runs []⟩
theorem completion_serial : ∃ g' c, completion G n₀ completes (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by runs []⟩

end LocalCase
