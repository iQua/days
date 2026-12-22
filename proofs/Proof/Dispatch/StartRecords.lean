import Proof.Dispatch.Launch

/-! # The records at the start of a run

The state that `new` returns and the first state of the model have recorded nothing, and the
completion of each packet in service carries the CE bit that the packet has in the packet table. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model SwitchArm

variable {im : Image} {bits : SentBits} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {mode : scalar.ObservationMode} {x : State} {s : MachineState (family (Role HostArm.Kept))}

/-- **A run starts with equal records**, all empty. -/
theorem Starts.reports (start : Starts im mode x) (h : Imports bits im c net) (init : InitialMachine net s) : Reports x s := by
  obtain ⟨pending, counts, packets, departures, arrivals, _⟩ := init
  have empty (p : Nat) : ¬Trace.lookup p s.observedPackets ≠ none := by rw [packets]; simp [Trace.lookup]
  refine ⟨⟨?_, fun full => ⟨full, ?_, fun i => ?_, ?_, ?_⟩⟩, fun p e _ _ some' => absurd some' (empty p), fun b mem done e here => .inl ?_⟩
  · exact start.unused.summary.trans counts.symm
  · exact start.unused.summary.trans counts.symm
  · simp [Completion.ledger, observe, packets, start.unused.observed, Completion.retainedIn, Trace.lookup]
  · simp [Completion.ledger, observe, departures, start.unused.departures]
  · simp [Completion.ledger, observe, arrivals, start.unused.arrivals]
  · rw [pending, canonicalizeEvents] at mem
    have mem : b ∈ net.initialEvents := by simpa using (mem_insertEvents_iff ..).mp mem
    rw [h.events] at mem
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
    have done : a.kind = .TxComplete := kind_injective done
    change _ = bitOf im a
    change Start.packets x a.payload.val = some e at here
    rw [start.table, initial, Option.map_eq_some_iff] at here
    obtain ⟨d, found, rfl⟩ := here
    simp [bitOf, done, imageTable, found]

end DispatchProof.Start
