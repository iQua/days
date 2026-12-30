import Proof.Dispatch.Setup

/-! # The records at the start of a run

The state that `new` returns and the first state of the model have recorded nothing, and the
completion of each packet in service carries the CE bit that the packet has in the packet table. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model SwitchArm

variable {im : Image} {bits : SentBits} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {mode : scalar.ObservationMode} {x : State} {s : MachineState (family (Role HostArm.Kept))}

/-- **A run starts with equal records**, all empty. -/
theorem Starts.reports (start : Starts im mode x) (h : Imports bits im c net) (init : InitialMachine net s) : Reports x s := by
  obtain ⟨pending, counts, packets, departures, arrivals, _⟩ := init
  have empty (p : Nat) : ¬Trace.lookup p s.observedPackets ≠ none := by rw [packets]; simp [Trace.lookup]
  refine ⟨⟨?_, fun full => ⟨full, ?_, fun i => ?_, ?_, ?_, ⟨fun _ => rfl, fun _ => by simp [HostArm.kindOf], fun _ => rfl⟩⟩⟩, fun p e _ _ some' => absurd some' (empty p), fun b mem done e here => .inl ?_⟩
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

variable {H M A Y : Type} [Ord M] {ct : Containers H M A} {d : Driver A State Y}
  {via : Wiring.Choices}
  {body : Body Assembly.Rows} {q last : Queue H M} {y : Y} {final : State} {frames : List (Frame Assembly.Rows)}
  {after : MachineState Assembly.Rows}

/-- **At the end of a run the engine has recorded what the model has**, for a run that starts in the
state that `new` returns. -/
theorem Passed.recorded {l : Launch H M A Y} {mode : scalar.ObservationMode} (p : Passed l.im via) (start : Starts l.im mode l.x)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) {before : MachineState Assembly.Rows} (init : InitialMachine l.setting.image before)
    (run : Execution l.c l.d l.setting.image body l.setting.shape q before l.x y last final l.log frames after) :
    Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) :=
  (run.sees (start.reports (p.imports start whole) init)).same

end DispatchProof.Start
