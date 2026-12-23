import Proof.Accept.Readers
import Proof.Dispatch.ImageWitness

/-! # The notes of `validate_packets_and_derive_delays`

`DerivedChannelDelays` has two parts: the least delay of each hop, and the hops that need a channel. The closure
`note` keeps them. The validator passes the delays to `channel::check`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small (Hops leastAt note)

/-- `DerivedChannelDelays`. -/
structure Notes where
  possible : Hops
  required : List Wiring.Crossing

/-- `DerivedChannelDelays::note`. -/
def Notes.put (t : Notes) (hop : Wiring.Crossing) (delay : U64) (live : Bool) : Notes :=
  ⟨note t.possible hop delay, if live then hop :: t.required else t.required⟩

/-- The closure `note`. -/
def noting : core.ops.function.FnMut Notes (event.LinkId × event.NodeId × U64 × Bool) Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun t x => ok ((), t.put (x.1, x.2.1) x.2.2.1 x.2.2.2)⟩

/-- How the proofs read the notes. -/
def notebook : Wiring.Notebook Notes := ⟨fun t => leastAt t.possible, fun t hop => hop ∈ t.required⟩

/-- **The closure keeps the least delay of a hop, and never forgets a hop.** -/
theorem notes : notebook.Notes noting := by
  constructor
  intro t t' l u delay live run
  simp only [noting, ok.injEq, Prod.mk.injEq, true_and] at run
  subst run
  obtain ⟨⟨later, _⟩, _, least⟩ := Small.notes.put (t := t.possible) (l := l) (u := u) (delay := delay) (live := live) rfl
  refine ⟨⟨later, fun hop has => ?_⟩, fun on => ?_, least⟩ <;> simp only [notebook, Notes.put] at *
  · split <;> simp [has]
  · simp [on]

end DispatchProof.Accept
