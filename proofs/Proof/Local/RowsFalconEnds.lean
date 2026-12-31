import Proof.Local.RowsSource

/-! # Lending a Falcon endpoint with some bitmaps still on the way

The sender and receiver maps are identical. The live reply map is the
only part of the Falcon host that differs between the two executions. -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (bitmapsOf)
open DispatchProof.Completion (bound same)

variable {F : Rows} {rs : Option image.SwiftHostReceivers}

@[agree] theorem sender_mut {flow} (H : Holding F (bitmapsOf rs)) :
    Follow (Calls fun x y => ∃ o back, x = (o, back) ∧ y = (o, fun v => lessEnds F (back v)) ∧
      ∀ v, Holding F (bitmapsOf (back v)))
      (scalar.host.falcon.sender_mut rs flow) (scalar.host.falcon.sender_mut (lessEnds F rs) flow) := by
  rintro x run -
  rcases rs with _ | ⟨rows, _ | e⟩ <;>
    simp only [scalar.host.falcon.sender_mut, scalar.host.falcon.ends, lessEnds, lessSwift, lessFalcon,
      Option.map_none, Option.map_some, bind_ok, uncurry] at run ⊢
  · cases same run; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => H⟩
  · cases same run; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => H⟩
  · obtain ⟨⟨o, back⟩, get, run⟩ := bound run
    cases same run
    rw [get, bind_ok]
    exact ⟨_, rfl, _, _, rfl, rfl, fun _ => H⟩

end LocalProof.Rows
