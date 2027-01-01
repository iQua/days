import Proof.Local.RowsAdaptive
import Proof.Dispatch.ArrivalStep

/-! # Dispatch with the SACK replies in flight removed -/

namespace LocalProof
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.TransitionState
open StoreProof (StoreInv payloadOf)

variable {R : Owed} {g k g' : State} {n : Node} {h : model.TransitionHandler} {a : event.Event}
  {c c' : alloc.vec.Vec event.Event} {o : Option Outgoing}

namespace Rows

@[agree] theorem dispatch {HPCC S T : Bool} {out : Option Outgoing} (O : Owing R g k)
    (store : StoreInv payloadOf g.packets) (own : Undue R n g a.payload h) :
    Follow (Steps fun u v x y => u = v ∧ Side R x y)
      (dispatch_selected HPCC S T g n h a c out) (dispatch_selected HPCC S T k n h a c out) := by
  have shifted (probe) : Undue R n { g with stage_probe := probe } a.payload h := by
    cases h <;> exact own
  unfold dispatch_selected
  cases h <;> dsimp only [Undue] at own ⊢
  all_goals walk

theorem returned {α : Type} {m m' : Result (core.result.Result Unit scalar.ExecutionError × State × α)}
    {r : α} (same : Follow (Steps fun u v x y => u = v ∧ Side R x y) m m')
    (run : m = ok (.Ok (), g', r)) : ∃ k', m' = ok (.Ok (), k', r) ∧ Owing R g' k' := by
  obtain ⟨⟨_, _⟩, result, u, v, i, j, eq, x, y, s, l, d, E⟩ := same _ run ⟨(), rfl⟩
  dsimp only at i j l d
  cases i
  subst v
  cases l
  exact ⟨y, by rw [result, j, d], E⟩

end Rows

/-- A successful serial call has the same children and outgoing telemetry without the pending rows. -/
theorem dispatch_rows {HPCC S T : Bool} (O : Owing R g k) (whole : g.local_node = none)
    (store : StoreInv payloadOf g.packets) (own : Undue R n g a.payload h)
    (run : dispatch_selected HPCC S T g n h a c none = ok (.Ok (), g', c', o)) :
    ∃ k', dispatch_selected HPCC S T k n h a c none = ok (.Ok (), k', c', o) ∧ Owing R g' k' :=
  Rows.returned (Rows.dispatch { O with whole := whole } store own) run

end LocalProof
