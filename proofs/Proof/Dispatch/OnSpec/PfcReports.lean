import Proof.Dispatch.OnSpec.PfcInstalled

/-! # The first PAUSE and last RESUME across both concrete rows -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptivePfcSpec (Site Input Output State answer)
open RailSpec (Node)
open PfcControl.Threshold (Delivery)

/-- The union of requests made by the actual queue monitors. -/
def asks (s : View) (l p : Nat) : Bool :=
  s.privateState.rest.queues.any fun q => (monitor q l p).any (·.asserted)

/-- There is exactly one answer for a change to the union, and
    silence for the link and priority otherwise. -/
def Reports (s w : View) (sent : Option Delivery) : Prop :=
  ∀ l p, answer sent l p = if asks s l p = asks w l p then none else some (asks w l p)

variable {s w : View} {st next : State} {site : Site}
    {f : SpraySpec.Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy}
    {e : Input} {o : Output}

theorem Scan.requests (row : Scan st site s.privateState.rest.queues) (l p : Nat) :
    asks s l p = st.asks site l p := by
  have bits : s.privateState.rest.queues.map (fun q => (monitor q l p).any (·.asserted)) =
      site.ports.map (fun n => st.asserted n l p) := by
    apply List.ext_getElem
    · simp [row.length]
    intro k left right
    have a := List.getElem?_eq_getElem (show k < s.privateState.rest.queues.length by simpa using left)
    have b := List.getElem?_eq_getElem (show k < site.ports.length by simpa using right)
    simp only [List.getElem_map, AdaptivePfcSpec.State.asserted, row.reads k _ _ a b]
  simpa only [List.any_map, Function.comp_def, id_eq, asks, AdaptivePfcSpec.State.asks] using
    congrArg (fun xs => xs.any id) bits

theorem reports (pre : Scan st site s.privateState.rest.queues)
    (post : Scan next site w.privateState.rest.queues)
    (inside : st.Ported site) (step : st.step f seed policy site e = some (next, o)) :
    Reports s w o.control := by
  intro l p
  rw [pre.requests l p, post.requests l p]
  obtain ⟨now, said⟩ := AdaptivePfcSpec.step_tells inside step l p
  cases sent : answer o.control l p with
  | none =>
    rw [sent, Option.getD_none] at now
    simp [now]
  | some bit =>
    rw [sent, Option.getD_some] at now
    simp [now, said bit sent]

end DispatchProof.OnSpec.Adaptive.Pause
