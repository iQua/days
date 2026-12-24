import Proof.Pfc.SwitchGate

/-! The physical queue of a port and the descriptors of its packets. A
deque can wrap at any position. Erasing an index keeps the other entries in
their original order. -/

namespace PfcControl

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open Reception

abbrev PortQueue.Packets := List (FlowDescriptor × PacketDescriptor)

namespace Switch

open PortQueue

/-- The PFC class of a packet of a flow, by the packet's kind. -/
abbrev KindRead (F : Type) :=
  core.ops.function.Fn F (FlowId × PacketKind) (core.result.Result Usize ExecutionError)

/-- The class lookup agrees with each queued packet's flow descriptor. -/
def Classified {F : Type} (classes : KindRead F) (image : F) (xs : Packets) : Prop :=
  ∀ x ∈ xs, classes.call image (x.2.flow, x.2.kind) = (do
    let c ← x.1.packet_priority x.2.kind
    ok (.Ok (core.convert.num.FromUsizeU8.from c)))

/-- The class lookup that reads the flow descriptor, as the arms do. -/
def classOf {F : Type} (flows : FlowRead F) : KindRead F :=
  let call (image : F) (arg : FlowId × PacketKind) : Result (core.result.Result Usize ExecutionError) := do
    let r ← flows.call image arg.1
    match r with
    | core.result.Result.Ok f =>
      let c ← f.packet_priority arg.2
      ok (.Ok (core.convert.num.FromUsizeU8.from c))
    | core.result.Result.Err e => ok (.Err e)
  { FnMutInst :=
      { FnOnceInst := { call_once := call }
        call_mut := fun image arg => do
          let r ← call image arg
          ok (r, image) }
    call := call }

end Switch

namespace PortQueue

open Switch LeanGuard.Days.Semantics

variable {Q C P F : Type} {read : PacketRead P} {flows : FlowRead F} {packets : P} {image : F}
  {xs : Packets}

/-- Primitive deque operations. No pause or packet classification
enters this contract, including the index of a removal. -/
structure Deque (ops : pfc.host.Queue Q) (values : Q → List PayloadId) (q : Q) : Prop where
  head : ops.head q = ok (values q).head?
  slices : ∃ left right, ops.slices q = ok (left, right) ∧ left.val ++ right.val = values q
  fits : (values q).length ≤ Usize.max
  remove : ∀ i : Usize, ∀ id, (values q)[i.val]? = some id →
    ∃ out, ops.remove q i = ok (some id, out) ∧ values out = (values q).eraseIdx i.val
  pop : ∃ out, ops.pop q = ok ((values q).head?, out) ∧ values out = (values q).tail

/-- Both lookups refer to the same immutable descriptors. Either class
may be used by the packet classifier. -/
structure Descriptors (read : PacketRead P) (flows : FlowRead F)
    (packets : P) (image : F) (ids : List PayloadId) (xs : Packets) : Prop where
  ids_match : ids = xs.map (fun x => x.2.id)
  classes : ∀ x ∈ xs, x.1.priority.val < 8 ∧ x.1.feedback_priority.val < 8
  packet : ∀ x ∈ xs, read.call packets x.2.id = ok (.Ok x.2)
  flow : ∀ x ∈ xs, flows.call image x.2.flow = ok (.Ok x.1)

theorem Descriptors.payloads {ids : List PayloadId}
    (d : Descriptors read flows packets image ids xs) :
    ids.map UScalar.val = (xs.map Switch.waiter).map Waiting.payload := by
  simp [d.ids_match, Function.comp_def, Switch.waiter]

/-- `classOf` reads the class from the same flow descriptors. -/
theorem _root_.PfcControl.Switch.classified {ids : List PayloadId} (ds : Descriptors read flows packets image ids xs) :
    Classified (classOf flows) image xs := by
  intro x hx
  simp [classOf, ds.flow x hx]

/-- The counter of departures saturates at no value. The caller reports
the exhausted word. -/
theorem increment (n : U64) :
    if n.val = maxWord then U64.checked_add n 1#u64 = none
    else ∃ next, U64.checked_add n 1#u64 = some next ∧ next.val = n.val + 1 := by
  have add := U64.checked_add_bv_spec n 1#u64
  have bound := U64.le_max n
  rw [show (1#u64).val = 1 from rfl] at add
  simp only [U64.max_eq] at add
  have max : maxWord = 18446744073709551615 := rfl
  rw [max]
  cases h : U64.checked_add n 1#u64 with
  | none =>
    rw [h] at add
    rw [ite_eq_left (by omega)]
  | some c =>
    rw [h] at add
    rw [ite_eq_right (by omega)]
    exact ⟨c, rfl, add.2.1⟩

end PortQueue

end PfcControl
