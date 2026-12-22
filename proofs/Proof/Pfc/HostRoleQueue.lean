import Proof.Pfc.HostRole
import Proof.Pfc.SwitchGate

/-! Host service observes the descriptors of the physical queue. A deque
can wrap at any position. Erasing an index keeps the other entries in
their original order. -/

namespace PfcControl

namespace HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception

abbrev Packets := List (FlowDescriptor × PacketDescriptor)

end HostRole

namespace Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open Reception HostRole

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

namespace HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception Switch

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {controllers : pfc.reception.Controllers C}
  {read : PacketRead P} {flows : FlowRead F} {classes : KindRead F} {packets : P} {image : F}
  {values : Q → List PayloadId} {q : Q} {sets : Sets C} {mask : Pfc.PauseMask} {xs : Packets}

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

private def Choice (ids : List PayloadId) (waiting : List Waiting) (mask : Pfc.PauseMask)
    (hit : Option Usize) : Prop :=
  let erase := waiting.eraseP fun w => Pfc.eligible mask w.priority
  match hit with
  | none => Host.eligible mask waiting = none ∧ erase = waiting
  | some i => ∃ id, ids[i.val]? = some id ∧
      (Host.eligible mask waiting).map Waiting.payload = some id.val ∧ erase = waiting.eraseIdx i.val

private theorem first_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Classified classes image xs) (counts : Counts controllers sets mask) :
    ∃ hit, pfc.host.first ops controllers read classes q sets packets image = ok (.Ok hit) ∧
      Choice (values q) (xs.map Switch.waiter) mask hit := by
  obtain ⟨left, right, pieces, concat⟩ := queue.slices
  let classifier :=
    pfc.host.first.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
      ops controllers read classes
  have resident : Switch.Resident classifier (packets, image) left right xs := by
    refine ⟨concat.trans d.ids_match, ?_, d.classes, ?_⟩
    · simpa [d.ids_match] using queue.fits
    · intro x hx
      change (do
        let r ← read.call packets x.2.id
        _) = _
      have label := labels x hx
      simp [d.packet x hx, core.result.Result.Insts.CoreOpsTry.branch, label]
  obtain ⟨bits, load, bits_ok⟩ := mask_refines counts
  obtain ⟨hit, reads, scan, chosen⟩ := Host.eligible_service resident.rows bits_ok
  dsimp only [classifier] at scan
  refine ⟨hit.map Prod.fst, ?_, ?_⟩
  · rcases hit with _ | ⟨pos, id⟩ <;> simp [pfc.host.first, pieces, load, scan,
      core.result.Result.Insts.CoreOpsTry.branch]
  · cases hit with
    | none => exact ⟨chosen.1, List.eraseP_of_forall_not chosen.2⟩
    | some pair =>
      rcases pair with ⟨pos, id⟩
      obtain ⟨pre, w, post, eligible, split, index, payload, free, skip, rest⟩ := chosen
      have entry : (values q)[pos.val]? = some id := by
        have eq := congrArg (fun ys => ys[pos.val]?) d.payloads
        simp only [List.getElem?_map, split, index,
          List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          Option.map_some] at eq
        rw [index]
        cases here : (values q)[pre.length]? <;> simp [here] at eq
        exact congrArg some (UScalar.eq_of_val_eq (eq.trans payload.symm))
      refine ⟨id, entry, by rw [eligible, Option.map_some, payload], ?_⟩
      dsimp only
      rw [rest, split, List.eraseP_append_right _ skip, List.eraseP_cons, ite_eq_left free]

/-- **The host's gate.** Without a paused class the port takes the head and
does not scan. That is the first eligible packet. -/
private theorem gate_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Classified classes image xs) (counts : Counts controllers sets mask) :
    (pfc.order.any_paused controllers sets = ok true ∧
      ∃ hit, pfc.host.first ops controllers read classes q sets packets image = ok (.Ok hit) ∧
        Choice (values q) (xs.map Switch.waiter) mask hit) ∨
    (pfc.order.any_paused controllers sets = ok false ∧
      (Host.eligible mask (xs.map Switch.waiter)).map Waiting.payload =
        (values q).head?.map UScalar.val ∧
      ((xs.map Switch.waiter).eraseP fun w => Pfc.eligible mask w.priority) =
        (xs.map Switch.waiter).tail) := by
  obtain ⟨blocked, test, clear⟩ := any_paused_refines counts
  cases blocked with
  | true => exact .inl ⟨test, first_refines queue d labels counts⟩
  | false =>
    refine .inr ⟨test, ?_⟩
    rw [d.ids_match]
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs =>
      have ⟨a, b⟩ := d.classes x (by simp)
      have bound : (Switch.waiter x).priority < 8 := by
        obtain ⟨c, _, eq, _, which⟩ := Admission.packet_priority_refines x.1 x.2.kind
        change Admission.packetClass x.1 x.2.kind < 8
        rw [← eq]
        rcases which with rfl | rfl <;> assumption
      have free := clear.mp rfl _ bound
      simp [Host.eligible, free, show (Switch.waiter x).payload = x.2.id.val from rfl]

theorem eligible_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Classified classes image xs) (counts : Counts controllers sets mask) :
    (pfc.order.any_paused controllers sets = ok true ∧
      ∃ hit, pfc.host.first ops controllers read classes q sets packets image = ok (.Ok hit) ∧
        hit.isSome = (Host.eligible mask (xs.map Switch.waiter)).isSome) ∨
    (pfc.order.any_paused controllers sets = ok false ∧
      (values q).head?.isSome = (Host.eligible mask (xs.map Switch.waiter)).isSome) := by
  rcases gate_refines queue d labels counts with ⟨test, hit, scan, choice⟩ | ⟨test, head, _⟩
  · refine .inl ⟨test, hit, scan, ?_⟩
    cases hit with
    | none => rw [choice.1]; rfl
    | some i =>
      obtain ⟨_, _, picked, _⟩ := choice
      cases e : Host.eligible mask (xs.map Switch.waiter) <;> simp_all
  · refine .inr ⟨test, ?_⟩
    simpa using (congrArg Option.isSome head).symm

/-- Service consumes the ready bit even on a busy-port error or a miss.
The link and winner are the inputs to normal transmission. The in-service
slot gets the exact descriptor removed from the queue. -/
theorem ready_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Classified classes image xs)
    (counts : Counts controllers sets mask) (node : NodeId) (link : LinkId)
    (busy : Option PayloadId) (pending : Bool) (cursor : Nat) :
    let p : Port := ⟨mask, xs.map Switch.waiter, busy.map UScalar.val, pending, cursor⟩
    let s := ready p
    ∃ final, ∃ picked serving : Option PayloadId,
      pfc.host.ready ops controllers read classes node link q busy pending
        (some sets) none packets image = ok
          ((if s.alreadyBusy then .Err (.HostAlreadyTransmitting node)
            else .Ok (picked.map fun id => (link, id))), final, serving, s.port.ready, none) ∧
      picked.map UScalar.val = s.selected ∧ serving.map UScalar.val = s.port.busy ∧
      (values final).map UScalar.val = s.port.waiting.map Waiting.payload := by
  cases busy with
  | some current => exact ⟨q, none, some current, rfl, rfl, rfl, d.payloads⟩
  | none =>
    rcases gate_refines queue d labels counts with ⟨test, hit, run, choice⟩ | ⟨test, selected, rest⟩
    · cases hit with
      | none =>
        obtain ⟨miss, kept⟩ := choice
        refine ⟨q, none, none, ?_⟩
        simp [pfc.host.ready, test, run, core.result.Result.Insts.CoreOpsTry.branch,
          ready, miss, kept, d.payloads]
      | some pos =>
        obtain ⟨id, here, selected, rest⟩ := choice
        obtain ⟨final, remove, values_eq⟩ := queue.remove pos id here
        refine ⟨final, some id, some id, ?_⟩
        simp [pfc.host.ready, test, run, core.result.Result.Insts.CoreOpsTry.branch,
          core.option.Option.ok_or, remove, ready, selected, rest, values_eq, ← List.eraseIdx_map,
          d.payloads]
    · obtain ⟨final, pop, values_eq⟩ := queue.pop
      have left : (values final).map UScalar.val =
          ((xs.map Switch.waiter).map Waiting.payload).tail := by
        rw [values_eq, List.map_tail, d.payloads]
      refine ⟨final, (values q).head?, (values q).head?, ?_⟩
      cases h : (values q).head? <;>
        simp_all [pfc.host.ready, ready]

end HostRole

end PfcControl
