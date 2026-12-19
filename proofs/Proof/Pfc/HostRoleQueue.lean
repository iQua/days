import Proof.Pfc.HostRole
import Proof.Pfc.PortState

/-! Host service observes the descriptors of the physical queue. A deque
can wrap at any position. Erasing an index keeps the other entries in
their original order. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception

abbrev Packets := List (FlowDescriptor × PacketDescriptor)

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {controllers : pfc.reception.Controllers C}
  {read : PacketRead P} {flows : FlowRead F} {packets : P} {image : F}
  {values : Q → List PayloadId} {q : Q} {sets : Sets C} {mask : Pfc.PauseMask} {xs : Packets}

/-- Primitive deque operations. No pause or packet classification
enters this contract, including the index of a removal. -/
structure Deque (ops : pfc.host.Queue Q) (values : Q → List PayloadId) (q : Q) : Prop where
  head : ops.head q = ok (values q).head?
  slices : ∃ left right, ops.slices q = ok (left, right) ∧ left.val ++ right.val = values q
  fits : (values q).length ≤ Usize.max
  remove : ∀ i : Usize, ∀ id, (values q)[i.val]? = some id →
    ∃ out, ops.remove q i = ok (some id, out) ∧ values out = (values q).eraseIdx i.val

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

private def Choice (ids : List PayloadId) (waiting : List Waiting) (mask : Pfc.PauseMask)
    (hit : Option Usize) : Prop :=
  let erase := waiting.eraseP fun w => Pfc.eligible mask w.priority
  match hit with
  | none => Host.eligible mask waiting = none ∧ erase = waiting
  | some i => ∃ id, ids[i.val]? = some id ∧
      (Host.eligible mask waiting).map Waiting.payload = some id.val ∧ erase = waiting.eraseIdx i.val

private theorem first_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (counts : Counts controllers sets mask) :
    ∃ hit, pfc.host.first ops controllers read flows q sets packets image = ok (.Ok hit) ∧
      Choice (values q) (xs.map Switch.waiter) mask hit := by
  cases h : (values q).head? with
  | none =>
    have empty := List.head?_eq_none_iff.mp h
    rw [d.ids_match, List.map_eq_nil_iff] at empty
    subst xs
    exact ⟨none, by simp [pfc.host.first, queue.head, h], rfl, rfl⟩
  | some head =>
    obtain ⟨left, right, pieces, concat⟩ := queue.slices
    let classifier :=
      pfc.host.first.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
        ops controllers read flows
    have resident : Switch.Resident classifier (packets, image) left right xs := by
      refine ⟨concat.trans d.ids_match, ?_, d.classes, ?_⟩
      · simpa [d.ids_match] using queue.fits
      · exact fun x hx => class_read (d.packet x hx) (d.flow x hx)
    obtain ⟨bits, load, bits_ok⟩ := mask_refines counts
    obtain ⟨hit, reads, scan, chosen⟩ := Host.eligible_service resident.rows bits_ok
    dsimp only [classifier] at scan
    refine ⟨hit.map Prod.fst, ?_, ?_⟩
    · cases hit with
      | none => simp [pfc.host.first, queue.head, h, pieces, load, scan,
          core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map]
      | some pair =>
        rcases pair with ⟨pos, id⟩
        simp [pfc.host.first, queue.head, h, pieces, load, scan,
          core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
          pfc.host.first.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairUsizePayloadIdUsize.call_once]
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

theorem eligible_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (counts : Counts controllers sets mask) :
    ∃ hit, pfc.host.first ops controllers read flows q sets packets image = ok (.Ok hit) ∧
      hit.isSome = (Host.eligible mask (xs.map Switch.waiter)).isSome := by
  obtain ⟨hit, scan, choice⟩ := first_refines queue d counts
  refine ⟨hit, scan, ?_⟩
  cases hit with
  | none => rw [choice.1]; rfl
  | some i =>
    obtain ⟨_, _, picked, _⟩ := choice
    cases e : Host.eligible mask (xs.map Switch.waiter) <;> simp_all

/-- Service consumes the ready bit even on a busy-port error or a miss.
The link and winner are the inputs to normal transmission. The in-service
slot gets the exact descriptor removed from the queue. -/
theorem ready_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (counts : Counts controllers sets mask) (node : NodeId) (link : LinkId)
    (busy : Option PayloadId) (pending : Bool) (cursor : Nat) :
    let p : Port := ⟨mask, xs.map Switch.waiter, busy.map UScalar.val, pending, cursor⟩
    let s := ready p
    ∃ final, ∃ picked serving : Option PayloadId,
      pfc.host.ready ops controllers read flows node link q busy pending
        (some (sets, none)) packets image = ok
          ((if s.alreadyBusy then .Err (.HostAlreadyTransmitting node)
            else .Ok (picked.map fun id => (link, id))), final, serving, s.port.ready,
            some (sets, none)) ∧
      picked.map UScalar.val = s.selected ∧ serving.map UScalar.val = s.port.busy ∧
      (values final).map UScalar.val = s.port.waiting.map Waiting.payload := by
  cases busy with
  | some current => exact ⟨q, none, some current, rfl, rfl, rfl, d.payloads⟩
  | none =>
    obtain ⟨hit, run, choice⟩ := first_refines queue d counts
    cases hit with
    | none =>
      obtain ⟨miss, kept⟩ := choice
      refine ⟨q, none, none, ?_⟩
      simp [pfc.host.ready, run, core.result.Result.Insts.CoreOpsTry.branch,
        ready, miss, kept, d.payloads]
    | some pos =>
      obtain ⟨id, here, selected, rest⟩ := choice
      obtain ⟨final, remove, values_eq⟩ := queue.remove pos id here
      refine ⟨final, some id, some id, ?_⟩
      simp [pfc.host.ready, run, core.result.Result.Insts.CoreOpsTry.branch,
        core.option.Option.ok_or, remove, ready, selected, rest, values_eq, ← List.eraseIdx_map,
        d.payloads]

end PfcControl.HostRole
