import Proof.Wfq.Check
import Proof.Wfq.Waiting

/-! Check the exact set of priorities that must once have been
bypassed. Current pauses do not determine whether bypass was possible. -/
namespace WfqProof.History

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open WfqSpec alloc.vec

variable {A T R C : Type} {a : scalar.wfq.Arithmetic A Q Nat} {table : scalar.wfq.Tags T Q}
  {get : Lookup T} {s : State T} {read : Read R} {ctx : R}
  {view : PayloadId → Resident} {busy : Option PayloadId}
  {ctrl : Control C} {links : C} {controlled : Nat → Bool}

private theorem empty {v : Vec U8} {n : Nat} (init : v.val = List.replicate n 0#u8) :
    Encodes v.val n (fun _ => 0) := by
  rw [Encodes, init, List.map_replicate, List.map_const', List.length_range]
  rfl

private theorem start (v : Vec U8) (init : v.val = List.replicate s.weights.val.length 0#u8)
    (someBusy : ∀ id ∈ busy, Reads a table s read ctx view id) :
    ∃ m latest,
      (match (generalizing := false) busy with
       | none => ok (v, none)
       | some id => do
         let (i, p, older) ← wfq.resident a table read s id ctx
         if older then
           let b ← 1#u8 <<< p
           let (_, change) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U8) v i
           ok (change b, none)
         else ok (v, some i)) = ok (m, latest) ∧
      Encodes m.val s.weights.val.length (skipped (busy.map view) []) ∧
      Latest (busy.map view) latest := by
  have zero := empty init
  cases busy with
  | none => exact ⟨v, none, rfl, zero, by simp [Latest, supplied]⟩
  | some id =>
    obtain ⟨i, p, run, slot⟩ := someBusy id rfl
    simp only [run, bind_ok, uncurry]
    cases older : (view id).older with
    | false =>
      refine ⟨v, some i, rfl, ?_, ?_⟩
      · have eq : skipped (some (view id)) [] = fun _ => 0 := by
          funext c
          simp [skipped, older]
        simpa only [Option.map_some, eq] using zero
      · simp [Latest, supplied, older, UScalar.eq_equiv, slot.index]
    | true =>
      obtain ⟨b, shiftEq, value⟩ := shift p slot.small
      obtain ⟨x, atI, _⟩ := zero.entry slot.fits
      refine ⟨v.set i b, none, ?_, ?_, by simp [Latest, supplied, older]⟩
      · simp only [bind_ok, uncurry, ite_true, shiftEq, index_mut atI]
      · rw [Vec.set_val_eq]
        refine zero.write i b (fun c => ?_)
        by_cases same : (view id).classId = c <;>
          simp [skipped, older, same, slot.index, value, slot.key]

private theorem classify (left right : Slice PayloadId)
    (all : ∀ id ∈ left.val ++ right.val, Reads a table s read ctx view id)
    (service : ∀ id ∈ busy, Reads a table s read ctx view id)
    (order : Coherent ((left.val ++ right.val).map view))
    (controllers : Controls ctrl links controlled) (departures : U64) :
    ∃ r, wfq.bypassed_priorities a table read ctrl s busy (left, right) ctx links departures =
        ok r ∧ project r = history s.weights.val.length (busy.map view)
          ((left.val ++ right.val).map view) controlled departures.val := by
  obtain ⟨v, allocate, init, _⟩ := Protocols.success
    (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 s.weights.len rfl)
  rw [Vec.len_val, Vec.length] at init
  obtain ⟨m, latest, serve, before, last⟩ := start v init service
  rw [List.map_append] at order ⊢
  obtain ⟨l, first, firstMasks⟩ := waiting_refines left
    (fun id mem => all id (List.mem_append_left _ mem)) m.slice [] before
    (List.pairwise_append.mp order).1
  obtain ⟨r, second, result⟩ := waiting_refines right
    (fun id mem => all id (List.mem_append_right _ mem)) l (left.val.map view) firstMasks order
  obtain ⟨out, finish, ok⟩ := check_refines controllers last departures ⟨r⟩ result
  refine ⟨out, ?_, ok⟩
  simp only [wfq.bypassed_priorities, allocate, bind_ok, lift, Vec.deref_mut, uncurry]
  conv =>
    lhs
    arg 1
    equals Result.ok (m, latest) => exact serve
  simp only [bind_ok, uncurry, first, second, finish]

/-- The validator gets its order and tag coverage from structural
validation. Its descriptor inputs are the raw packet and flow tables.
All possible acceptances and both typed refusals are covered. -/
theorem bypassed_priorities_refines (ex : Exact a) (map : Table table get)
    (left right : Slice PayloadId)
    (live : Live get s (left.val ++ right.val) busy)
    (desc : PayloadId → PacketDescriptor) (flow : PayloadId → FlowDescriptor)
    (images : ∀ id ∈ (left.val ++ right.val) ++ busy.toList,
      (desc id).id = id ∧ (flow id).id = (desc id).flow ∧
      ((flow id).priority.val < 8 ∧ (flow id).feedback_priority.val < 8) ∧
      read.call ctx id = (do
        let priority ← (flow id).packet_priority (desc id).kind
        ok (desc id, priority)))
    (controllers : Controls ctrl links controlled) (departures : U64) :
    let view := resident get s desc flow
    ∃ r, wfq.bypassed_priorities a table read ctrl s busy (left, right) ctx links departures =
        ok r ∧ project r = history s.weights.val.length (busy.map view)
          ((left.val ++ right.val).map view) controlled departures.val := by
  intro view
  have all : ∀ id ∈ (left.val ++ right.val) ++ busy.toList,
      Reads a table s read ctx view id := by
    intro id mem
    obtain ⟨same, owner, classes, fields⟩ := images id mem
    exact resident_refines ex map live.valid (id := id) (desc := desc) (flow := flow)
      ⟨same, owner, live.present id mem, classes, fields⟩
  exact classify left right (fun id mem => all id (List.mem_append_left _ mem))
    (fun id mem => all id (List.mem_append_right _ (by simpa using mem)))
    (coherent (s := s) live.order.ordered desc flow) controllers departures

end WfqProof.History
