import Proof.Accept.AdaptiveInitial
import Proof.Dispatch.AdaptiveVisit
import Proof.Dispatch.AdaptiveWiring
import Proof.Dispatch.PathChange
import Proof.Dispatch.SprayPaths

/-! # Decoded prefixes in the LP numbering of the executor -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion Start Model
open EventProof
open SprayProof (decodedLinks)
open RailSpec (Node)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
  {e : Ends} {r : U32} {path : Trip.Path}

/-- The check on physical switch numbers and the check on LP slots
    together identify an adaptive switch in either direction. -/
structure Point (im : image.SimulationImage) (plan : spray.SprayImage) (n : image.NodeDescriptor) : Prop where
  checked : Initial.Passed im plan
  placing : Placing im
  switches : (Slots.named .Switch im.nodes.val).Nodup
  member : n ∈ im.nodes.val
  switch : n.kind = .Switch
  state : ∃ ss, im.switch_states.val[n.state_slot.val]? = some ss

theorem Point.shape (h : Point im plan n) : Shape plan.fabric := by
  obtain ⟨_, row⟩ := h.state
  obtain ⟨_, _, start⟩ := Initial.initial_row h.checked row
  exact start.shape

theorem Point.here (h : Point im plan n) : placeAt im n.id.val = .switch n.state_slot.val := by
  obtain ⟨_, row⟩ := h.state
  obtain ⟨_, _, start⟩ := Initial.initial_row h.checked row
  rw [placeAt_id]
  simp [Completion.placeOf, h.placing.at' h.member, h.switch, row, start.number]

theorem Point.only (h : Point im plan n) {id : event.NodeId}
    (at' : Completion.placeOf im id = some (.switch n.state_slot.val)) : id = n.id := by
  unfold Completion.placeOf at at'
  obtain ⟨m, found, at'⟩ := Option.bind_eq_some_iff.mp at'
  have number : m.id = id := UScalar.eq_of_val_eq (h.placing.nodes _ _ found)
  cases kind : m.kind with
  | Host => simp [kind] at at'
  | Switch =>
    simp only [kind] at at'
    obtain ⟨_, row, same⟩ := Option.map_eq_some_iff.mp at'
    obtain ⟨_, _, start⟩ := Initial.initial_row h.checked row
    have slot := start.number.symm.trans (Node.switch.inj same)
    by_contra other
    have sym : Std.Symm fun a a' : image.NodeDescriptor =>
        ∀ b, (if role a.kind = role .Switch then some a.state_slot.val else none) = some b →
        ∀ b', (if role a'.kind = role .Switch then some a'.state_slot.val else none) = some b' → b ≠ b' :=
      ⟨fun _ _ k x hx y hy => (k y hy x hx).symm⟩
    have apart := (List.pairwise_filterMap.mp h.switches).forall (List.mem_of_getElem? found) h.member
      fun eq => other (number.symm.trans (congrArg image.NodeDescriptor.id eq))
    exact apart _ (by simp [kind]) _ (by simp [h.switch]) slot

/-- Map every link's source LP to its physical identity. -/
theorem sources (joined : Joined im plan.fabric) (ha : Ends.attached e plan.fabric)
    (run : spray.decode_path_links plan.fabric e.src e.dst r = ok (some path)) :
    ∃ xs, routeAt plan.fabric e r = some xs ∧ xs.Nodup ∧
      (Trip.sources im path).map (placeAt im) = .host e.src.val :: xs.map .switch := by
  obtain ⟨hs, es⟩ := List.getElem?_eq_some_iff.mp ha.1
  obtain ⟨hd, ed⟩ := List.getElem?_eq_some_iff.mp ha.2
  obtain ⟨out, ran, spec⟩ := SprayProof.decode_path_links_refines plan.fabric _ joined.wired e.src e.dst r hs hd
  cases Completion.same (run.symm.trans ran)
  rw [es, ed, SpraySpec.Fabric.routeLinks, Option.map_some] at spec
  obtain ⟨xs, eq, same⟩ := Option.map_eq_some_iff.mp spec.symm
  obtain ⟨once, notEmpty⟩ := SprayRoute.switches_distinct eq
  refine ⟨xs, eq, once, ?_⟩
  have loc : (Trip.sources im path).map (placeAt im) =
      ((decodedLinks path).map (endsOf im)).map Prod.fst := by
    simp only [Trip.sources, List.map_map]
    apply List.map_congr_left
    intro id mem
    obtain ⟨k, row, _, from'⟩ := decoded_source joined hs hd run mem
    simp only [Function.comp_apply, Route.sourceOf, slice_val, row, Option.map_some, Option.getD_some,
      placeAt_id, from']
  rw [loc, ← same]
  exact List.append_cancel_right (SprayRoute.links_stops (src := e.src.val) (dst := e.dst.val) notEmpty)

theorem simple (placing : Placing im) (joined : Joined im plan.fabric) (ha : Ends.attached e plan.fabric)
    (run : spray.decode_path_links plan.fabric e.src e.dst r = ok (some path)) :
    Trip.Simple im path := by
  obtain ⟨xs, _, once, loc⟩ := sources joined ha run
  have distinct : (Trip.sources im path).Nodup := by
    apply List.Nodup.of_map (placeAt im)
    rw [loc, List.nodup_cons]
    exact ⟨by simp, once.map (fun _ _ eq => Node.switch.inj eq)⟩
  refine ⟨distinct, ?_, ?_⟩
  · intro id mem
    obtain ⟨k, row, named, _⟩ := decoded_source joined (List.getElem?_eq_some_iff.mp ha.1).1
      (List.getElem?_eq_some_iff.mp ha.2).1 run mem
    exact ⟨k, row, named⟩
  · intro m mem host seen
    obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp seen
    rw [Trip.index_at distinct pos]
    have h := congrArg (·[i]?) loc
    rw [List.getElem?_map, pos, Option.map_some, placing.host mem host] at h
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_map] at h
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h.symm
      cases eq

theorem Point.index (h : Point im plan n) (joined : Joined im plan.fabric)
    (ha : Ends.attached e plan.fabric) (run : spray.decode_path_links plan.fabric e.src e.dst r = ok (some path))
    {i : Nat} (loc : ((Trip.sources im path).map (placeAt im))[i]? = some (.switch n.state_slot.val)) :
    (Trip.sources im path)[i]? = some n.id.val := by
  rw [Trip.sources, List.map_map, List.getElem?_map] at loc
  obtain ⟨id, at', switch⟩ := Option.map_eq_some_iff.mp loc
  obtain ⟨k, row, _, place⟩ := decoded_source joined (List.getElem?_eq_some_iff.mp ha.1).1
    (List.getElem?_eq_some_iff.mp ha.2).1 run (List.mem_of_getElem? at')
  simp only [Function.comp_apply, Route.sourceOf, slice_val, row, Option.map_some, Option.getD_some,
    placeAt_id, place] at switch
  have from' := h.only (place.trans (congrArg some switch))
  simp only [Trip.sources, List.getElem?_map, at', Option.map_some, Route.sourceOf,
    slice_val, row, Option.getD_some, from']

end DispatchProof.AdaptiveArm
