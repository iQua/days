import Proof.Round.SprayTcp.Premises

/-! # What the validator leaves for the image of the sprayed run

The notes of the validator, and the few returns of `Checks`. A packet of data can take each of the two paths of the fabric, so the notes have the hops of both. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- The notes of the validator. -/
def written : Notes where
  possible := [((5#u64, 1#u64), 101#u64), ((11#u64, 5#u64), 101#u64), ((4#u64, 11#u64), 101#u64), ((0#u64, 4#u64), 101#u64), ((9#u64, 5#u64), 101#u64), ((3#u64, 9#u64), 101#u64), ((0#u64, 3#u64), 101#u64), ((2#u64, 0#u64), 140#u64), ((8#u64, 2#u64), 140#u64), ((6#u64, 8#u64), 140#u64), ((1#u64, 6#u64), 140#u64), ((5#u64, 1#u64), 1100#u64), ((11#u64, 5#u64), 1100#u64), ((4#u64, 11#u64), 1100#u64), ((0#u64, 4#u64), 1100#u64), ((9#u64, 5#u64), 1100#u64), ((3#u64, 9#u64), 1100#u64), ((0#u64, 3#u64), 1100#u64)]
  required := [(5#u64, 1#u64), (11#u64, 5#u64), (4#u64, 11#u64), (0#u64, 4#u64), (9#u64, 5#u64), (3#u64, 9#u64), (0#u64, 3#u64), (2#u64, 0#u64), (8#u64, 2#u64), (6#u64, 8#u64), (1#u64, 6#u64), (5#u64, 1#u64), (11#u64, 5#u64), (4#u64, 11#u64), (0#u64, 4#u64), (9#u64, 5#u64), (3#u64, 9#u64), (0#u64, 3#u64)]

theorem noted_at : Noted compiled written := by
  refine ⟨Unit, Unit, Unit, answers _ _ (.Ok ()), reads fun _ => ⟨lit [(0#u64, 3#u64), (3#u64, 9#u64), (9#u64, 5#u64), (0#u64, 4#u64), (4#u64, 11#u64), (11#u64, 5#u64), (5#u64, 1#u64)]⟩, (), (), ?first, fun _ f mem all is => by
    cases Completion.same is; rw [forward f mem]; exact congrArg some (lit_val _ (by decide)).symm, ?one, ?two⟩
  case one =>
    compute [answers, reads, token, ownToken, HostArm.sprays, HostArm.forward, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, no_links, noting, Notes.put, note, leastAt,
      imagePath, choices, StoreSpec.Map.empty]
    rfl
  case two =>
    compute [reads, answers, replyBytes, hasData, HostArm.receiversOf, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_max, lit_sum]
    rfl

theorem route_forth : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [0#u64, 3#u64, 9#u64, 5#u64]).deref 0#u64 1#u64 = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant]
theorem route_back : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [1#u64, 6#u64, 8#u64, 2#u64]).deref 1#u64 0#u64 = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant]

/-- Each hop of the notes is a link of the image that ends at a switch or at the LP of the hop. -/
theorem spray_hops : ∀ hop ∈ ([(5#u64, 1#u64), (11#u64, 5#u64), (4#u64, 11#u64), (0#u64, 4#u64), (9#u64, 5#u64), (3#u64, 9#u64), (0#u64, 3#u64), (2#u64, 0#u64), (8#u64, 2#u64), (6#u64, 8#u64), (1#u64, 6#u64)] : List (event.LinkId × event.NodeId)),
    Hop compiled.links.deref compiled.nodes.deref compiled.switch_states.deref hop.1 hop.2 := by
  have at' : ∀ hop ∈ ([(5#u64, 1#u64), (11#u64, 5#u64), (4#u64, 11#u64), (0#u64, 4#u64), (9#u64, 5#u64), (3#u64, 9#u64), (0#u64, 3#u64), (2#u64, 0#u64), (8#u64, 2#u64), (6#u64, 8#u64), (1#u64, 6#u64)] : List (event.LinkId × event.NodeId)),
      ∃ d, links[hop.1.val]? = some d ∧ (d.target = hop.2 ∨ ∃ n ∈ nodes, n.id = d.target ∧ n.kind = .Switch) := by
    unfold links nodes
    decide +kernel
  intro hop mem
  obtain ⟨d, found, enters⟩ := at' hop mem
  exact .sprayed (d := d) (by simpa [links_is, vec_val, slice_val] using found) (by simpa [nodes_is, vec_val, slice_val] using enters)

theorem checks : Checks compiled written where
  links := by compute
  flows := by look []; all_goals compute
  forth := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact route_forth
  back := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact route_back
  hops hop least is := spray_hops hop (by
    simp only [leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, _⟩ := is
    have : ∀ e ∈ written.possible, e.1 ∈ ([(5#u64, 1#u64), (11#u64, 5#u64), (4#u64, 11#u64), (0#u64, 4#u64), (9#u64, 5#u64), (3#u64, 9#u64), (0#u64, 3#u64), (2#u64, 0#u64), (8#u64, 2#u64), (6#u64, 8#u64), (1#u64, 6#u64)] : List (event.LinkId × event.NodeId)) := by look [written]
    have at' : e.1 = hop := by simpa using List.find?_some found
    exact at' ▸ this e (List.mem_of_find?_eq_some found))
  channels := ⟨[(11#u64, 5#u64), (9#u64, 5#u64), (8#u64, 2#u64), (6#u64, 8#u64), (5#u64, 1#u64), (4#u64, 11#u64), (3#u64, 9#u64), (2#u64, 0#u64), (1#u64, 6#u64), (0#u64, 4#u64), (0#u64, 3#u64)],
    by compute [answers, claiming, bounds, written, leastAt], by simp [written]⟩
  nodes := by look [descriptor]
  creditless := by unfold Creditless; look [Completion.creditOf]
  pauses := by look [pauseClaims, pauses]
  silent := by look [marked, senderOf, staged, notifies]
  packets := by look []
  placed := by look [Start.placed, arriving, hostWire, switchWire]
  hosts := by look []
  switches := by look []

theorem accepts : Accepted false true false compiled written := accepted_with noted_at image_paths sprayable

end DispatchProof.Accept.SprayTcp.Whole
