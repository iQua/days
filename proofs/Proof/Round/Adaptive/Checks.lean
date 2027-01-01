import Proof.Round.Adaptive.First
import Proof.Accept.Adaptive

/-! # What the validator leaves for the image of the adaptive run

The notes of the validator, and the few returns of `Checks`. Data can take either path of the fabric, and its ACK can take the reverse of either one. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- The two paths share their first physical hop. Only one bound is
    stored for that hop on each pass. -/
def physical (reply : Bool) : List (event.LinkId × event.NodeId) :=
  if reply then
    [(1#u64, 3#u64), (6#u64, 4#u64), (8#u64, 2#u64), (7#u64, 5#u64), (10#u64, 2#u64), (2#u64, 0#u64)]
  else
    [(0#u64, 2#u64), (3#u64, 4#u64), (9#u64, 3#u64), (4#u64, 5#u64), (11#u64, 3#u64), (5#u64, 1#u64)]

theorem physical_hops (b) : physical b = (railHops b).eraseDups := by cases b <;> rfl

/-- The validator visits the initial packet first, the receiver's
    40-byte replies next and the sender's least frame last. -/
def written : Notes where
  possible := (physical false).reverse.map (·, 101#u64) ++
    (physical true).reverse.map (·, 102#u64) ++ (physical false).reverse.map (·, 150#u64)
  required := (railHops false).reverse ++ (railHops true).reverse ++ (railHops false).reverse

theorem noted_at : Noted compiled written := by
  refine ⟨Unit, Unit, Unit, answers _ _ (.Ok ()), reads fun pair => ⟨lit (railHops pair.2)⟩, (), (), ?first, written, none, fun _ f mem back all is => by
    cases Completion.same is
    rw [route_hops f mem]
    cases back <;> exact congrArg some (lit_val _ (by decide)).symm, ?one, ?two, untrimmed, rfl⟩
  case one =>
    compute [usesPaths, railHops, answers, reads, token, ownToken, HostArm.sprays, HostArm.needsChoice, HostArm.forward,
      HostArm.kindOf, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, HostArm.tcpRows,
      no_links, noting, Notes.put, note, leastAt, settledPath, Routing.adaptive, imagePath, choices, StoreSpec.Map.empty]
    rfl
  case two =>
    compute [usesPaths, railHops, reads, answers, replyBytes, hasData, HostArm.receiversOf, HostArm.tcpRows,
      HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting, Notes.put, note, leastAt, lit_max, lit_sum]
    rfl

theorem route_forth : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [0#u64, 3#u64, 9#u64, 5#u64]).deref 0#u64 1#u64 = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant]
theorem route_back : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [1#u64, 6#u64, 8#u64, 2#u64]).deref 1#u64 0#u64 = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant]

/-- Each hop of the notes is a link of the image that ends at a switch or at the LP of the hop. -/
theorem spray_hops : ∀ hop ∈ railHops false ++ railHops true,
    Hop compiled.links.deref compiled.nodes.deref compiled.switch_states.deref hop.1 hop.2 := by
  have at' : ∀ hop ∈ railHops false ++ railHops true,
      ∃ d, links[hop.1.val]? = some d ∧ (d.target = hop.2 ∨ ∃ n ∈ nodes, n.id = d.target ∧ n.kind = .Switch) := by
    unfold links nodes railHops
    decide +kernel
  intro hop mem
  obtain ⟨d, found, enters⟩ := at' hop mem
  exact .sprayed (d := d) (by simpa [links_is, vec_val, slice_val] using found) (by simpa [nodes_is, vec_val, slice_val] using enters)

theorem checks : Checks compiled written where
  links := links_ok
  flows := by look []; compute
  forth := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact route_forth
  back := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact route_back
  hops hop least is := spray_hops hop (by
    simp only [leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, _⟩ := is
    have : ∀ e ∈ written.possible, e.1 ∈ railHops false ++ railHops true := by
      simp [written, physical_hops]
      rintro _ _ _ (⟨m, _⟩ | ⟨m, _⟩ | ⟨m, _⟩)
      · exact .inl m
      · exact .inr m
      · exact .inl m
    have at' : e.1 = hop := by simpa using List.find?_some found
    exact at' ▸ this e (List.mem_of_find?_eq_some found))
  channels := ⟨[(11#u64, 3#u64), (10#u64, 2#u64), (9#u64, 3#u64), (8#u64, 2#u64),
    (7#u64, 5#u64), (6#u64, 4#u64), (5#u64, 1#u64), (4#u64, 5#u64),
    (3#u64, 4#u64), (2#u64, 0#u64), (1#u64, 3#u64), (0#u64, 2#u64)],
    by compute [answers, claiming, bounds, written, physical, railHops, List.reverse_cons, leastAt], by decide +kernel⟩
  nodes := by look [descriptor]
  creditless := by unfold Creditless; look [Completion.creditOf]
  pauses := by look [pauseClaims, pauses]
  silent := by look [marked, senderOf, staged, notifies]
  hosts := by look []
  switches := by look []

theorem accepts : Accepted false true false false compiled written := accepted_with noted_at image_paths sprayed

end DispatchProof.Accept.Adaptive.Whole
