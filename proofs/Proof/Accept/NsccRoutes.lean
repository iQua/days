import Proof.Accept.Concrete
import Proof.Accept.NsccDelays

/-! # The channels of the mixed image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

local macro "checked_route " t:ident " [" ls:term,* "]" source:term:max target:term:max : command => `(
theorem $t : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [$ls,*]).deref $source $target = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant])

checked_route plain_forth [0#u64, 4#u64, 11#u64, 7#u64] 0#u64 2#u64
checked_route plain_back [2#u64, 8#u64, 9#u64, 3#u64] 2#u64 0#u64
checked_route nscc_forth [1#u64, 6#u64, 11#u64, 7#u64] 1#u64 2#u64
checked_route nscc_back [2#u64, 8#u64, 10#u64, 5#u64] 2#u64 1#u64

/-- The channel order. Link 8 can lead to either return path. -/
def hops : List (event.LinkId × event.NodeId) :=
  [(0#u64, 4#u64), (1#u64, 6#u64), (2#u64, 8#u64), (3#u64, 0#u64), (4#u64, 11#u64), (5#u64, 1#u64), (6#u64, 11#u64), (7#u64, 2#u64),
    (8#u64, 9#u64), (8#u64, 10#u64), (9#u64, 3#u64), (10#u64, 5#u64), (11#u64, 7#u64)]

theorem route_hops : ∀ hop ∈ hops, Hop compiled.links.deref compiled.nodes.deref compiled.switch_states.deref hop.1 hop.2 := by
  intro hop mem
  simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .routed (step := 0#usize) plain_forth (by look []) (by compute)
  · exact .routed (step := 0#usize) nscc_forth (by look []) (by compute)
  · exact .routed (step := 0#usize) plain_back (by look []) (by compute)
  · exact .routed (step := 3#usize) plain_back (by look []) (by compute)
  · exact .routed (step := 1#usize) plain_forth (by look []) (by compute)
  · exact .routed (step := 3#usize) nscc_back (by look []) (by compute)
  · exact .routed (step := 1#usize) nscc_forth (by look []) (by compute)
  · exact .routed (step := 3#usize) plain_forth (by look []) (by compute)
  · exact .routed (step := 1#usize) plain_back (by look []) (by compute)
  · exact .routed (step := 1#usize) nscc_back (by look []) (by compute)
  · exact .routed (step := 2#usize) plain_back (by look []) (by compute)
  · exact .routed (step := 2#usize) nscc_back (by look []) (by compute)
  · exact .routed (step := 2#usize) plain_forth (by look []) (by compute)

theorem checks : Checks compiled written where
  links := by compute
  flows := by look []; compute
  forth := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨plain_forth, nscc_forth⟩
  back := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨plain_back, nscc_back⟩
  hops hop least is := route_hops hop (by
    simp only [leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, _⟩ := is
    have : ∀ e ∈ written.possible, e.1 ∈ hops := by look [written, hops]
    have at' : e.1 = hop := by simpa using List.find?_some found
    exact at' ▸ this e (List.mem_of_find?_eq_some found))
  channels := ⟨hops.reverse,
    by compute [answers, claiming, bounds, written, leastAt, hops],
    by simp [written, hops]⟩
  nodes := by look [descriptor]
  creditless := by unfold Creditless; look [Completion.creditOf]
  pauses := by look [pauseClaims, pauses]
  silent := by look [marked, senderOf, staged, notifies]
  hosts := by look []
  switches := by look []

end DispatchProof.Accept.Nscc
