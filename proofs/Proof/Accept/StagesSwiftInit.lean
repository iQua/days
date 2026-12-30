import Proof.Accept.Concrete
import Proof.Accept.RunOnSpec
import Proof.Dispatch.OnSpec.StageSwiftWitness
import Proof.Dispatch.OnSpec.SwiftStart
import Proof.Dispatch.OnSpec.SwiftTicks

/-! # Checking the staged Swift image and its initial timers -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.StagesSwift

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The notes of the validator. -/
def written : Notes where
  possible := [((8#u64, 2#u64), 1000#u64), ((7#u64, 8#u64), 1000#u64), ((1#u64, 7#u64), 1000#u64), ((5#u64, 1#u64), 64#u64),
    ((9#u64, 5#u64), 64#u64), ((2#u64, 9#u64), 64#u64), ((5#u64, 1#u64), 1000#u64), ((4#u64, 5#u64), 1000#u64), ((0#u64, 4#u64), 1000#u64),
    ((3#u64, 0#u64), 64#u64), ((6#u64, 3#u64), 64#u64), ((1#u64, 6#u64), 64#u64)]
  required := [(8#u64, 2#u64), (7#u64, 8#u64), (1#u64, 7#u64), (5#u64, 1#u64), (9#u64, 5#u64), (2#u64, 9#u64), (8#u64, 2#u64), (7#u64, 8#u64),
    (1#u64, 7#u64), (5#u64, 1#u64), (9#u64, 5#u64), (2#u64, 9#u64), (5#u64, 1#u64), (4#u64, 5#u64), (0#u64, 4#u64), (3#u64, 0#u64), (6#u64, 3#u64),
    (1#u64, 6#u64)]

notes_are written
image_tables

/-- The four routes of the image: the way of the data and the way back, from host 1 to host 2 and from host 0 to host 1. -/
def routes : List (List U64 × U64 × U64) :=
  [([1#u64, 7#u64, 8#u64], 1#u64, 2#u64), ([2#u64, 9#u64, 5#u64], 2#u64, 1#u64), ([0#u64, 4#u64, 5#u64], 0#u64, 1#u64), ([1#u64, 6#u64, 3#u64], 1#u64, 0#u64)]

local macro "checked_route " t:ident " [" ls:term,* "]" source:term:max target:term:max : command => `(
theorem $t : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [$ls,*]).deref $source $target = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant])

checked_route swift_forth [1#u64, 7#u64, 8#u64] 1#u64 2#u64
checked_route swift_back [2#u64, 9#u64, 5#u64] 2#u64 1#u64
checked_route stage_forth [0#u64, 4#u64, 5#u64] 0#u64 1#u64
checked_route stage_back [1#u64, 6#u64, 3#u64] 1#u64 0#u64

/-- The next LP of each hop. -/
def hops : List (event.LinkId × event.NodeId) :=
  [(1#u64, 7#u64), (7#u64, 8#u64), (8#u64, 2#u64), (2#u64, 9#u64), (9#u64, 5#u64), (5#u64, 1#u64), (0#u64, 4#u64), (4#u64, 5#u64),
    (1#u64, 6#u64), (6#u64, 3#u64), (3#u64, 0#u64)]

theorem route_hops : ∀ hop ∈ hops, Hop compiled.links.deref compiled.nodes.deref compiled.switch_states.deref hop.1 hop.2 := by
  intro hop mem
  simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .routed (step := 0#usize) swift_forth (by look []) (by compute)
  · exact .routed (step := 1#usize) swift_forth (by look []) (by compute)
  · exact .routed (step := 2#usize) swift_forth (by look []) (by compute)
  · exact .routed (step := 0#usize) swift_back (by look []) (by compute)
  · exact .routed (step := 1#usize) swift_back (by look []) (by compute)
  · exact .routed (step := 2#usize) swift_back (by look []) (by compute)
  · exact .routed (step := 0#usize) stage_forth (by look []) (by compute)
  · exact .routed (step := 1#usize) stage_forth (by look []) (by compute)
  · exact .routed (step := 0#usize) stage_back (by look []) (by compute)
  · exact .routed (step := 1#usize) stage_back (by look []) (by compute)
  · exact .routed (step := 2#usize) stage_back (by look []) (by compute)

theorem checks : Checks compiled written where
  links := by compute
  flows := by look []; compute
  forth := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨swift_forth, stage_forth, swift_forth⟩
  back := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨swift_back, stage_back, swift_back⟩
  hops hop least is := route_hops hop (by
    simp only [leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, _⟩ := is
    have : ∀ e ∈ written.possible, e.1 ∈ hops := by look [written, hops]
    have at' : e.1 = hop := by simpa using List.find?_some found
    exact at' ▸ this e (List.mem_of_find?_eq_some found))
  channels := ⟨[(9#u64, 5#u64), (8#u64, 2#u64), (7#u64, 8#u64), (6#u64, 3#u64), (5#u64, 1#u64), (4#u64, 5#u64), (3#u64, 0#u64), (2#u64, 9#u64),
      (1#u64, 7#u64), (1#u64, 6#u64), (0#u64, 4#u64)],
    by compute [answers, claiming, bounds, written, leastAt], by simp [written]⟩
  nodes := by look [descriptor]
  creditless := by unfold Creditless; look [Completion.creditOf]
  pauses := by look [pauseClaims, pauses]
  silent := by look [marked, senderOf, staged, notifies]
  hosts := by look []
  switches := by look []

theorem accepts : Accepted false false true false compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

/-! ## The initial state and timers -/

evaluation start.state := started compiled using [started, Small.Swift.table_built]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)

end DispatchProof.Accept.StagesSwift
