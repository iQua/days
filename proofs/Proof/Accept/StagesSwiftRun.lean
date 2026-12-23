import Proof.Accept.Concrete
import Proof.Dispatch.OnSpec.StageSwiftWitness
import Proof.Dispatch.OnSpec.SwiftStart
import Proof.Dispatch.OnSpec.SwiftTicks

/-! # A run with Swift of an image with stages

The image is the one of [StagesSwift.toml](../../../tests/accept/StagesSwift.toml): a Swift flow from the host that also forwards the data of a
broadcast. The driver takes the two steps before 500 ns, both at this host: the pacing timer of the Swift sender, which emits the first packet and arms
the retransmission timer, and then the port starts to send this packet. The broadcast starts at 1000 ns, so no step here starts or ends a stage.
`swift_run` meets every premise of `accepted_run` and `accepted_swift_on_spec`. -/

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
  packets := by look []
  placed := by look [Start.placed, arriving, hostWire, switchWire]
  hosts := by look []
  switches := by look []

theorem accepts : Accepted false false true compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl) (early_off rfl)

/-! ## The start and the two steps -/

evaluation start.state := started compiled using [started, Small.Swift.table_built]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)
driver_step one true false ← start
driver_step two true false ← one
evaluation rest := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage two.out using [two.out, heap, timers, Lists.storage, drain_lit]

/-- The log of the driver: the state after each step, the event, and the events that it added. -/
noncomputable def log : List (Visit L L State) :=
  [⟨start.out, one.rest, one.after, one.event, one.children⟩, ⟨one.out, two.rest, two.after, two.event, two.children⟩]

/-- **The driver takes two steps and stops**, because the next event is at 1000 ns. -/
theorem ran (marks : Mark) : Ran true compiled 500#u64 marks start.out start.state (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log two.out two.state :=
  .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq (by simp [records, one.rest, one.children, vec_lit])
    (.step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq (by simp [records, two.rest, two.children, vec_lit])
      (.stop rest_eq (by decide)))

/-- Host 1, which has the Swift sender. -/
def sender : NodeDescriptor := ⟨1, .host, 1⟩

/-- **A run that meets every premise of `accepted_run` and of `accepted_swift_on_spec`.** It has two steps, one for each event, and both theorems
    hold for it. The first step is the tick of the Swift sender (`SwiftTick`). -/
theorem swift_run :
    let r := (launch true compiled 500#u64 start.state log).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver true compiled 500#u64) r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape
        start.out before start.state () two.out two.state log frames after ∧ frames.length = 2 ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger two.state) (observe after) ∧
      (∀ f ∈ frames, OnSpec.Numbered (OnSpec.SwiftOnSpec r) f) ∧
      ∃ mark input res, ∃ seq : U64, frames.head? = some ⟨sender, wire one.event mark, input, res⟩ ∧ seq.val = input.privateState.cursor ∧
        OnSpec.SwiftTick compiled packets[1].flow.val one.event mark seq input res := by
  obtain ⟨start', before, frames, after, init, run, sees⟩ := checks.realized accepts start.state_eq start.out_eq ran
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  refine ⟨before, frames, after, run, by simpa [log] using (congrArg List.length run.batches).symm, sees,
    accepted_swift_on_spec accepts start' (checks.driven accepts) init run, ?_⟩
  have batches := run.batches
  match frames, run, batches with
  | [], _, batches => simp [log] at batches
  | f :: rest, run, batches =>
  have parent := congrArg Prod.fst (List.cons.inj batches).1
  obtain ⟨member, target⟩ := run.loop.targeted f List.mem_cons_self
  obtain ⟨node, e, input, res⟩ := f
  simp only [Frame.observation, Visit.view, project] at parent
  subst parent
  have here : node = sender := by
    have member : node ∈ compiled.nodes.val.map descriptor := member
    have target : node.id = 1 := target
    look [descriptor] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd target (by decide)
  subst here
  obtain ⟨_, _, p⟩ := accepts.premises.1
  obtain ⟨seq, number, tick⟩ := OnSpec.swift_ticks p accepts.checked accepts.hpcc_free start' (checks.driven accepts) init run List.mem_cons_self (a := one.event) rfl (token := packets[1])
    (by look [imported, isTcpData]) (by rfl) (by look [HostArm.kindOf]) (s₀ := hosts[1]) (i := 0) (g₀ := hosts[1].generators.val[0]'(by look [])) (by look []) (by look []) (by look []) rfl
  exact ⟨_, _, _, seq, rfl, number, tick⟩
end DispatchProof.Accept.StagesSwift
