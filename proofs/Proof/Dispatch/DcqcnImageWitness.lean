import Proof.Dispatch.ImageWitness
import Proof.Dispatch.SmallDcqcnImage

/-! # One compiled image with a plain DCQCN source meets the premises about the image

`first_run` asks for facts about the image. Here they hold together for one image that the compiler made:
two hosts, each at its own switch, and one flow of the type "DCQCN" ([SmallDcqcnImage.lean](SmallDcqcnImage.lean)).
The pending pacing timer of such a source carries its next packet, of 1,000 bytes. [ImageWitness.lean](ImageWitness.lean)
does the same with RoCE, TCP, PFC and weighted fair queues; the image here has none of these. The premises about a run and
about the tables of its driver are not covered. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)

namespace DispatchProof.Small.Dcqcn

/-- Decide a fact about the lists of the image. -/
local macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {maxSteps := 1000000, decide := true, failIfUnchanged := false}) [compiled, vec_val, slice_val', nodes,
    hosts, switches, flows, packets, links, channels, events, $ls,*] $[$loc]?)

attribute [local congr] lazy
set_option maxHeartbeats 400000

/-! ## Checks of the validator -/

theorem slots : validate.structure.state_slots compiled.nodes.deref compiled.host_states.len
    compiled.switch_states.len = ok (.Ok ()) := by
  evaluate

theorem owners : validate.ownership.unique_payloads compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref
    compiled.initial_events.deref = ok (.Ok ()) := by
  evaluate

theorem services : validate.placement.service_events compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref
    compiled.initial_events.deref = ok (.Ok ()) := by
  evaluate

theorem places : validate.placement.positions (never _) compiled.initial_events.deref () = ok (.Ok ()) := by
  evaluate

/-- The first origin number that is free at each node. -/
def firstFree (n : event.NodeId) : U64 := if n.val = 0 then 1#u64 else 0#u64

theorem latest : validate.pfc.reserve.latest compiled.initial_events.deref compiled.nodes.deref.len =
    ok ⟨lit [some 0#u64, none, none, none, none, none]⟩ := by
  evaluate

theorem owned : validate.pfc.reserve.owned compiled.initial_packets.deref compiled.nodes.deref.len =
    ok ⟨lit [⟨lit [0#u64]⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩]⟩ := by
  evaluate

theorem reserved : ∃ next : event.NodeId → U64,
    Nonempty (Reserved compiled.nodes.deref compiled.initial_events.deref compiled.initial_packets.deref next) ∧
      ∀ d ∈ compiled.nodes.val, (next d.id).val = originAt compiled d := by
  refine ⟨firstFree, ⟨⟨_, _, latest, owned, ?_⟩⟩, by look [firstFree, originAt]⟩
  intro n mem
  look [alloc.vec.Vec.deref] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨_, _, 6#u64, (0#u128, 0#u128), 0#u64, by look [vlit]; rfl, by look [vlit]; rfl, ?_⟩
    evaluate [firstFree]

theorem sends : Sends compiled := by
  intro d md host s ms i inside
  look [] at md
  rcases md with rfl | rfl | rfl | rfl | rfl | rfl <;> look [] at host ms
  · subst ms
    look [] at inside
    have is : i = 0#usize := UScalar.eq_of_val_eq (by simpa using inside)
    subst is
    exact ⟨_, by evaluate; rfl⟩
  · subst ms
    look [] at inside

theorem empty_table : Matched compiled (lit []) := by
  refine ⟨?_, lit [], by simp [lit_val], ?_, by simp [lit_val]⟩ <;> evaluate

theorem tables : Tabled compiled := by
  constructor
  · intro s ms
    look [] at ms
    exact ⟨_, empty_table, by rcases ms with rfl | rfl <;> simp [lit_val, HostArm.recordsOf]⟩
  · intro s ms q mq
    look [] at ms
    exact ⟨_, empty_table, by
      rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> simp [lit_val, SwitchArm.recordsOf]⟩

/-! ## The transports -/

theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  intro s ms g mg
  look [] at ms
  rcases ms with rfl | rfl <;> look [] at mg
  subst mg
  refine ⟨4#u64, ?_⟩
  evaluate [core.option.Option.map, U128.checked_mul]

theorem heard : Heard compiled := by
  intro s ms r mr
  look [] at ms
  rcases ms with rfl | rfl <;> look [HostArm.receiversOf] at mr

theorem fit : Fit compiled := by
  intro q mq s ms g mg same
  look [] at mq
  subst mq; trivial

theorem sequenced : Sequenced compiled := by
  refine ⟨?_, ?_⟩
  · intro q mq s ms g mg same
    look [] at mq ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    subst mq; simp
  · intro q mq h kind
    look [] at mq
    subst mq; simp at kind

/-! ## Lists and tokens -/

theorem flow_ids : validate.structure.flow_ids compiled.flows.deref = ok (.Ok ()) := by evaluate
theorem packet_ids : validate.structure.packet_ids compiled.initial_packets.deref = ok (.Ok ()) := by evaluate
theorem node_ids : validate.structure.node_ids compiled.nodes.deref = ok (.Ok ()) := by evaluate
theorem link_ids : validate.structure.link_ids compiled.links.deref = ok (.Ok ()) := by evaluate

theorem scanned : Nonempty (Scanned compiled.nodes.deref compiled.initial_events.deref) :=
  ⟨⟨Unit, Unit, answers' _ _ (.Ok ()), (), (), by
    evaluate [answers', core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body,
      core.cmp.impls.OrdU16.cmp]⟩⟩

set_option maxHeartbeats 4000000 in
theorem routed : Routed compiled :=
  ⟨Unit, Unit, Unit, answers' _ _ (.Ok ()), answers _ _ .Routes, (), (), (), by
    evaluate [answers', answers, no_places, validate.PhysicalLocation.read_discriminant]⟩

theorem homed : Homed compiled :=
  ⟨Unit, Unit, Unit, Unit, answers _ _ (.Ok ()), answers' _ _ (.Ok ()), answers _ _ (.Ok ()), (), (), (), (), by
    evaluate [answers', answers]⟩

theorem carried : Carried compiled :=
  ⟨Unit, Unit, Unit, Unit, Unit, Unit, answers _ _ false, answers _ _ true, answers _ _ (.Ok ()), answers _ _ .Fixed,
    answers' _ _ (), (), (), (), (), (), (), by evaluate [answers', answers], fun _ _ no => by simp [answers] at no⟩

theorem ranked : Ranked compiled := by look [Ranked]

theorem flag : scalar.image_has_hpcc compiled = ok false := by evaluate [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

theorem lanes : Lanes compiled := by constructor <;> look [Brings, kindOf]

theorem claims : Claims compiled := by unfold Claims; look [kindOf]

theorem made : ∀ q ∈ compiled.initial_packets.val, ∀ d ∈ compiled.nodes.val, d.id.val = q.id.val % compiled.nodes.val.length →
    q.id.val / compiled.nodes.val.length < nextId compiled d := by look [nextId]

theorem unreleased : ∀ s ∈ compiled.host_states.val, HostArm.Unreleased s.generators.val s.stages.val := by
  look [HostArm.Unreleased]

theorem issued : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued compiled.nodes.val.length s.next_payload_seq.val g := by
  unfold HostArm.IdsIssued; look []

theorem marking : Marking compiled := by constructor <;> look [kindOf]

theorem few : ∀ plan, compiled.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30 := by look []

theorem tokens : Start.Tokens compiled := by unfold Start.Tokens; look [Start.tokenOf, kindOf]

theorem separate : Edges.Separate compiled := by
  constructor <;> look [kindOf, edgeOf, HostArm.receiversOf]

theorem ticks (HPCC : Bool) : ∀ d ∈ compiled.initial_packets.val, kindOf d.kind = .rocePacingTimer →
    HostArm.Token HPCC d.kind := by
  look [kindOf, HostArm.Token]

theorem apart : compiled.host_states.val.any (·.roce_selective.isSome) = false := by look []

/-! ## Paths and switches -/

theorem stands : Stands compiled fun _ => none := by
  constructor
  · intro d md x mx
    exfalso
    look [] at md
    rcases md with rfl | rfl | rfl | rfl | rfl | rfl <;>
      look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held] at mx
  · intro e me brings
    look [] at me
    subst me
    simp [Brings] at brings
  · look [kindOf]
  · look [kindOf]

theorem flow_of {id : event.FlowId} {f : image.FlowDescriptor} (found : HostArm.flowOf compiled id = some f) :
    f = flows[0] := by
  have := (Wiring.flow_known found).1
  look [alloc.vec.Vec.deref] at this ⊢
  exact this

/-- The controller of the source. -/
abbrev controller : dcqcn.DcqcnController :=
  ⟨⟨1000000000#u64, 10000000#u64, 1000000000#u64, 5000000#u64, 50000000#u64, 36028797018963968#u64, 1000#u64, 4000#u64,
    50000#u64, 1#u32, false⟩, 9223372036854775808#u64, 1000000000#u64, 1000000000#u64, 0#u64, 0#u64, 0#u64, 0#u32, false,
    false, false, false⟩

theorem one : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl

theorem controlled : validate.dcqcn.controller_state controller = ok (.Ok ()) := by
  have floor : dcqcn.dcqcn_rate_floor_bps 10000000#u64 = ok 9999998#u64 := by
    have sub : core.num.U64.saturating_sub 10000000#u64 1#u64 = 9999999#u64 := rfl
    unfold dcqcn.dcqcn_rate_floor_bps
    rw [sub]
    simp only [lift]
    evaluate
  unfold validate.dcqcn.controller_state
  rw [floor]
  evaluate
  simp [one]

theorem least : core.cmp.impls.OrdU64.min 1000#u64 4000#u64 = 1000#u64 :=
  UScalar.eq_of_val_eq (by simp [core.cmp.impls.OrdU64.min])

/-- A product of two literals. -/
theorem times {x y z : U128} (is : x.val * y.val = z.val) : U128.checked_mul x y = some z := by
  obtain ⟨w, run, eq⟩ := Protocols.success (U128.mul_spec (x := x) (y := y) (by scalar_tac))
  obtain rfl : w = z := UScalar.eq_of_val_eq (eq.trans is)
  change Option.ofResult (x * y) = _
  rw [run]; rfl

theorem scale : scalar.pacing_credit_scale 1#u64 = ok (some 1000000000#u128) := by
  have one : U128.checked_mul (core.convert.num.FromU128U64.from 1#u64) 1000000000#u128 = some 1000000000#u128 :=
    times (by simp [u128_from])
  unfold scalar.pacing_credit_scale
  simp only [lift, bind_ok]
  exact congrArg ok one

theorem cost : scalar.paced_packet_cost 1000#u64 1000000000#u128 = ok (some 8000000000000#u128) := by
  have one : U128.checked_mul (core.convert.num.FromU128U64.from 1000#u64) 8#u128 = some 8000#u128 := times (by simp [u128_from])
  have two : U128.checked_mul 8000#u128 1000000000#u128 = some 8000000000000#u128 := times (by simp)
  unfold scalar.paced_packet_cost
  simp only [lift, bind_ok, core.option.Option.and_then]
  rw [one]
  dsimp only
  simp only [scalar.paced_packet_cost.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128,
    scalar.paced_packet_cost.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once]
  exact congrArg ok two

theorem bound : Bound compiled := by
  refine ⟨⟨?echoes, ?heard, ?pairs, ?rated, ?windows⟩, ?segments, ?paused, ?waits⟩
  case segments =>
    look [kindOf]
  case echoes =>
    intro s ms g mg t kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg; simp at kind
  case heard =>
    intro s ms r mr
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mr
  case pairs =>
    intro s ms g mg r kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg; simp at kind
  case rated =>
    intro s ms g mg d kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg; simp at kind; subst kind
    refine ⟨_, _, answers _ _ (some packets[0]), answers _ _ 1#usize, (), (), true, ?_⟩
    unfold validate.dcqcn.sender
    simp only [controlled, scale]
    have sub : core.num.U64.saturating_sub 100000#u64 0#u64 = 100000#u64 := rfl
    evaluate [answers, one, least, cost, sub, core.option.Option.map, U128.checked_mul]
  case paused =>
    intro s ms q mq p which
    look [] at ms
    rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> simp [pfcOf] at which
  case waits =>
    intro s ms l has
    look [] at ms
    rcases ms with rfl | rfl <;> simp at has
  case windows => look []

theorem watching : Watching compiled [] := by
  constructor
  · look [QueueRole.Admitted]
  · look [watches, pfcOf, creditOf]

theorem staging (marked : image.FlowDescriptor → Bool) : Staging compiled marked := by
  constructor <;> look []

theorem paced : Paced compiled := by
  constructor
  · exact ⟨fun _ => 0#u64, by look [], by look []⟩
  · exact ⟨_, by evaluate; rfl, by look []⟩

/-! ## Delays -/

/-- What the walks leave at 8 Gb/s: 1 byte forward, the least packet of a DCQCN source, and a CNP of 64 bytes back. -/
def walkedHops : Hops := [((4#u64, 1#u64), 1#u64), ((3#u64, 4#u64), 1#u64), ((0#u64, 3#u64), 1#u64),
  ((2#u64, 0#u64), 64#u64), ((5#u64, 2#u64), 64#u64), ((1#u64, 5#u64), 64#u64)]

theorem forward_walk : validate.route.delays noting compiled.links.deref (lit [0#u64, 3#u64, 4#u64]) 1#u64 1#u64 true false [] =
    ok (.Ok (), forwardHops 1#u64) := by
  evaluate [noting, note, leastAt, forwardHops]

theorem reverse_walk : validate.route.delays noting compiled.links.deref (lit [1#u64, 5#u64, 2#u64]) 0#u64 64#u64 true false [] =
    ok (.Ok (), reverseHops 64#u64) := by
  evaluate [noting, note, leastAt, reverseHops]

theorem forward_walked (flow : event.FlowId) : Wiring.Walked notebook walkedHops compiled none flow true 1 := by
  intro f found
  refine ⟨lit [0#u64, 3#u64, 4#u64], 1#u64, 1#u64, false, noting, [], forwardHops 1#u64, ?_,
    le_refl _, notes, forward_walk, later ?_⟩
  · rw [flow_of found]; look [Wiring.trip, lit_val]
  · simp [forwardHops, walkedHops, leastAt]

theorem reverse_walked (flow : event.FlowId) : Wiring.Walked notebook walkedHops compiled none flow false 64 := by
  intro f found
  refine ⟨lit [1#u64, 5#u64, 2#u64], 0#u64, 64#u64, false, noting, [], reverseHops 64#u64, ?_,
    le_refl _, notes, reverse_walk, later ?_⟩
  · rw [flow_of found]; look [Wiring.trip, lit_val]
  · simp [reverseHops, walkedHops, leastAt]

theorem walks : Wiring.Walks notebook walkedHops compiled := by
  have still (q : image.PacketDescriptor) : HostArm.sprays compiled q = false := Bool.and_false _
  constructor
  · intro q mq travels
    look [] at mq
    subst mq
    intro _
    rw [imagePath_off (im := compiled) rfl]
    exact (forward_walked _).more (by decide)
  · intro q _ on; rw [still] at on; cases on
  · intro s ms g mg _ _
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    refine (forward_walked _).more ?_; decide
  · intro s _ g _ _ on; cases on
  · intro s ms row mr _
    look [] at ms
    rcases ms with rfl | rfl <;> look [Edges.replies, HostArm.receiversOf, HostArm.Receivers.fixed, HostArm.recorded] at mr
    subst mr
    exact reverse_walked _

/-! ## Together -/

/-- No host has a card, and no sender takes part in the round of one. -/
theorem attended : ∀ s ∈ compiled.host_states.val, HostArm.Attended compiled s.generators.val (HostArm.waitingOf s.pfc) ∧
    HostArm.turnsOf s.generators.val.length s.pfc = true := by
  intro s ms
  look [] at ms
  rcases ms with rfl | rfl <;> refine ⟨fun g mg waits => ?_, rfl⟩ <;> look [] at mg
  subst mg
  simp [scalar.card.waits] at waits

theorem approved : Approved false false compiled where
  attended := attended
  flowIds := flow_ids
  packetIds := packet_ids
  nodeIds := node_ids
  linkIds := link_ids
  scan := scanned
  routed := routed
  homed := homed
  carried := carried
  owners := owners
  services := services
  places := ⟨_, never _, (), places, fun _ _ _ _ => by simp [never]⟩
  stands := by rw [imagePath_off (im := compiled) rfl]; exact stands
  lanes := lanes
  sends := sends
  claims := claims
  tables := tables
  made := made
  fit := fit
  sequenced := sequenced
  asked := asked
  heard := heard
  unreleased := unreleased
  issued := issued
  marks := marking
  few := few
  slots := slots
  tokens := tokens
  reserved := reserved
  bound := bound
  paced := paced
  ranked := ranked
  flag := flag
  separate := separate
  moded := rfl
  spraying := .off rfl
  alone _ := rfl
  ticks := ticks _
  apart := fun _ => apart

/-- **The premises of `first_run` about the image hold together** for an image of the compiler.
    `marked` is the choice of the notified flows; this image has none. -/
theorem image_premises (marked : image.FlowDescriptor → Bool) : Approved false false compiled ∧
    Watching compiled [] ∧ Staging compiled marked ∧ ∃ (T : Type) (n : Wiring.Notebook T) (notes : T), Wiring.Walks n notes compiled :=
  ⟨approved, watching, staging marked, _, notebook, walkedHops, walks⟩

end DispatchProof.Small.Dcqcn
