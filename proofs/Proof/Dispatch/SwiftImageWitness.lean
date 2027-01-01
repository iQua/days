import Proof.Dispatch.ImageWitness
import Proof.Dispatch.SmallSwiftImage
import Proof.Dispatch.SwiftComplete

/-! # One compiled image with Swift meets the premises about the image

`first_swift_run` asks for facts about the image. Here they hold together for one image that the compiler
made: two hosts, each at its own switch, and one Swift pair ([SmallSwiftImage.lean](SmallSwiftImage.lean)).
[ImageWitness.lean](ImageWitness.lean) does the same for `first_run`, with RoCE, TCP, PFC and weighted fair
queues; the image here has none of these. The premises about a run and about the tables of its driver are
not covered. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)

namespace DispatchProof.Small.Swift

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
    ok ⟨lit [⟨lit [0#u64]⟩, ⟨lit [0#u64]⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩]⟩ := by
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
  · intro s ms p some'
    look [] at ms
    rcases ms with rfl | rfl <;> simp [replyIn, HostArm.optionsOf] at some'
  · intro s ms p some'
    look [] at ms
    rcases ms with rfl | rfl <;> simp [replyIn, HostArm.bitmapsOf] at some'
  · intro s ms q mq p some'
    look [] at ms
    rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> simp [replyIn, SwitchArm.optionsOf] at some'

/-! ## The transports -/

/-- The bound of a time in the Swift checks. -/
theorem shifted : (1#u64 <<< 56#i32 : Result U64) = ok 72057594037927936#u64 := by
  obtain ⟨z, run, is, _⟩ := Protocols.success (U64.ShiftLeft_IScalar_spec 1#u64 56#i32 (by decide) (by decide))
  rw [run]; congr 1; apply UScalar.eq_of_val_eq
  rw [is, show IScalar.toNat 56#i32 = 56 from rfl, U64.size]
  simp [Nat.shiftLeft_eq, U64.numBits]

theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  intro s ms g mg
  look [] at ms
  rcases ms with rfl | rfl <;> look [] at mg
  subst mg
  exact ⟨by evaluate [shifted], fun is => by simp [HostArm.Idle, scalar.card.waits] at is⟩

theorem heard : Heard compiled := by
  intro s ms r mr
  look [] at ms
  rcases ms with rfl | rfl <;> look [HostArm.receiversOf] at mr

theorem fit : Fit compiled := by
  intro q mq s ms g mg same
  look [] at mq
  rcases mq with rfl | rfl <;> trivial

theorem sequenced : Sequenced compiled := by
  refine ⟨?_, ?_⟩
  · intro q mq s ms g mg same
    look [] at mq ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    rcases mq with rfl | rfl <;> simp
  · intro q mq h kind
    look [] at mq
    rcases mq with rfl | rfl <;> simp at kind

/-- No host has a Swift receiver and a sender. -/
theorem sided : HostArm.OneSided compiled := by
  intro h mh r mr g mg
  look [] at mh
  rcases mh with rfl | rfl <;> look [HostArm.receiversOf] at mr mg

theorem drained : Drained compiled := by
  unfold Drained; look [HostArm.receiversOf]

theorem unpaced : ∀ d ∈ compiled.initial_packets.val, d.kind ≠ .HpccPacingTimer := by look []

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
    evaluate [answers', answers, Routing.adaptive]⟩

theorem carried : Carried compiled :=
  ⟨Unit, Unit, Unit, Unit, Unit, Unit, answers _ _ false, answers _ _ true, answers _ _ (.Ok ()), answers _ _ .Fixed,
    answers' _ _ (), (), (), (), (), (), (), by evaluate [answers', answers], fun _ _ no => by simp [answers] at no⟩

theorem ranked : Ranked compiled := by look [Ranked]

theorem flag : scalar.image_has_hpcc compiled = ok false := by evaluate [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

theorem lanes : Lanes compiled := by constructor <;> look [Brings, kindOf]

theorem claims : Claims compiled := by unfold Claims; look [kindOf]

theorem made : ∀ q ∈ compiled.initial_packets.val, ∀ d ∈ compiled.nodes.val, d.id.val = q.id.val % compiled.nodes.val.length →
    q.id.val / compiled.nodes.val.length < nextId compiled d := by look [nextId]

theorem unreleased : ∀ s ∈ compiled.host_states.val, HostArm.Unreleased (HostArm.scores s.tcp_receivers) s.generators.val s.stages.val := by
  look [HostArm.Unreleased]

theorem boarded : ∀ s ∈ compiled.host_states.val, HostArm.Boarded s.generators.val (HostArm.scores s.tcp_receivers) := by
  intro s ms rows is
  look [] at ms
  rcases ms with rfl | rfl <;> cases is

theorem issued : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued compiled.nodes.val.length s.next_payload_seq.val g := by
  unfold HostArm.IdsIssued; look []

theorem marking : Marking compiled := by constructor <;> look [kindOf]

theorem few : ∀ plan, compiled.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30 := by look []

theorem tokens : Start.Tokens compiled := by unfold Start.Tokens; look [Start.tokenOf, kindOf]

theorem separate : Edges.Separate compiled := by
  constructor <;> look [kindOf, edgeOf, HostArm.receiversOf]

theorem apart : compiled.host_states.val.any (·.roce_selective.isSome) = false := by look []

/-! ## Paths and switches -/

theorem stands : Stands compiled fun _ => none := by
  constructor
  · intro d md x mx
    exfalso
    look [] at md
    rcases md with rfl | rfl | rfl | rfl | rfl | rfl <;>
      look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held, waitingPackets, high] at mx
  · intro e me brings
    look [] at me
    subst me
    simp [Brings] at brings
  · look [kindOf]
  · look [kindOf]
  · look [Raised, high]

theorem flow_of {id : event.FlowId} {f : image.FlowDescriptor} (found : HostArm.flowOf compiled id = some f) :
    f = flows[0] := by
  have := (Wiring.flow_known found).1
  look [alloc.vec.Vec.deref] at this ⊢
  exact this

theorem bound : Bound compiled := by
  refine ⟨⟨?echoes, ?heard, ?aimed, ?pairs, ?windows⟩, ?segments, ?paused, ?ascending, ?positive, ?ranged⟩
  case ranged =>
    intro s ms rows is
    look [] at ms
    rcases ms with rfl | rfl <;> cases is
  case positive =>
    look [HostArm.Positive]
  case aimed =>
    look [HostArm.tcpRows]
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
    rcases ms with rfl | rfl <;> look [HostArm.tcpRows] at mr
  case paused =>
    intro s ms q mq p which
    look [] at ms
    rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> simp [pfcOf] at which
  case ascending =>
    intro s ms l has c mem
    look [] at ms
    rcases ms with rfl | rfl <;> simp at has <;> subst has <;> look [none', eight] at mem <;> subst mem <;> simp [Ascending]
  all_goals
    intro s ms g mg r kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg; simp at kind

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
  · look [high]

/-! ## Delays -/

/-- What the walks leave at 8 Gb/s: one segment of 1,000 bytes forward and an ACK of 64 bytes back. -/
def walkedHops : Hops := [((4#u64, 1#u64), 1000#u64), ((3#u64, 4#u64), 1000#u64), ((0#u64, 3#u64), 1000#u64),
  ((2#u64, 0#u64), 64#u64), ((5#u64, 2#u64), 64#u64), ((1#u64, 5#u64), 64#u64)]

theorem forward_walk : validate.route.delays noting compiled.links.deref (lit [0#u64, 3#u64, 4#u64]) 1#u64 1000#u64 true false none [] =
    ok (.Ok (), forwardHops 1000#u64) := by
  evaluate [noting, note, leastAt, forwardHops]

theorem reverse_walk : validate.route.delays noting compiled.links.deref (lit [1#u64, 5#u64, 2#u64]) 0#u64 64#u64 true false none [] =
    ok (.Ok (), reverseHops 64#u64) := by
  evaluate [noting, note, leastAt, reverseHops]

theorem forward_walked (flow : event.FlowId) : Wiring.Walked notebook walkedHops compiled none flow true false 1000 := by
  intro f found
  refine ⟨lit [0#u64, 3#u64, 4#u64], 1#u64, 1000#u64, false, noting, [], forwardHops 1000#u64, ?_,
    le_refl _, notes, forward_walk, later ?_⟩
  · rw [flow_of found]; look [Wiring.trip, lit_val]
  · simp [forwardHops, walkedHops, leastAt]

theorem reverse_walked (flow : event.FlowId) : Wiring.Walked notebook walkedHops compiled none flow false false 64 := by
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
    rcases mq with rfl | rfl <;> simp [factsOf, Facts.travels, kindOf, PacketKind.deliveryLane] at travels
  · intro q _ on; rw [still] at on; cases on
  · intro s ms g mg _ _
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    refine (forward_walked _).more ?_; decide
  · intro s _ g _ _ on; cases on
  · intro s ms row mr _
    look [] at ms
    rcases ms with rfl | rfl <;> look [Edges.replies, HostArm.receiversOf, HostArm.tcpRows, HostArm.Receivers.fixed, HostArm.recorded, HostArm.falconReceivers] at mr
    subst mr
    exact reverse_walked _

/-! ## Options of the ports -/

/-- No port trims or marks at departure, and no host or port has reply tables. -/
theorem optioned : Optioned false compiled where
  choosing := by
    constructor
    · look [atDeparture, trimOf]
    · look [HostArm.scores]
    · exact ⟨none, by look [trimOf]⟩
    · look [trimOf]
    · look [trimOf]
    · intro on; cases on
    · look [Compatible]
  cutting := by constructor <;> look [heldAt, kindOf]
  selecting := by look [headerSize, HostArm.wires]
  pairs := by
    look [Edges.Cumulative, Edges.Unrecorded, HostArm.recorded, HostArm.fixedOf]
  given := by
    look [HostArm.forward, factsOf, Facts.original, kindOf, edgeOf, HostArm.fixedOf, HostArm.Transport.Attempt]

/-- No port cuts a packet. -/
theorem untrimmed : headerSize compiled = 0 := by look [headerSize, HostArm.wires]

/-! ## Together -/

/-- No sender waits for the card at the start: the one Swift pair has its first tick. -/
theorem attended : ∀ s ∈ compiled.host_states.val, HostArm.Attended compiled s.generators.val (HostArm.waitingOf s.pfc) ∧
    HostArm.turnsOf s.generators.val.length s.pfc = true := by
  intro s ms
  look [] at ms
  have empty : ∀ k : CardSpec.Class, HostArm.members (none'.val[k.val]'(by simp)) = [] := by
    intro k; fin_cases k <;> rfl
  rcases ms with rfl | rfl
  · refine ⟨⟨?_, fun k p => ?_⟩, by simp [HostArm.turnsOf]⟩
    · intro s mem; look [none', eight] at mem; subst mem; simp [HostArm.members]
    · rw [show HostArm.members (none'.val[k.val]'(by simp)) = [] from empty k]
      refine ⟨fun mem => absurd mem List.not_mem_nil, fun ⟨g, at', waits, _⟩ => ?_⟩
      have mg := List.mem_of_getElem? at'
      look [] at mg
      subst mg
      simp [scalar.card.waits] at waits
  · refine ⟨fun g mg => ?_, rfl⟩
    look [] at mg

theorem approved : SwiftApproved false compiled where
  finite := by rw [U64.max_eq]; decide
  attended := attended
  flowIds := flow_ids
  packetIds := packet_ids
  uncontrolled := by intro on; cases on
  tallied := by intro on; cases on
  adaptive := by intro plan has; cases has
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
  boarded := boarded
  marks := marking
  few := few
  slots := slots
  tokens := tokens
  ticking := ⟨by look [HostArm.scores, HostArm.tickersOf], by look []⟩
  reserved := reserved
  bound := bound
  paced := paced
  ranked := ranked
  flag := flag
  separate := separate
  moded := rfl
  spraying := .off rfl
  alone _ := rfl
  apart := fun _ => apart
  unpaced := unpaced
  sided := sided
  drained := drained
  separatePackets := by
    intro _ _ _ s ms g mg _ h kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind
  acked := by unfold Acked; look [HostArm.receiversOf, HostArm.falconReceivers]
  sources := by unfold OnSpec.FalconSources; look [HostArm.receiversOf, HostArm.falconReceivers]
  pacing := by unfold OnSpec.Falcon.Pacing; look []
  boot := by
    rintro ⟨s, ms, g, mg, h, kind⟩
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind

/-- **The premises of `first_swift_run` about the image hold together** for an image of the compiler.
    `marked` is the choice of the notified flows; this image has none. -/
theorem image_premises (marked : image.FlowDescriptor → Bool) : SwiftApproved false compiled ∧
    Watching compiled [] ∧ Staging compiled marked ∧ Optioned false compiled ∧
      ∃ (T : Type) (n : Wiring.Notebook T) (notes : T), Wiring.Walks n notes compiled ∧
        (0 < headerSize compiled → Wiring.Shortened n notes compiled (headerSize compiled)) :=
  ⟨approved, watching, staging marked, optioned, _, notebook, walkedHops, walks, fun cuts => by rw [untrimmed] at cuts; cases cuts⟩

end DispatchProof.Small.Swift
