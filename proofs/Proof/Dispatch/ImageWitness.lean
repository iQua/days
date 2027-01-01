import Proof.Dispatch.Complete
import Proof.Dispatch.Evaluate
import Proof.Tcp.BankModel

/-! # One compiled image meets the premises about the image

`first_run` asks for facts about the image. Here they hold together for one image that the compiler
made: two hosts, a WFQ port with PFC at each switch, a TCP Reno flow and a RoCE flow with DCQCN
([SmallImage.lean](SmallImage.lean)). Where a premise names a function of the validator, the proof runs
the extracted function on this image.

The image has no stage, so `Staging` holds there without a case. The premises about a run and about the
tables of its driver are not covered. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)

namespace DispatchProof.Small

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

/-- The callbacks of the extracted loops that this image does not reach, or whose one answer it needs. -/
def answers (T A : Type) (a : A) : core.ops.function.Fn Unit T A :=
  ⟨⟨⟨fun _ _ => ok a⟩, fun s _ => ok (a, s)⟩, fun _ _ => ok a⟩
def answers' (T A : Type) (a : A) : core.ops.function.FnMut Unit T A := ⟨⟨fun _ _ => ok a⟩, fun s _ => ok (a, s)⟩

/-- No two events name one packet, so the check does not ask the closure. -/
def never (T : Type) : core.ops.function.Fn Unit T Bool :=
  ⟨⟨⟨fun _ _ => ok false⟩, fun s _ => ok (false, s)⟩, fun _ _ => ok false⟩

theorem places : validate.placement.positions (never _) compiled.initial_events.deref () = ok (.Ok ()) := by
  evaluate

/-- The first origin number that is free at each node. -/
def firstFree (n : event.NodeId) : U64 := if n.val = 0 then 2#u64 else 0#u64

theorem latest : validate.pfc.reserve.latest compiled.initial_events.deref compiled.nodes.deref.len =
    ok ⟨lit [some 1#u64, none, none, none, none, none]⟩ := by
  evaluate

theorem owned : validate.pfc.reserve.owned compiled.initial_packets.deref compiled.nodes.deref.len =
    ok ⟨lit [⟨lit [0#u64, 1#u64]⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩, ⟨lit []⟩]⟩ := by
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
    obtain is | is : i = 0#usize ∨ i = 1#usize := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      exact this.imp (fun h => UScalar.eq_of_val_eq (by simpa using h)) fun h => UScalar.eq_of_val_eq (by simpa using h)
    · subst is
      exact ⟨_, by evaluate; rfl⟩
    · subst is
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

theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  intro s ms g mg
  look [] at ms
  rcases ms with rfl | rfl
  · look [] at mg
    rcases mg with rfl | rfl <;> unfold Asked <;> dsimp only
    · refine ⟨3#u64, ?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
      · evaluate
      · evaluate
      · evaluate
      · evaluate
      · simp [TcpProof.controlOf, TcpProof.Control.Valid, TcpProof.Control.Admitted, TcpProof.renoOf, TcpProof.Control.smss,
          TcpProof.Control.phase, TcpProof.Control.recover, TcpProof.phaseOf]
    · refine ⟨fun _ _ => ⟨?_, fun is => absurd is ?_⟩, fun s back found => ?_⟩
      · evaluate
      · rintro (is | is)
        · cases is
        · simp [scalar.card.waits] at is
      · simp [scalar.selective.find_sender_mut] at found
  · look [] at mg

theorem heard : Heard compiled := by
  intro s ms r mr t mt g mg same
  look [] at ms mt
  rcases ms with rfl | rfl <;> look [HostArm.receiversOf] at mr
  subst mr
  rcases mt with rfl | rfl <;> look [] at mg
  rcases mg with rfl | rfl
  · simp at same
  · refine ⟨0#u64, ?_⟩
    evaluate

theorem fit : Fit compiled := by
  intro q mq s ms g mg same
  look [] at mq
  rcases mq with rfl | rfl <;> trivial

theorem sequenced : Sequenced compiled := by
  refine ⟨?_, ?_⟩
  · intro q mq s ms g mg same
    look [] at mq ms
    rcases ms with rfl | rfl <;> look [] at mg
    rcases mq with rfl | rfl <;> rcases mg with rfl | rfl <;> simp at same ⊢
    · right
      refine ⟨_, TcpProof.Bank.Model.iterator _, packets.take 1, packets.take 1, ?_, by simp [packets], ?_⟩
      · exact TcpProof.Bank.Model.reads _
      · evaluate [TcpProof.Bank.Model.iterator]
  · intro q mq h kind
    look [] at mq ⊢
    rcases mq with rfl | rfl <;> simp at kind ⊢

/-! ## Lists and tokens -/

theorem flow_ids : validate.structure.flow_ids compiled.flows.deref = ok (.Ok ()) := by evaluate
theorem packet_ids : validate.structure.packet_ids compiled.initial_packets.deref = ok (.Ok ()) := by evaluate
theorem node_ids : validate.structure.node_ids compiled.nodes.deref = ok (.Ok ()) := by evaluate
theorem link_ids : validate.structure.link_ids compiled.links.deref = ok (.Ok ()) := by evaluate

theorem scanned : Nonempty (Scanned compiled.nodes.deref compiled.initial_events.deref) :=
  ⟨⟨Unit, Unit, answers' _ _ (.Ok ()), (), (), by
    evaluate [answers', core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body,
      core.cmp.impls.OrdU16.cmp]⟩⟩

theorem no_places (n : Usize) : alloc.vec.Vec.with_capacity validate.PhysicalLocation n = ⟨lit []⟩ := by rw [← from_lit [] (by simp)]; rfl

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

theorem lanes : Lanes compiled := by
  constructor
  · look []
    evaluate
  all_goals look [Brings, kindOf]

theorem claims : Claims compiled := by unfold Claims; look [kindOf]

theorem made : ∀ q ∈ compiled.initial_packets.val, ∀ d ∈ compiled.nodes.val, d.id.val = q.id.val % compiled.nodes.val.length →
    q.id.val / compiled.nodes.val.length < nextId compiled d := by look [nextId]

theorem unreleased : ∀ s ∈ compiled.host_states.val, HostArm.Unreleased (HostArm.scores s.tcp_receivers) s.generators.val s.stages.val := by
  look [HostArm.Unreleased]

theorem boarded : ∀ s ∈ compiled.host_states.val, HostArm.Boarded s.generators.val (HostArm.scores s.tcp_receivers) := by
  intro s ms rows is
  look [] at ms
  rcases ms with rfl | rfl <;> cases is

/-- One host has a TCP sender with a scheduled packet. -/
theorem issued : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued compiled.nodes.val.length s.next_payload_seq.val g := by
  unfold HostArm.IdsIssued; look []

theorem marking : Marking compiled := by constructor <;> look [kindOf]

theorem few : ∀ plan, compiled.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30 := by look []

theorem tokens : Start.Tokens compiled := by unfold Start.Tokens; look [Start.tokenOf, kindOf]

theorem separate : Edges.Separate compiled := by
  constructor <;> look [kindOf, edgeOf, HostArm.receiversOf, Edges.Cumulative, Edges.Unrecorded, HostArm.recorded]

theorem apart : compiled.host_states.val.any (·.roce_selective.isSome) = false := by look []

theorem ticks (HPCC : Bool) : ∀ d ∈ compiled.initial_packets.val, kindOf d.kind = .rocePacingTimer →
    HostArm.Token HPCC d.kind := by
  look [kindOf, HostArm.Token]

/-! ## Paths -/

theorem stands : Stands compiled fun _ => none := by
  constructor
  · intro d md x mx
    exfalso
    look [] at md
    rcases md with rfl | rfl | rfl | rfl | rfl | rfl <;>
      look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held, waitingPackets, high] at mx
  · intro e me brings
    look [] at me
    rcases me with rfl | rfl
    · refine ⟨packets[0], by look [], rfl, fun _ =>
        ⟨lit [0#u64, 3#u64, 4#u64], 1#u64, ?_, by simp [lit_val], .inr ⟨0#usize, ?_⟩⟩⟩
      · exact ⟨flows[0], by look [], rfl, rfl, by
          simp [validate.packet_route, flows, packets, alloc.vec.Vec.deref, vec, vslice, vlit, from_lit]⟩
      · evaluate
    · simp [Brings] at brings
  · look [kindOf]
  · look [kindOf]
  · look [Raised, high]

theorem flows_of {id : event.FlowId} {f : image.FlowDescriptor} (found : HostArm.flowOf compiled id = some f) :
    f ∈ flows ∧ f.id = id := by
  have := Wiring.flow_known found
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
    intro d md _ s here r mr f found
    look [] at md
    rcases md with rfl | rfl | rfl | rfl | rfl | rfl <;> look [] at here <;> try contradiction
    all_goals subst here; look [HostArm.tcpRows] at mr
    all_goals
      subst mr
      obtain ⟨mf, same⟩ := flows_of found
      look [] at mf
      rcases mf with rfl | rfl <;> simp at same ⊢
  case segments =>
    look [kindOf]
  case echoes =>
    intro s ms g mg t kind f found
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    rcases mg with rfl | rfl <;> simp at kind
    subst kind
    have := Wiring.flow_known (net := compiled) (id := 0#u64) (f := f) (by unfold HostArm.flowOf; rw [found]; rfl)
    look [alloc.vec.Vec.deref] at this
    obtain ⟨rfl | rfl, same⟩ := this <;> simp at same
    evaluate
  case heard =>
    intro s ms r mr
    look [] at ms
    rcases ms with rfl | rfl <;> look [HostArm.tcpRows] at mr
    subst mr
    refine ⟨hosts[0], by look [], (hosts[0].generators.val[0]'(by look [])), List.getElem_mem _, by look [], ?_⟩
    refine ⟨_, by simp only [hosts, List.getElem_cons_zero, vec_val]; rfl, ?_⟩
    evaluate
  case pairs =>
    intro s ms g mg r kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    rcases mg with rfl | rfl <;> simp at kind
    subst kind
    have one : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl
    have active : image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq .Dcqcn .None = ok false := by
      unfold image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq; rfl
    have floor : dcqcn.dcqcn_rate_floor_bps 10000000#u64 = ok 9999998#u64 := by
      have sub : core.num.U64.saturating_sub 10000000#u64 1#u64 = 9999999#u64 := rfl
      unfold dcqcn.dcqcn_rate_floor_bps
      rw [sub]
      simp only [lift, bind_tc_ok]
      evaluate
    refine ⟨?_, ?_, ?_⟩
    · have other : image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq .Dcqcn .Nscc = ok false := by
        unfold image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq; rfl
      simp [validate.qp.mode, active, other]
    · evaluate
      simp [one]
    · unfold validate.dcqcn.controller_state
      rw [floor]
      evaluate
      simp [one]
  case paused =>
    intro s ms q mq p which
    look [] at ms
    rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> simp [pfcOf] at which <;> subst which
    all_goals
      constructor
      · intro m mem i h
        look [] at mem
        subst mem
        have cases8 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
        rcases cases8 with e | e | e | e | e | e | e | e <;> simp [PfcControl.Threshold.Valid, PfcControl.Threshold.monitor, eight, e]
      · intro s mem
        look [none', eight] at mem
        subst mem
        simp [Ascending]
  case ascending =>
    intro s ms l has c mem
    look [] at ms
    rcases ms with rfl | rfl <;> simp at has <;> subst has <;> look [none', eight] at mem <;> subst mem <;> simp [Ascending]
  all_goals
    intro s ms g mg r kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    rcases mg with rfl | rfl <;> simp at kind

/-! ## Switches -/

/-- The node, the control channel and the watched link of each PFC monitor. -/
def monitors : List (Nat × Nat × Nat) := [(2, 9, 5), (3, 6, 0), (4, 8, 3), (5, 7, 1)]

theorem watching : Watching compiled monitors := by
  constructor
  · look [QueueRole.Admitted]
  · look [watches, pfcOf, creditOf, monitors]

theorem staging (marked : image.FlowDescriptor → Bool) : Staging compiled marked := by
  constructor <;> look []

/-! ## Delays -/

/-- The least delay of a live packet over each hop. -/
abbrev Hops := List ((event.LinkId × event.NodeId) × U64)

def leastAt (t : Hops) (r : Wiring.Crossing) : Option U64 := (t.find? fun e => e.1 = r).map (·.2)

/-- `delays` keeps the least delay, as the closure of `validate_packets_and_derive_delays` does. -/
def note (t : Hops) (r : Wiring.Crossing) (d : U64) : Hops :=
  match leastAt t r with
  | some m => if m.val ≤ d.val then t else (r, d) :: t
  | none => (r, d) :: t

def noting : core.ops.function.FnMut Hops (event.LinkId × event.NodeId × U64 × Bool) Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun t x => ok ((), note t (x.1, x.2.1) x.2.2.1)⟩

def notebook : Wiring.Notebook Hops := ⟨leastAt, fun t r => (leastAt t r).isSome = true⟩

theorem note_at (t : Hops) (r s : Wiring.Crossing) (d : U64) : leastAt (note t r d) s = if s = r then
    some (match leastAt t r with | some m => if m.val ≤ d.val then m else d | none => d) else leastAt t s := by
  unfold note
  split
  · next m is =>
    split_ifs with le same same
    · rw [same, is]
    · rfl
    · simp [leastAt, same]
    · simp [leastAt, Ne.symm same]
  · split_ifs with same
    · simp [leastAt, same]
    · simp [leastAt, Ne.symm same]

theorem notes : notebook.Notes noting := by
  constructor
  intro t t' l u delay live run
  simp only [noting, ok.injEq, Prod.mk.injEq, true_and] at run
  subst run
  refine ⟨⟨fun r m is => ?_, fun r has => ?_⟩, ?_, ?_⟩ <;> dsimp only [notebook] at *
  · rw [note_at]
    split_ifs with same
    · subst same; rw [is]; dsimp only
      split_ifs with le
      · exact ⟨m, rfl, le_refl _⟩
      · exact ⟨delay, rfl, by omega⟩
    · exact ⟨m, is, le_refl _⟩
  · rw [note_at]
    split_ifs
    · rfl
    · exact has
  · rw [note_at]; simp
  · rw [note_at]
    simp only [ite_true, Option.some.injEq, exists_eq_left']
    split
    · split_ifs with le
      · exact le
      · exact le_refl _
    · exact le_refl _

/-- A table with a smaller delay for each hop was reached later. -/
theorem later {a b : Hops} (each : ∀ e ∈ a, ∃ m, leastAt b e.1 = some m ∧ m.val ≤ e.2.val) : notebook.Later a b := by
  constructor
  · intro r m is
    simp only [notebook, leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, rfl⟩ := is
    have := each e (List.mem_of_find?_eq_some found)
    have same := List.find?_some found
    simp only [decide_eq_true_eq] at same
    rwa [same] at this
  · intro r has
    dsimp only [notebook] at has ⊢
    obtain ⟨m, is⟩ := Option.isSome_iff_exists.mp has
    simp only [leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, rfl⟩ := is
    obtain ⟨m, at', _⟩ := each e (List.mem_of_find?_eq_some found)
    have same := List.find?_some found
    simp only [decide_eq_true_eq] at same
    rw [← same, at']; rfl

/-- What the walks leave at 8 Gb/s: 1 byte forward, the least segment of a TCP sender, and 40 bytes back. -/
def walkedHops : Hops := [((4#u64, 1#u64), 1#u64), ((3#u64, 4#u64), 1#u64), ((0#u64, 3#u64), 1#u64),
  ((2#u64, 0#u64), 40#u64), ((5#u64, 2#u64), 40#u64), ((1#u64, 5#u64), 40#u64)]

def forwardHops (n : U64) : Hops := [((4#u64, 1#u64), n), ((3#u64, 4#u64), n), ((0#u64, 3#u64), n)]
def reverseHops (n : U64) : Hops := [((2#u64, 0#u64), n), ((5#u64, 2#u64), n), ((1#u64, 5#u64), n)]

theorem forward_walk : validate.route.delays noting compiled.links.deref (lit [0#u64, 3#u64, 4#u64]) 1#u64 1#u64 true false none [] =
    ok (.Ok (), forwardHops 1#u64) := by
  evaluate [noting, note, leastAt, forwardHops]

theorem reverse_walk (n : U64) (is : n = 40#u64 ∨ n = 64#u64) :
    validate.route.delays noting compiled.links.deref (lit [1#u64, 5#u64, 2#u64]) 0#u64 n true false none [] = ok (.Ok (), reverseHops n) := by
  rcases is with rfl | rfl
  · evaluate [noting, note, leastAt, reverseHops]
  · evaluate [noting, note, leastAt, reverseHops]

theorem forward_walked (flow : event.FlowId) : Wiring.Walked notebook walkedHops compiled none flow true false 1 := by
  intro f found
  refine ⟨lit [0#u64, 3#u64, 4#u64], 1#u64, 1#u64, false, noting, [], forwardHops 1#u64, ?_,
    le_refl _, notes, forward_walk, later ?_⟩
  · have := (flows_of found).1
    look [] at this
    rcases this with rfl | rfl <;> look [Wiring.trip, lit_val]
  · simp [forwardHops, walkedHops, leastAt]

theorem reverse_walked (flow : event.FlowId) (n : U64) (is : n = 40#u64 ∨ n = 64#u64) :
    Wiring.Walked notebook walkedHops compiled none flow false false n.val := by
  intro f found
  refine ⟨lit [1#u64, 5#u64, 2#u64], 0#u64, n, false, noting, [], reverseHops n, ?_,
    le_refl _, notes, reverse_walk n is, later ?_⟩
  · have := (flows_of found).1
    look [] at this
    rcases this with rfl | rfl <;> look [Wiring.trip, lit_val]
  · rcases is with rfl | rfl <;> simp [reverseHops, walkedHops, leastAt]

theorem walks : Wiring.Walks notebook walkedHops compiled := by
  have still (q : image.PacketDescriptor) : HostArm.sprays compiled q = false := Bool.and_false _
  constructor
  · intro q mq travels _
    rw [settled_off (im := compiled) rfl, imagePath_off (im := compiled) rfl]
    look [] at mq
    rcases mq with rfl | rfl
    · exact (forward_walked _).more (by decide)
    · simp [factsOf, Facts.travels, kindOf, PacketKind.deliveryLane] at travels
  · intro q _ on; rw [still] at on; cases on
  · intro s ms g mg _ _
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    rcases mg with rfl | rfl <;> refine (forward_walked _).more ?_ <;> decide
  · intro s _ g _ _ on; cases on
  · intro s ms row mr _
    look [] at ms
    rcases ms with rfl | rfl <;> look [Edges.replies, HostArm.receiversOf, HostArm.tcpRows, HostArm.Receivers.fixed, HostArm.recorded, HostArm.falconReceivers] at mr
    rcases mr with rfl | rfl
    · exact reverse_walked _ _ (.inl rfl)
    · exact reverse_walked _ _ (.inr rfl)

/-! ## Weighted fair queues -/

def never_reads : core.ops.function.Fn Unit event.PayloadId event.FlowId :=
  ⟨⟨⟨fun _ _ => ok 0#u64⟩, fun s _ => ok (0#u64, s)⟩, fun _ _ => ok 0#u64⟩

/-- The clock of a queue that has carried nothing, with the weights 1 and 3. -/
def idle : Wfq := ⟨vec [1#u64, 3#u64], ⟨0, 1⟩, 0#u64, vec [⟨0, 1⟩, ⟨0, 1⟩], vec [0#u64, 0#u64], ⟨[]⟩⟩

theorem one_defined : validate.wfq.defined ⟨0, 1⟩ = ok true := by
  simp [Nat.beq, validate.wfq.defined, num_rational.Ratio.impl.denom, num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq]

theorem idle_stamped (flow : event.PayloadId → event.FlowId) : Stamped idle [] [] flow := by
  constructor
  · evaluate [idle]
  · exact one_defined
  · intro x mem
    obtain rfl : x = ⟨0, 1⟩ := by simpa [idle, vec_val] using mem
    exact one_defined
  · simp [idle, Library.tag]
  · exact ⟨[], by simp, by simp⟩
  · refine ⟨Unit, never_reads, (), [], lit [0#u64, 0#u64], by simp, rfl, by evaluate [idle],
      ⟨[lit [0#u64, 0#u64]], rfl, ?_, rfl, ?_⟩⟩
    · rintro a ⟨⟩; simp [lit_val, idle, vec_val]
    · simp
  · simp

theorem paced : Paced compiled := by
  constructor
  · refine ⟨fun id => if id.val = 0 then 0#u64 else 1#u64, by look [], ?_⟩
    intro s ms q mq w is
    look [] at ms
    rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> cases is <;> exact idle_stamped _
  · refine ⟨_, by evaluate; rfl, fun s ms q mq w is => ?_⟩
    look [] at ms
    rcases ms with rfl | rfl | rfl | rfl <;> look [] at mq <;> subst mq <;> cases is <;> evaluate [idle]
  · look [high]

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

/-- No sender waits for the card at the start: the one RoCE pair has its first tick. -/
theorem attended : ∀ s ∈ compiled.host_states.val, HostArm.Attended compiled s.generators.val (HostArm.waitingOf s.pfc) ∧
    HostArm.turnsOf s.generators.val.length s.pfc = true := by
  intro s ms
  look [] at ms
  have empty : ∀ k : CardSpec.Class, HostArm.members (none'.val[k.val]'(by simp)) = [] := by
    intro k; fin_cases k <;> rfl
  rcases ms with rfl | rfl <;> refine ⟨⟨?_, fun k p => ?_⟩, by simp [HostArm.turnsOf]⟩
  · intro s mem; look [none', eight] at mem; subst mem; simp [HostArm.members]
  · rw [show HostArm.members (none'.val[k.val]'(by simp)) = [] from empty k]
    refine ⟨fun mem => absurd mem List.not_mem_nil, fun ⟨g, at', waits, _⟩ => ?_⟩
    have mg := List.mem_of_getElem? at'
    look [] at mg
    rcases mg with rfl | rfl <;> simp [scalar.card.waits] at waits
  · intro s mem; look [none', eight] at mem; subst mem; simp [HostArm.members]
  · rw [show HostArm.members (none'.val[k.val]'(by simp)) = [] from empty k]
    refine ⟨fun mem => absurd mem List.not_mem_nil, fun ⟨g, at', _, _⟩ => ?_⟩
    have mg := List.mem_of_getElem? at'
    look [] at mg

theorem approved : Approved false false compiled where
  finite := by simp [compiled, U64.max_eq]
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
  separatePackets := by
    intro _ _ _ s ms g mg _ h kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    rcases mg with rfl | rfl <;> cases kind
  plainPackets := by
    intro p mp
    look [] at mp
    rcases mp with rfl | rfl <;> rfl
  ticks d mem kind := .inl (ticks _ d mem kind)
  apart := fun _ => apart

/-- **The premises of `first_run` about the image hold together** for an image of the compiler. `marked`
    is the choice of the notified flows; this image has none. HPCC and spraying are off, because the image has no HPCC state and
    no spray plan. -/
theorem image_premises (marked : image.FlowDescriptor → Bool) : Approved false false compiled ∧
    Watching compiled monitors ∧ Staging compiled marked ∧ Optioned false compiled ∧
      ∃ (T : Type) (n : Wiring.Notebook T) (notes : T), Wiring.Walks n notes compiled ∧
        (0 < headerSize compiled → Wiring.Shortened n notes compiled (headerSize compiled)) :=
  ⟨approved, watching, staging marked, optioned, _, notebook, walkedHops, walks, fun cuts => by rw [untrimmed] at cuts; cases cuts⟩

end DispatchProof.Small
