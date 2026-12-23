import Proof.Accept.Together
import Proof.Accept.Images.Spray

/-! # The image Spray is accepted

`image_accepted` is the theorem. The image is that of [Spray.toml](../../../tests/accept/Spray.toml): one flow with selective
recovery whose data packets are sprayed over the two paths of a rail fabric. No packet has left its source, so the
image stores no choice of a path. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Spray

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
answered_premise
table_premises 12#u64
path_premises
selective_premises
transport_premises false

/-! ## Spraying -/

/-- The plan of the image. -/
def plan : spray.SprayImage := (compiled.spray.toList.head (by simp [compiled]))

theorem planned : compiled.spray = some plan := rfl

/-- No packet has a choice yet. -/
theorem image_paths : imagePath compiled = fun _ => none := by
  funext id
  simp [imagePath, compiled, choices, StoreSpec.Map.empty, vec_val]

theorem joined : Joined compiled plan.fabric := by
  unfold Joined SprayProof.HostsWired SprayProof.RailWired SprayProof.Joins
  look [plan, endsOf, placeOf]

theorem woven : Woven compiled plan where
  joined := joined
  flows := by
    intro f mf
    look [plan] at mf
    subst mf
    refine ⟨false, false, some 0#u64, ?_⟩
    unfold plan
    compute
  pairs := by
    rintro flow ⟨h, mh, pair⟩
    exfalso
    revert h
    look [HostArm.receiversOf]
    intro same
    subst same
    compute

theorem seated : Seated compiled plan := by
  constructor
  · look [plan, entryOf]
  · look [plan, entryOf]
  · intro f mf s is _
    look [] at mf
    subst mf
    look [plan, entryOf] at is
    subst is
    unfold plan
    exact ⟨_, by compute; rfl, by simp [SprayProof.decodedLinks, vec_val, Array.make]⟩

theorem sprayable : Sprayable compiled where
  woven p is := by rw [planned] at is; cases is; exact woven
  seated p is := by rw [planned] at is; cases is; exact seated
  lively := by
    constructor
    · look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held]
    · look []

/-- What `Fanned` asks of one hop: the link first, then the LP that it leads to. -/
theorem hop_of {links : List image.LinkDescriptor} {f : image.FlowDescriptor} {last : Notes} {bytes : Nat} {hop : event.LinkId × Option event.LinkId}
    (here : ∃ l, links[hop.1.val]? = some l ∧ hop.1 = l.id ∧ ∃ u, (match hop.2 with
        | none => u = f.target
        | some next => ∃ k, links[next.val]? = some k ∧ k.id = next ∧ u = k.source) ∧
      (l.id, u) ∈ last.required ∧ ∃ m, leastAt last.possible (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes) :
    ∃ (l : image.LinkDescriptor) (u : event.NodeId) (m : U64), hop.1 = l.id ∧ links[l.id.val]? = some l ∧
      (match hop.2 with
        | none => u = f.target
        | some next => ∃ k, links[next.val]? = some k ∧ k.id = next ∧ u = k.source) ∧
      (l.id, u) ∈ last.required ∧ leastAt last.possible (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes := by
  obtain ⟨l, look, own, u, next, asked, m, least, small⟩ := here
  exact ⟨l, u, m, own, own ▸ look, next, asked, least, small⟩

/-- What `for_each_forward_hop` gives for the flow: the links of both paths. -/
theorem forward : ∀ f ∈ compiled.flows.val, forwardHops compiled f =
    [(0#u64, 3#u64), (3#u64, 9#u64), (9#u64, 5#u64), (0#u64, 4#u64), (4#u64, 11#u64), (11#u64, 5#u64), (5#u64, 1#u64)] := by
  intro f mem
  look [] at mem
  subst mem
  have found : (spray.collect_pair_forward_hops plan.fabric 0#usize 1#usize (alloc.vec.Vec.new _)) = ok (true, ?_) := by
    unfold plan
    compute; rfl
  look [plan] at found
  have one : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (by simp)
  have two : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (by simp)
  look [forwardHops, planned, entryOf, one, two, found]
  rw [show ∀ (l : Slice (event.LinkId × Option event.LinkId)), (⟨l⟩ : alloc.vec.Vec _).val = l.val from fun _ => rfl, lit_val _ (by decide)]
  look []

/-- The notes of the validator. -/
def seen : Notes :=
  ⟨[((5#u64, 1#u64), 1100#u64), ((11#u64, 5#u64), 1100#u64), ((4#u64, 11#u64), 1100#u64), ((0#u64, 4#u64), 1100#u64),
    ((9#u64, 5#u64), 1100#u64), ((3#u64, 9#u64), 1100#u64), ((0#u64, 3#u64), 1100#u64),
    ((2#u64, 0#u64), 164#u64), ((8#u64, 2#u64), 164#u64), ((6#u64, 8#u64), 164#u64), ((1#u64, 6#u64), 164#u64)],
   [(5#u64, 1#u64), (11#u64, 5#u64), (4#u64, 11#u64), (0#u64, 4#u64), (9#u64, 5#u64), (3#u64, 9#u64), (0#u64, 3#u64),
    (2#u64, 0#u64), (8#u64, 2#u64), (6#u64, 8#u64), (1#u64, 6#u64)]⟩

theorem noted_seen : Noted compiled seen := by
  refine ⟨Unit, Unit, Unit, answers _ _ (.Ok ()), reads fun _ => ⟨lit [(0#u64, 3#u64), (3#u64, 9#u64), (9#u64, 5#u64), (0#u64, 4#u64), (4#u64, 11#u64), (11#u64, 5#u64),
      (5#u64, 1#u64)]⟩, (), (), ⟨[], []⟩, fun _ f mem => ⟨_, rfl, (lit_val _ (by decide)).trans (forward f mem).symm⟩, ?one, ?two⟩
  case one =>
    compute [answers, reads, token, ownToken, held, senderOf, staged, computes, HostArm.receiversOf, no_links, noting, Notes.put, note, leastAt,
      sprayedPath, imagePath]
  case two =>
    compute [reads, answers, replyBytes, hasData, HostArm.receiversOf, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_max, lit_sum]
    rfl

/-- One walk of `delays` covers the packets of a flow, if the notes have its hops. -/
theorem walked_of {im : Image} {last : Notes} {flow : event.FlowId} {data : Bool} {n : Nat} (low : n ≤ UScalar.cMax .U64)
    (each : ∀ f ∈ im.flows.val, f.id = flow → ∃ hops : Notes,
      validate.route.delays noting im.links.deref (if data then f.route else f.reverse_route).deref (if data then f.target else f.source)
        (UScalar.ofNat n low) true false ⟨[], []⟩ = ok (.Ok (), hops) ∧
      (∀ e ∈ hops.possible, ∃ m, leastAt last.possible e.1 = some m ∧ m.val ≤ e.2.val) ∧ ∀ hop ∈ hops.required, hop ∈ last.required) :
    Wiring.Walked notebook last im none flow data n := by
  intro f found
  obtain ⟨mem, id⟩ := Wiring.flow_known found
  obtain ⟨hops, run, less, asked⟩ := each f (by simpa [slice_val] using mem) id
  exact ⟨_, _, _, false, noting, ⟨[], []⟩, hops, by cases data <;> simp [Wiring.trip], by simp, notes, run, (Small.later less).1, asked⟩

/-- The validator noted the hops of both paths of the sprayed flow. -/
theorem fans : Wiring.Fanned notebook seen compiled 0#u64 1000 := by
  intro f found p s is at'
  rw [planned] at is
  cases is
  obtain ⟨mem, _⟩ := Wiring.flow_known found
  look [] at mem
  subst mem
  look [plan, entryOf] at at'
  subst at'
  refine ⟨alloc.vec.Vec.new _, ?out, ?room, ?run, fun hop mem => hop_of ?hops⟩
  case run =>
    unfold plan
    compute; rfl
  case room =>
    look [plan]
    scalar_tac
  case hops =>
    revert hop
    have read (s : Slice (event.LinkId × Option event.LinkId)) : (⟨s⟩ : alloc.vec.Vec _).val = s.val := rfl
    simp (config := {decide := true}) only [read, lit_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    look [seen, notebook, leastAt, linkDelayNs, TimeProof.link]

theorem walks : Wiring.Walks notebook seen compiled := by
  constructor
  · each []
    intro travels _
    simp [factsOf, Facts.travels, kindOf, PacketKind.deliveryLane] at travels
  · each []
    intro on
    simp [HostArm.sprays, HostArm.forward, image.PacketKind.is_data] at on
  · each []
    intro _ off
    look [Wiring.fanned, entryOf] at off
  · each []
    intro _ _
    look [HostArm.fixedOf, HostArm.Transport.least, Sizes.least]
    exact fans
  · each [Edges.replies, HostArm.receiversOf, HostArm.Receivers.fixed, HostArm.recorded]
    all_goals look []
    intros
    refine walked_of (by decide) ?_
    each []
    all_goals
      intro same'
      first
        | exact absurd same' (by decide)
        | exact ⟨_, by compute [noting, Notes.put, note, leastAt] <;> rfl, by look [seen, leastAt], by look [seen]⟩

/-! ## Together -/

staging_premise

/-- **The validator accepted the image.** -/
theorem image_accepted : Accepted false true false compiled seen ∧ Wiring.Walks notebook seen compiled :=
  ⟨{
    nodeIds := node_ids
    linkIds := link_ids
    flowIds := flow_ids
    packetIds := packet_ids
    slots := slots
    flows := routed
    ports := homed
    packets := noted_seen
    events := scanned
    services := services
    owners := owners
    positions := ⟨_, _, never _, never _, (), (), places, fun _ _ _ _ => by simp [never]⟩
    flag := flag
    sends := sends
    asked := asked
    heard := heard
    bound := bound
    recovery := recovery
    unreleased := unreleased
    issued := issued
    sequenced := sequenced
    fit := fit
    tokens := tokens
    claims := claims
    separate := separate
    staging := staging
    answered := answered
    inputs := inputs
    lanes := lanes
    named := named
    stands := by rw [image_paths]; exact stands
    tables := tables
    made := made
    reserved := reserved
    paced := paced
    ranked := ranked
    policy := policy
    either := either
    spraying := sprayable
    moded := rfl
    apart := nofun
    alone := nofun
    transport := ticks
    one := one_queue
    few := few
    away := away
    live := live
    unfinished := unfinished }, walks⟩

end DispatchProof.Accept.Spray
