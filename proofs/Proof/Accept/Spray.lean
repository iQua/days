import Proof.Accept.Together
import Proof.Accept.Images.Spray

/-! # The image Spray meets the premises about the image

`image_premises` is the theorem. The image is that of [Spray.toml](../../../tests/accept/Spray.toml): one flow with selective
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
theorem hop_of {links : List image.LinkDescriptor} {f : image.FlowDescriptor} {last : Small.Hops} {bytes : Nat} {hop : event.LinkId × Option event.LinkId}
    (here : ∃ l, links[hop.1.val]? = some l ∧ hop.1 = l.id ∧ ∃ u, (match hop.2 with
        | none => u = f.target
        | some next => ∃ k, links[next.val]? = some k ∧ k.id = next ∧ u = k.source) ∧
      ∃ m, leastAt last (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes) :
    ∃ (l : image.LinkDescriptor) (u : event.NodeId) (m : U64), hop.1 = l.id ∧ links[l.id.val]? = some l ∧
      (match hop.2 with
        | none => u = f.target
        | some next => ∃ k, links[next.val]? = some k ∧ k.id = next ∧ u = k.source) ∧
      (leastAt last (l.id, u)).isSome = true ∧ leastAt last (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes := by
  obtain ⟨l, look, own, u, next, m, least, small⟩ := here
  exact ⟨l, u, m, own, own ▸ look, next, by simp [least], least, small⟩

/-- The validator noted the hops of both paths of the sprayed flow. -/
theorem fans : Wiring.Fanned notebook (channelled compiled) compiled 0#u64 1000 := by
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
    look [channelled, leastAt, linkDelayNs, TimeProof.link]

theorem walks : Wiring.Walks notebook (channelled compiled) compiled := by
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
    walk

/-! ## Together -/

staging_premise

theorem approved : Approved false true compiled where
  flowIds := flow_ids
  packetIds := packet_ids
  nodeIds := node_ids
  linkIds := link_ids
  scan := scanned
  routed := routed
  homed := homed
  carried := carried
  one := one_queue
  owners := owners
  services := services
  places := ⟨_, _, never _, never _, (), (), places, fun _ _ _ _ => by simp [never]⟩
  stands := by rw [image_paths]; exact stands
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
  named := named
  reserved := reserved
  bound := bound
  paced := paced
  ranked := ranked
  flag := flag
  separate := separate
  moded := rfl
  spraying := sprayable
  alone off := nomatch off
  ticks := ticks
  apart off := nomatch off

theorem image_premises : Approved false true compiled ∧ Watching compiled (monitored compiled) ∧
    Staging compiled (marked compiled) ∧ ∃ (T : Type) (n : Wiring.Notebook T) (notes : T), Wiring.Walks n notes compiled :=
  ⟨approved, watching, staging, _, notebook, channelled compiled, walks⟩

end DispatchProof.Accept.Spray
