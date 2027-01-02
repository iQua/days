import Proof.Credit.Lane
import Proof.Dispatch.Pinned
import Proof.Dispatch.Route
import Proof.Pfc.ValidatedLane

/-! # The accepted channel table: specification

One table declares every channel of an image, and three kinds of channel share
it. A *control lane* was claimed by a switch's PFC or credit monitor
(`validate::pfc::lane`, `validate::credit::lane`). A *notify lane* is the one
direct channel of a host pair with stage notifies
(`validate::channel::notify_lanes`). Every other channel is a *service* channel
(`validate::channel::check`). `ChannelTable` records the successful returns of
these checks and how the image decodes the table.

The model has no credit return among its packet kinds and no credit lane. A
credit lane is decoded as `.pfc`, because it is claimed under the same rules: its
controller is a switch, it returns over the reverse link to the source of the
link that it controls, and its latency is that of a 64-byte frame. Only the
endpoint and latency conditions use this reading. It says nothing about what a
credit frame does. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec

variable {A X Y : Type} {S : StateFamily}

/-- The lane of channel `i`. `control` lists the claimed channels, each with the
    link that it controls, and `notify` lists the notify lanes. -/
def laneOf (control : List (Nat × Nat)) (notify : List Nat) (i : Nat) : DeliveryLane :=
  match control.find? (·.1 == i) with
  | some m => .pfc m.2
  | none => if i ∈ notify then .stageNotify else .service

/-- The model's channel at position `i`. -/
def channelAt (control : List (Nat × Nat)) (notify : List Nat) (i : Nat)
    (c : image.RemoteChannel) : DaysExecutor.RemoteChannel :=
  { TimeProof.serviceChannel c with lane := laneOf control notify i }

/-- A packet can take link `l` to node `t`. On an accepted route, `t` starts the
    next link or is the terminal. A sprayed hop enters a switch or its target host,
    which `validate_fabric_links` checks on every fabric link. -/
inductive Hop (links : Slice image.LinkDescriptor) (nodes : Slice Descriptor)
    (switches : Slice image.SwitchState) (l : event.LinkId) (t : event.NodeId) : Prop
  | routed {path : Slice event.LinkId} {start terminal : event.NodeId} {step : Usize}
      (accepted : validate.route.check links nodes switches path start terminal = ok (.Ok ()))
      (here : path.val[step.val]? = some l)
      (leads : validate.route.direct_target links path step terminal = ok t)
  | sprayed {d : image.LinkDescriptor} (found : links.val[l.val]? = some d)
      (enters : d.target = t ∨ ∃ n ∈ nodes.val, n.id = d.target ∧ n.kind = .Switch)

/-- The physical place of an LP: a host itself, or the switch of a port. -/
def placeOf (image : SimulationImage S) (n : NodeDescriptor) : Nat :=
  match n.kind with
  | .host => 2 * n.id
  | .switch => 2 * image.physicalSwitch n.id + 1

section Credit

open PfcControl.Validated CreditProof

/-- The credit monitors in table order, each with its accepted `credit::lane`. -/
inductive Granted {L P Q D C : Type} (links : LinkRead L) (sites : SiteRead P)
    (ports : GrantRead Q) (controllers : PfcControl.Validated.Insert D (event.LinkId × event.NodeId))
    (lanes : PfcControl.Validated.Insert C Usize) (l : L) (s : P) (u : Q)
    (channels : Slice image.RemoteChannel) :
    D → C → List (event.NodeId × image.CreditIngressState) → D → C → Prop
  | nil (d : D) (c : C) : Granted links sites ports controllers lanes l s u channels d c [] d c
  | cons {d e f : D} {a b c : C} {owner : event.NodeId} {m : image.CreditIngressState}
      {forward : image.LinkDescriptor} {egress : image.CreditEgressState}
      {xs : List (event.NodeId × image.CreditIngressState)}
      (record : validate.credit.lane links sites ports controllers lanes (owner, m) channels
        l s u d a = ok (.Ok (forward, egress), e, b))
      (rest : Granted links sites ports controllers lanes l s u channels e b xs f c) :
      Granted links sites ports controllers lanes l s u channels d a ((owner, m) :: xs) f c

/-- The monitors that claimed the control lanes. An image has PFC or credit
    monitors, never both, and may have none. The first list pairs each claimed
    channel with its controlled link. -/
inductive Control (image : SimulationImage S) (links : Slice RustTime.image.LinkDescriptor)
    (channels : Slice RustTime.image.RemoteChannel) : List (Nat × Nat) → Type 1
  | pause {L P Q D C : Type} {reads : LinkRead L} {sites : SiteRead P} {ports : PortRead Q}
      {l : L} {s : P} {u : event.LinkId → Q} {controllers : PfcControl.Validated.Insert D (event.LinkId × event.NodeId)}
      {lanes : PfcControl.Validated.Insert C Usize} {before after : D} {unused used : C}
      {monitors : List Ingress}
      (hw : PfcControl.Validated.Hardware reads sites ports l s u)
      (table : hw.descriptors = links)
      (placed : ∀ n ∈ image.nodes, hw.site n.id = placeOf image n)
      (owners : SetWrite controllers) (claims : SetWrite lanes)
      (switches : ∀ m ∈ monitors, HasRole image m.1.val .switch)
      (installed : Installed reads sites ports controllers lanes l s u channels
        before unused monitors after used) :
      Control image links channels
        (monitors.map fun m => (m.2.control_channel_index.val, m.2.controlled_link.val))
  | credit {L P Q D C : Type} {reads : LinkRead L} {sites : SiteRead P} {ports : GrantRead Q}
      {l : L} {s : P} {u : Q} {controllers : PfcControl.Validated.Insert D (event.LinkId × event.NodeId)}
      {lanes : PfcControl.Validated.Insert C Usize} {before after : D} {unused used : C}
      {monitors : List (event.NodeId × RustTime.image.CreditIngressState)}
      (hw : CreditProof.Hardware reads sites ports l s u)
      (table : hw.descriptors = links)
      (placed : ∀ n ∈ image.nodes, hw.site n.id = placeOf image n)
      (owners : SetWrite controllers) (claims : SetWrite lanes)
      (switches : ∀ m ∈ monitors, HasRole image m.1.val .switch)
      (granted : Granted reads sites ports controllers lanes l s u channels
        before unused monitors after used) :
      Control image links channels
        (monitors.map fun m => (m.2.control_channel_index.val, m.2.controlled_link.val))

end Credit

/-- The flow table's notifies and the lanes found for their host pairs. `marked`
    is `FlowIndex::is_notify_flow`. `validate_flows` accepted the ends of every
    flow, and `slot` searches the sorted pairs. -/
structure Notifies (d : Driver A X Y) (image : SimulationImage S)
    (links : Slice RustTime.image.LinkDescriptor) (channels : Slice RustTime.image.RemoteChannel)
    (notify : List Nat) : Type 1 where
  flows : Slice RustTime.image.FlowDescriptor
  marked : RustTime.image.FlowDescriptor → Bool
  decoded : (image.notifyFlows.map fun f => (f.flow, f.source, f.target)) =
    (flows.val.filter marked).map fun f => (f.id.val, f.source.val, f.target.val)
  ids : validate.structure.flow_ids flows = ok (.Ok ())
  ends : ∀ f ∈ flows.val, validate.channel.ends d.nodes f = ok (.Ok ())
  offFabric : ∀ f ∈ flows.val, marked f = true → validate.channel.off_fabric f = ok true
  pairs : Slice (event.NodeId × event.NodeId)
  paired : ∀ p, p ∈ pairs.val ↔ ∃ f ∈ flows.val, marked f = true ∧ (f.source, f.target) = p
  {K R : Type}
  {slot : core.ops.function.Fn K (event.NodeId × event.NodeId) (Option Usize)}
  {routed : core.ops.function.Fn R (event.LinkId × event.NodeId) Bool}
  {k : K} {r : R}
  sorted : ∀ p o, slot.call k p = ok o → ∀ i, o = some i ↔ pairs.val[i.val]? = some p
  found : alloc.vec.Vec validate.channel.Found
  ran : validate.channel.notify_lanes slot routed links channels pairs k r = ok (.Ok found)
  named : notify = found.val.map (·.index.val)

/-- The shipped validators accepted the channel table that the image decodes. -/
structure ChannelTable (d : Driver A X Y) (image : SimulationImage S)
    (links : Slice RustTime.image.LinkDescriptor) : Type 1 where
  channels : Slice RustTime.image.RemoteChannel
  control : List (Nat × Nat)
  notify : List Nat
  decoded : channels.val.mapIdx (channelAt control notify) = image.channels
  controls : Control image links channels control
  notifies : Notifies d image links channels notify
  switches : Slice RustTime.image.SwitchState
  {O C B : Type}
  {outOfBand : core.ops.function.Fn O Usize Bool}
  {claim : core.ops.function.FnMut C (event.LinkId × event.NodeId) Bool}
  {bound : core.ops.function.FnMut B (event.LinkId × event.NodeId) (Option (Option U64))}
  {o : O} {served served' : C} {delays delays' : B}
  lanes : ∀ i b, outOfBand.call o i = ok b → b = decide (laneOf control notify i.val ≠ .service)
  once : PfcControl.Validated.SetWrite claim
  hops : ∀ b l t least b', bound.call_mut b (l, t) = ok (some least, b') →
    Hop links d.nodes switches l t
  ran : validate.channel.check outOfBand claim bound d.nodes links channels o served delays =
    ok (.Ok (), served', delays')

end DispatchProof
