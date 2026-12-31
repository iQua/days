import Proof.Dispatch.OnSpec.FalconInteraction
import Proof.Dispatch.OnSpec.FalconPending
import Proof.Dispatch.OnSpec.AttemptTimers
import Proof.Dispatch.FalconRearmed
import Proof.Dispatch.FalconFinish
import Proof.Dispatch.FalconPayload

/-! # The facts needed by Falcon at any prefix of dispatch

This invariant is for all saved windows. It uses only their shape, the
configured packet limits, and the events waiting in the queue. The
protocol history used for the pair theorem is separate. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}

/-- A wake always comes from its target, even if it names the previous packet. -/
def LocalWakes (m : MachineState Rows) : Prop :=
  ∀ e ∈ m.pending, e.kind = .txReady → e.key.originNode = e.target

theorem LocalWakes.next (p : Premises run) (step : Pass run m frame u) (old : LocalWakes m) : LocalWakes u := by
  intro b live wake
  rcases (crossing p.stop step).sent live with child | kept
  · obtain ⟨_, source, _, remote⟩ := step.step.2.2.1.2.2.2.2 b child
    rw [source]
    by_contra ne
    obtain ⟨c, mem, carries, _⟩ := remote (Ne.symm ne)
    have routes : ChannelsReferenceDirectedLinks run.image := p.machine.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, kind⟩ := routes c mem
    cases kind.symm.trans (carries.2.2.1.trans wake)
  · exact old b kept wake

/-- The endpoint corresponding to a generator, in the local state of a host. -/
structure Sender (m : MachineState Rows) (id stop : Nat) (g : image.FlowGeneratorState)
    (h : image.FalconHandle) (tx : falcon.FalconSender) : Prop where
  stream : SameStream h tx
  bound : ∃ k, Window.Bounded tx k
  covered : Idle g → FalconCovered tx
  clock : ∃ n, Since m n ∧ Deadline tx h.timer_ns n stop
  alarm : ∀ d, h.timer_ns = some d → Ringing m id h.pacing_timer_payload.val d.val

theorem Sender.deadline (old : Sender m id stop g h tx) {atNs : Nat}
    (earliest : Since m atNs) {e : DaysExecutor.Event} (live : e ∈ m.pending) (now : e.key.timeNs = atNs) :
    Deadline tx h.timer_ns atNs stop := by
  obtain ⟨start, past, before⟩ := old.clock
  apply before.advance ((past e live).trans_eq now)
  intro d member
  exact (old.alarm _ (by simpa using member)).time earliest

theorem Sender.away (old : Sender m id stop g h tx) (step : Crossing run m frame u)
    (other : id ≠ frame.node.id) : Sender u id stop g h tx := by
  obtain ⟨start, past, deadline⟩ := old.clock
  refine ⟨old.stream, old.bound, old.covered, ⟨start, ?_, deadline⟩, fun d eq => (old.alarm d eq).away step other⟩
  exact fun b mem => (past frame.parent step.live).trans (step.later b mem)

def Senders (m : MachineState Rows) (id stop : Nat) (gs : List image.FlowGeneratorState)
    (ends : Option image.SwiftHostReceivers) : Prop :=
  ∀ {i : Nat} {g}, gs[i]? = some g → ∀ {h}, g.kind = .Falcon h →
    ∃ tx, senderAt ends g.flow = some tx ∧ Sender m id stop g h tx

def Receivers (net : image.SimulationImage) (id : Nat) (ends : Option image.SwiftHostReceivers) : Prop :=
  ∀ f r, receiverAt ends f = some r → AckOrigin net id f r

structure Host (run : Setting HeapT M A Y) (m : MachineState Rows) (id : Nat) (s : image.HostState) : Prop where
  owns : Attempts.Own run.image run.net s.generators.val
  sends : Senders m id run.net.stop_time_ns.val s.generators.val s.swift_receivers
  receives : Receivers run.net id s.swift_receivers

structure Standing (run : Setting HeapT M A Y) (m : MachineState Rows) : Prop where
  present : ∃ x, Synced run.image run.shape x m
  wakes : LocalWakes m
  hosts : ∀ {id slot : Nat}, let n : NodeDescriptor := ⟨id, .host, slot⟩
    n ∈ run.image.nodes → Host run m id (m.localState n).privateState.rest.state

theorem Standing.acks (old : Standing run m) : AckSupport run.image run.net m :=
  fun _ _ mem => (old.hosts mem).receives

theorem Standing.read (old : Standing run m) (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes)
    (state : (m.localState ⟨id, .host, slot⟩).privateState.rest.state = erase s) (gen : g ∈ s.generators.val)
    (tag : g.kind = .Falcon h) : ∃ tx, senderAt s.swift_receivers g.flow = some tx ∧
      Sender m id run.net.stop_time_ns.val g h tx := by
  have host := old.hosts mem
  rw [state] at host
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp gen
  obtain ⟨tx, before, good⟩ := host.sends at' tag
  exact ⟨tx, by simpa only [HostArm.erase, senderAt_withoutBitmaps] using before, good⟩

theorem owner_of (p : Premises run) (B : Attempts.Basis run) {local' : HostArm.Kept}
    (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes)
    (now : OccursAt run.net slot local') (gen : g ∈ local'.state.generators.val)
    (kind : g.kind = .Falcon h) : FalconOwner run.image id g.flow h.pacing_timer_payload := by
  obtain ⟨s, first⟩ := now.host
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp gen
  obtain ⟨g₀, was, fixed⟩ := now.fixed_at first at'
  obtain ⟨h₀, tag⟩ := fixed_falcon fixed kind
  have flow : g₀.flow = g.flow := congrArg Prod.fst fixed
  have eq : h₀.pacing_timer_payload = h.pacing_timer_payload := by
    simp only [fixedOf, kind, tag, Prod.mk.injEq, Transport.falcon.injEq] at fixed
    exact fixed.2.1
  have pin := B.pins mem first (List.mem_of_getElem? was) (p := h₀.pacing_timer_payload) (by simp [tokenIn, fixedOf, tag])
  rw [← eq, ← flow]
  exact ⟨tick_falcon B.ticks (OneSender.single p.one) (List.mem_of_getElem? first) (List.mem_of_getElem? was) tag,
    pin.pinned, pin.named, pin.kind⟩

theorem Standing.replies (old : Standing run m) (p : Premises run) (B : Attempts.Basis run) :
    ReplySupport run.image run.values.marks run.d.cut m := by
  intro slot a s g h tx n mem least state gen tag found
  obtain ⟨x, sync⟩ := old.present
  obtain ⟨_, eq, good⟩ := old.read mem state gen tag
  cases found.symm.trans eq
  have who := owner_of p B mem (occurs sync mem) (g := g) (by rw [state]; exact gen) tag
  obtain ⟨_, bounded⟩ := good.bound
  rw [p.stop]
  exact ⟨who, good.deadline (earlier least) least.1 rfl, good.covered, bounded.finishes _⟩

theorem lookup (B : Attempts.Basis run) (lone : (input.privateState.rest.state.generators.val.map (·.flow)).Nodup)
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (kind : g.kind = .Falcon h) :
    run.image.armedTimer ⟨id, .host, slot⟩ input g.flow.val = falconArm h.pacing_timer_payload h.timer_ns := by
  unfold SimulationImage.armedTimer
  rw [B.armed]
  change (armedIn input.privateState.rest.state.roce_selective _).lookup _ = _
  rw [armed_lookup lone at', armedOf, kind]; rfl

end DispatchProof.OnSpec.Falcon
