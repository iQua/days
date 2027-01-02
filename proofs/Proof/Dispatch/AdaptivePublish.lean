import Proof.Dispatch.SwitchReady
import Proof.Pfc.ThresholdDelivery

/-! # The control child of an adaptive switch

The control event, if any, is emitted before the ordinary suffix. The
packet descriptor and the event both carry the process-strided payload
number. The time comes from the same reverse lane as the monitor. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime EventProof
open Model Completion ControlFrame AdaptiveProof.Publication
open PfcControl.Threshold

/-- The controller uses the channel of its incoming link. -/
def RoutedPlan (net : image.SimulationImage) (site : AdaptivePfcSpec.Site)
    (f : scalar.PfcFramePlan) : Prop :=
  ∃ c, net.channels.val[f.channel_index.val]? = some c ∧
    c.target.val = (site.lane f.header.controlled_link.val).target ∧
    c.min_delay_ns.val = DaysExecutor.linkDelayNs (site.lane f.header.controlled_link.val).reverse 64

def MatchesDelivery (now seq : Nat) (r : Recorded × image.PacketDescriptor) (d : Delivery) : Prop :=
  r.1.wire = d.frame.event ∧ packetView r.2 = some d.packet ∧ d.created = now ∧ d.next = seq + 1

private theorem matches_sent {net : image.SimulationImage} {site : AdaptivePfcSpec.Site}
    {f : scalar.PfcFramePlan} {parent : event.Event} {seq : U64} {r : Recorded}
    (owner : parent.target.val = site.node) (size : net.nodes.val.length = site.count)
    (route : RoutedPlan net site f) (made : pfcFrame net f parent seq = some r) :
    MatchesDelivery parent.key.time_ns.val seq.val (r, pfcPacket f r.event.payload)
      (deliver (request f) (site.lane f.header.controlled_link.val)
        site.node site.count parent.key.time_ns.val seq.val) := by
  obtain ⟨c, at', target, delay⟩ := route
  unfold pfcFrame sentOver at made
  rw [at'] at made
  obtain ⟨_, channel, made⟩ := Option.bind_eq_some_iff.mp made
  cases channel
  obtain ⟨count, counted, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨id, issue, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨due, add, made⟩ := Option.bind_eq_some_iff.mp made
  obtain rfl := Option.some.inj made
  have payload := EventProof.from_node_sequence_refines parent.target count seq
  dsimp only at payload
  split at payload
  · obtain ⟨p, issued, value⟩ := payload
    simp only [issued, result_ok, Option.join_some, Option.some.injEq] at issue
    subst p
    rw [owner, HostArm.nodes_total counted, size] at value
    have checked := U64.checked_add_bv_spec parent.key.time_ns c.min_delay_ns
    rw [add] at checked
    have time := checked.2.1.trans (congrArg (parent.key.time_ns.val + ·) delay)
    simp only [MatchesDelivery, Recorded.wire, wire, key, arrivalOf, owner, target, value, time,
      pfcPacket, packetView, deliver, request, PfcControl.Frame.event]
    repeat' constructor
  · simp [payload] at issue

/-- The handler can retain just the success of frame construction.
    This also covers a call with no selected plan. -/
theorem confirmed_send {net : image.SimulationImage} {parent : event.Event} {seq : U64}
    {plan : Option scalar.PfcFramePlan} {queues : Queues}
    {st : AdaptivePfcSpec.State} {site : AdaptivePfcSpec.Site} {port : RailSpec.Node} {u : Update}
    (owner : parent.target.val = site.node) (size : net.nodes.val.length = site.count)
    (cursor : seq.val = st.cursor)
    (distinct : site.ports.Nodup) (present : port ∈ site.ports)
    (edge : plan.map request = u.record.bind Record.request)
    (after : ∀ f ∈ plan, AfterCrossing st site port queues f)
    (lane : ∀ f ∈ plan, RoutedPlan net site f)
    (sent : (frameOf net (publishPlan queues plan) parent seq).isSome = (publishPlan queues plan).isSome) :
    Option.Rel (MatchesDelivery parent.key.time_ns.val st.cursor)
      (frameOf net (publishPlan queues plan) parent seq) (st.send site port parent.key.time_ns.val u) := by
  rw [← send_eq distinct present edge after, ← cursor]
  generalize selected : publishPlan queues plan = eff at sent ⊢
  cases eff with
  | none => exact .none
  | some f =>
    have mem : f ∈ plan := by
      cases plan with
      | none => cases selected
      | some p =>
        simp only [publishPlan, Option.bind_some] at selected
        split at selected
        · cases selected
        · exact selected
    simp only [frameOf, Option.bind_some, Option.map_some] at sent ⊢
    cases made : pfcFrame net f parent seq with
    | none => simp [made] at sent
    | some r => exact .some (matches_sent owner size (lane f mem) made)

/-- A successful call of the shipped publisher emits exactly `State.send`.
    The result identifies both the optional control event and the packet
    stored for it. `Published` also fixes the order of the remaining children,
    the advanced cursor and the final state. -/
theorem published_send {x y : Rust} {slot : Usize} {parent : event.Event}
    {plan : Option scalar.PfcFramePlan} {suffix : scalar.pfc.egress.Suffix}
    {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    {st : AdaptivePfcSpec.State} {site : AdaptivePfcSpec.Site} {port : RailSpec.Node} {u : Update}
    (read : x.switch_states.val[slot.val]? = some s)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (owner : parent.target.val = site.node) (size : x.image.nodes.val.length = site.count)
    (cursor : s.next_origin_seq.val = st.cursor)
    (distinct : site.ports.Nodup) (present : port ∈ site.ports)
    (edge : plan.map request = u.record.bind Record.request)
    (after : ∀ f ∈ plan, AfterCrossing st site port s.queues.val f)
    (lane : ∀ f ∈ plan, RoutedPlan x.image site f)
    (run : scalar.switch.TransitionState.publish_switch_children x slot parent plan suffix before =
      ok (.Ok (), y, out)) :
    let frame := frameOf x.image (publishPlan s.queues.val plan) parent s.next_origin_seq
    Published x y slot.val parent suffix before out s frame ∧
      Option.Rel (MatchesDelivery parent.key.time_ns.val st.cursor) frame
        (st.send site port parent.key.time_ns.val u) := by
  obtain ⟨effect, sent⟩ := published_selected read store run
  refine ⟨effect, ?_⟩
  exact confirmed_send owner size cursor distinct present edge after lane sent

end DispatchProof.SwitchReady
