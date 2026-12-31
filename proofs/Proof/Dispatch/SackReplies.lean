import Proof.Dispatch.TcpAckArrival

/-! # The step of an acknowledgment at a SACK sender

`sackAckReplies` is what an ACK does to the host of a sender with a SACK row: one call of the shipped `sack::step`, the stages that count the
end of the flow, and the stages that start then. A plain ACK and an ACK with SACK blocks take the same step. A sender with a row of BBR calls
`bbr::step` instead (`AckHeard`), which can also set the time of the next departure. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- The host with one reply at most in flight: the one of the packet `id`. -/
def withReply (h : image.HostState) (id : event.PayloadId) (r : Option image.SackReply) : image.HostState :=
  { h with tcp_receivers := match h.tcp_receivers with
      | .Plain rows => .Plain rows
      | .WithSack table => .WithSack { table with live := ⟨(r.map (id, ·)).toList⟩ } }

/-- The acknowledgment that ended the flow, as the stages read it. -/
def endedBy (step : scalar.sack.Step) : Option (U64 × U64 × U64) :=
  step.completed.map fun h => (h.acknowledgment, h.echoed_sent_time_ns, h.acknowledged_bytes)

/-- The same for a sender with BBR. -/
def bbrEnded (step : scalar.host.bbr.Step) : Option (U64 × U64 × U64) :=
  step.completed.map fun h => (h.acknowledgment, h.echoed_sent_time_ns, h.acknowledged_bytes)

/-- **The shipped step for an acknowledgment.** `o` says whether the sender has BBR. `events` are the events of the step beside those of its
    timer and of the transmitter. -/
inductive AckHeard (o : Scores) (src : scalar.tcp.Source) (h : image.HostState) (position : Usize) (p : image.PacketDescriptor) (next : image.HostState) :
    scalar.TcpSendPlan → Option scalar.SupersededTimer → Option (U64 × U64 × U64) → List scalar.ChildEmission → Prop
  | plain {step : scalar.sack.Step} (free : ¬ WithBbr o p.flow) (run : scalar.sack.step src h position (.Feedback p) = ok (.Ok step, next)) :
      AckHeard o src h position p next step.plan step.superseded (endedBy step) []
  | paced {step : scalar.host.bbr.Step} (on : WithBbr o p.flow) (run : scalar.host.bbr.step src h position (.Feedback p) = ok (.Ok step, next)) :
      AckHeard o src h position p next step.plan step.superseded (bbrEnded step) step.departure.toList

theorem AckHeard.once {o : Scores} {src : scalar.tcp.Source} {h : image.HostState} {position : Usize} {p : image.PacketDescriptor}
    {next next' : image.HostState} {plan plan' : scalar.TcpSendPlan} {superseded superseded' : Option scalar.SupersededTimer}
    {ended ended' : Option (U64 × U64 × U64)} {events events' : List scalar.ChildEmission}
    (one : AckHeard o src h position p next plan superseded ended events) (two : AckHeard o src h position p next' plan' superseded' ended' events') :
    next = next' ∧ plan = plan' ∧ superseded = superseded' ∧ ended = ended' ∧ events = events' := by
  cases one with
  | plain free run =>
    cases two with
    | plain _ run' =>
      obtain ⟨eq, rfl⟩ := Prod.mk.inj (same (run.symm.trans run'))
      cases eq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | paced on _ => exact absurd on free
  | paced on run =>
    cases two with
    | plain free _ => exact absurd on free
    | paced _ run' =>
      obtain ⟨eq, rfl⟩ := Prod.mk.inj (same (run.symm.trans run'))
      cases eq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **What an acknowledgment does to the host of its SACK sender.** `carried` gives the SACK blocks of the packet, which a table beside the
    packet has. `next` is the host after the step. The segments join the queue and wake an idle transmitter. If the flow ended, the
    stages count it (`PairStep`), and those that are ready start after the segments. -/
def sackAckReplies (sent : Sent) (carried : Carried) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    ∃ (packet : RustTime.image.PacketDescriptor) (i : stage_index.HostStageSlot) (position : Usize) (nodes : U64) (sends : scalar.TcpSendPlan)
      (superseded : Option scalar.SupersededTimer) (ended : Option (U64 × U64 × U64)) (events : List scalar.ChildEmission)
      (next : RustTime.image.HostState) (ready : Option event.PayloadId) (first : Plan Kept) (b : Board) (ms : List Begun) (c : Board),
      Brings sent a packet ∧ sackRole packet.kind = some true ∧ sacked st.tcp_receivers packet.flow true = true ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      nodes.val = input.privateState.rest.net.nodes.val.length ∧
      AckHeard (scores st.tcp_receivers) { node := a.target, nodes := nodes, flow := packet.flow, now := a.key.time_ns }
        (withReply st packet.id (carried a.payload.val a.target.val).2) position packet next sends superseded ended events ∧
      ready.map (·.val) = TcpTimeout.wakes input.committedService input.privateState.wake
        (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) sends.packets.val).1 ∧
      first = { advances input a { st with
        generators := next.generators, next_payload_seq := next.next_payload_seq, sourced_packets := next.sourced_packets
        tcp_receivers := withoutOptions next.tcp_receivers } ⟨input.privateState.rest.segments⟩ sends.packets.val sends.timer ready with
          ops := TcpSend.issues a sends.timer ready ++ events } ∧
      PairStep input.privateState.rest.net packet ended
        ⟨next.generators, st.stages, next.next_payload_seq, i.index, noCauses, portIn input, st.roce_selective⟩ b ∧
      Ensues input.privateState.rest.net a.target a.key.time_ns
        { boardAfter input first i b.causes with stages := b.stages, index := b.index } ms c ∧
      plan = withStarts first i c ms ∧ timer = superseded.map fun t => ⟨.tcp t.payload.val, t.deadline_ns.val⟩

/-- **The state and the event fix the step of an acknowledgment at a SACK sender.** -/
theorem sack_ack_once {sent : Sent} {carried : Carried} {k input a plan plan' timer timer'}
    (one : sackAckReplies sent carried k input a plan timer) (two : sackAckReplies sent carried k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨p, i, position, nodes, _, _, _, _, next, ready, first, b, ms, c, came, _, _, index, finds, many, steps, wakes, rfl, ends, starts, rfl, rfl⟩ := one
    obtain ⟨p', i', position', nodes', _, _, _, _, next', ready', first', b', ms', c', came', _, _, index', finds', many', steps', wakes', rfl, ends',
      starts', rfl, rfl⟩ := two
    obtain rfl := came.once came'
    obtain rfl := Option.some.inj (index.symm.trans index')
    obtain rfl : position = position' := by simpa using finds.symm.trans finds'
    obtain rfl : nodes = nodes' := UScalar.eq_of_val_eq (many.trans many'.symm)
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := steps.once steps'
    obtain rfl := Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) (wakes.trans wakes'.symm)
    obtain rfl := ends.once ends'
    obtain ⟨rfl, rfl⟩ := starts.once starts'
    exact ⟨rfl, rfl⟩

/-- **The bytes of a TCP flow are not 0.** The validator checks it (`tcp::positive_sizes`). -/
def Positive (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ t, g.kind = .Tcp t → 0 < t.total_bytes.val

/-- The packet is an acknowledgment, and its sender at this host has a SACK row. -/
def SackAck (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ sackRole e.descriptor.kind = some true ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    sacked s.tcp_receivers e.descriptor.flow true = true

end DispatchProof.HostArm
