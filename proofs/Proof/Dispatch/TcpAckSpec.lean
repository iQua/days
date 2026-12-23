import Proof.Dispatch.TcpAckStep
import Proof.Dispatch.TcpPrepared
import Proof.Dispatch.TcpRows

/-! # The step of a TCP acknowledgment is the one of the specification

`Credits.refines` says so for every acknowledgment, with a window of new data, with a fast
retransmission, or with neither. No premise is about overflow: a call that returned did not
overflow. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpSend (issues)

/-- **What the specification says of a TCP acknowledgment**, at the sender of its flow. `Heeded` contains the step
    of the sender (`ActionResult`): the window, the recovery, the round-trip time, the released timer and the request.
    If the step asks for segments, `BatchResult` says that the call sends exactly the retry and the new data of the
    specification, and `install` that it arms the timer of the specification. No other sender changes. -/
def AckSpec (brings : Raw → image.PacketDescriptor → Prop) (input : RoleState (family (Role Kept)) .host) (a : Raw)
    (packet : image.PacketDescriptor) (header : image.TcpAckHeader) (note : scalar.tcp.Feedback) (plan : Plan Kept)
    (timer : Option ArmedTimer) : Prop :=
  brings a packet ∧ packet.kind = .TcpAck header ∧
  ∃ (flow : image.FlowDescriptor) (position : Usize) (g g' : image.FlowGeneratorState) (s t : TcpProof.Host.Sender)
    (act : TcpProof.Host.Action) (n : U64),
    scalar.image_flow input.privateState.rest.net packet.flow = ok (.Ok flow) ∧
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧
    TcpCounts.Heeded a.target a.key packet.flow (heard flow.dctcp packet header) true g g' note s t act n ∧
    timer = freed note ∧
    ((note.request = none ∧ plan.join.fresh = [] ∧ plan.ops = [] ∧
        plan.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val g') ∨
      ∃ (r : scalar.tcp.Request) (choice : TcpProof.Host.Retry) (nodes emitted : U64) (u : TcpProof.Host.Sender)
        (tm : Option image.TcpTimerState) (ps : TcpProof.Host.Packets) (ready : Option event.PayloadId),
        let source : TcpProof.Host.Source := { node := a.target, nodes := nodes, flow := packet.flow, now := a.key.time_ns }
        note.request = some r ∧ choice.map (·.1) = r.retry ∧ nodes.val = input.privateState.rest.net.nodes.val.length ∧
        TcpProof.Host.BatchResult source t input.privateState.rest.state.next_payload_seq g.packets_emitted choice r.fill
          u plan.rest.state.next_payload_seq emitted ps ∧
        tm.map TcpProof.Host.clock = TcpProof.Host.install source u r.reserved ∧
        plan.join.fresh = ps.val.map (·.id.val) ∧ plan.ops = issues a tm ready ∧
        plan.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val
          (TcpProof.Host.planned g' (TcpProof.Host.armed u tm) emitted r.reserved))

/-- **The sender takes the acknowledgment as the specification says.** `able` is the validator's domain of a TCP
    sender, and `named` says that the index of the host finds the sender of the flow. -/
theorem Credits.refines {brings : Raw → image.PacketDescriptor → Prop} {input : RoleState (family (Role Kept)) .host}
    {a : Raw} {packet header i gs note} {plan : Plan Kept} {timer : Option ArmedTimer} (does : Credits brings input a packet header i gs note plan timer)
    (able : ∀ g ∈ input.privateState.rest.state.generators.val, ∀ s, g.kind = .Tcp s → TcpProof.Host.Valid s ∧
      g.bytes_emitted = s.next_sequence ∧ ∀ flow, scalar.image_flow input.privateState.rest.net g.flow = ok (.Ok flow) →
        TcpProof.mode s.control = flow.dctcp)
    (named : ∀ (i : stage_index.HostStageSlot) (position : Usize) (flow : event.FlowId) (g : image.FlowGeneratorState),
      input.privateState.rest.index = some i → stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) →
      input.privateState.rest.state.generators.val[position.val]? = some g → g.flow = flow) :
    AckSpec brings input a packet header note plan timer := by
  have reads : ∀ {packet header flow i position g g' note l},
      Hears brings input.privateState.rest a packet header flow i position g g' note l → ∃ s t act n,
        TcpCounts.Heeded a.target a.key packet.flow (heard flow.dctcp packet header) true g g' note s t act n ∧
        g.bytes_emitted = s.next_sequence := by
    intro packet header flow i position g g' note l H
    have here := H.step
    have ⟨s, kind⟩ : ∃ s, g.kind = .Tcp s := by
      unfold scalar.tcp.feedback at here
      cases kind : g.kind with
      | Tcp t => exact ⟨t, rfl⟩
      | _ => simp [kind] at here
    obtain ⟨valid, bytes, mode⟩ := able g (List.mem_of_getElem? H.sender) s kind
    obtain ⟨act, t, n, heeded⟩ := TcpCounts.heeded kind valid (mode flow (named i position packet.flow g H.index H.first H.sender ▸ H.route)) H.step
    exact ⟨s, t, act, n, heeded, bytes⟩
  cases does with
  | @rests flow i position g g' note l H silent =>
    obtain ⟨s, t, act, n, heeded, _⟩ := reads H
    refine ⟨H.brought, H.kind, flow, position, g, g', s, t, act, n, H.route, H.sender,
      named _ _ _ _ H.index H.first H.sender, heeded, rfl,
      .inl ⟨silent, rfl, rfl, ?_⟩⟩
    simp [advances]
  | @sends flow i position g g' note l r choice g2 cursor sourced plan nodes sent ready H asks chooses many
      prepares records wakes =>
    obtain ⟨s, t, act, n, heeded, bytes⟩ := reads H
    have kind' : g'.kind = .Tcp t := heeded.sender.1
    have asked : r.retry = act.retry := by
      have := heeded.told ▸ asks
      simp only [TcpProof.Host.report, TcpProof.Host.request] at this
      split at this
      · rw [← Option.some.inj this]
      · cases this
    have picks : choice.map (·.1) = r.retry := by
      cases again : r.retry with
      | none =>
        rw [again] at chooses
        have := same chooses
        simp only [core.result.Result.Ok.injEq] at this
        rw [← this]; rfl
      | some k =>
        rw [again] at chooses
        obtain ⟨_, rfl⟩ := TcpTimeout.chosen chooses
        rfl
    have gap : ∀ p ∈ choice, TcpProof.Host.Gap t p.1 := fun p mem => by
      refine TcpProof.Host.ack_gap heeded.step ?_
      rw [← asked, ← picks, show choice = some p from mem]; rfl
    have bytes' : g'.bytes_emitted = t.next_sequence := by
      rw [heeded.after, heeded.step.frame.next]; exact bytes
    have count : g'.packets_emitted = g.packets_emitted := by rw [heeded.after]; rfl
    obtain ⟨u, emitted, batch, clocks, rfl, _, _⟩ :=
      TcpPrepared.planned_spec kind' bytes' heeded.step.state gap prepares
    rw [count] at batch
    refine ⟨H.brought, H.kind, flow, position, g, g', s, t, act, n, H.route, H.sender,
      named _ _ _ _ H.index H.first H.sender, heeded, rfl,
      .inr ⟨r, choice, nodes, emitted, u, plan.timer, plan.packets, ready, asks, picks, many, batch, clocks, rfl, rfl, ?_⟩⟩
    simp [advances]

end DispatchProof.HostArm
