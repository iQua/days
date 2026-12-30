import Proof.Trim.Reply
import Proof.Selective.Lookup
import Proof.Pfc.ValidatedTable

/-! The selective receiver never passes a trimmed header to its ordinary
data handler. The borrowed receiver, its bitmap and all delivery counters
are unchanged. Only the reply itself can consume a payload number. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce_selective
open PfcControl.Validated (bound read)
open TrimProof

/-- Accounting and the transmitted descriptor for one targeted reply. -/
def Responded (state next : HostState) (node : event.NodeId) (count : U64)
    (pkt : PacketDescriptor) (h : RoceTrimmedHeader) (choice : Option Nat)
    (r : RoceSelectiveReceiverState) (n : TrimSpec.Nack)
    (reply : PacketDescriptor) (wake : Bool) : Prop :=
  ∃ nack, Says r.mtu_bytes.val nack n ∧ n.choice = choice ∧
    nack.echoed_sent_time_ns = h.sent_time_ns ∧
    nack.acknowledged_bytes.val = SelectiveSpec.sizeOfOrd r.mtu_bytes.val r.total_bytes.val n.target.targetOrd ∧
    reply = { pkt with id := reply.id, kind := .RoceSelectiveNack nack,
                       size_bytes := r.ack_size_bytes, ecn_marked := false } ∧
    scalar.selective.allocate node count state.next_payload_seq state.sourced_packets =
      ok (.Ok reply.id, next.next_payload_seq, next.sourced_packets) ∧
    wake = (state.in_service.isNone && !state.tx_ready_pending) ∧
    next = { state with
      next_payload_seq := next.next_payload_seq
      sourced_packets := next.sourced_packets
      tx_ready_pending := state.tx_ready_pending || wake }

theorem trimmed_reply_refines (state next : HostState) (node : event.NodeId) (count : U64)
    (pkt : PacketDescriptor) (h : RoceTrimmedHeader) (choice : Option Nat)
    (r : RoceSelectiveReceiverState) (small : r.mtu_bytes.val < 2 ^ 32)
    (counted : Option U64)
    (back : Option (RoceSelectiveReceiverState × Option U64) → Option HostSelectiveRoceState)
    (lookup : scalar.selective.find_receiver_mut state.roce_selective pkt.flow = ok (some (r, counted), back))
    (answer : Option (PacketDescriptor × Bool))
    (run : scalar.selective.trimmed_reply state node count pkt h = ok (.Ok answer, next)) :
    next.roce_selective = state.roce_selective ∧
    ∃ out, TrimSpec.onTrimmed r.mtu_bytes.val r.total_bytes.val r.reorder_packets.val
        (receiverState r) (arrivalOf h pkt.ecn_marked choice) = some out ∧
      out.state = receiverState r ∧ out.frontierAdvance = 0 ∧
      match out.reply, answer with
      | none, none => next = state
      | some n, some (reply, wake) => Responded state next node count pkt h choice r n reply wake
      | _, _ => False := by
  obtain ⟨rows, slot, held, -, -, place, read, -⟩ := find_receiver_spec lookup
  obtain ⟨a, call, spec⟩ := answer_refines r h pkt.ecn_marked choice small
  simp only [scalar.selective.trimmed_reply, held, deref_refines, place, read, bind_ok, uncurry, call] at run
  cases step : TrimSpec.onTrimmed r.mtu_bytes.val r.total_bytes.val r.reorder_packets.val
      (receiverState r) (arrivalOf h pkt.ecn_marked choice) with
  | none =>
    rw [step] at spec
    cases a <;> simp at run spec
  | some out =>
    have stable : out.state = receiverState r ∧ out.frontierAdvance = 0 := by
      unfold TrimSpec.onTrimmed at step
      split at step
      · cases step
      · cases step; exact ⟨rfl, rfl⟩
    rw [step] at spec
    cases a with
    | Invalid => simp at spec
    | Silent =>
      change out.reply = none at spec
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨rfl, out, rfl, stable.1, stable.2, by rw [spec]⟩
    | Nack nack =>
      obtain ⟨n, sent, named, path, echo, bytes⟩ := spec
      obtain ⟨⟨status, cursor, sourced⟩, alloc, run⟩ := bound run
      cases status with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok id =>
        cases idle : state.in_service <;> cases pending : state.tx_ready_pending <;>
          simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none, idle, pending] at run <;>
          obtain ⟨rfl, rfl⟩ := run <;>
          refine ⟨held.symm, out, rfl, stable.1, stable.2, ?_⟩ <;>
          rw [sent] <;>
          exact ⟨nack, named, path, echo, bytes, rfl, alloc, by simp [idle, pending], by simp [idle, pending, held]⟩

/-- The path decision is taken on the sender obtained from this flow,
before the selective feedback handler updates it. The source borrow is
returned unchanged. -/
theorem trim_blame_refines (t : scalar.TransitionState) (node : NodeDescriptor) (flow : event.FlowId)
    (i : Usize) (src : scalar.SourceView) (pair : RoceGenerator) (s : RoceSelectiveSenderState)
    (h : RoceSelectiveNackHeader) (n : TrimSpec.Nack)
    (back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → scalar.TransitionState)
    (source : t.flow_source_mut node flow = ok (.Ok (some (i, src)), back))
    (kind : src.generator.kind = .Roce pair) (sender : scalar.selective.find_sender src.selective flow = ok (some s))
    (told : Says pair.pacer.mtu_bytes.val h n) (mtu : pair.pacer.mtu_bytes.val ≠ 0)
    (words : 0 < s.acked.length ∧ s.acked.length ≤ 510) :
    ∃ b, scalar.host.TransitionState.trim_blame t node flow h = ok (.Ok b, back (.Ok (some (i, src)))) ∧
      TrimSpec.penalized (selectiveSenderState src.generator pair s) n = if b then n.choice else none := by
  obtain ⟨b, used, spec⟩ := blames_refines src.generator pair s h n told mtu words
  exact ⟨b, by simp [scalar.host.TransitionState.trim_blame, source, kind, sender, used,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch], spec⟩

end SelectiveProof
