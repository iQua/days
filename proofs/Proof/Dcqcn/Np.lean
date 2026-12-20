import Proof.Dcqcn.HostSpec
import Proof.Source.Arith
import Proof.Dcqcn.Transitions

/-! The notification point at an unreliable DCQCN flow's target
(`scalar::dcqcn::notify`, `roce::notification_point_sends_cnp`): the CNP
decision of `DcqcnHostSpec.Np`, the host's counters, the CNP descriptor and
the transmitter claim. At most one payload identity per data arrival. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

/-- The notification point a receiver holds. -/
def np (r : DcqcnReceiverState) : DcqcnHostSpec.Np :=
  ⟨r.cnp_interval_ns.val, r.last_cnp_time_ns.map (·.val)⟩

/-- A natural deadline beyond the word limit cannot be reached by a machine timestamp. -/
theorem opened (last interval now : U64) :
    core.option.Option.is_none_or
      roce.notification_point_sends_cnp.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
      (some last) (interval, now) = ok (decide (last.val + interval.val ≤ now.val)) := by
  have h := U64.checked_add_bv_spec last interval
  simp only [core.option.Option.is_none_or,
    roce.notification_point_sends_cnp.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
    lift, bind_ok]
  cases e : U64.checked_add last interval with
  | none =>
    rw [e] at h
    simp only at h
    rw [U64.max_eq] at h
    have hn : ¬ last.val + interval.val ≤ now.val := by have := U64.le_max now; omega
    simp [core.option.Option.is_some_and, e, hn]
  | some w =>
    rw [e] at h
    simp only at h
    simp [core.option.Option.is_some_and, e,
      roce.notification_point_sends_cnp.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      UScalar.le_equiv, h.2.1]

/-- The decision and the receiver after it are the specification's. -/
theorem cnp_refines (r : DcqcnReceiverState) (now : U64) (ce : Bool) :
    ∃ r', roce.notification_point_sends_cnp r now ce = ok ((np r).sends now.val ce, r') ∧
      np r' = (np r).after now.val ce ∧ r'.flow = r.flow ∧ r'.cnp_size_bytes = r.cnp_size_bytes := by
  have hopen : core.option.Option.is_none_or
      roce.notification_point_sends_cnp.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool
      r.last_cnp_time_ns (r.cnp_interval_ns, now) =
      ok ((r.last_cnp_time_ns.map (·.val)).all (fun last => decide (last + r.cnp_interval_ns.val ≤ now.val))) := by
    cases hl : r.last_cnp_time_ns with
    | none => rfl
    | some last => rw [opened]; rfl
  simp only [roce.notification_point_sends_cnp, hopen, bind_ok]
  have hsends : (np r).sends now.val ce = (ce && (r.last_cnp_time_ns.map (·.val)).all
      (fun last => decide (last + r.cnp_interval_ns.val ≤ now.val))) := rfl
  rw [hsends]
  generalize (r.last_cnp_time_ns.map (·.val)).all
    (fun last => decide (last + r.cnp_interval_ns.val ≤ now.val)) = o at *
  cases ce <;> cases o
  · exact ⟨r, rfl, by simp [DcqcnHostSpec.Np.after, hsends], rfl, rfl⟩
  · exact ⟨r, rfl, by simp [DcqcnHostSpec.Np.after, hsends], rfl, rfl⟩
  · exact ⟨r, rfl, by simp [DcqcnHostSpec.Np.after, hsends], rfl, rfl⟩
  · refine ⟨{ r with last_cnp_time_ns := some now }, rfl, ?_, rfl, rfl⟩
    rw [DcqcnHostSpec.Np.after, hsends]
    simp [np]

theorem codepoint_eq (p : PacketDescriptor) (data : p.kind = .Data) :
    p.ecn_codepoint = ok (if p.ecn_marked then .Ce else .Ect0) := by
  cases h : p.ecn_marked <;> simp [PacketDescriptor.ecn_codepoint, data, PacketKind.is_data, h]

theorem ce_eq (b : Bool) :
    EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq (if b then .Ce else .Ect0) .Ce = ok b := by
  cases b <;> simp [EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq] <;> decide

/-- The step at a data arrival: the host receives the packet; a CNP the
specification sends takes the next payload identity, counts as sourced and
claims an idle transmitter, and carries the flow, the receiver's CNP size and
the trigger; otherwise nothing else changes. -/
def Notified (node : NodeId) (nc : U64) (now : ℕ) (packet : PacketDescriptor)
    (r : DcqcnReceiverState) (received seq sourced : U64) (busy : Option PayloadId) (pending : Bool)
    (out : Option (PacketDescriptor × Bool)) (r' : DcqcnReceiverState)
    (received' seq' sourced' : U64) (pending' : Bool) : Prop :=
  let sends := (np r).sends now packet.ecn_marked
  np r' = (np r).after now packet.ecn_marked ∧ r'.flow = r.flow ∧
    r'.cnp_size_bytes = r.cnp_size_bytes ∧
    (⟨received'.val, sourced'.val, seq'.val⟩ : DcqcnHostSpec.Counters) =
      DcqcnHostSpec.Counters.arrive ⟨received.val, sourced.val, seq.val⟩ sends ∧
    if sends then
      ∃ id : PayloadId, id.val = node.val + nc.val * seq.val ∧
        out = some (⟨id, packet.flow, r.cnp_size_bytes, false, .DcqcnCnp ⟨packet.id⟩⟩,
          SourceSpec.claims busy.isSome pending) ∧
        pending' = (pending || SourceSpec.claims busy.isSome pending)
    else out = none ∧ pending' = pending

theorem notify_refines (node : NodeId) (nc : U64) (parent : Event) (packet : PacketDescriptor)
    (r : DcqcnReceiverState) (received seq sourced : U64) (busy : Option PayloadId)
    (pending : Bool) (data : packet.kind = .Data) :
    ∃ res r' received' seq' sourced' pending',
      scalar.dcqcn.notify node nc parent packet r received seq sourced busy pending =
        ok (res, r', received', seq', sourced', pending') ∧
      match res with
      | .Ok out => Notified node nc parent.key.time_ns.val packet r received seq sourced busy
          pending out r' received' seq' sourced' pending'
      | .Err e => e = .CounterOverflow node ∨ e = .PayloadSequenceOverflow node := by
  obtain ⟨r1, hnp, hnpv, hflow, hsize⟩ := cnp_refines r parent.key.time_ns packet.ecn_marked
  have h1 := U64.checked_add_bv_spec received 1#u64
  rw [show (1#u64).val = 1 from rfl] at h1
  cases e1 : U64.checked_add received 1#u64 <;> rw [e1] at h1
  · refine ⟨.Err (.CounterOverflow node), r, received, seq, sourced, pending, ?_, Or.inl rfl⟩
    simp [scalar.dcqcn.notify, e1]
  rename_i rc
  obtain ⟨_, hrc, _⟩ := h1
  rcases hsb : (np r).sends parent.key.time_ns.val packet.ecn_marked with _ | _
  case false =>
    rw [hsb] at hnp
    refine ⟨.Ok none, r1, rc, seq, sourced, pending, ?_, ?_⟩
    · simp [scalar.dcqcn.notify, e1, codepoint_eq packet data, ce_eq, hnp]
    simp only [Notified, hnpv, hflow, hsize, hsb, Bool.false_eq_true, ite_false,
      DcqcnHostSpec.Counters.arrive, hrc, Nat.add_zero, and_self]
  rw [hsb] at hnp
  have halloc := EventProof.from_node_sequence_refines node nc seq
  dsimp only at halloc
  split at halloc
  case isFalse =>
    refine ⟨.Err (.PayloadSequenceOverflow node), r1, rc, seq, sourced, pending, ?_, Or.inr rfl⟩
    simp [scalar.dcqcn.notify, e1, codepoint_eq packet data, ce_eq, hnp, allocate_payload_id,
      halloc]
  obtain ⟨pid, hpid, hpv⟩ := halloc
  have hseq := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at hseq
  cases e4 : U64.checked_add seq 1#u64 <;> rw [e4] at hseq
  · refine ⟨.Err (.PayloadSequenceOverflow node), r1, rc, seq, sourced, pending, ?_, Or.inr rfl⟩
    simp [scalar.dcqcn.notify, e1, codepoint_eq packet data, ce_eq, hnp, allocate_payload_id,
      hpid, e4]
  rename_i seq'
  obtain ⟨_, hseq', _⟩ := hseq
  obtain ⟨ri, s', p', hinj, hinjv⟩ := SourceProof.inject_spec node sourced busy pending
  split at hinjv
  · obtain ⟨hsv, hr, hp'⟩ := hinjv
    subst hr
    refine ⟨.Ok (some (⟨pid, packet.flow, r1.cnp_size_bytes, false, .DcqcnCnp ⟨packet.id⟩⟩,
      SourceSpec.claims busy.isSome pending)), r1, rc, seq', s', p', ?_, ?_⟩
    · simp [scalar.dcqcn.notify, e1, codepoint_eq packet data, ce_eq, hnp, allocate_payload_id,
        hpid, e4, hinj]
    simp only [Notified, hnpv, hflow, hsize, hsb, ite_true, DcqcnHostSpec.Counters.arrive, hrc,
      hseq', hsv, true_and]
    exact ⟨pid, hpv, rfl, hp'⟩
  · obtain ⟨hr, -, -⟩ := hinjv
    subst hr
    refine ⟨.Err (.CounterOverflow node), r1, rc, seq', s', p', ?_, Or.inl rfl⟩
    simp [scalar.dcqcn.notify, e1, codepoint_eq packet data, ce_eq, hnp, allocate_payload_id,
      hpid, e4, hinj]

end DcqcnProof
