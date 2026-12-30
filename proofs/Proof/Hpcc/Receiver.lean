import Proof.Hpcc.State
import Proof.Roce.Stream

/-!
# The shipped HPCC receiver accepts data in any order

HPCC in Days uses the go-back-N receiver of a RoCE queue pair. The simulator of the authors has a
go-back-N receiver too, but it sends nothing for a duplicate.
`onData` of `LeanGuard.Days.Roce` specifies it. `receive_spec` covers every arrival: data in order,
a duplicate, a gap, and a gap whose NACK is suppressed. `Proof.Hpcc.Host` covers only data in order.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open LeanGuard.Days.Roce RoceProof
open CardProof (ran same)

/-- The reply to a data packet. It names the next byte that the receiver expects. The host adds the
telemetry of the data packet to it. -/
def dataReply (packet : image.PacketDescriptor) (header : hpcc.HpccDataHeader) (id : event.PayloadId)
    (expected size : U64) (nack : Bool) : image.PacketDescriptor :=
  let ack : image.RoceAckHeader :=
    { acknowledgment := expected
      echoed_sent_time_ns := header.sent_time_ns
      acknowledged_bytes := header.payload_bytes
      ce_echo := packet.ecn_marked }
  { packet with id := id, size_bytes := size, ecn_marked := false,
                kind := if nack then .HpccNack ack else .HpccAck ack }

theorem data_ce {packet : image.PacketDescriptor} {header} (data : packet.kind = .HpccData header) :
    (do
      let ec ← image.PacketDescriptor.ecn_codepoint packet
      image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq ec image.EcnCodepoint.Ce) =
      ok packet.ecn_marked := by
  cases ce : packet.ecn_marked <;>
    simp [image.PacketDescriptor.ecn_codepoint, data, image.PacketKind.travels_forward, image.PacketKind.is_data, ce,
      image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant]

theorem is_nack (a : roce.RoceReceiverAction) :
    roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq a roce.RoceReceiverAction.Nack =
      ok (decide (action a = .nack)) := by
  cases a <;> simp [roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq, action,
    roce.RoceReceiverAction.read_discriminant]

/-- **Every data packet that the receiver accepts.** -/
theorem receive_spec {node count r packet header now received next sourced idle pending}
    {step r' received' next' sourced' pending'} (data : packet.kind = .HpccData header)
    (valid : validReceiverState (receiverConfig r) (receiverState r))
    (run : scalar.hpcc.receive_data node count r packet header now received next sourced idle pending =
      ok (.Ok step, r', received', next', sourced', pending')) :
    let out := onData (receiverConfig r) (receiverState r) now.val
      ⟨header.psn.val, header.payload_bytes.val, packet.ecn_marked⟩
    0 < header.payload_bytes.val ∧ header.psn.val + header.payload_bytes.val ≤ r.total_bytes.val ∧
    receiverState r' = out.state ∧ receiverConfig r' = receiverConfig r ∧ r'.flow = r.flow ∧
    validReceiverState (receiverConfig r') (receiverState r') ∧
    step.advance.val = out.state.expectedPsn - r.expected_psn.val ∧ received'.val = received.val + 1 ∧
    if out.action.sendsFeedback then
      ∃ id, scalar.hpcc.allocate node count next sourced = ok (.Ok id, next', sourced') ∧
        step.feedback = some (dataReply packet header id r'.expected_psn r.ack_size_bytes (out.action = .nack)) ∧
        step.ready = (idle && !pending) ∧ pending' = (pending || idle)
    else step.feedback = none ∧ step.ready = false ∧ next' = next ∧ sourced' = sourced ∧ pending' = pending := by
  intro out
  unfold scalar.hpcc.receive_data at run
  obtain ⟨bytes, wide, run⟩ := ran run
  have bytesv : bytes.val = header.payload_bytes.val := by
    rw [← same wide]; exact core.convert.num.FromU64U32.from_val_eq _
  split at run
  · cases same run
  rename_i zero
  split at run
  · cases same run
  have pos : 0 < header.payload_bytes.val := by
    rw [← bytesv]; exact Nat.pos_of_ne_zero fun e => zero (UScalar.eq_of_val_eq e)
  obtain ⟨o, add, run⟩ := ran run
  obtain ⟨b, beyond, run⟩ := ran run
  split at run
  · cases same run
  rename_i over
  have inside : header.psn.val + bytes.val ≤ r.total_bytes.val := by
    cases o with
    | none => exact absurd (same (beyond.symm.trans rfl)) (by simpa using over)
    | some last =>
      have lastv := CardProof.checked_add_spec (same add)
      have : b = decide (last > r.total_bytes) := same (beyond.symm.trans rfl)
      rw [this, decide_eq_true_eq] at over
      have := mt (UScalar.lt_equiv _ _).mpr over
      omega
  obtain ⟨⟨a, t⟩, got, run⟩ := ran run
  have fit := fits_of_valid r header.psn bytes valid inside
  obtain ⟨a', t', send, got', sends, flow, config, is⟩ := receive_refines r header.psn bytes now packet.ecn_marked fit
  cases same (got.symm.trans got')
  have is : response t a send packet.ecn_marked = out := by rw [is, bytesv]
  have keep := on_data_preserves (receiverConfig r) (receiverState r) now.val
    ⟨header.psn.val, header.payload_bytes.val, packet.ecn_marked⟩ valid (by rw [← bytesv]; exact inside) (U64.le_max _)
  have state : receiverState t = out.state := by rw [← is]; rfl
  have act : action a = out.action := by rw [← is]; rfl
  have size : t.ack_size_bytes = r.ack_size_bytes :=
    UScalar.eq_of_val_eq (congrArg ReceiverConfig.ackSizeBytes config)
  have sendv : send = out.action.sendsFeedback := by
    rw [← act]; exact same (sends.symm.trans (sends_feedback_refines a))
  obtain ⟨advance, sub, run⟩ := ran run
  have advancev : advance.val = out.state.expectedPsn - r.expected_psn.val := by
    rw [← state]
    exact (CardProof.less sub).2
  sum run as n nv
  obtain ⟨b1, sends', run⟩ := ran run
  have b1v : b1 = out.action.sendsFeedback := (same (sends'.symm.trans sends)).trans sendv
  have rest : receiverState t = out.state ∧ receiverConfig t = receiverConfig r ∧ t.flow = r.flow ∧
      validReceiverState (receiverConfig t) (receiverState t) ∧
      advance.val = out.state.expectedPsn - r.expected_psn.val ∧ n.val = received.val + 1 :=
    ⟨state, config, flow, by rw [config, state]; exact keep, advancev, nv⟩
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    rw [← b1v]
    exact ⟨pos, by rw [← bytesv]; exact inside, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
      rest.2.2.2.2.2, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨r1, n1, s1⟩, alloc, run⟩ := ran run
    pass run as id
    obtain ⟨ready, readyv, run⟩ := ran run
    obtain ⟨pend, pendv, run⟩ := ran run
    have ce := data_ce data
    obtain ⟨ec, code, run⟩ := ran run
    rw [code, bind_ok] at ce
    rw [ce, bind_ok, is_nack, bind_ok, act] at run
    have readyv : ready = (idle && !pending) := by
      cases idle <;> simp at readyv ⊢ <;> simp [readyv]
    have pendv : pend = (pending || idle) := by
      rw [readyv] at pendv
      cases idle <;> cases pending <;> simp at pendv ⊢ <;> exact pendv
    rw [← b1v]
    have nack : decide (out.action = .nack) = true ∨ decide (out.action = .nack) = false := by
      cases decide (out.action = .nack) <;> simp
    rcases nack with nack | nack <;> rw [nack] at run <;> simp only [ite_true, Bool.false_eq_true, ite_false] at run <;>
      cases same run <;>
      exact ⟨pos, by rw [← bytesv]; exact inside, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
        rest.2.2.2.2.2, id, alloc, by rw [nack, size]; rfl, readyv, pendv⟩

private theorem admitted_from {rows : Slice image.RoceReceiverState} : ∀ (n : Nat) (i : Usize), rows.val.length - i.val = n →
    validate.hpcc.wrong_receiver_loop rows i = ok none → ∀ j (h : j < rows.val.length), i.val ≤ j →
      validReceiverState (receiverConfig rows.val[j]) (receiverState rows.val[j]) = true := by
  intro n
  induction n with
  | zero => intro i size _ j h le; omega
  | succ n ih =>
    intro i size run j h le
    have inside : i.val < rows.val.length := by omega
    rw [validate.hpcc.wrong_receiver_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, inside, ite_true] at run
    obtain ⟨row, at', run⟩ := ran run
    obtain rfl : rows.val[i.val] = row := by
      obtain ⟨r, get, is⟩ := Protocols.success (Slice.index_usize_spec rows i inside)
      exact is.symm.trans (same (get.symm.trans at'))
    obtain ⟨nacked, last, run⟩ := ran run
    obtain ⟨front, run⟩ := rejectS.mp run
    obtain ⟨count, run⟩ := rejectS.mp run
    obtain ⟨mark, run⟩ := rejectS.mp run
    obtain ⟨k, next, run⟩ := ran run
    have next : k.val = i.val + 1 := by
      obtain ⟨r, add, is⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [← same (add.symm.trans next)]; simpa using is
    by_cases here : j = i.val
    · subst here
      simp only [ge_iff_le, UScalar.le_equiv, not_lt, not_le] at front count mark
      simp only [validReceiverState, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨front, count⟩, ?_⟩
      cases is : rows.val[i.val].last_nack with
      | none => simp [receiverState, is]
      | some m =>
        rw [is] at last
        cases same last
        simp only [receiverState, is, Option.map_some, Option.all_some, mark, decide_true, Bool.true_and, decide_eq_true_eq]
        exact U64.le_max _
    · exact ih k (by omega) run j h (by omega)

/-- **The start states of the receivers.** `validate_hpcc_state` refuses a host for which `wrong_receiver` finds a receiver. -/
theorem receivers_admitted {rows : Slice image.RoceReceiverState} (run : validate.hpcc.wrong_receiver rows = ok none) :
    ∀ r ∈ rows.val, validReceiverState (receiverConfig r) (receiverState r) = true := by
  intro r mem
  obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp mem
  exact admitted_from _ 0#usize rfl run j h (Nat.zero_le _)

end HpccProof
