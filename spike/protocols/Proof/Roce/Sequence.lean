import Proof.Roce.ReceiverRow

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

private abbrev History := Std.HashMap Nat ReceiverRow

private def continuous (last : History) (row : ReceiverRow) : Prop :=
  match last[row.flowId]? with
  | none => row.before = initialReceiver
  | some prior => prior.nodeId = row.nodeId ∧ prior.config = row.config ∧ prior.after = row.before

def payloadOrdered (issued : Std.HashMap Nat Nat) (row : ReceiverRow) : Prop :=
  match row.feedbackPayload, issued[row.nodeId]? with
  | some next, some prev => prev < next
  | _, _ => True

def advancePayload (issued : Std.HashMap Nat Nat) (row : ReceiverRow) : Std.HashMap Nat Nat :=
  match row.feedbackPayload with
  | some next => issued.insert row.nodeId next
  | none => issued

private def checked (last : History) (issued : Std.HashMap Nat Nat) : List ReceiverRow → Prop
  | [] => True
  | row :: rows =>
    continuous last row ∧ checkReceiverRow row = .ok () ∧ payloadOrdered issued row ∧
    checked (last.insert row.flowId row) (advancePayload issued row) rows

private theorem bind_unit_iff {α : Type} (e : Except String Unit)
    (f : Unit → Except String α) (out : α) :
    (e >>= f) = .ok out ↔ e = .ok () ∧ f () = .ok out := by
  cases e <;> simp [Bind.bind, Except.bind]

private theorem keys_iff (rows : List ReceiverRow) :
    checkKeyOrder (·.key) (·.srcLine) rows = .ok () ↔
      rows.IsChain (fun a b => a.key < b.key) := by
  induction rows with
  | nil => simp [checkKeyOrder]; rfl
  | cons first rest ih =>
    cases rest with
    | nil => simp [checkKeyOrder]; rfl
    | cons second tail =>
      rw [checkKeyOrder, require_iff, decide_eq_true_eq, List.isChain_cons_cons, ih]

private theorem sequence_iff (rows : List ReceiverRow) :
    checkReceiverSequence rows = .ok () ↔ checked ∅ ∅ rows := by
  simp only [checkReceiverSequence, Std.HashMap.get?_eq_getElem?]
  generalize (∅ : History) = last
  generalize (∅ : Std.HashMap Nat Nat) = issued
  induction rows generalizing last issued with
  | nil => simp [checked]; rfl
  | cons row rows ih =>
    rw [List.forIn_cons, checked]
    simp only [continuous, payloadOrdered, advancePayload]
    cases hl : last[row.flowId]? <;> cases hp : row.feedbackPayload <;>
      cases hi : issued[row.nodeId]? <;>
      simp only [bind_assoc, pure_bind, bind_unit_iff, require_last_iff, decide_eq_true_eq,
        ih, and_assoc, true_and]

/-- The two input widths guaranteed by the CSV parser but not checked by
    checkReceiverRow itself. All other word bounds follow from receiverInput. -/
def receiverWidths (row : ReceiverRow) : Prop :=
  row.flowId ≤ maxU64 ∧ row.key.timeNs ≤ maxU64

def describes (row : ReceiverRow) (view : ReceiverState) (s : RoceReceiverState) : Prop :=
  row.flowId = s.flow.val ∧ row.config = receiverConfig s ∧ view = receiverState s

/-- The row supplies an actual machine state and packet. The returned
    machine state is retained, in addition to checking the feedback columns. -/
def receiverStep (row : ReceiverRow) (s t : RoceReceiverState) : Prop :=
  receiverInput row ∧ describes row row.before s ∧
    ∃ x : Arrival, row.packet = x.packet ∧ row.key.timeNs = x.now.val ∧
      ∃ a send, receive s x.psn x.bytes x.now = ok (a, t) ∧
        a.sends_feedback = ok send ∧ row.feedbackPayload.isSome = send ∧
        receiverOutput row = response t a send x.ce

private theorem input_of_check (row : ReceiverRow) (h : checkReceiverRow row = .ok ()) :
    receiverInput row := by
  simp only [checkReceiverRow, require_iff, require_last_iff, decide_eq_true_eq] at h
  obtain ⟨cfg, state, _, phase, pos, width, bound, sent, _⟩ := h
  exact ⟨cfg, state, phase, pos, width, bound, sent⟩

private theorem word_exists (n : Nat) (h : n ≤ maxU64) : ∃ x : U64, n = x.val := by
  have fit : n < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    unfold maxU64 at h
    omega
  exact ⟨UScalar.ofNatCore n fit, (UScalar.ofNatCore_val_eq fit).symm⟩

private theorem initial_exists (row : ReceiverRow) (w : receiverWidths row)
    (h : receiverInput row) (initial : row.before = initialReceiver) :
    ∃ s, describes row row.before s := by
  have cfg := h.1
  simp only [validReceiverConfig, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at cfg
  obtain ⟨_, hb, _, ha, hn, _, hs⟩ := cfg
  obtain ⟨flow, vf⟩ := word_exists _ w.1
  obtain ⟨total, vt⟩ := word_exists _ hb
  obtain ⟨ack, va⟩ := word_exists _ ha
  obtain ⟨interval, vi⟩ := word_exists _ hn
  obtain ⟨size, vs⟩ := word_exists _ hs
  refine ⟨⟨flow, total, 0#u64, ack, 0#u64, size, interval, none, row.config.duplicateAck⟩,
    vf, ?_, ?_⟩
  · simp [receiverConfig, ← vt, ← va, ← vi, ← vs]
  · exact initial

theorem step_of_row_iff (row : ReceiverRow) (s : RoceReceiverState)
    (before : describes row row.before s) (ht : row.key.timeNs ≤ maxU64) :
    checkReceiverRow row = .ok () ↔ ∃ t, receiverStep row s t := by
  constructor
  · intro h
    have hi := input_of_check row h
    obtain ⟨_, _, _, _, _, bound, _⟩ := hi
    rw [before.2.1] at bound
    change row.packet.psn + row.packet.bytes ≤ s.total_bytes.val at bound
    have max : s.total_bytes.val ≤ maxU64 := U64.le_max _
    obtain ⟨psn, vp⟩ := word_exists row.packet.psn (by omega)
    obtain ⟨bytes, vb⟩ := word_exists row.packet.bytes (by omega)
    obtain ⟨time, vt⟩ := word_exists _ ht
    let x : Arrival := ⟨time, psn, bytes, row.packet.ce⟩
    have packet : row.packet = x.packet := by simp [x, Arrival.packet, ← vp, ← vb]
    obtain ⟨hinput, a, t, send, out⟩ :=
      (check_receiver_row_iff s x row before.2.1 before.2.2 packet vt).mp h
    exact ⟨t, hinput, before, x, packet, vt, a, send, out⟩
  · rintro ⟨t, hi, _, x, packet, time, a, send, out⟩
    exact (check_receiver_row_iff s x row before.2.1 before.2.2 packet time).mpr
      ⟨hi, a, t, send, out⟩

theorem step_after (row : ReceiverRow) (s t : RoceReceiverState)
    (h : receiverStep row s t) : describes row row.after t := by
  obtain ⟨⟨_, valid, _, _, _, bound, _⟩, ⟨flow, config, state⟩,
    x, packet, _, a, send, run, _, _, out⟩ := h
  rw [config, state] at valid
  rw [config, packet] at bound
  obtain ⟨_, u, _, hu, _, hflow, hcfg, _⟩ :=
    receive_refines s x.psn x.bytes x.now x.ce (fits_of_valid _ _ _ valid bound)
  rw [run] at hu
  simp at hu
  obtain ⟨_, rfl⟩ := hu
  exact ⟨by rw [flow, hflow], config.trans hcfg.symm, congrArg ReceiverResult.state out⟩

/-- The table carries the target node and the last returned Rust receiver
    for each flow. The feedback allocation sequence is shared by that node. -/
abbrev ReceiverTable := Std.HashMap Nat (Nat × RoceReceiverState)

def follows (previous : Option (Nat × RoceReceiverState)) (row : ReceiverRow)
    (s : RoceReceiverState) : Prop :=
  match previous with
  | none => receiverState s = initialReceiver
  | some (node, prior) => node = row.nodeId ∧ s = prior

def replayReceivers (live : ReceiverTable) (issued : Std.HashMap Nat Nat) :
    List ReceiverRow → Prop
  | [] => True
  | row :: rows =>
    payloadOrdered issued row ∧
      ∃ s t, follows live[row.flowId]? row s ∧ receiverStep row s t ∧
        replayReceivers (live.insert row.flowId (row.nodeId, t)) (advancePayload issued row) rows

private def mirrors (last : History) (live : ReceiverTable) : Prop :=
  ∀ key, match last[key]?, live[key]? with
    | none, none => True
    | some row, some (node, s) =>
      key = row.flowId ∧ node = row.nodeId ∧ describes row row.after s
    | _, _ => False

private theorem mirrors_insert (last : History) (live : ReceiverTable) (m : mirrors last live)
    (row : ReceiverRow) (s : RoceReceiverState) (h : describes row row.after s) :
    mirrors (last.insert row.flowId row) (live.insert row.flowId (row.nodeId, s)) := by
  intro key
  by_cases same : row.flowId = key
  · subst key
    simp [h]
  · simpa [Std.HashMap.getElem?_insert, same] using m key

private theorem continuity_iff (last : History) (live : ReceiverTable) (m : mirrors last live)
    (row : ReceiverRow) (w : receiverWidths row) (input : receiverInput row) :
    continuous last row ↔ ∃ s, follows live[row.flowId]? row s ∧ describes row row.before s := by
  have prev := m row.flowId
  unfold continuous follows
  cases l : last[row.flowId]? <;> cases v : live[row.flowId]? <;>
    simp only [l, v] at prev
  · constructor
    · intro init
      obtain ⟨s, hs⟩ := initial_exists row w input init
      exact ⟨s, hs.2.2.symm.trans init, hs⟩
    · rintro ⟨s, init, _, _, hb⟩
      exact hb.trans init
  · rename_i prior pair
    obtain ⟨node, s⟩ := pair
    obtain ⟨key, host, flow, config, after⟩ := prev
    constructor
    · rintro ⟨hn, hc, state⟩
      exact ⟨s, ⟨host.trans hn, rfl⟩, key.trans flow, hc.symm.trans config, state.symm.trans after⟩
    · rintro ⟨t, ⟨hn, rfl⟩, _, hc, state⟩
      exact ⟨host.symm.trans hn, config.trans hc.symm, after.trans state.symm⟩

private theorem checked_iff (last : History) (live : ReceiverTable) (m : mirrors last live)
    (issued : Std.HashMap Nat Nat) (rows : List ReceiverRow)
    (w : ∀ row ∈ rows, receiverWidths row) :
    checked last issued rows ↔ replayReceivers live issued rows := by
  induction rows generalizing last live issued with
  | nil => exact Iff.rfl
  | cons row rows ih =>
    obtain ⟨width, rest⟩ := List.forall_mem_cons.mp w
    rw [checked, replayReceivers]
    constructor
    · rintro ⟨cont, accepted, ordered, tail⟩
      obtain ⟨s, hs, before⟩ :=
        (continuity_iff last live m row width (input_of_check row accepted)).mp cont
      obtain ⟨t, step⟩ := (step_of_row_iff row s before width.2).mp accepted
      have next := mirrors_insert last live m row t (step_after row s t step)
      exact ⟨ordered, s, t, hs, step, (ih _ _ next _ rest).mp tail⟩
    · rintro ⟨ordered, s, t, hs, step, tail⟩
      have next := mirrors_insert last live m row t (step_after row s t step)
      exact ⟨(continuity_iff last live m row width step.1).mpr ⟨s, hs, step.2.1⟩,
        (step_of_row_iff row s step.2.1 width.2).mpr ⟨t, step⟩,
        ordered, (ih _ _ next _ rest).mpr tail⟩

theorem check_receiver_sequence_iff (rows : List ReceiverRow)
    (w : ∀ row ∈ rows, receiverWidths row) :
    checkReceiverSequence rows = .ok () ↔ replayReceivers ∅ ∅ rows := by
  rw [sequence_iff]
  exact checked_iff ∅ ∅ (by intro key; simp) ∅ rows w

/-- Interleaving between flows is arbitrary. Each receiver starts fresh
    and resumes from exactly the state returned by its last extracted call.
    LeanGuard additionally requires strict event order and strictly
    increasing feedback payload IDs at each target. -/
theorem check_receiver_rows_iff (rows : List ReceiverRow)
    (w : ∀ row ∈ rows, receiverWidths row) :
    checkReceiverRows rows = .ok () ↔
      rows.IsChain (fun a b => a.key < b.key) ∧ replayReceivers ∅ ∅ rows := by
  rw [checkReceiverRows, bind_unit_iff, keys_iff, check_receiver_sequence_iff rows w]

end RoceProof
