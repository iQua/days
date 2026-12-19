import Proof.Pfc.SwitchEmit

/-! The emitted vector contains the representable prefix in production
order. Resolving a bad destination cannot retract the completion. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open EventProof (wire Children)
open SwitchRole

variable {e : Event} {seq next : U64} {before after : Children}
  {op : pfc.egress.Suffix} {s : Suffix} {status : Status}

theorem SuffixView.success (view : SuffixView e seq next before after (.Ok ()) s) :
    Appended before after (s.events (wire e false) seq.val) ∧
    next.val = seq.val + (s.events (wire e false) seq.val).length := by
  obtain ⟨append, cursor, result⟩ := view
  split at result
  · rename_i fits
    have room : (s.events (wire e false) seq.val).length ≤ maxWord - seq.val := by omega
    simp only [issued, List.take_of_length_le room] at append cursor
    exact ⟨append, cursor⟩
  contradiction

private theorem wake (e : Event) (seq : U64) (before : Children) (id : Option PayloadId)
    (phase : e.key.phase.val < DaysExecutor.eventPhase .txReady)
    (space : before.val.length < Usize.max) :
    ∃ status next after, pfc.egress.Suffix.emit (.Wake id) e seq before =
        ok (status, next, after) ∧
      SuffixView e seq next before after status (.wake (id.map UScalar.val)) := by
  have bound : seq.val ≤ maxWord := U64.le_max _
  cases id with
  | none =>
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
    · simpa [issued, Suffix.events] using Appended.none before
    · simp [issued, Suffix.events]
    · simp [Suffix.events, bound]
  | some id =>
    have send := issue_one e seq before ⟨e.target, .TxReady, id, e.key.time_ns⟩ space
      (.inr ⟨rfl, phase⟩)
    split at send
    · rename_i full
      refine ⟨_, _, _, send, ?_, ?_, ?_⟩
      · simpa [issued, full] using Appended.none before
      · simp [issued, full]
      · simp [Suffix.events, full]
    · rename_i free
      obtain ⟨next, after, child, step, size, push, event⟩ := send
      have room : seq.val + 1 ≤ maxWord := by omega
      have fits : 1 ≤ maxWord - seq.val := by omega
      refine ⟨_, _, _, step, ?_, ?_, ?_⟩
      · rw [issued, List.take_of_length_le (by simpa [Suffix.events] using fits)]
        exact Appended.cons push event (Appended.none _)
      · simp [issued, Suffix.events, size, fits]
      · simp [Suffix.events, room]

private theorem pair (e : Event) (seq : U64) (before : Children)
    (id : PayloadId) (tx arrival : U64) (target : NodeId)
    (first : e.key.time_ns.val < tx.val) (second : e.key.time_ns.val < arrival.val)
    (space : before.val.length + 2 ≤ Usize.max) :
    ∃ status next after, pfc.egress.Suffix.emit (.Service id tx arrival (.Ok target)) e seq before =
        ok (status, next, after) ∧
      SuffixView e seq next before after status (.serve id.val tx.val arrival.val target.val) := by
  have send := issue_one e seq before ⟨e.target, .TxComplete, id, tx⟩ (by omega) (.inl first)
  have bound : seq.val ≤ maxWord := U64.le_max _
  simp only [pfc.egress.Suffix.emit]
  split at send
  · rename_i full
    simp only [send, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
    · simpa [issued, full] using Appended.none before
    · simp [issued, full]
    · simp [Suffix.events, full]
  obtain ⟨mid, out, child, done, inc, push, complete⟩ := send
  have more : out.val.length < Usize.max := by rw [push, List.length_append]; simp; omega
  have transmit := issue_one e mid out ⟨target, .RemoteArrival, id, arrival⟩ more (.inl second)
  simp only [done, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  split at transmit
  · rename_i full
    have one : maxWord - seq.val = 1 := by omega
    refine ⟨_, _, _, transmit, ?_, ?_, ?_⟩
    · rw [issued, one]
      exact Appended.cons push complete (Appended.none _)
    · simpa [issued, one, Suffix.events] using inc
    · rw [ite_eq_right (by simp [Suffix.events]; omega)]
  rename_i free
  have upper : mid.val ≤ maxWord := U64.le_max _
  obtain ⟨last, final, packet, sent, _, append, remote⟩ := transmit
  have room : seq.val + 2 ≤ maxWord := by omega
  have fits : 2 ≤ maxWord - seq.val := by omega
  have spent := Storage.service_cost done sent
  refine ⟨_, _, _, sent, ?_, ?_, ?_⟩
  · rw [issued, List.take_of_length_le (by simpa [Suffix.events] using fits)]
    rw [inc] at remote
    exact Appended.cons push complete (Appended.cons append remote (Appended.none _))
  · simpa [issued, Suffix.events, min_eq_right fits] using spent
  · simp [Suffix.events, room]

theorem suffix_refines (plan : Plans e op s) (seq : U64) (before : Children)
    (space : before.val.length + 2 ≤ Usize.max) :
    ∃ status next after, op.emit e seq before = ok (status, next, after) ∧
      SuffixView e seq next before after status s := by
  cases plan with
  | wake id phase => exact wake e seq before id phase (by omega)
  | service id tx arrival target first second =>
    exact pair e seq before id tx arrival target first second space

/-- A failed ordinary route lookup is consumed after the completion
write. If that write itself fails, its error takes precedence. -/
theorem destination_error (e : Event) (seq : U64) (before : Children)
    (id : PayloadId) (tx arrival : U64) (err : ExecutionError)
    (first : e.key.time_ns.val < tx.val) (space : before.val.length < Usize.max) :
    let send := pfc.egress.Suffix.emit (.Service id tx arrival (.Err err)) e seq before
    if seq.val = maxWord then
      send = ok (.Err (.OriginSequenceOverflow e.target), seq, before)
    else ∃ next after, send = ok (.Err err, next, after) ∧ next.val = seq.val + 1 ∧
      ∀ dst, Appended before after
        (((Suffix.serve id.val tx.val arrival.val dst).events (wire e false) seq.val).take 1) := by
  have issuedTx := issue_one e seq before ⟨e.target, .TxComplete, id, tx⟩ space (.inl first)
  simp only [pfc.egress.Suffix.emit]
  split at issuedTx
  · rename_i full
    simp only [full, ↓reduceIte, issuedTx, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  rename_i room
  obtain ⟨next, after, child, run, inc, push, done⟩ := issuedTx
  simp only [room, ↓reduceIte, run, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]
  exact ⟨next, after, rfl, inc, fun _ => Appended.cons push done (Appended.none _)⟩

end PfcControl.Switch
