import Proof.Dispatch.Completion

/-! # The record of an arrival, for every status

`record::arrival` observes the packet in full mode and counts it. In full mode it also writes the row
(`record::arrived`). A caller that knows its disposition only has to look at the row. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime

/-- **What `record::arrival` does before the row**: observations only. -/
theorem arrival_recorded {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {disposition : scalar.ArrivalDisposition}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.arrival sink x node packet key disposition = ok (status, y)) :
    ∃ w, Recorded x w ∧ (y = w ∨ ∃ st, scalar.record.arrived sink w node packet key disposition = ok (st, y)) := by
  unfold scalar.record.arrival at run
  obtain ⟨full, _, run⟩ := bound run
  split at run
  case' isTrue =>
    obtain ⟨⟨r, z⟩, first, run⟩ := bound run
    have head := observed first
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, head, .inl rfl⟩
    | Continue _ => ?_
  case' isFalse =>
    have head := Recorded.refl x
  all_goals
    dsimp only at run
    obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
    have lens : ∀ v, Recorded x (back v) := by
      intro v; cases same read; exact head.trans ⟨_, _, _, _, rfl⟩
    have rowed : ∀ {v} {r' : core.result.Result Unit scalar.ExecutionError} {w : Rust}
        (_ : scalar.record.arrived sink (back v) node packet key disposition = ok (r', w)) (_ : (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r'
          match cf with
          | .Continue _ => ok (.Ok (), w)
          | .Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame scalar.ExecutionError) residual
            ok (r2, w)) = ok (status, y)),
        ∃ w, Recorded x w ∧ (y = w ∨ ∃ st, scalar.record.arrived sink w node packet key disposition = ok (st, y)) := by
      intro v r' w last run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Continue _ => cases same run; exact ⟨_, lens _, .inr ⟨_, last⟩⟩
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, lens _, .inr ⟨_, last⟩⟩
    cases disposition
    case Trimmed =>
      dsimp only at run
      first
        | (cases same run; exact ⟨_, lens _, .inl rfl⟩)
        | (obtain ⟨⟨r', w⟩, last, run⟩ := bound run; exact rowed last run)
    all_goals
      obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, lens _, .inl rfl⟩
      | Continue _ =>
        dsimp only at run
        first
          | (cases same run; exact ⟨_, lens _, .inl rfl⟩)
          | (obtain ⟨⟨r', w⟩, last, run⟩ := bound run; exact rowed last run)

end DispatchProof.Completion
