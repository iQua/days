import Proof.Pfc.Emission

namespace PfcControl.Switch

open Aeneas.Std RustTime.event EventProof

/-- The live switch emitter stamps a proposal with the receiving port as
origin. This equality includes cursor, key order and vector failures. -/
theorem emit_eq (parent proposal : Event) (seq : U64) (children : Children) :
    RustTime.scalar.switch.ChildEmission.emit
      ⟨proposal.target, proposal.kind, proposal.payload, proposal.key.time_ns⟩
      parent.target seq parent children = EventProof.emit parent proposal seq children := by
  unfold RustTime.scalar.switch.ChildEmission.emit EventProof.emit
  cases U64.checked_add seq 1#u64 <;>
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, stamped]

/-- A same-time ready event follows the control arrival by phase. With one
free child slot, only exhaustion of the origin cursor can prevent it. -/
theorem append_ready (parent : Event) (f : Frame) (id : PayloadId) (seq : U64)
    (children : Children) (frame : wire parent false = f.event)
    (space : children.val.length < Usize.max) :
    ∃ status next out,
      RustTime.scalar.switch.ChildEmission.emit ⟨parent.target, .TxReady, id, parent.key.time_ns⟩
        parent.target seq parent children = .ok (status, next, out) ∧
      if seq.val = U64.max then
        status = .Err (.OriginSequenceOverflow parent.target) ∧ next = seq ∧ out = children
      else
        status = .Ok () ∧ next.val = seq.val + 1 ∧
        ∃ e, out.val = children.val ++ [e] ∧ wire e false = child f seq.val (.ready id.val) := by
  let proposal := { parent with kind := .TxReady, payload := id }
  rw [emit_eq parent proposal seq children]
  by_cases full : seq.val = U64.max
  · exact ⟨_, _, _, overflow parent proposal seq children full, by simp [full]⟩
  have room : seq.val < U64.max := by
    rw [U64.max_eq] at full ⊢
    exact Nat.lt_of_le_of_ne (U64.le_max seq) full
  obtain ⟨next, phase, succ, _, hp, run⟩ := emit_exact parent proposal seq children room
  have arrival : parent.key.phase.val = DaysExecutor.eventPhase .remoteArrival :=
    congrArg (fun e => e.key.phase) frame
  have later : key parent.key < key (stamped parent proposal seq phase).key := by
    refine Or.inr ⟨rfl, Or.inl ?_⟩
    change parent.key.phase.val < phase.val
    rw [arrival, hp]
    exact Nat.zero_lt_succ _
  dsimp only at run
  rw [ite_eq_left later, ite_eq_left space] at run
  obtain ⟨out, done, val⟩ := run
  refine ⟨_, _, _, done, ?_⟩
  rw [ite_eq_right full]
  refine ⟨rfl, succ, _, val, ?_⟩
  have time : parent.key.time_ns.val = f.now := congrArg (fun e => e.key.timeNs) frame
  have node : parent.target.val = f.node := congrArg DaysExecutor.Event.target frame
  simp only [wire, stamped, key, child, hp, proposal, kind, time, node]

end PfcControl.Switch
