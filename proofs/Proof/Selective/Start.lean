import Proof.Selective.Nack
import Proof.Selective.Admit
import Proof.Roce.Validated

/-! # The start of a selective sender

The validator accepts an image: the sender and the receiver of each selective pair are valid
(`validated_sender`). A stage that waits is released: the shipped calls give the initial state of
the specification at the release instant (`stage_start_refines`). -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)

private theorem passed {E : Type} {p : Prop} [Decidable p] {e : E} {k : Result (core.result.Result Unit E)}
    (run : (if p then ok (.Err e) else k) = ok (.Ok ())) : ¬p ∧ k = ok (.Ok ()) := by
  split at run
  · simp at run
  · exact ⟨‹_›, run⟩

private theorem passed' {E : Type} {p : Prop} [Decidable p] {e : E} {k : Result (core.result.Result Unit E)}
    (run : (if p then k else ok (.Err e)) = ok (.Ok ())) : p ∧ k = ok (.Ok ()) := by
  split at run
  · exact ⟨‹_›, run⟩
  · simp at run

private theorem either {E : Type} {p : Prop} [Decidable p] {k k' : Result (core.result.Result Unit E)}
    (run : (if p then k else k') = ok (.Ok ())) : p ∧ k = ok (.Ok ()) ∨ ¬p ∧ k' = ok (.Ok ()) := by
  split at run
  · exact .inl ⟨‹_›, run⟩
  · exact .inr ⟨‹_›, run⟩

/-- The validator accepts a sender that waits for its window only with an idle pacer. -/
theorem parked_idle {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {total : U64}
    (parked : r.window_parked = true) (run : validate.selective.state_status g r s total = ok (.Ok ())) :
    r.pacer_armed = false := by
  cases armed : r.pacer_armed with
  | false => rfl
  | true =>
    exfalso
    unfold validate.selective.state_status at run
    simp only [parked, armed, ite_true] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    split_ifs at run <;> simp at run

attribute [local irreducible] validate.selective.state_status

theorem state_ends {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    (run : validate.selective.state g r s = ok (.Ok ())) :
    ∃ total, validate.selective.state_status g r s total = ok (.Ok ()) := by
  unfold validate.selective.state at run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed' run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed' run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed' run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, run⟩ := passed run
    obtain ⟨_, run⟩ := passed run
    exact ⟨_, run⟩
  · obtain ⟨_, run⟩ := passed run
    exact ⟨_, run⟩

theorem released_controller {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    (run : validate.selective.unreleased g r s = ok (.Ok ())) :
    DcqcnProof.state r.controller = LeanGuard.Days.Dcqcn.pristine (DcqcnProof.cfg r.controller.config) := by
  unfold validate.selective.unreleased at run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨d, made, run⟩ := bind_eq_ok run
  obtain ⟨b, compared, run⟩ := bind_eq_ok run
  obtain ⟨same, -⟩ := passed run
  obtain ⟨d', made', -, start⟩ := RoceProof.pristine_refines r.controller.config
  rw [made, ok.injEq] at made'
  subst made'
  obtain ⟨b', compared', iff⟩ := RoceProof.controller_diff r.controller d
  rw [compared, ok.injEq] at compared'
  subst compared'
  exact (iff.mp (Bool.eq_false_iff.mpr same)).1.trans start

theorem no_repairs {g r s} (h : SenderInv g r s) (none' : s.pending_repair_count.val = 0) : CursorLeMin s := by
  intro x has
  have count := h.facts.count
  rw [none'] at count
  rw [List.length_eq_zero_iff.mp count.symm] at has
  cases has

/-- What the validator proves about one selective pair. -/
structure Validated (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (gated : Bool)
    (p : RoceSelectiveReceiverState) : Prop where
  sender : SenderInv g r s
  ready : RoceProof.Ready r
  parked : r.window_parked = true → r.pacer_armed = false
  receiver : ReceiverInv p
  waiting : gated = true → validate.selective.unreleased g r s = ok (.Ok ())

/-- The state is valid when no repair is queued. An image that waits, and an image that starts, has
no queued repair. -/
theorem Validated.live {g r s gated p} (h : Validated g r s gated p) (cursor : CursorLeMin s) : Live g r s :=
  ⟨⟨h.sender, cursor, h.parked⟩, h.ready⟩

theorem Validated.start {g r s gated p} (h : Validated g r s gated p) (idle : s.pending_repair_count.val = 0) :
    Live g r s :=
  h.live (no_repairs h.sender idle)

set_option hygiene false in
/-- One check of the validator returned no error. -/
local macro "rule " fact:ident : tactic => `(tactic| (
  obtain ⟨answer, asked, run⟩ := bind_eq_ok run
  cases answer
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have $fact := asked))

/-- An image that the validator accepted starts in a valid state: the sender, its controller and the
receiver. -/
theorem validated_sender {T B R P : Type} (ft : core.ops.function.FnOnce T (Option U64) Usize)
    (fb : core.ops.function.FnOnce B Unit Bool) (fr : core.ops.function.Fn R (Option U64) U64)
    (fp : core.ops.function.FnOnce P Unit (Option RoceSelectiveReceiverState))
    {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {gated reverse : Bool} {stop : U64}
    {first : Option U64} {resident : Option PacketDescriptor} {ticks : T} {blocked : B} {timers : R} {peer : P}
    (mode : validate.qp.mode r = ok (.Ok ())) (config : r.controller.config.validate = ok (.Ok ()))
    (check : r.controller.validate_state = ok (.Ok ()))
    (run : validate.selective.validate_sender ft fb fr fp g r s gated stop first resident ticks blocked timers
      reverse peer = ok (.Ok ())) :
    ∃ p, fp.call_once peer () = ok (some p) ∧ Validated g r s gated p := by
  have ready := RoceProof.controller_ready r mode config check
  unfold validate.selective.validate_sender at run
  rule stated
  rule _checked
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  rule _checked
  rule _checked
  rule _checked
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨-, run⟩ := passed' run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  rule timed
  have sender := (validate_selective_state_timeout_admits ready.maximum stated timed).1
  obtain ⟨_, status⟩ := state_ends stated
  have parked := fun waits => parked_idle waits status
  rcases either run with ⟨waits, run⟩ | ⟨free, run⟩
  · rule unreleased
    obtain ⟨-, run⟩ := passed' run
    obtain ⟨p, read, run⟩ := bind_eq_ok run
    cases p with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some p =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨p, read, sender, ready, parked,
      (validate_selective_receiver_admits sender.facts.mtu sender.facts.total sender.facts.reorder
        sender.facts.reorderMax run).1, fun _ => unreleased⟩
  · obtain ⟨-, run⟩ := passed' run
    obtain ⟨p, read, run⟩ := bind_eq_ok run
    cases p with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some p =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨p, read, sender, ready, parked,
      (validate_selective_receiver_admits sender.facts.mtu sender.facts.total sender.facts.reorder
        sender.facts.reorderMax run).1, fun waits => absurd waits free⟩

end SelectiveProof
