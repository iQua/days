import Proof.Accept.CardRows
import Proof.Accept.SenderRows
import Proof.Accept.StageRows
import Proof.Dispatch.RecordSearch
import Proof.Dispatch.OnSpec.HostStands
import Proof.Selective.Release
import Proof.Swift.State

/-! # The senders of an accepted image are in states of their specifications

The theorems about the steps of a run start from `OnSpec.SendersStand`: each queue pair is in a state that its specification allows, a
queue pair whose stage has not started has sent nothing, and each DCQCN source is admitted. The validator checks each sender once, by
its transport. This file proves `SendersStand` for each host from these checks. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image Bounded)
open DispatchProof.OnSpec (QueuePair PairStands PairFresh SendersStand Dormant Fed)
open Completion (bound same)

variable {im : Image} {stop : U64} {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}

/-- The timer check reads the timeouts at the deadline only if one has to be there. -/
theorem timed_pair {F : Type} {at_deadline : core.ops.function.FnOnce F Unit U64} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {count : U64} {f : F}
    (run : validate.selective.timeout at_deadline r s count f = ok (.Ok ())) : ∃ due, SelectiveProof.TimerOk r s count due := by
  by_cases reads : ∃ due, at_deadline.call_once f () = ok due
  · obtain ⟨due, reads⟩ := reads
    exact ⟨due, SelectiveProof.timer_spec reads run⟩
  · refine ⟨0#u64, SelectiveProof.timer_spec (f := ⟨fun _ _ => ok 0#u64⟩) (arg := f) rfl ?_⟩
    rw [← run]
    unfold validate.selective.timeout at run ⊢
    have never : ∀ {A : Type} {k : U64 → Result A} {v : A}, (do let due ← at_deadline.call_once f (); k due) ≠ ok v := by
      intro A k v is
      obtain ⟨due, is, _⟩ := bound is
      exact reads ⟨due, is⟩
    repeat' split at run
    all_goals first | (exact absurd run never) | simp_all

/-- `validate::dcqcn::controller_state` calls the check of the controller. -/
theorem checked_controller {c : dcqcn.DcqcnController} (run : validate.dcqcn.controller_state c = ok (.Ok ())) :
    c.validate_state = ok (.Ok ()) := by
  unfold validate.dcqcn.controller_state at run
  obtain ⟨r, is, run⟩ := bound run
  cases r with
  | Ok u => exact is
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- The checks of an HPCC sender do not depend on the telemetry that its host keeps. -/
theorem checked_bare {hops : Nat} {q : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry} (h : HpccProof.Checked hops g q history) :
    HpccProof.Checked 0 g q [] := by
  refine ⟨h.flow, h.counted, ?_, h.quiet, h.token⟩
  have control := h.control
  unfold HpccSpec.validState at control ⊢
  simp only [Bool.and_eq_true] at control ⊢
  exact ⟨control.1, by simp [HpccProof.controlOf]⟩

/-- **A queue pair that may send.** -/
theorem pair_stands (bounded : ∀ r, g.kind = .Roce r → validate.qp.mode r = ok (.Ok ()) ∧ r.controller.config.validate = ok (.Ok ()) ∧
      validate.dcqcn.controller_state r.controller = ok (.Ok ()))
    (windows : ∀ q, g.kind = .Hpcc q → ∃ path every, validate.hpcc.validate_config q.config path q.pacer.mtu_bytes q.pacer.total_bytes
      q.rto_ns every q.pacer.pacing_interval_ns q.int_wire_bytes = ok none)
    (asked : Questioned stop sel g)
    (scheduled : ∀ record, scalar.selective.find_sender sel g.flow = ok record → Scheduled stop g record false) (pair : QueuePair g) :
    PairStands sel g := by
  obtain ⟨record, look⟩ := HostArm.record_search_ends sel g.flow
  have turn := scheduled record look
  rcases pair with ⟨r, kind⟩ | ⟨q, kind⟩ | ⟨q, kind⟩
  · obtain ⟨mode, config, control⟩ := bounded r kind
    have ready := RoceProof.controller_ready mode config (checked_controller control)
    simp only [Questioned, kind] at asked
    have asked := asked record look
    cases record with
    | none =>
      simp only [Scheduled, kind] at turn
      obtain ⟨need, ticks, is, turn⟩ := turn
      have state := RoceProof.state_spec asked
      obtain ⟨n, again, alike, _⟩ := RoceProof.need_refines g state.scaled
      cases same (is.symm.trans again)
      have kept := ((RoceProof.schedule_spec turn).2 rfl).1
      rw [alike] at kept
      exact .goBackN (HostArm.recordFor_of look) ⟨kind, state.order, ready, kept, state.outstanding, state.unacknowledged⟩
    | some s =>
      simp only [Scheduled, kind] at turn
      obtain ⟨need, ticks, is, turn⟩ := turn
      obtain ⟨state, F, at_deadline, count, f, timer⟩ := asked
      obtain ⟨due, timer⟩ := timed_pair timer
      have state := SelectiveProof.state_spec state
      obtain ⟨inv, cursor⟩ := state.inv timer
      obtain ⟨n, again, alike⟩ := SelectiveProof.need_refines 0 inv
      cases same (is.symm.trans again)
      have kept := ((RoceProof.schedule_spec turn).2 rfl).1
      rw [alike] at kept
      exact .selective (HostArm.recordFor_of look) ⟨kind, inv, cursor, ready, kept, state.outstanding, state.unacknowledged⟩
  · obtain ⟨path, every, config⟩ := windows q kind
    simp only [Questioned, kind] at asked
    obtain ⟨hops, history, state⟩ := asked
    simp only [Scheduled, kind] at turn
    obtain ⟨need, is, turn⟩ := turn trivial
    exact .hpcc (OnSpec.hpcc_anew (HpccProof.first_stands kind (HpccProof.state_spec config state) is turn).1 (.inl rfl))
  · simp only [Questioned, kind] at asked
    obtain ⟨⟨hops, config⟩, state⟩ := asked
    simp only [Scheduled, kind] at turn
    obtain ⟨token, ticks, timeouts, due, turn⟩ := turn
    exact .swift (SwiftProof.first_stands kind config state turn).1

/-- **A queue pair whose stage has not started.** `turn` refuses a Swift sender with such a stage. -/
theorem pair_fresh (bounded : ∀ r, g.kind = .Roce r → validate.qp.mode r = ok (.Ok ()) ∧ r.controller.config.validate = ok (.Ok ()) ∧
      validate.dcqcn.controller_state r.controller = ok (.Ok ()))
    (windows : ∀ q, g.kind = .Hpcc q → ∃ path every, validate.hpcc.validate_config q.config path q.pacer.mtu_bytes q.pacer.total_bytes
      q.rto_ns every q.pacer.pacing_interval_ns q.int_wire_bytes = ok none)
    (asked : Questioned stop sel g)
    (scheduled : ∀ record, scalar.selective.find_sender sel g.flow = ok record → Scheduled stop g record true)
    (roce : ∀ r, g.kind = .Roce r → ∀ record, scalar.selective.find_sender sel g.flow = ok record → match record with
      | none => validate.qp.unreleased g r = ok (.Ok ())
      | some x => validate.selective.unreleased g r x = ok (.Ok ()))
    (hpcc : ∀ q, g.kind = .Hpcc q → validate.hpcc.unreleased g q = ok true) (pair : QueuePair g) : PairFresh sel g := by
  obtain ⟨record, look⟩ := HostArm.record_search_ends sel g.flow
  rcases pair with ⟨r, kind⟩ | ⟨q, kind⟩ | ⟨q, kind⟩
  · obtain ⟨mode, config, control⟩ := bounded r kind
    have ready := RoceProof.controller_ready mode config (checked_controller control)
    simp only [Questioned, kind] at asked
    have asked := asked record look
    have fresh := roce r kind record look
    cases record with
    | none => exact .goBackN kind (HostArm.recordFor_of look) (RoceProof.state_spec asked) ready ((RoceProof.unreleased_refines g r).mp fresh)
    | some s =>
      obtain ⟨state, F, at_deadline, count, f, timer⟩ := asked
      obtain ⟨due, timer⟩ := timed_pair timer
      exact .selective kind (HostArm.recordFor_of look) (SelectiveProof.state_spec state) timer ready (SelectiveProof.unreleased_spec fresh)
  · obtain ⟨path, every, config⟩ := windows q kind
    simp only [Questioned, kind] at asked
    obtain ⟨hops, history, state⟩ := asked
    exact .hpcc kind (checked_bare (HpccProof.state_spec config state)) (HpccProof.unreleased_spec (hpcc q kind))
  · have turn := scheduled record look
    simp only [Scheduled, kind] at turn
    obtain ⟨token, ticks, timeouts, due, turn⟩ := turn
    exact nomatch (SwiftProof.validate_sender_timers_sound turn).free

/-- **The senders of each host of an accepted image are in states of their specifications.** -/
theorem senders_of (bounded : Bounded im) (carded : Carded im) (rested : Rested im) (rates : OnSpec.RatesAll im) (constants : OnSpec.ConstantsAll im)
    (asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, openLoop g = none → Questioned im.stop_time_ns s.roce_selective g) :
    ∀ s ∈ im.host_states.val, SendersStand im.stop_time_ns s.roce_selective s.generators.val s.stages.val := by
  intro s ms
  have closed : ∀ {g : image.FlowGeneratorState}, QueuePair g → openLoop g = none := by
    rintro g (⟨_, kind⟩ | ⟨_, kind⟩ | ⟨_, kind⟩) <;> simp [openLoop, kind]
  refine ⟨fun {i g} at' pair dormant => ?_, fun {i g} at' pair awake => ?_, fun {i g d} at' kind => ?_,
    fun at' kind => rates.start s ms _ (List.mem_of_getElem? at') _ kind, fun at' kind free => constants.start ms at' kind free⟩
  · have mg := List.mem_of_getElem? at'
    obtain ⟨stage, there, off⟩ := dormant
    obtain ⟨roce, hpcc⟩ := rested s ms i g stage at' there off
    have on := gated_iff.mpr ⟨stage, there, off⟩
    exact pair_fresh (bounded.pairs s ms g mg) (fun q kind => (bounded.windows s ms g mg q kind).1) (asked s ms g mg (closed pair))
      (fun record look => on ▸ carded.scheduled s ms i g at' record look) roce hpcc pair
  · have mg := List.mem_of_getElem? at'
    have off : gated (stageAt s.stages.val i) = false := by
      cases is : gated (stageAt s.stages.val i) with
      | false => rfl
      | true => exact absurd (gated_iff.mp is) awake
    exact pair_stands (bounded.pairs s ms g mg) (fun q kind => (bounded.windows s ms g mg q kind).1) (asked s ms g mg (closed pair))
      (fun record look => off ▸ carded.scheduled s ms i g at' record look) pair
  · obtain ⟨P, T, read, count, packets, ticks, active, run⟩ := bounded.rated s ms g (List.mem_of_getElem? at') d kind
    exact Fed.start kind run

end DispatchProof.Accept
