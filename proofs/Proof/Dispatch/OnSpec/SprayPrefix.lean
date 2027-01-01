import Proof.Dispatch.OnSpec.SpraySwitch
import Proof.Dispatch.OnSpec.SprayRun
import Proof.Dispatch.Production

/-! # Separating the adaptive decision from the rest of the dispatcher -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open StoreProof (StoreInv payloadOf)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x y : Rust}
    {n : image.NodeDescriptor} {a : Raw} {h : model.TransitionHandler}
    {H M A Y : Type} {c : Containers H M A} {d : Driver A Rust Y} {HPCC SWIFT TRIM : Bool}
    {old out : Children} {log : List (Visit H M Rust)}

def replyRank (im : image.SimulationImage) (value : U32) : U32 :=
  if Routing.adaptive im then 0#u32 else value

theorem SprayTable.echo (table : SprayTable im plan T x) {p : event.PayloadId} {value : U32} :
    scalar.host.TransitionState.echoed_choice true x p = ok (some value) ↔
      replyLabel x.image (choiceNow x p) = some value := by
  rw [echo_choice, replyLabel]
  cases Routing.adaptive x.image <;> simp [table.reads_iff]

theorem SprayTable.permits (table : SprayTable im plan T x) (n : image.NodeDescriptor) (p : event.PayloadId) :
    (Echo x n p).Weaker (Permits x n p) :=
  ⟨fun _ _ ⟨packet, there, origin⟩ => ⟨packet, origin.imp
      (fun ⟨data, had, answers, number⟩ => ⟨there, data, table.echo.mp had, answers, number⟩)
      (fun held => ⟨there, held⟩)⟩,
    fun _ _ ⟨packet, there, tells, had, flow⟩ => ⟨packet, there, tells, table.reads had, flow⟩,
    fun _ _ => id, id⟩

/-- The input of each dispatch is whole and has a sound packet map.
    With reply tables disabled no SACK lookup can return a hit. -/
def LiveLog (TRIM : Bool) (d : Driver A Rust Y) (x : Rust) (log : List (Visit H M Rust)) : Prop :=
  ∀ i v z, log[i]? = some v → StartsAt d x log i z →
    (z.local_node = none ∧ StoreInv payloadOf z.packets) ∧
      (TRIM = false → ∀ n, scalar.sack.TransitionState.sack_host z n ≠ ok (.Ok true))

theorem LiveLog.of_run {r : Setting H M A Y} {q last : Queue H M} {before after : MachineState Rows}
    {body : Body Rows} {y : Y} {final : Rust} {frames : List (Frame Rows)}
    (run : Execution c d r.image body r.shape q before x y last final log frames after)
    (takes : Into.Takes d)
    (plain : TRIM = false → ∀ h ∈ r.net.host_states.val, (HostArm.scores h.tcp_receivers).isSome = false) :
    LiveLog TRIM d x log := by
  intro i v z at' start
  have view := congrArg (·[i]?) run.batches
  simp only [List.getElem?_map, at', Option.map_some] at view
  obtain ⟨f, there, _⟩ := Option.map_eq_some_iff.mp view.symm
  obtain ⟨z', _, _, first, _, sync, _⟩ := run.told i f there
  have eq : z = z' := by
    cases i with
    | zero => exact Eq.trans start (Eq.symm first)
    | succ i =>
      obtain ⟨u, _, _, prev, take⟩ := start
      obtain ⟨w, _, _, other, take'⟩ := first
      cases prev.symm.trans other
      rw [takes] at take take'
      exact (Into.take take).1.trans (Into.take take').1.symm
  subst z'
  have whole := sync.valid.2.2.1.whole
  refine ⟨⟨whole, sync.valid.2.2.1.store⟩, fun off n hit => ?_⟩
  have read := hit
  unfold scalar.sack.TransitionState.sack_host at read
  obtain ⟨r, state, read⟩ := Completion.bound read
  cases r with
  | Err => cases Completion.same read
  | Ok h =>
    have slot := HostArm.state_read whole state
    have miss := (during_of_sync sync).still.sack_host_off whole (plain off) slot
    cases Completion.same (hit.symm.trans miss)

theorem LiveLog.tail {v : Visit H M Rust} {ts next} (live : LiveLog TRIM d x (v :: log))
    (take : d.ops.take_timers_into v.shown ts = ok (y, next)) : LiveLog TRIM d y log := by
  intro i u z at' start
  apply live (i + 1) u z at'
  cases i with
  | zero => cases start; exact ⟨_, _, _, rfl, take⟩
  | succ => exact start

theorem dispatch_prefix
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM)
    (table : SprayTable im plan T x) (fits : RowsFit plan x) (has : im.spray = some plan)
    (checked : plan.config.mode = .Adaptive → AdaptiveProof.Initial.Passed im plan ∧ HPCC = false)
    (live : x.local_node = none ∧ StoreInv payloadOf x.packets)
    (target : scalar.dispatch_target d.nodes a = ok (.Ok (n, h)))
    (run : d.ops.dispatch_into x n h a old = ok (.Ok (), y, out)) :
    ∃ w, BeforeMoves plan x n h a w ∧ SprayMoves a.key.time_ns (Permits x n a.payload) w y := by
  by_cases away : h = .SwitchRemoteArrival → plan.config.mode ≠ .Adaptive
  · rw [ops] at run
    have without : h = .SwitchRemoteArrival → AdaptiveProof.Without x := by
      intro remote other row
      rw [table.net, has] at row
      cases row
      exact away remote
    exact ⟨x, .idle away, (dispatch_moves without run).mono (table.permits _ _)⟩
  obtain ⟨rfl, active⟩ := Classical.not_imp.mp away
  have active := Classical.not_not.mp active
  obtain ⟨valid, rfl⟩ := checked active
  have switch : n.kind = .Switch := by
    have branch := (dispatch_target target).2.2.2
    cases k : n.kind <;> simp [descriptor, k, role, handler] at branch ⊢
  obtain ⟨w, blank, chose, call, _⟩ := Adaptive.split_call switch ops run
  have state : ∀ rt, x.spray = some rt → n.state_slot.val < rt.switches.val.length →
      ∃ ss, im.switch_states.val[n.state_slot.val]? = some ss := by
    intro rt loaded inside
    rw [fits _ loaded, valid.switches.2.1] at inside
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  have choose := table.other (by rw [active]; nofun)
  have seen := AdaptiveArm.inspect_stored valid state table.net live.1 choose
    (table.live.trans (by rw [has]; rfl)) live.2 chose
  refine ⟨w, .switch rfl active chose seen, ?_⟩
  exact Moved.scalar.switch.TransitionState.switch_remote_arrival w _ _ false true TRIM w n a blank trivial .refl _ call

end DispatchProof.OnSpec
