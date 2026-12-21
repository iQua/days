import Proof.Roce.Run
import Proof.Roce.Validated
import Proof.Roce.Opening

/-! Validation on the actual initial generator and the unedited,
individually validated owner states at the exclusive cuts. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def inventory : Inventory :=
  ⟨false, stop, some tick1.key.time_ns, some token,
    fun atTime => if atTime = none ∨ atTime = some tick1.key.time_ns then 1#usize else 0#usize,
    false, fun _ => 0#u64, true, some start.peer⟩

structure Good (p : Pair) : Prop where
  kind : p.g.kind = .Roce p.r
  noMark : p.peer.last_nack = none
  state : StateOk p.g p.r
  peer : peerOk p.g p.r p.peer
  ready : Ready p.r
  maximum : variableOk p.r
  resident : tokenOk p.g p.r token = true

def states := [start, sent, rewound, received, acknowledged, lastSent, lastReceived, complete]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem checkpoints : ∀ p ∈ states, Good p := by
  simp only [states, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨rfl, rfl, ?_, ⟨rfl, rfl⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_, rfl⟩
    · constructor <;> first | rfl | decide +kernel
    · decide
    · first | exact fun _ => rfl | intro h; contradiction
    · intro h; contradiction
    · exact fun _ => by decide

private theorem controller : start.r.controller.validate_state = ok (.Ok ()) := by
  have cfg := (checked_config start.r.controller.config).mpr (by rfl)
  obtain ⟨d, run, same, view⟩ := pristine_refines start.r.controller.config
  obtain ⟨b, cmp, eq⟩ := controller_diff start.r.controller d
  have off : b = false := eq.mpr ⟨view.symm, congrArg DcqcnProof.cfg same.symm⟩
  have add : start.r.controller.config.fast_recovery_steps + 1#u32 = ok 2#u32 := by rfl
  have bound : ¬ start.r.controller.alpha_q63 > 9223372036854775808#u64 := by decide
  have low : ¬ start.r.controller.stage > 2#u32 := by decide
  simp only [RustTime.dcqcn.DcqcnController.validate_state, cfg,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    DcqcnProof.alpha_one_eq, bind_ok, bound, ite_false, add, low,
    show start.r.controller.armed = false by rfl, Bool.false_eq_true, run, cmp, off]

private theorem checked : qp.state start.g start.r = ok (.Ok ()) := by
  have remaining := (remaining_refines start.g start.r 2#u64 (by decide)).mpr ⟨rfl, rfl⟩
  have sub : start.g.bytes_emitted - start.r.snd_una = ok 0#u64 := by rfl
  simp only [qp.state, lift, bind_ok, remaining, core.result.Result.Insts.CoreOpsTry.branch,
    boundary_refines, sub, status_eq, not_blocked, rejectL, rejectR, UScalar.eq_equiv, gt_iff_lt,
    UScalar.lt_equiv, show start.r.variable_window = true by rfl,
    show start.r.window_parked = false by rfl, Bool.false_eq_true, ite_false, ite_true, and_true]
  decide +kernel

private def blocked (_ : Unit) := ok inventory.blocked
private def timers (t : Option U64) := ok (inventory.timers t)
private def readPeer (_ : Unit) := ok inventory.peer
private def ticks (t : Option U64) := ok (inventory.ticks t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem admitted : Admitted start.g start.r inventory := by
  have cfg := (checked_config start.r.controller.config).mpr (by rfl)
  have pair := checkpoints start (by simp [states])
  refine (validated_pair
    (BuiltinFnOnce (Option U64) Usize) (BuiltinFnOnce Unit Bool)
    (BuiltinFn (Option U64) U64) (BuiltinFnOnce Unit (Option RoceReceiverState))
    start.g start.r inventory ticks blocked timers readPeer
    rfl rfl (fun _ => rfl) rfl ((mode_refines _).mpr (by intro h; contradiction)) cfg controller ?_).2
  have ht := (token_refines start.g start.r inventory.resident).mpr ⟨token, rfl, pair.resident⟩
  have hs := (schedule_refines (BuiltinFnOnce _ _) start.g start.r false 1#usize
    blocked false rfl pair.state.period pair.maximum).mpr (by rfl)
  have he := (stopped_refines start.g start.r inventory.stop inventory.first pair.state.period).mpr
    (by rfl)
  have ho := opportunities_refines start.g start.r false inventory.stop inventory.first
    pair.state.period
  rw [(checked_slots_ok _ 5#u64).mpr (by rfl)] at ho
  have hc : qp.credit_room start.r 5#u64 = ok true := by
    rw [credit_room_refines start.g, Result.ok.injEq]
    decide +kernel
  have timer := (timeout_inventory
    (qp.validate_sender.closure.Insts.CoreOpsFunctionFnOnceTupleU64
      (BuiltinFnOnce (Option U64) Usize) (BuiltinFnOnce Unit Bool)
      (BuiltinFn (Option U64) U64) (BuiltinFnOnce Unit (Option RoceReceiverState)))
    start.r start.g.bytes_emitted 0#u64 (timers, start.r) 0#u64 rfl (by decide)).mpr (by rfl)
  have hp := (receiver_refines start.g start.r start.peer pair.state.mtu (by decide)).mpr pair.peer
  have hd : RustTime.core.bool.Bool.then_some start.r.pacer_armed start.g.next_emission.departure_time_ns =
      ok (some 0#u64) := rfl
  have k : (BuiltinFnOnce _ _).call_once ticks (some 0#u64) = ok 1#usize := rfl
  have first : (BuiltinFn _ _).call timers none = ok 0#u64 := rfl
  have peer : (BuiltinFnOnce _ _).call_once readPeer () = ok (some start.peer) := rfl
  simp only [qp.validate_sender, checked, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    ht, hd, k, hs, he, ho, hc, first, timer, peer, core.option.Option.ok_or, hp,
    show inventory.gated = false by rfl, show inventory.reverse = true by rfl,
    Bool.false_eq_true, ite_false, ite_true]

theorem validated :
    RustTime.validate.qp.receiver start.r start.g.bytes_emitted start.peer = ok (.Ok ()) ∧
    RustTime.validate.qp.token start.g start.r inventory.resident = ok (.Ok ()) := by
  have h := checkpoints start (by simp [states])
  exact ⟨(receiver_refines _ _ _ h.state.mtu (by decide)).mpr h.peer,
    (token_refines _ _ _).mpr admitted.token⟩

theorem opening :
    senderState start.g start.r = RoceSpec.opening (senderConfig start.r) 0 false ∧
    receiverState start.peer = initialReceiver ∧
    DcqcnProof.state start.r.controller =
      LeanGuard.Days.Dcqcn.pristine (DcqcnProof.cfg start.r.controller.config) := by
  decide +kernel

end RoceProof.Witness
