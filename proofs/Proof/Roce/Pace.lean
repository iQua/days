import Proof.Roce.Open

/-! Window test before credit, in the extracted caller. The caller's
generator stores the final local sender exactly once. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

abbrev ClassRead (P : Type) := core.ops.function.FnOnce P Unit (core.result.Result U8 ExecutionError)

def held (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  r.next_psn.val < r.pacer.total_bytes.val ∧
    windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r)

instance (g : FlowGeneratorState) (r : RoceGenerator) : Decidable (held g r) := by
  unfold held
  infer_instance

def bindSender (g : FlowGeneratorState) (r : RoceGenerator) : FlowGeneratorState :=
  {g with kind := .Roce r}

def activeRate (r : RoceGenerator) : Option U64 :=
  if r.next_psn.val < r.pacer.total_bytes.val then some r.controller.current_rate_bps else none

theorem at_window (g : FlowGeneratorState) (r : RoceGenerator)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) (okVar : variableOk r) :
    window_bound r =
      ok (windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r)) :=
  (PfcControl.Grid.window_bound_all r).trans
    (congrArg _ ((bound_agrees_iff g r).mpr (boundDomain_pending r okVar hp)))

variable {P : Type} (lookup : ClassRead P) (ctx : P) (g : FlowGeneratorState) (r : RoceGenerator)
  (next sourced : U64) (node : NodeId) (count : U64) (parent : Event) (flow : FlowId) (stop : U64)

theorem pace_blocked (okVar : variableOk r) (block : held g r)
    (priority : U8) (read : lookup.call_once ctx () = ok (.Ok priority))
    (post : FlowGeneratorState)
    (done : settle_roce_sender g {r with window_parked := true} .Blocked = ok post) :
    qp.pace lookup g r next sourced node count parent flow stop ctx =
      ok (.Ok ⟨none, none, none, none, some priority⟩, bindSender post {r with window_parked := true},
        {r with window_parked := true}, next, sourced) := by
  have win : r.window_bytes.val ≠ 0 := by
    intro hz
    have h := block.2
    simp [windowBound, window, senderConfig, hz] at h
  have nonzero : r.window_bytes ≠ 0#u64 := fun h => win (congrArg UScalar.val h)
  simp only [qp.pace, bne_iff_ne, ite_eq_left nonzero, ite_true, UScalar.lt_equiv, block.1, at_window g r block.1 okVar,
    block.2, bind_ok, read, core.result.Result.Insts.CoreOpsTry.branch, done, bindSender]

set_option maxHeartbeats 800000 in
theorem pace_open (okVar : variableOk r) (free : ¬held g r)
    (e : Option RoceEmission) (timer tick : Option U64)
    (j u post : FlowGeneratorState) (a b old : RoceGenerator) (k v : U64)
    (parked : GeneratorStatus)
    (send : trySend g r next sourced node count parent.key.time_ns flow =
      ok (.Ok (e, timer), j, a, k, v))
    (schedule : qp.reschedule j a flow e parent.key.time_ns stop = ok (.Ok (parked, tick), u, b))
    (done : settle_roce_sender u b parked = ok post) (kind : post.kind = .Roce old) :
    qp.pace lookup g r next sourced node count parent flow stop ctx =
      ok (.Ok ⟨e, tick, timer, activeRate r, none⟩, bindSender post b, b, k, v) := by
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  · have test : window_bound r = ok false := by
      rw [at_window g r hp okVar, Bool.eq_false_iff.mpr (fun closed => free ⟨hp, closed⟩)]
    rw [trySend, ite_eq_left hp] at send
    simp [qp.pace, hp, test, send, schedule, core.result.Result.Insts.CoreOpsTry.branch,
      done, kind, activeRate, bindSender]
  · simp only [trySend, hp, ite_false, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq]
      at send
    rcases send with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    simp [qp.pace, hp, schedule, core.result.Result.Insts.CoreOpsTry.branch, done, kind,
      activeRate, bindSender]

end RoceProof
