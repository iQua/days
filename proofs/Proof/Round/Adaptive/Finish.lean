import Proof.Round.Adaptive.Serial

/-! # The serial engine returns a result with both choices live -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo none₃ v first₁ second₁ shuffled_nil)
open LocalCase (run_bind)
open SetupProof (begun taken ended)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

theorem spray_map : core.option.Option.map
    scalar.TransitionState.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSprayRuntimeSprayParts
    ten.state.spray () = ok (some sprayParts) := by
  rw [show ten.state.spray = some runtime from rfl]
  simp only [core.option.Option.map,
    scalar.TransitionState.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSprayRuntimeSprayParts.call_once,
    spray_finish, bind_ok, Std.uncurry_apply_pair]
  apply run_bind (a := sprayParts) rfl
  rfl

worker_call result₁ := result.run_result parts₁
  using [parts₁, ten.state, served, shuffled_nil, waiting, completing, via₅, via₄, timeout, sprayParts, v,
    rank₀, rank₆, flow, rememberedRows, cold, ↓begun, ↓taken, ↓ended]

theorem finishes : scalar.TransitionState.finish ten.state ⟨lit waiting⟩ = ok result₁ := by
  unfold scalar.TransitionState.finish
  apply run_bind (a := ()) rfl
  apply run_bind served_eq
  apply run_bind resumes
  apply run_bind (a := none) rfl
  apply run_bind spray_map
  exact result₁_eq

theorem final_choices : ∃ s, result₁.spray = some s ∧ s.packet_choices.val = [rank₀, rank₆] ∧
    s.switches.val = [⟨some 2#u32, 2#u64⟩, cold, cold, cold] := by
  refine ⟨_, rfl, ?_, ?_⟩ <;> exact vec_lit _ rfl

end DispatchProof.Accept.Adaptive.Whole
