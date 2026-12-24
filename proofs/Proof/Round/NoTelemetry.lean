import Proof.Dispatch.Completion

/-! # A run without HPCC collects no telemetry

A call of `dispatch_selected` without HPCC gets no list for the telemetry of the packets that it sends, and it returns none. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DispatchProof DispatchProof.Completion

/-- If `m` returns, then without a list. -/
def Bare {α β : Type} (list : α → Option β) (m : Result α) : Prop := ∀ v, m = ok v → list v = none

theorem Bare.done {α β : Type} {list : α → Option β} {v : α} (h : list v = none) : Bare list (ok v) := fun w eq => by cases same eq; exact h

theorem Bare.bind {α β γ : Type} {list : α → Option β} {m : Result γ} {k : γ → Result α} (h : ∀ w, m = ok w → Bare list (k w)) : Bare list (m >>= k) :=
  fun v run => by obtain ⟨w, call, run⟩ := bound run; exact h w call v run

/-- Goes through the calls of a function. `known` says of a call with the list that it returns none, and `last` of a call at the end. -/
local macro "bare" known:term "," last:term : tactic => `(tactic| repeat first
  | with_reducible exact $last
  | (refine Bare.bind fun w call => ?_
     have gone := $known call
     clear call
     obtain ⟨_, _, _⟩ := w
     dsimp only at gone
     subst gone
     simp only [uncurry])
  | (refine Bare.bind fun w call => ?_
     clear call
     try simp only [uncurry])
  | split
  | dsimp only)

theorem host_int {s : scalar.TransitionState} {n target packet w} (call : scalar.host.TransitionState.send_host_int false s n target packet none = ok w) :
    w.2.2 = none := by
  simp only [scalar.host.TransitionState.send_host_int, Bool.false_eq_true, ite_false] at call
  cases same call; rfl

theorem host_ready {S : Bool} {s : scalar.TransitionState} {n a cs} :
    Bare (fun v => v.2.2.2) (scalar.host.TransitionState.host_tx_ready false S s n a cs none) := by
  unfold scalar.host.TransitionState.host_tx_ready
  bare host_int, Bare.done rfl

private theorem launch {s : scalar.TransitionState} {n a port packet target} :
    Bare (fun v => v.2.2) (scalar.switch.TransitionState.launch false s n a port packet target none) := by
  unfold scalar.switch.TransitionState.launch
  simp only [Bool.false_eq_true, ite_false]
  bare host_int, Bare.done rfl

theorem launched {s : scalar.TransitionState} {n a port packet target w} (call : scalar.switch.TransitionState.launch false s n a port packet target none = ok w) :
    w.2.2 = none := launch w call

theorem credit_ready {S : Bool} {s : scalar.TransitionState} {n a port cs} :
    Bare (fun v => v.2.2.2) (scalar.switch.TransitionState.switch_credit_tx_ready false S s n a port cs none) := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  bare launched, Bare.done rfl

set_option maxHeartbeats 1000000 in
theorem switch_ready {S : Bool} {s : scalar.TransitionState} {n a cs} :
    Bare (fun v => v.2.2.2) (scalar.switch.TransitionState.switch_tx_ready_with false S s n a cs none) := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  bare launched, (by first | exact Bare.done rfl | exact credit_ready)

/-- **Without HPCC a call returns no list.** -/
theorem no_telemetry {S : Bool} {s : scalar.TransitionState} {n h a cs} : Bare (fun v => v.2.2.2) (scalar.TransitionState.dispatch_selected false S s n h a cs none) := by
  unfold scalar.TransitionState.dispatch_selected
  refine Bare.bind fun w _ => ?_
  cases h with
  | HostTxReady => exact host_ready
  | SwitchTxReady => exact switch_ready
  | _ => exact Bare.bind fun _ _ => .done rfl

end RoundProof
