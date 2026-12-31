import Proof.Dispatch.PairTick
import Proof.Dispatch.TimeoutArm
import Proof.Dispatch.FalconSettled

/-! # The two alarms of a Falcon sender

The tick reads the endpoint, and the timeout writes the endpoint if it
is still due. A timeout which has lost the race does not wake the card.
The two clocks use the same pinned payload. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

structure FalconChange where
  generator : image.FlowGeneratorState
  ends : Option image.SwiftHostReceivers
  timers : scalar.qp.Timers

def FalconChange.renewal (o : FalconChange) (s : image.HostState) : Renewal :=
  ⟨o.generator, s.roce_selective, o.timers.tick_ns, o.timers.timer_ns⟩

def OnTime (a : Raw) (h : image.FalconHandle) : Prop :=
  h.timer_ns = some a.key.time_ns ∧ h.pacing_timer_payload = a.payload

/-- The local computations. The order of the two timer posts is the one of `qp::timers`. -/
inductive FalconAlarm (k : Kept) (a : Raw) (g : image.FlowGeneratorState) (h : image.FalconHandle) :
    Option FalconChange → Prop
  | tick {t g' class'} (time : a.kind = .PacingTimer)
      (classed : scalar.image_flow_priority k.net g.flow = ok (.Ok class'))
      (run : scalar.host.pair.tick (tickContext k.net g.flow a class') g (k.state.roce_selective, k.state.swift_receivers)
        ⟨none, none⟩ = ok (.Ok t, g', (k.state.roce_selective, k.state.swift_receivers), ⟨none, none⟩))
      (keeps : t.superseded_ns = none) :
      FalconAlarm k a g h (some ⟨g', k.state.swift_receivers, t⟩)
  | stale (time : a.kind = .RetransmissionTimeout) (off : ¬OnTime a h) : FalconAlarm k a g h none
  | expire {s s' ends t g'} (time : a.kind = .RetransmissionTimeout) (due : OnTime a h)
      (put : PutTx g.flow s s' k.state.swift_receivers ends)
      (step : falcon.on_timer s a.key.time_ns = ok s')
      (settled : scalar.host.falcon.settle g { h with timer_ns := none } s' a.key.time_ns a.key.time_ns k.net.stop_time_ns =
        ok (.Ok t, g')) (keeps : t.superseded_ns = none) :
      FalconAlarm k a g h (some ⟨g', ends, t⟩)

variable {k : Kept} {a : Raw} {g : image.FlowGeneratorState} {h : image.FalconHandle}

theorem FalconAlarm.once {o o'} (one : FalconAlarm k a g h o) (two : FalconAlarm k a g h o') : o = o' := by
  cases one with
  | tick time classed run =>
    cases two with
    | stale other | expire other => cases time.symm.trans other
    | tick _ classed' run' =>
      cases same (classed.symm.trans classed')
      cases same (run.symm.trans run')
      rfl
  | stale time off =>
    cases two with
    | tick other => cases time.symm.trans other
    | stale => rfl
    | expire _ due => exact (off due).elim
  | expire time due put step settled =>
    cases two with
    | tick other => cases time.symm.trans other
    | stale _ off => exact (off due).elim
    | expire _ _ put' step' settled' =>
      obtain ⟨rfl, ends⟩ := put.once put'
      cases same (step.symm.trans step')
      cases same (settled.symm.trans settled')
      rw [ends rfl]

/-- The sender is found by the host index, and replaces just its own generator and endpoint. -/
def falconRings (flowOf : Raw → Nat) : Step (Role Kept)
  | .switch, _, _, _, _, _ => False
  | .host, input, a, after, ops, token =>
    let k := input.privateState.rest
    ∃ (flow : event.FlowId) (position : Usize) (i : stage_index.HostStageSlot)
      (g : image.FlowGeneratorState) (h : image.FalconHandle) (out : Option FalconChange),
      flow.val = flowOf a ∧ k.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) ∧
      k.state.generators.val[position.val]? = some g ∧ g.flow = flow ∧ g.kind = .Falcon h ∧
      FalconAlarm k a g h out ∧
      match out with
      | none => after = k ∧ ops = [] ∧ token = none
      | some new => ops = Alarm.timers new.timers.tick_ns new.timers.timer_ns ∧
          Placed k flow position g a (new.renewal k.state) after new.ends ∧
          token = tokenAt input after ∧ Spares k.state.roce_selective g (new.renewal k.state) ∧
          receiversOf { k.state with swift_receivers := new.ends } = receiversOf k.state

theorem falconRings.once {flowOf : Raw → Nat} {k input a rest rest' ops ops' token token'}
    (one : falconRings flowOf k input a rest ops token) (two : falconRings flowOf k input a rest' ops' token') :
    rest = rest' ∧ ops = ops' ∧ token = token' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨f, i, l, g, h, o, names, index, first, at', _, kind, step, result⟩ := one
    obtain ⟨f', _, _, _, _, o', names', index', first', at'', _, kind', step', result'⟩ := two
    obtain rfl : f = f' := UScalar.eq_of_val_eq (names.trans names'.symm)
    cases index.symm.trans index'
    cases same (first.symm.trans first')
    cases at'.symm.trans at''
    cases kind.symm.trans kind'
    obtain rfl := step.once step'
    cases o with
    | none => exact ⟨result.1.trans result'.1.symm, result.2.1.trans result'.2.1.symm, result.2.2.trans result'.2.2.symm⟩
    | some new =>
      obtain ⟨wires, placed, wakes, _⟩ := result
      obtain ⟨wires', placed', wakes', _⟩ := result'
      obtain rfl := placed.once placed'
      exact ⟨rfl, wires.trans wires'.symm, wakes.trans wakes'.symm⟩

variable {flowOf : Raw → Nat} {input : RoleState (family (Role Kept)) .host} {after : Kept} {ops token}

theorem falconRings.renewed (step : falconRings flowOf .host input a after ops token) :
    Renewed input.privateState.rest after := by
  obtain ⟨_, _, _, _, _, o, _, _, _, at', flow, kind, _, result⟩ := step
  cases o with
  | none => rw [result.1]; exact .receives rfl rfl rfl id rfl (.still rfl rfl fun _ round => round) rfl
  | some new =>
    obtain ⟨_, placed, _, spares, same⟩ := result
    exact renewed_step placed at' flow spares (fun t is => by cases is.symm.trans kind) same

theorem falconRings.wakes (step : falconRings flowOf .host input a after ops token) :
    ∀ p ∈ token.toList, tokenAt input after = some p := by
  obtain ⟨_, _, _, _, _, o, _, _, _, _, _, _, _, result⟩ := step
  cases o with
  | none => rw [result.2.2]; simp
  | some new => rw [result.2.2.1]; exact fun _ mem => Option.mem_toList.mp mem

end DispatchProof.HostArm
