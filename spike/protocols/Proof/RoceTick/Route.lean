import Proof.RoceTick.Schedule

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- Manual sequencing at scalar.rs:5450–5478. -/
def route (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (sent : Option RoceEmission) :
    Step Landing := do
  if r.next_psn < r.pacer.total_bytes then
    match U64.checked_add i.now r.pacer.pacing_interval_ns with
    | none => ok (.Err (.GeneratorTimeOverflow g.flow))
    | some next =>
      let updated := timed g next
      if next ≤ i.stop then
        let closed ← close r sent next
        if closed then
          land updated {r with window_parked := true} .Blocked none (some next)
        else land updated r .Blocked (some next) (some next)
      else land updated r .Stopped none (some next)
  else land g r .Blocked none none

def routeCheck (i : Input) (flow : event.FlowId) (c : SenderConfig) (s : SenderState) :
    Option scalar.ExecutionError :=
  if s.nextPsn < c.totalBytes ∧ maxU64 < i.now.val + c.pacingIntervalNs then
    some (.GeneratorTimeOverflow flow)
  else none

def within (i : Input) (c : SenderConfig) : Bool :=
  decide (i.now.val + c.pacingIntervalNs ≤ i.stop.val)

theorem finish_cases (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (e : Option Emission) :
    finish c rate now due inside s e =
      (if s.nextPsn < c.totalBytes then
        let tick := now + c.pacingIntervalNs
        if inside then
          if closePark c rate due tick s e then ⟨park c rate s, e, some tick⟩
          else ⟨keep c rate s tick, e, some tick⟩
        else ⟨stop c rate s tick, e, some tick⟩
      else ⟨park c rate s, e, none⟩) := by
  simp only [finish, closePark]
  split
  · split
    · split
      · rename_i h; erw [ite_eq_left h]; rfl
      · rename_i h; erw [ite_eq_right h]; rfl
    · rfl
  · rfl

theorem finish_emission (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (e : Option Emission) :
    (finish c rate now due inside s e).emission = e := by
  simp only [finish_cases]
  split_ifs <;> rfl

/-- The checker recovers the stop decision from the observed pacer. -/
theorem finish_stop (i : Input) (c : SenderConfig) (rate due : Nat)
    (s : SenderState) (e : Option Emission) (ho : Ordered s) :
    let out := finish c rate i.now.val due (within i c) s e
    finish c rate i.now.val due (out.state.pacer != .stopped) s e = out ∧
      ∀ q, out.stopQuery = some q → (out.state.pacer != .stopped) = decide (q ≤ i.stop.val) := by
  by_cases hp : s.nextPsn < c.totalBytes
  case neg => simp [finish_cases, hp]
  have hu := ho.progress.trans_lt hp
  by_cases inside : i.now.val + c.pacingIntervalNs ≤ i.stop.val
  · cases hc : closePark c rate due (i.now.val + c.pacingIntervalNs) s e <;>
      simp [finish_cases, hp, within, inside, hc, park_state, (keep_state _ _ _ _).1]
  · simp [finish_cases, hp, within, inside, stop_state c rate s _ hu]
    exact Nat.lt_of_not_ge inside

/-- Reached tests after successful checked arithmetic. A pending,
    within-horizon tick alone can inspect the window. A timer matters only
    when there was a send and the timeout is enabled. -/
structure RouteDomain (i : Input) (c : SenderConfig) (rate : Nat)
    (s : SenderState) (e : Option Emission) : Prop where
  outstanding : s.sndUna ≤ s.bytesEmitted
  pending : s.nextPsn < c.totalBytes →
    if within i c then WindowAt c rate s ∧ (e.isSome → c.rtoNs ≠ 0 → s.sndUna < s.bytesEmitted)
    else s.sndUna < c.totalBytes

theorem route_domain (i : Input) (c : SenderConfig) (rate : Nat) (s : SenderState) (e : Option Emission)
    (hw : WindowOK c) (ho : Ordered s) (hs : e.isSome → s.sndUna < s.bytesEmitted) :
    RouteDomain i c rate s e := by
  refine ⟨ho.outstanding, ?_⟩
  intro hp
  split
  · exact ⟨hw.atState _ _, fun sent _ => hs sent⟩
  · exact ho.progress.trans_lt hp

theorem route_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (sent : Option RoceEmission)
    (safe : routeCheck i g.flow (senderConfig r) (senderState g r) = none →
      RouteDomain i (senderConfig r) r.controller.current_rate_bps.val
        (senderState g r) (sent.map emission)) :
    let out := finish (senderConfig r) r.controller.current_rate_bps.val i.now.val
      (controllerDue r.controller) (within i (senderConfig r)) (senderState g r) (sent.map emission)
    Agrees (routeCheck i g.flow (senderConfig r) (senderState g r))
      (route i g r sent) (Scheduled g r out.state out.stopQuery) := by
  simp only [route, routeCheck, UScalar.lt_equiv, finish_cases]
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  case neg =>
    have hn : ¬ (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
    have ho := safe (by simp [routeCheck, hn])
    obtain ⟨l, he, hl⟩ := idle_landing g r ho.outstanding
    simp only [hp, hn, false_and, ite_false]
    exact .success l rfl he hl
  have pending : (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
  have add := add64 i.now r.pacer.pacing_interval_ns
  simp only [pending, hp, ite_true, true_and]
  by_cases fit : i.now.val + r.pacer.pacing_interval_ns.val ≤ maxU64
  case neg =>
    rw [ite_eq_right fit] at add
    have overflow : maxU64 < i.now.val + (senderConfig r).pacingIntervalNs := Nat.lt_of_not_ge fit
    exact .error _ (ite_eq_left overflow) (by simp only [add])
  rw [ite_eq_left fit] at add
  obtain ⟨next, hn, vn⟩ := add
  have value : i.now.val + (senderConfig r).pacingIntervalNs = next.val := vn.symm
  have fits : ¬maxU64 < next.val := Nat.not_lt.mpr (U64.le_max _)
  simp only [hn, within, value, fits, ite_false, UScalar.le_equiv, decide_eq_true_eq]
  have ho := safe (by simp only [routeCheck, pending, value, fits, and_false, ite_false])
  have reached := ho.pending pending
  simp only [within, value, decide_eq_true_eq, Option.isSome_map] at reached
  by_cases inside : next.val ≤ i.stop.val
  · rw [ite_eq_left inside] at reached
    have hw := (pending_domain_iff g r hp).mpr reached.1
    simp only [inside, ite_true, close_refines g r sent next hw reached.2, bind_ok]
    split
    · obtain ⟨l, he, hl⟩ := closed_landing g r next ho.outstanding
      exact .success l rfl he hl
    · obtain ⟨l, he, hl⟩ := armed_landing g r next (fun _ _ => hw) ho.outstanding
      exact .success l rfl he hl
  · simp only [inside, ite_false]
    rw [ite_eq_right inside] at reached
    obtain ⟨l, he, hl⟩ := stopped_landing g r next ho.outstanding reached
    exact .success l rfl he hl

end RoceTickProof
