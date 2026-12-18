import Proof.RoceTick.Ordinary

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

def disarm (r : RoceGenerator) : RoceGenerator :=
  {r with pacer_armed := false}

/-- The caller supplies the class block result from the host's PFC or
    link-credit state. The class takes precedence over the window. -/
def detect (paused : Bool) (r : RoceGenerator) : Result (Option TickPark) := do
  if paused then ok (some .ClassPaused)
  else if r.window_bytes != 0#u64 && r.next_psn < r.pacer.total_bytes then
    let blocked ← window_bound r
    if blocked then ok (some .WindowBlocked) else ok none
  else ok none

def blocked (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (why : TickPark) : Step Output :=
  complete r (some why) (idle i g r) (land g (marked r (some why)) .Blocked none none)

/-- Manual composition of the pure sender path at scalar.rs:5303–5495.
    The pair carries the materialized controller. Host lookup, controller
    advance, class lookup and the downstream event heap are separate. -/
def tick (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool) :
    Step Output := do
  let a := disarm r
  let reason ← detect paused a
  match reason with
  | some why => blocked i g a why
  | none => ordinary i g a

def policy (paused : Bool) (c : SenderConfig) (rate : Nat) (s : SenderState) : Option TickPark :=
  if paused then some .ClassPaused
  else if s.nextPsn < c.totalBytes ∧ windowBound c rate s then some .WindowBlocked
  else none

def reference (c : SenderConfig) (rate now due : Nat) (inside : Bool) (s : SenderState) :
    Option TickPark → SenderResult
  | some .ClassPaused => onPausedTick c rate s
  | some .WindowBlocked => onWindowBlockedTick c rate s
  | none => onTick c rate rate now due inside s

def tickCheck (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) :
    Option TickPark → Option scalar.ExecutionError
  | some _ => none
  | none => ordinaryCheck i g (disarm r)

structure Domain (c : SenderConfig) (s : SenderState) : Prop where
  mtu : 0 < c.mtuBytes
  window : WindowOK c
  ordered : Ordered s

theorem domain_valid (c : SenderConfig) (s : SenderState)
    (hc : validSenderConfig c) (hs : validSenderState c s) : Domain c s := by
  simp only [validSenderConfig, Bool.and_eq_true, decide_eq_true_eq] at hc
  have w := hc.1.2
  simp only [and_assoc] at hc
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs
  refine ⟨hc.1, ?_, hs.1, hs.1.trans hs.2.1⟩
  intro hv
  simp [hv] at w
  exact w.2

/-- On unvalidated windows the machine uses its own bounded window size. -/
def machineReason (paused : Bool) (r : RoceGenerator) : Option TickPark :=
  if paused then some .ClassPaused
  else if r.next_psn.val < r.pacer.total_bytes.val ∧ machineBound r then some .WindowBlocked
  else none

theorem detect_all (paused : Bool) (r : RoceGenerator) :
    detect paused (disarm r) = ok (machineReason paused r) := by
  cases paused
  case true => rfl
  have same : machineBound (disarm r) = machineBound r := rfl
  simp only [detect, machineReason, window_bound_all, bind_ok, same, Bool.false_eq_true, ite_false]
  by_cases hz : r.window_bytes.val = 0
  · simp [machineBound, machineWindow, senderConfig, disarm, hz]
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val <;>
    cases hb : machineBound r <;> simp [hz, hp, disarm]

def GateDomain (paused : Bool) (c : SenderConfig) (rate : Nat) (s : SenderState) : Prop :=
  paused = false → s.nextPsn < c.totalBytes → WindowAt c rate s

theorem detect_iff (paused : Bool) (g : FlowGeneratorState) (r : RoceGenerator) :
    detect paused (disarm r) = ok (policy paused (senderConfig r) r.controller.current_rate_bps.val
      (senderState g r)) ↔
    GateDomain paused (senderConfig r) r.controller.current_rate_bps.val (senderState g r) := by
  rw [detect_all]
  cases paused
  case true => simp [machineReason, policy, GateDomain]
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  case neg =>
    have hn : ¬ (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
    simp [machineReason, policy, GateDomain, hp, hn]
  have pending : (senderState g r).nextPsn < (senderConfig r).totalBytes := hp
  have agreement := (bound_agrees_iff g r).trans (pending_domain_iff g r hp)
  simp only [machineReason, policy, GateDomain, hp, pending, true_implies, true_and,
    Bool.false_eq_true, ite_false, ok.injEq, ← agreement]
  cases machineBound r <;>
    cases windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) <;> simp

theorem detect_refines (paused : Bool) (g : FlowGeneratorState) (r : RoceGenerator)
    (hw : WindowOK (senderConfig r)) :
    detect paused (disarm r) = ok (policy paused (senderConfig r)
      r.controller.current_rate_bps.val (senderState g r)) := by
  exact (detect_iff _ _ _).mpr (fun _ _ => hw.atState _ _)

private theorem restore {i : Input} {g : FlowGeneratorState} {r : RoceGenerator}
    {why : Option TickPark} {out : SenderResult} {o : Output}
    (m : Matches i g (disarm r) why out o) : Matches i g r why out o := by
  refine ⟨?_, m.reasonEq, m.rate, m.emissionEq, m.payload, m.seq, m.sourced, m.timer⟩
  have h := m.scheduled
  refine ⟨h.observed, ?_, ?_, h.flow, h.queryTime, h.next, h.departure, ?_⟩
  · rw [h.config]
    match why with | none | some .ClassPaused | some .WindowBlocked => rfl
  · rw [h.controller]
    match why with | none | some .ClassPaused | some .WindowBlocked => rfl
  · rw [h.parked]
    match why with | none | some .ClassPaused | some .WindowBlocked => rfl

theorem blocked_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (why : TickPark) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ o, blocked i g (disarm r) why = ok (.Ok o) ∧
      Matches i g r (some why) (reference (senderConfig r) r.controller.current_rate_bps.val
        i.now.val (controllerDue r.controller) (within i (senderConfig r))
        (senderState g r) (some why)) o := by
  have ho' : (marked (disarm r) (some why)).snd_una.val ≤ g.bytes_emitted.val := by
    cases why <;> exact ho
  obtain ⟨l, he, hs⟩ := idle_landing g (marked (disarm r) (some why)) ho'
  simp only [blocked, complete, he, bind_ok]
  refine ⟨_, rfl, restore ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · cases why <;> exact hs
  all_goals cases why <;> rfl

theorem paused_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ o, tick i g r true = ok (.Ok o) ∧ Matches i g r (some .ClassPaused)
      (onPausedTick (senderConfig r) r.controller.current_rate_bps.val (senderState g r)) o := by
  simp only [tick, detect, ite_true, bind_ok]
  exact blocked_refines i g r .ClassPaused ho

/-- Branch-specific preconditions. A class block skips window arithmetic.
    A blocked tick needs only an exact gate decision and a nonnegative
    mirror subtraction. On checked errors no post-state is required. -/
def TickDomain (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool) : Prop :=
  GateDomain paused (senderConfig r) r.controller.current_rate_bps.val (senderState g r) ∧
  match policy paused (senderConfig r) r.controller.current_rate_bps.val (senderState g r) with
  | some _ => r.snd_una.val ≤ g.bytes_emitted.val
  | none => OrdinaryDomain i g (disarm r)

theorem tick_domain (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool)
    (h : Domain (senderConfig r) (senderState g r)) : TickDomain i g r paused := by
  refine ⟨fun _ _ => h.window.atState _ _, ?_⟩
  split
  · exact h.ordered.outstanding
  · exact ordinary_domain i g (disarm r) h.mtu h.window
      ⟨h.ordered.progress, h.ordered.outstanding⟩

/-- Every checked failure is the first error in Scalar's program order.
    Otherwise the complete state, emission, stop query and host outputs agree. -/
theorem tick_guarded (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool)
    (h : TickDomain i g r paused) :
    let c := senderConfig r
    let rate := r.controller.current_rate_bps.val
    let s := senderState g r
    let reason := policy paused c rate s
    Agrees (tickCheck i g r reason) (tick i g r paused)
      (Matches i g r reason (reference c rate i.now.val (controllerDue r.controller)
        (within i c) s reason)) := by
  have gate := (detect_iff paused g r).mpr h.1
  have active := h.2
  simp only [tick, gate, bind_ok]
  cases hg : policy paused (senderConfig r) r.controller.current_rate_bps.val (senderState g r) with
  | some why =>
    rw [hg] at active
    obtain ⟨o, he, hm⟩ := blocked_refines i g r why active
    exact .success o rfl he hm
  | none =>
    rw [hg] at active
    have he : onTick (senderConfig r) r.controller.current_rate_bps.val
        r.controller.current_rate_bps.val i.now.val (controllerDue r.controller)
        (within i (senderConfig r)) (senderState g (disarm r)) =
      onTick (senderConfig r) r.controller.current_rate_bps.val r.controller.current_rate_bps.val
        i.now.val (controllerDue r.controller) (within i (senderConfig r)) (senderState g r) :=
      tick_pacer_overwritten _ _ _ _ _ (senderState g r)
        (senderState g (disarm r)).pacer (senderState g (disarm r)).nextTickNs
    simp only [reference, ← he]
    cases ordinary_refines i g (disarm r) active with
    | success o hc hr p => exact .success o hc hr (restore p)
    | error e hc hr => exact .error e hc hr

/-- A uniform sufficient domain, implied by valid sender configuration and state. -/
theorem tick_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool)
    (h : Domain (senderConfig r) (senderState g r)) :
    let c := senderConfig r
    let rate := r.controller.current_rate_bps.val
    let s := senderState g r
    let reason := policy paused c rate s
    Agrees (tickCheck i g r reason) (tick i g r paused)
      (Matches i g r reason (reference c rate i.now.val (controllerDue r.controller)
        (within i c) s reason)) := by
  exact tick_guarded _ _ _ _ (tick_domain i g r paused h)

end RoceTickProof
