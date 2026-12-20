import Proof.Roce.PulseTick

/-! The charged timer counts are the actual fields passed to emission.
A past-stop proposal contributes no child. Retransmission and first
transmission have the same one-packet bound. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

theorem tick_pulse (c : SenderConfig) (s : SenderState) (rate n due stop phase : Nat)
    (mtu : 0 < c.mtuBytes) (order : s.sndUna ≤ s.nextPsn) (ht : timedRight c s)
    (armed : pendingTick s = some n) :
    let out := RoceSpec.tick c s rate n due stop false
    let b := decide (s.nextPsn < c.totalBytes ∧ windowBound c rate s)
    let y := tickClocks c n b out
    Pulse c stop (clocksOf s none) y n phase (n + 1)
      ⟨charge b, (pendingTick out.state).isSome.toNat, 0, tickCost c s out.emission⟩ ∧
    out.emission.isSome.toNat ≤ charge b := by
  simp only [RoceSpec.tick, Bool.false_eq_true, ite_false]
  split
  · rename_i block
    have silent : pendingTick (onWindowBlockedTick c rate s).state = none := by
      rw [onWindowBlockedTick]
      exact (settle_pending _ _ _ _).trans rfl
    rw [decide_eq_true block, silent]
    exact ⟨blocked_pulse c s rate n stop phase armed block.2, le_rfl⟩
  · rename_i openWindow
    rw [decide_eq_false openWindow]
    obtain ⟨step, time⟩ := open_pulse c s rate n due stop phase mtu order ht armed
    rw [time] at step
    exact ⟨step, by unfold charge; simp; exact Bool.toNat_le _⟩

open Aeneas Aeneas.Std RustTime RustTime.image RustTime.scalar RustTime.event RustTime.dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (Armed)

theorem armed_clock {parent : Event} {g : FlowGeneratorState} {r : RoceGenerator}
    (h : Armed parent g r) :
    pendingTick (senderState g r) = some parent.key.time_ns.val := by
  simp [pendingTick, senderState, PfcControl.Grid.pacerFor, h.tick, h.time]

theorem Paced.pulse {parent : Event} {g post : FlowGeneratorState} {prior a : RoceGenerator}
    {ctrl : DcqcnController} {next sourced count k v stop : U64} {tick : qp.Tick}
    {priority : U8} (phase : Nat)
    (armed : Armed parent g prior) (clear : prior.window_parked = false)
    (ord : Sequence g prior) (same : ctrl.config = prior.controller.config)
    (step : Paced g (consumed prior ctrl) next sourced parent.target count parent.key.time_ns
      priority (hostTick g prior ctrl parent stop false) tick post a k v) :
    let paid := charge (decide (held g (consumed prior ctrl)))
    let bill := Usage.mk paid tick.tick_ns.isSome.toNat 0 tick.timer_ns.isSome.toNat
    Pulse (senderConfig prior) stop.val (initialState g prior) (initialState post a)
      parent.key.time_ns.val phase (parent.key.time_ns.val + 1) bill ∧
      tick.emission.isSome.toNat ≤ paid := by
  let out := hostTick g prior ctrl parent stop false
  have pulse := tick_pulse (senderConfig prior) (senderState g prior) ctrl.current_rate_bps.val
    parent.key.time_ns.val (controllerDue ctrl) stop.val phase ord.mtu ord.una
    (timed_right g prior) (armed_clock armed)
  have he : (decide (held g (consumed prior ctrl))) =
      decide ((senderState g prior).nextPsn < (senderConfig prior).totalBytes ∧
        windowBound (senderConfig prior) ctrl.current_rate_bps.val (senderState g prior)) := by
    apply decide_eq_decide.mpr
    rw [held, consumed_config prior ctrl same]
    exact Iff.rfl
  have installed : tick.timer_ns.isSome.toNat =
      tickCost (senderConfig prior) (senderState g prior) out.emission := by
    rw [← Option.isSome_map (f := UScalar.val) (x := tick.timer_ns), step.timeout]
    change (if out.emission.isSome then sendTimer g prior parent.key.time_ns else none).isSome.toNat = _
    simp only [tickCost, sendTimer, armOnSend, senderState, senderConfig]
    split_ifs <;> grind
  have sent : tick.emission.isSome = out.emission.isSome := by
    rw [← Option.isSome_map (f := emitted), step.packet]
  have pace : tick.tick_ns.isSome = (pendingTick out.state).isSome := by
    rw [← Option.isSome_map (f := UScalar.val), step.pace]
  have floor := step.floor
  rw [consumed_config prior ctrl same] at floor
  dsimp only
  rw [initialState, initialState, step.view, floor, installed, pace, sent, he,
    show windowFloor g prior = none by simp [windowFloor, clear]]
  exact pulse

end RoceProof
