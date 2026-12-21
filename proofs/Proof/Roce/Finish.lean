import Proof.Roce.Reschedule

/-! A stopped tick remains visible but is never enqueued. A window
floor is present precisely on the separate window-parked path. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState status pacerFor)

def readyView (g : FlowGeneratorState) (r : RoceGenerator) (k : GeneratorStatus) : SenderState :=
  settle (senderConfig r) r.controller.current_rate_bps.val (senderState (updateStatus g k) r)
    (status k)

def mirrors (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  g.feedback.outstanding_bytes.val = RoceSpec.outstanding (senderState g r) ∧
  g.feedback.unacknowledged_bytes.val = RoceSpec.outstanding (senderState g r)

theorem settle_with (g : FlowGeneratorState) (r : RoceGenerator) (k : GeneratorStatus)
    (varOk : variableOk r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ j, settle_roce_sender g r k = ok j ∧ senderState j r = readyView g r k ∧
      mirrors j r ∧ j.kind = g.kind ∧ j.flow = g.flow ∧
      windowFloor j r = windowFloor g r := by
  have h : settleDomain r := fun _ _ hp _ => boundDomain_pending r varOk hp
  obtain ⟨j, hj, view, _, _⟩ := settle_sender_refines (updateStatus g k) r h ho
  obtain ⟨n, hk, vn⟩ := settle_sender_all (updateStatus g k) r k ho
  change settle_roce_sender (updateStatus g k) r k = ok j at hj
  rw [hk] at hj
  simp only [ok.injEq] at hj
  subst j
  obtain ⟨m, he, vm⟩ := settle_sender_all g r k ho
  have same : n = m := by rw [UScalar.eq_equiv]; exact vn.trans vm.symm
  subst n
  exact ⟨_, he, view, ⟨vm, vm⟩, rfl, rfl, rfl⟩

def pendingTick (s : SenderState) : Option Nat :=
  if s.pacer = .armed then s.nextTickNs else none

def finishAt (g : FlowGeneratorState) (r : RoceGenerator) (e : Option RoceEmission)
    (now stop : U64) : SenderResult :=
  finishTick (senderConfig r) r.controller.current_rate_bps.val now.val
    (controllerDue r.controller) (decide (now.val + r.pacer.pacing_interval_ns.val ≤ stop.val))
    (senderState g r) (e.map emitted)

structure Scheduled (g : FlowGeneratorState) (r : RoceGenerator) (out : SenderResult)
    (j : FlowGeneratorState) (a : RoceGenerator) (k : GeneratorStatus) (t : Option U64) : Prop where
  view : readyView j a k = out.state
  floor : windowFloor j a = RoceSpec.tickFloor (senderConfig r) 0 false false out
  tick : t.map UScalar.val = pendingTick out.state
  config : senderConfig a = senderConfig r
  control : a.controller = r.controller
  token : a.pacing_timer_payload = r.pacing_timer_payload
  kind : j.kind = g.kind
  flow : j.flow = g.flow
  outstanding : a.snd_una.val ≤ j.bytes_emitted.val

theorem no_more_data (g : FlowGeneratorState) (r : RoceGenerator) (e : Option RoceEmission)
    (now stop : U64) (done : r.pacer.total_bytes.val ≤ r.next_psn.val)
    (off : r.pacer_armed = false) (clear : r.window_parked = false)
    (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    Scheduled g r (finishAt g r e now stop) g r .Blocked none := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ho⟩
  all_goals
    simp only [finishAt, finishTick, show (senderState g r).nextPsn = r.next_psn.val from rfl,
      show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl, Nat.not_lt.mpr done,
      ite_false]
    by_cases completed : r.pacer.total_bytes.val ≤ r.snd_una.val <;>
      simp [readyView, pendingTick, windowFloor, RoceSpec.tickFloor, senderState, senderConfig,
        updateStatus, status, off, clear, pacerFor, settle, completed] <;> rfl

theorem next_view (g : FlowGeneratorState) (r : RoceGenerator) (t : U64)
    (off : r.pacer_armed = false) (incomplete : r.snd_una.val < r.pacer.total_bytes.val) :
    let c := senderConfig r
    let rate := r.controller.current_rate_bps.val
    let s := senderState g r
    readyView (timed g t) r .Stopped =
        settle c rate {s with pacer := .stopped, nextTickNs := some t.val} .stopped ∧
    readyView (timed g t) {r with window_parked := true} .Blocked =
        settle c rate {s with pacer := .parked, nextTickNs := none} .blocked ∧
    readyView (timed g t) {r with pacer_armed := true} .Blocked =
        settle c rate {s with pacer := .armed, nextTickNs := some t.val} .blocked := by
  simp only [readyView, senderState, updateStatus, timed, off, status, pacerFor, settle,
    senderConfig, ge_iff_le, Nat.not_le.mpr incomplete]
  exact ⟨rfl, rfl, rfl⟩

/-- With another packet remaining, every branch asks the same stop
question. The answer and the close rule determine which of the visible
tick, independent floor and queued tick are present. -/
theorem next_schedule (g : FlowGeneratorState) (r : RoceGenerator) (flow : FlowId)
    (e : Option RoceEmission) (now stop t : U64)
    (off : r.pacer_armed = false) (clear : r.window_parked = false)
    (varOk : variableOk r) (ho : r.snd_una.val ≤ g.bytes_emitted.val)
    (live : e.isSome = true → r.snd_una.val < g.bytes_emitted.val)
    (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (incomplete : r.snd_una.val < r.pacer.total_bytes.val)
    (ht : U64.checked_add now r.pacer.pacing_interval_ns = some t)
    (vt : t.val = now.val + r.pacer.pacing_interval_ns.val) :
    ∃ k tick j a, qp.reschedule g r flow e now stop = ok (.Ok (k, tick), j, a) ∧
      Scheduled g r (finishAt g r e now stop) j a k tick := by
  rw [reschedule_next g r flow e now stop t hp varOk live ht]
  obtain ⟨stopped, closed, armed⟩ := next_view g r t off incomplete
  simp only [choose, finishAt, finishTick,
    show (senderState g r).nextPsn = r.next_psn.val from rfl,
    show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
    show (senderConfig r).pacingIntervalNs = r.pacer.pacing_interval_ns.val from rfl,
    hp, ite_true, ← vt, decide_eq_true_eq]
  by_cases inside : t.val ≤ stop.val
  · simp only [inside, ite_true]
    by_cases park : closeAt g r t e = true
    · rw [ite_eq_left park]
      unfold closeAt closes at park
      rw [ite_eq_left park]
      refine ⟨_, _, _, _, rfl, closed, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ho⟩
      all_goals simp [windowFloor, RoceSpec.tickFloor, pendingTick, timed, settle, senderState,
        senderConfig, hp, Nat.not_le.mpr incomplete]
    · rw [ite_eq_right park]
      unfold closeAt closes at park
      rw [ite_eq_right park]
      refine ⟨_, _, _, _, rfl, armed, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ho⟩
      all_goals simp [windowFloor, RoceSpec.tickFloor, pendingTick, clear, settle]
  · simp only [inside, ite_false]
    refine ⟨_, _, _, _, rfl, stopped, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ho⟩
    all_goals simp [windowFloor, RoceSpec.tickFloor, pendingTick, clear, settle, senderState,
      senderConfig, Nat.not_le.mpr incomplete]

def advanceFits (c : SenderConfig) (s : SenderState) (now : Nat) : Prop :=
  s.nextPsn < c.totalBytes → now + c.pacingIntervalNs ≤ maxU64

theorem schedule_tick (g : FlowGeneratorState) (r : RoceGenerator) (flow : FlowId)
    (e : Option RoceEmission) (now stop : U64)
    (off : r.pacer_armed = false) (clear : r.window_parked = false)
    (varOk : variableOk r) (ho : r.snd_una.val ≤ g.bytes_emitted.val)
    (live : e.isSome = true → r.snd_una.val < g.bytes_emitted.val)
    (incomplete : r.next_psn.val < r.pacer.total_bytes.val → r.snd_una.val < r.pacer.total_bytes.val)
    (fits : advanceFits (senderConfig r) (senderState g r) now.val) :
    ∃ k tick j a, qp.reschedule g r flow e now stop = ok (.Ok (k, tick), j, a) ∧
      Scheduled g r (finishAt g r e now stop) j a k tick := by
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  · have ht := check_add now r.pacer.pacing_interval_ns
    rw [ite_eq_left (show now.val + r.pacer.pacing_interval_ns.val ≤ maxU64 from fits hp)] at ht
    obtain ⟨t, ht, vt⟩ := ht
    exact next_schedule g r flow e now stop t off clear varOk ho live hp (incomplete hp) ht vt
  · have done := Nat.le_of_not_gt hp
    exact ⟨_, _, _, _, reschedule_done g r flow e now stop done,
      no_more_data g r e now stop done off clear ho⟩

end RoceProof
