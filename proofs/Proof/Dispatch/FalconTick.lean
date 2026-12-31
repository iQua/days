import Proof.Dispatch.FalconAlarm
import Proof.Dispatch.FalconDeadline

/-! # The pacing tick reads the endpoint and releases the card

A tick does not run the controller. It re-evaluates the need, the next turn,
and the deadline on the *same* sender. The test of the old arm is separate. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm
open FalconProof (senderAt sender_mut_ran)
open CardProof (ran)

variable {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {s : falcon.FalconSender}
  {c : scalar.host.pair.Context} {sel sel' : Option roce_selective.HostSelectiveRoceState}
  {ends ends' : Option image.SwiftHostReceivers} {t : scalar.qp.Timers} {rows rows' : scalar.host.RoceRows}

def releasedGenerator (g : image.FlowGeneratorState) : image.FlowGeneratorState :=
  { g with next_emission := { g.next_emission with status := .Blocked } }

/-- The result of the successful call, with the live bitmaps hidden. -/
theorem tick_endpoint (kind : g.kind = .Falcon h) (order : c.parent.key.time_ns.val ≤ c.stop_time_ns.val)
    (run : scalar.host.pair.tick c g (sel, ends) rows = ok (.Ok t, g', (sel', ends'), rows')) :
    sel' = sel ∧ ends' = ends ∧ rows' = rows ∧ scalar.card.waits g = ok false ∧
    CardProof.Due c g h.pacer_armed h.pacing_timer_payload ∧
    scalar.host.pair.tick (muted c) g (sel, withoutBitmaps ends) ⟨none, none⟩ =
      ok (.Ok t, g', (sel, withoutBitmaps ends), ⟨none, none⟩) ∧
    ∃ s h', senderAt ends g.flow = some s ∧
      FalconSettled (releasedGenerator g) { h with pacer_armed := false } s c.parent.key.time_ns c.stop_time_ns t g' h' := by
  unfold scalar.host.pair.tick at run
  simp only [kind, uncurry] at run
  obtain ⟨res, asked, run⟩ := ran run
  pass run as u
  have due := CardProof.expected_spec asked
  obtain ⟨⟨o, g₁, store⟩, ticked, run⟩ := ran run
  try dsimp only [uncurry_apply_pair] at run
  cases o with
  | none => obtain ⟨_, _, run⟩ := ran run; cases CardProof.same run
  | some r =>
    cases CardProof.same run
    unfold scalar.host.falcon.tick at ticked
    obtain ⟨⟨o', back⟩, look, ticked⟩ := ran ticked
    cases o' with
    | none => cases CardProof.same ticked
    | some s =>
      obtain ⟨found, _, keep⟩ := sender_mut_ran look
      have returned := (keep s rfl).1
      try dsimp only [uncurry_apply_pair] at ticked
      obtain ⟨⟨next, armed⟩, freed, ticked⟩ := ran ticked
      cases CardProof.same freed
      try dsimp only [uncurry_apply_pair] at ticked
      obtain ⟨⟨r, g₂⟩, settled, ticked⟩ := ran ticked
      cases CardProof.same ticked
      obtain ⟨h', result⟩ := settled_of order settled
      have put : PutTx g.flow s s ends ends := ⟨back, look, returned.symm⟩
      obtain ⟨back', read, same'⟩ := put.private_part.2.2
      refine ⟨rfl, returned, rfl, by simp [scalar.card.waits, kind, due.armed],
        due, ?_, s, h', found.symm, result⟩
      unfold scalar.host.pair.tick
      simp only [kind, uncurry, (expected_quiet asked).2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        scalar.host.falcon.tick, read, scalar.card.release]
      simp only [kind] at settled
      simp only [muted, settled, bind_ok, ← same']
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      rfl

theorem FalconSettled.tick_spares {now stop : U64} (kind : g.kind = .Falcon h)
    (old : Idle g → FalconCovered s)
    (step : FalconSettled (releasedGenerator g) { h with pacer_armed := false } s now stop t g' h') :
    Spares sel g ⟨g', sel, t.tick_ns, t.timer_ns⟩ := by
  refine ⟨?_, rfl, fun _ => id, ?_, fun idle => (step.finished (by simp [Idle, releasedGenerator])).mpr (old idle)⟩
  · simp only [fixedOf, kind, step.kind, step.flow, releasedGenerator]
    rw [step.handle]
  · simp [Counted, step.kind]

/-- What the host knows about the sender when its token is selected. -/
def AlarmReady (x : Rust) (node : image.NodeDescriptor) (flow : event.FlowId) (a : Raw) : Prop :=
  ∀ {state : image.HostState} {g : image.FlowGeneratorState},
    (states x.hosts)[node.state_slot.val]? = some state → g ∈ state.generators.val → g.flow = flow →
    ∃ h s, g.kind = .Falcon h ∧ senderAt state.swift_receivers g.flow = some s ∧
      (Idle g → FalconCovered s) ∧ Deadline s h.timer_ns a.key.time_ns.val x.image.stop_time_ns.val

/-- The timer rule needs the deadline before this tick. In a saved image the
    validator bounds a clamped timeout by the first event. -/
theorem falcon_tick_rung {sentBits : SentBits} {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {flow : event.FlowId} {blank out : Children} (real : Real (hostStorage sentBits) x) (still : Still x.image x)
    (owner : node.id = a.target) (names : flow.val = flowOf a) (time : a.kind = .PacingTimer)
    (order : a.key.time_ns.val ≤ x.image.stop_time_ns.val) (before : AlarmReady x node flow a)
    (run : scalar.host.pair.TransitionState.host_pair_tick x node a flow blank = ok (.Ok (), y, out)) :
    DoesRing sentBits (falconRings flowOf) x y node a blank out := by
  refine kept_tick_rung real still owner (fun {state i g position back c cls sel1 ends rows timers g1} L prio quiet ran => ?_) run
  have own := L.owns still
  obtain ⟨h, s, kind, found, covered, clock⟩ := before L.state (List.mem_of_getElem? L.generator) own
  have parent : c.parent = a := congrArg (fun ctx => ctx.parent) quiet
  have stop : c.stop_time_ns = x.image.stop_time_ns := congrArg (fun ctx => ctx.stop_time_ns) quiet
  obtain ⟨rfl, rfl, rfl, waits, _, same, _, h', read, step⟩ := tick_endpoint kind (by rwa [parent, stop]) ran
  cases found.symm.trans read
  rw [parent, stop] at step
  have keeps := Deadline.kept (h := { h with pacer_armed := false }) clock step
  rw [quiet, ← own] at same
  rw [← own] at prio
  refine ⟨rfl, keeps.2.1, step.flow, waits, fun after placed =>
    ⟨flow, position, i, g, h, some ⟨g1, withoutBitmaps state.swift_receivers, timers⟩,
      names, L.index, L.first, L.generator, own, kind, .tick time prio same keeps.2.1, rfl, placed, rfl, ?_, rfl⟩⟩
  exact FalconSettled.tick_spares kind covered step

end DispatchProof.HostArm
