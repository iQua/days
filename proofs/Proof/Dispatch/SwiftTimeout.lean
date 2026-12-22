import Proof.Dispatch.HostTimeout
import Proof.Swift.Sender

/-! # The Swift timeout on the shipped code

`swiftQp` is Swift's part of the arm: the shipped `swift::on_timeout`, run on
the pair when the token and the deadline match. `swiftQp_refines` gives its
meaning in the specification of Falcon §10.3.2. The Swift row proves that
function on its own extraction, and `on_timeout_shared` says that both
extractions give the same function. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-- The timer of the pair is armed for this event. -/
def SwiftDue (q : image.SwiftGenerator) (g : image.FlowGeneratorState) (a : Raw) : Prop :=
  swift.live_timeout q g.bytes_emitted a.key.time_ns = ok true ∧ q.pacing_timer_payload = a.payload

/-- **Swift's timeout of one pair.** The host's link state stays: a parked pair
    carries its own flag. -/
def swiftQp : Qp := fun net _ pfc sel _ g a out =>
  ∃ q, g.kind = .Swift q ∧
    match out with
    | none => ¬SwiftDue q g a
    | some new => SwiftDue q g a ∧ ∃ step q' departs status,
        swift.on_timeout q g.bytes_emitted g.next_emission.departure_time_ns g.next_emission.status
          net.stop_time_ns a.key.time_ns = ok (.Ok step, q', departs, status) ∧
        new = { generator := { g with
                  next_emission := { g.next_emission with status := status, departure_time_ns := departs }
                  kind := .Swift q' }
                pfc := pfc, selective := sel, tick := step.pace_timer_ns, deadline := some step.new_rto_ns }

theorem swiftQp_unique {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : swiftQp net flow pfc sel position g a out)
    (right : swiftQp net flow pfc sel position g a out') : out = out' := by
  obtain ⟨q, kind, left⟩ := left
  obtain ⟨q', kind', right⟩ := right
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  cases out <;> cases out' <;> dsimp only at left right
  · rfl
  · exact absurd right.1 left
  · exact absurd left.1 right
  · obtain ⟨_, step, r, t, st, run, rfl⟩ := left
    obtain ⟨_, step', r', t', st', run', rfl⟩ := right
    have eq := same (run.symm.trans run')
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    rfl

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The scalar wrapper runs `swift::on_timeout` and stores its result. -/
private theorem stepped {node : event.NodeId} {a : Raw} {flow : event.FlowId} {stop : U64} {full : Bool}
    {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {out : scalar.swift.TimeoutOut}
    (run : scalar.swift.timeout node a flow stop full g q = ok (.Ok out, g', q')) :
    ∃ step departs status,
      swift.on_timeout q g.bytes_emitted g.next_emission.departure_time_ns g.next_emission.status
        stop a.key.time_ns = ok (.Ok step, q', departs, status) ∧
      g' = { g with
        next_emission := { g.next_emission with status := status, departure_time_ns := departs }
        kind := .Swift q' } ∧
      out.pace_timer_ns = step.pace_timer_ns ∧ out.new_rto_ns = step.new_rto_ns := by
  unfold scalar.swift.timeout at run
  obtain ⟨⟨r, q1, departs, status⟩, step, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e =>
    obtain ⟨r1, mapped, run⟩ := bound run
    obtain ⟨e', rfl⟩ : ∃ e', r1 = .Err e' := by
      simp only [core.result.Result.map_err] at mapped
      obtain ⟨e', _, mapped⟩ := bound mapped
      exact ⟨e', (same mapped).symm⟩
    simp at run
  | Ok val =>
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    split at run <;> cases same run <;> exact ⟨val, departs, status, step, rfl, rfl, rfl⟩

/-- **`host_swift_timeout` on the shipped code.** -/
theorem swift_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_swift_timeout x node a blank = ok (.Ok (), y, out)) :
    ∃ R N ops seq, Rung sentBits x y node.state_slot.val a R N ops seq blank out ∧
      Renews flowOf swiftQp .host R.rest a N.rest ops := by
  unfold scalar.host.timeout.TransitionState.host_swift_timeout at run
  obtain ⟨⟨r, x1, record, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  -- The records of the run, after the pair's step.
  obtain ⟨transitions, rfl, rfl⟩ : ∃ transitions, y = { x1 with mechanism_transitions := transitions } ∧
      out = out1 := by
    obtain ⟨x2, checked, run⟩ := bound run
    have still : x2 = x1 := by
      cases armed with
      | true => simpa using checked.symm
      | false =>
        simp only [Bool.false_eq_true, ite_false] at checked
        obtain ⟨_, _, checked⟩ := bound checked
        exact (same checked).symm
    rw [still] at run
    cases record with
    | none => cases same run; exact ⟨_, rfl, rfl⟩
    | some row =>
      obtain ⟨v, _, run⟩ := bound run
      cases same run; exact ⟨v, rfl, rfl⟩
  clear run
  unfold scalar.host.timeout.TransitionState.swift_expire at expire
  obtain ⟨r, read, expire⟩ := bound expire
  cases r with
  | Err e => simp at expire
  | Ok packet =>
  obtain ⟨e, stored, rfl⟩ := packet_read real.store read
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at expire
  obtain ⟨full, _, expire⟩ := bound expire
  obtain ⟨⟨r1, back⟩, borrow, expire⟩ := bound expire
  simp only [uncurry] at expire
  cases r1 with
  | Err e => cases same expire
  | Ok o =>
  cases o with
  | none => cases same expire
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent real.whole borrow
  simp only at expire
  have step : ∀ {out rest ops}, swiftQp x.image e.descriptor.flow (unrecorded s.pfc) s.roce_selective position g a out →
      (match out with
        | none => rest = (lender sentBits x node.state_slot.val s).rest ∧ ops = []
        | some new => ops = Alarm.timers new.tick new.deadline ∧
          rest = { (lender sentBits x node.state_slot.val s).rest with state := { erase s with
            generators := s.generators.set position new.generator, pfc := new.pfc
            roce_selective := new.selective } }) →
      Renews flowOf swiftQp .host (lender sentBits x node.state_slot.val s).rest a rest ops := by
    intro out rest ops step result
    refine ⟨e.descriptor.flow, position, i, g, out, known e stored, L.index, L.first, L.generator, step, ?_⟩
    cases out with
    | none => exact result
    | some new => exact result
  have g_eq : (SourceTick.view s g x.packets).generator = g := rfl
  rw [g_eq] at expire
  cases kind : g.kind <;> simp only [kind] at expire
  case Swift q =>
    obtain ⟨live, due, expire⟩ := bound expire
    have quiet : ¬SwiftDue q g a → x1 = back (.Ok (some (position, SourceTick.view s g x.packets))) →
        out = blank → ∃ R N ops seq,
          Rung sentBits x { x1 with mechanism_transitions := transitions } node.state_slot.val a R N ops seq blank out ∧
          Renews flowOf swiftQp .host R.rest a N.rest ops := by
      rintro stale rfl rfl
      exact ⟨_, _, _, _, (L.stale real).logged, step (out := none) ⟨q, kind, stale⟩ ⟨rfl, rfl⟩⟩
    cases live with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at expire
      cases same expire
      refine quiet (fun due' => ?_) rfl rfl
      have := same (due.symm.trans due'.1)
      cases this
    | true =>
      simp only [ite_true] at expire
      obtain ⟨other, compared, expire⟩ := bound expire
      have value : other = decide (q.pacing_timer_payload ≠ a.payload) := by
        rw [SourceProof.ne_payload] at compared
        exact (same compared).symm
      cases other with
      | true =>
        simp only [ite_true] at expire
        cases same expire
        exact quiet (fun due' => (of_decide_eq_true value.symm) due'.2) rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false] at expire
        have token : q.pacing_timer_payload = a.payload := by
          by_contra ne; simp [ne] at value
        obtain ⟨⟨r2, g', q'⟩, ran, expire⟩ := bound expire
        cases r2 with
        | Err e => simp at expire
        | Ok new =>
        simp only [bind_ok, uncurry] at expire
        obtain ⟨⟨r3, cursor, out2⟩, sent, expire⟩ := bound expire
        cases r3 with
        | Err e => simp at expire
        | Ok _ =>
        simp only [bind_ok, uncurry] at expire
        cases same expire
        obtain ⟨done, departs, status, inner, rfl, tick, deadline⟩ := stepped ran
        rw [owner] at sent
        obtain ⟨N, E, rest⟩ := L.live (y := { back _ with mechanism_transitions := transitions }) real
          (pfc := s.pfc) (sel := s.roce_selective) (transitions := transitions) (g' := { g with
            next_emission := { g.next_emission with status := status, departure_time_ns := departs }
            kind := .Swift q' }) rfl rfl sent rfl
        refine ⟨_, N, _, _, E, step (out := some _) ⟨q, kind, ⟨due, token⟩, done, q', departs, status,
          inner, rfl⟩ ⟨by rw [tick, deadline], rest⟩⟩
  all_goals cases same expire

/-! ## The specification of the step -/

/-- The Swift row and the dispatcher extract the same function. -/
theorem live_timeout_shared : RustSwift.swift.live_timeout = swift.live_timeout := rfl
theorem on_timeout_shared : RustSwift.swift.on_timeout = swift.on_timeout := by
  -- Three constants of the module are irreducible.
  with_unfolding_all rfl

/-- **A live Swift timeout is the specification's.** The pair's state becomes the
    state of `SwiftSpec.onTimeout`, and the deadline and the pacing tick are the
    specification's. -/
theorem swiftQp_refines {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {a : Raw} {new : Renewal}
    (step : swiftQp net flow pfc sel position g a (some new)) (kind : g.kind = .Swift q)
    (valid : SwiftProof.SenderInv q) :
    ∃ q' result deadline, new.generator.kind = .Swift q' ∧ new.deadline = some deadline ∧
      SwiftSpec.onTimeout (SwiftProof.senderConfigOf q)
        (SwiftProof.senderStateOf q g.bytes_emitted g.packets_emitted g.next_emission.departure_time_ns
          g.next_emission.status) net.stop_time_ns.val a.key.time_ns.val = .ok result ∧
      SwiftProof.senderConfigOf q' = SwiftProof.senderConfigOf q ∧
      SwiftProof.senderStateOf q' new.generator.bytes_emitted new.generator.packets_emitted
        new.generator.next_emission.departure_time_ns new.generator.next_emission.status = result.state ∧
      deadline.val = result.newRtoNs ∧ new.tick.map (·.val) = result.paceTimerNs ∧
      SwiftProof.SenderInv q' := by
  obtain ⟨q0, kind', _, out, q', departs, status, late, rfl⟩ := step
  obtain rfl : q = q0 := by simpa using kind.symm.trans kind'
  obtain ⟨res, s', nt', st', late', spec⟩ := SwiftProof.on_timeout_refines q g.bytes_emitted
    g.packets_emitted g.next_emission.departure_time_ns g.next_emission.status net.stop_time_ns
    a.key.time_ns valid
  rw [on_timeout_shared] at late'
  have e := same (late.symm.trans late')
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  cases meaning : SwiftSpec.onTimeout (SwiftProof.senderConfigOf q)
      (SwiftProof.senderStateOf q g.bytes_emitted g.packets_emitted g.next_emission.departure_time_ns
        g.next_emission.status) net.stop_time_ns.val a.key.time_ns.val with
  | error e => rw [meaning] at spec; exact spec.elim
  | ok result =>
    rw [meaning] at spec
    obtain ⟨config, state, deadline, tick, valid'⟩ := spec
    exact ⟨q', result, out.new_rto_ns, rfl, rfl, rfl, config, state, deadline, tick, valid'⟩

end DispatchProof.HostArm
