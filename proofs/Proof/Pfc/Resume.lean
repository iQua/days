import Proof.Pfc.Advance

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.dcqcn RustTime.mechanism_trace
open LeanGuard.Days DcqcnProof

abbrev Priority (T : Type) :=
  core.ops.function.Fn T event.FlowId (core.result.Result U8 scalar.ExecutionError)

/-- Relate a selected generator to its independent queue-pair input. Neither
the time of the next tick nor any post-state is prescribed. -/
structure PairView (g : FlowGeneratorState) (r : RoceGenerator) (q : Pair) (now : Nat) : Prop where
  kind : g.kind = .Roce r
  parked : Grid.Input g r q.parked
  config : q.config = Grid.senderConfig r
  before : q.before = Grid.senderState g r
  control : q.control = cfg r.controller.config
  rate : q.rate = state r.controller
  valid : WhenDue r.controller now

/-- All per-generator mutations and the row suffix for one successful
restart. The controller state is accounted for even if its rate is inert.
The order here is rate row (when due), then exactly one sender row. -/
def Installed (parent : event.Event) (g t : FlowGeneratorState) (e : Effect)
    (rows : List MechanismTransitionRecord) : Prop :=
  ∃ (r s : RoceGenerator) (before after : roce.RoceSenderView) (due : U64) (priority : U8)
      (changes : List MechanismTransitionRecord),
    g.kind = .Roce r ∧ t.kind = .Roce s ∧
    s = {r with controller := s.controller, pacer_armed := e.restart.armed} ∧
    s.controller.config = r.controller.config ∧ state s.controller = e.controller ∧
    t = {g with
      kind := .Roce s
      next_emission := {g.next_emission with
        status := t.next_emission.status, departure_time_ns := t.next_emission.departure_time_ns}
      feedback := {g.feedback with
        outstanding_bytes := t.feedback.outstanding_bytes
        unacknowledged_bytes := t.feedback.outstanding_bytes}} ∧
    t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
    t.next_emission.departure_time_ns.val = e.restart.tick ∧
    Grid.senderState t s = e.sender ∧
    Grid.senderView before = e.pair.before ∧ Grid.senderView after = e.sender ∧
    priority.val = e.pair.parked.priority ∧
    due.val = min (Dcqcn.increaseDue e.controller) (Dcqcn.decreaseDue e.controller) ∧
    RateRows parent g.flow r.controller s.controller e.counts changes ∧
    rows = changes ++ [.Roce (.Sender (Grid.resumeRecord parent.key parent.target
      g.flow priority s before after due))]

def timerRequest (t : Timer) : Request := .timer t.2.val t.1.val

def scheduled (r : Restart) : Option Request :=
  if r.armed then some (.timer r.tick r.pair.token) else none

variable {T : Type} {read : Priority T} {ctx : T} {g : FlowGeneratorState}
  {r : RoceGenerator} {q : Pair} {parent : event.Event}

private theorem advanced (inp : Grid.Input g r q.parked) {d : DcqcnController}
    (fixed : d.config = r.controller.config) :
    Grid.Input g {r with controller := d} q.parked := by
  exact ⟨inp.flow, inp.token, inp.anchor, inp.interval, inp.positive, inp.unarmed, inp.noWindow,
    inp.unstopped, inp.pending, inp.unfinished, inp.outstanding,
    fun h => by simpa only [fixed] using inp.maximum h⟩

private theorem timer (tick : Option U64) (s : RoceGenerator) :
    core.option.Option.map
      (scalar.pfc.resume.restart_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64PairPayloadIdU64
        read) tick s.pacing_timer_payload =
      ok (tick.map fun time => (s.pacing_timer_payload, time)) := by
  cases tick <;> simp [core.option.Option.map,
    scalar.pfc.resume.restart_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64PairPayloadIdU64.call_once]

/-- The actual host restart, including the first failed word operation.
On error the caller discards all accumulated resume rows. -/
theorem restart_one_refines (stop : U64) (records : Records)
    (view : PairView g r q parent.key.time_ns.val)
    (priority : ∃ p, read.call ctx g.flow = ok (.Ok p) ∧ p.val = q.parked.priority)
    (room : records.val.length + 2 ≤ Usize.max) :
    let e := q.resume parent.key.time_ns.val stop.val
    ∃ result t out, scalar.pfc.resume.restart_one read parent stop g none ctx records =
        ok (result, t, out) ∧
      if e.restart.tick ≤ maxWord then
        ∃ token rows, result = .Ok token ∧ token.map timerRequest = scheduled e.restart ∧
          out.val = records.val ++ rows ∧ rows.length ≤ 2 ∧ Installed parent g t e rows
      else result = .Err (.GeneratorTimeOverflow g.flow) ∧ t = g := by
  let now := parent.key.time_ns
  let e := q.resume now.val stop.val
  have live : decide (r.snd_una >= r.pacer.total_bytes) = false := by
    simp [Nat.not_le_of_lt view.parked.unfinished]
  obtain ⟨before, initial, vbefore⟩ := Grid.sender_view_refines g r
  obtain ⟨d, mid, changes, advance, fixed, rate, midval, small, trace⟩ :=
    advance_refines parent g.flow r.controller records (by omega) view.valid
  have inp := advanced view.parked fixed
  simp only [scalar.pfc.resume.restart_one, scalar.selective.find_sender, view.kind, initial, live,
    advance, bind_ok]
  by_cases fits : e.restart.tick ≤ maxWord
  · obtain ⟨tick, g', s, t, restart, settle, result⟩ := Grid.resume_refines now stop inp fits
    let installed := {t with kind := FlowGeneratorKind.Roce s}
    obtain ⟨p, hp, pc⟩ := priority
    obtain ⟨after, final, vafter⟩ := Grid.sender_view_refines installed s
    obtain ⟨due, hd, hval⟩ := due_ns_refines s.controller
    have sender := Grid.sender_record parent.key parent.target g.flow p s before after hd
    let row : MechanismTransitionRecord := .Roce (.Sender
      (Grid.resumeRecord parent.key parent.target g.flow p s before after due))
    obtain ⟨out, push, written⟩ := Protocols.success (alloc.vec.Vec.push_spec mid row
      (by rw [midval, List.length_append]; omega))
    have dstate : state d = e.controller := by
      change state d = (Dcqcn.materialize q.control q.rate now.val).1
      rw [view.control, view.rate]
      exact rate
    have control : s.controller = d := by rw [result.pair]
    have endState : state s.controller = e.controller := by rw [control, dstate]
    have config : q.config = Grid.senderConfig {r with controller := d} := by
      simp only [view.config, Grid.senderConfig, fixed]
    have actual : Grid.senderState installed s = e.sender := by
      change Grid.senderState t s = (Roce.onResume q.config e.controller.currentRateBps
        now.val e.restart.armed q.before).state
      rw [config, ← dstate, view.before]
      exact (congrArg Roce.SenderResult.state result.sender).symm
    change ∃ result t out, _ ∧ if e.restart.tick ≤ maxWord then _ else _
    simp only [ite_eq_left fits]
    refine ⟨.Ok (tick.map fun time => (s.pacing_timer_payload, time)), installed, out,
      ?_, _, changes ++ [row], rfl, ?_, ?_, ?_, ?_⟩
    · unfold row at push
      unfold installed at final
      simp [restart, settle, hp, final, sender, push, timer, core.result.Result.Insts.CoreOpsTry.branch,
        now, installed]
    · change (tick.map fun time => (s.pacing_timer_payload, time)).map timerRequest = scheduled e.restart
      have eq := result.timer
      change tick.map UScalar.val = if e.restart.armed then some e.restart.tick else none at eq
      have token : s.pacing_timer_payload.val = e.restart.pair.token := result.token
      cases h : tick <;> cases a : e.restart.armed <;>
        simp [scheduled, h, a, timerRequest, token] at eq ⊢
      exact eq
    · rw [written, midval, List.append_assoc]
    · simp; omega
    · refine ⟨r, s, before, after, due, p, changes, view.kind, rfl, ?_, by rw [control, fixed],
        endState, ?_, result.outstanding, result.tick, actual, vbefore.trans view.before.symm,
        vafter.trans actual, pc, ?_, ?_, rfl⟩
      · rw [control]
        exact result.pair
      · exact congrArg (fun a => {a with kind := FlowGeneratorKind.Roce s}) result.generator
      · rw [hval, endState]
      · change RateRows parent g.flow r.controller s.controller
          (Dcqcn.materialize q.control q.rate now.val).2 changes
        rw [control, view.control, view.rate]
        exact trace
  · have overflow := Grid.resume_overflow now stop inp (Nat.lt_of_not_ge fits)
    change ∃ result t out, _ ∧ if e.restart.tick ≤ maxWord then _ else _
    simp [overflow, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, fits, now]

end PfcControl.Host
