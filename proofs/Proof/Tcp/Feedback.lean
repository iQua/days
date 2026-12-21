import Proof.Tcp.Action
import Proof.Tcp.Log

/-! ACK arrival. The generator accounts for every arrival, including a stale
ACK. The request, stage completion, supersession and transition record are
the effects passed to the surrounding host. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 1200000

abbrev Note := scalar.tcp.Feedback
abbrev Record := scalar.TcpTransitionRecord
abbrev Key := event.EventKey
abbrev Wire := scalar.TcpTransitionInput
abbrev Request := scalar.tcp.Request

def through : Option Wire → Option U64
  | some (.NewAck _ _ _ k) | some (.DctcpAck _ _ _ k _) => some k
  | _ => none

def entry (node : Node) (key : Key) (flow : Bank.Flow) (s t : Sender) (i : Wire) : Record :=
  ⟨key, node, flow, t.mss_bytes, i, s.control, t.control⟩

def request (a : Action) (reserved : Bool) : Option Request :=
  if a.input.isSome && (!reserved || a.retry.isSome) then
    some ⟨a.retry, a.fill && !reserved, reserved⟩
  else none

def report (node : Node) (key : Key) (flow : Bank.Flow) (s t : Sender) (a : Action)
    (reserved stage : Bool) : Note :=
  ⟨through a.input, a.superseded, a.input.map (entry node key flow s t),
    request a reserved, stage && (through a.input).any (fun k => decide (k ≥ t.total_bytes))⟩

def arrived (g : Gen) (n : U64) : Gen :=
  {g with feedback := {g.feedback with arrivals := n}}

theorem feedback_run (node : Node) (key : Key) (flow : Bank.Flow) (h : AckHeader)
    (stage : Bool) (g : Gen) (s t : Sender) (a : Action) (n : U64)
    (kind : g.kind = .Tcp s) (count : U64.checked_add g.feedback.arrivals 1#u64 = some n)
    (step : scalar.tcp.acknowledge (mode s.control) s h key.time_ns = ok (a,t)) :
    scalar.tcp.feedback (mode s.control) node key flow h stage g =
      ok (.Ok (report node key flow s t a (Admit.scheduled g.next_emission.status) stage),
        stored (arrived g n) t) := by
  simp only [scalar.tcp.feedback, kind, scalar.apply_generator_feedback, count, lift,
    core.option.Option.ok_or, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch, step,
    store, stored, Admit.scheduled_eq, arrived, report, request]
  cases a.input with
  | none =>
    cases stage <;>
      simp [bind_ok, uncurry, core.option.Option.map, core.option.Option.is_some,
        core.option.Option.is_some_and, through, Option.any]
  | some w =>
    have req (b : Bool) (r : Option U64) (fill : Bool) :
        (if b then
          if core.option.Option.is_none r then ok none
          else (do
            let f ← if fill then ok (decide (¬ b)) else ok false
            ok (some (⟨r, f, b⟩ : Request)))
        else (do
          let f ← if fill then ok (decide (¬ b)) else ok false
          ok (some (⟨r, f, b⟩ : Request)))) =
        ok (if !b || r.isSome then some ⟨r, fill && !b, b⟩ else none) := by
      cases b <;> cases r <;> cases fill <;> simp [core.option.Option.is_none, bind_ok]
    cases w <;>
      simp only [bind_ok, uncurry, core.option.Option.map,
        scalar.tcp.feedback.closure.Insts.CoreOpsFunctionFnOnceTupleTcpTransitionInputTcpTransitionRecord.call_once,
        core.option.Option.is_some, Option.isSome, ↓reduceIte, req, Bool.true_and] <;>
      cases stage <;>
      simp [bind_tc_ok, bind_ok, core.option.Option.is_some_and,
        scalar.tcp.feedback.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        entry, through, Option.any]

def requestOf (r : Request) : Option ℕ × Bool := (r.retry.map UScalar.val, r.fill)

theorem request_eq (a : Action) (reserved : Bool) (i : Option Input) (out : Response)
    (row : a.input.map input = i) (retry : a.retry.map UScalar.val = out.retry)
    (fill : a.fill = out.fill) :
    (request a reserved).map requestOf = plan reserved i out ∧
    ∀ r ∈ request a reserved, r.reserved = reserved := by
  simp only [request, plan, ← row, ← retry, ← fill, Option.isSome_map]
  split <;> simp [requestOf]

theorem retired (s : Sender) (a : Action) (now : ℕ) (i : Option Input)
    (row : a.input.map input = i) :
    (through a.input).map UScalar.val = (response s now i).retire := by
  subst i
  cases a.input with
  | none => rfl
  | some x => cases x <;> rfl

theorem effect (s t : Sender) (a : Action) (i : Option Input)
    (node : Node) (key : Key) (flow : Bank.Flow) (reserved stage : Bool)
    (step : ActionResult s t a key.time_ns.val i) :
    let note := report node key flow s t a reserved stage
    let out := response s key.time_ns.val i
    note.through.map UScalar.val = out.retire ∧
    note.superseded = (if out.cancel then s.active_timer else none) ∧
    note.request.map requestOf = plan reserved i out ∧
    (∀ r ∈ note.request, r.reserved = reserved) ∧
    note.stage_completed = (stage && out.retire.any (fun k => decide (s.total_bytes.val ≤ k))) ∧
    note.transition.map (fun r => input r.input) = i := by
  obtain ⟨req, res⟩ := request_eq a reserved i _ step.row step.retry step.fill
  have th := retired s a key.time_ns.val i step.row
  refine ⟨th, step.cancel, req, res, ?_, ?_⟩
  · simp only [report, ← th, step.frame.total, ge_iff_le, UScalar.le_equiv]
    cases through a.input <;> rfl
  · rw [← step.row]
    simp only [report, Option.map_map]
    rfl

theorem feedback (node : Node) (key : Key) (flow : Bank.Flow) (h : AckHeader) (stage : Bool)
    (g : Gen) (s : Sender) (kind : g.kind = .Tcp s) (valid : Valid s)
    (room : g.feedback.arrivals.val < word) :
    ∃ a t n, scalar.tcp.feedback (mode s.control) node key flow h stage g =
      ok (.Ok (report node key flow s t a (Admit.scheduled g.next_emission.status) stage),
        stored (arrived g n) t) ∧
      n.val = g.feedback.arrivals.val + 1 ∧
      ActionResult s t a key.time_ns.val (onAck s h key.time_ns) ∧
      Admit.Balanced t (stored (arrived g n) t).feedback := by
  obtain ⟨n, count, val⟩ := checked g.feedback.arrivals 1#u64 room
  obtain ⟨a, t, run, prop⟩ := acknowledge s h key.time_ns valid
  exact ⟨a, t, n, feedback_run _ _ _ _ _ _ _ _ _ _ kind count run, val, prop, balanced prop.state _⟩

/-- The validated flow flag selects the matching handler, masks the wire bit
and determines the advancing record's constructor. The resulting controller
still selects the same handler for the next packet. -/
theorem feedback_selected (node : Node) (key : Key) (h : image.TcpAckHeader)
    (echo marked stage : Bool) (g : Gen) (s : Sender) (kind : g.kind = .Tcp s)
    (admitted : validate.tcp.dctcp s echo = ok true) (valid : Valid s)
    (room : g.feedback.arrivals.val < word) :
    let ack : AckHeader := ⟨h.acknowledgment, h.echoed_sent_time_ns, echo && marked⟩
    let i := TcpHost.feedback s.highest_ack.val s.next_sequence.val h.acknowledgment.val
      key.time_ns.val h.echoed_sent_time_ns.val (echo && marked)
    ∃ a t n,
      let note := report node key g.flow s t a (Admit.scheduled g.next_emission.status) stage
      scalar.tcp.feedback echo node key g.flow ack stage g = ok (.Ok note, stored (arrived g n) t) ∧
      n.val = g.feedback.arrivals.val + 1 ∧ ActionResult s t a key.time_ns.val i ∧
      Admit.Balanced t (stored (arrived g n) t).feedback ∧ mode t.control = echo ∧
      note.transition.map (fun r => input r.input) = i ∧
      ∀ r, note.transition = some r → AckShape echo (some r.input) := by
  intro ack i
  have selected := mode_of_admission s echo admitted
  obtain ⟨a,t,n,run,inc,step,bal⟩ := feedback node key g.flow ack stage g s kind valid room
  rw [selected] at run
  have projected : onAck s ack key.time_ns = i := by
    simp only [onAck, ack, i, selected, ← Bool.and_assoc, Bool.and_self]
  rw [projected] at step
  have keep : mode t.control = echo := by
    let uses : Control → Bool := fun | .dctcp _ => true | _ => false
    have tag (c : Controller) : uses (controlOf c) = mode c := by cases c <;> rfl
    rw [← tag, step.ctrl, ← selected]
    cases i with
    | none => exact tag _
    | some j =>
      simp only [update]
      cases j <;> cases s.control <;> rfl
  obtain ⟨_,_,_,_,_,row⟩ :=
    effect s t a i node key g.flow (Admit.scheduled g.next_emission.status) stage step
  refine ⟨a,t,n,run,inc,step,bal,keep,row,?_⟩
  intro r logged
  obtain ⟨j,eq,rfl⟩ := Option.map_eq_some_iff.mp logged
  have typed := step.selected
  rw [selected, eq] at typed
  exact typed

end TcpProof.Host
