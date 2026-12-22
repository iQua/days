import Proof.Dispatch.TcpCounts
import Proof.Tcp.Clock

/-! # What an acknowledgment and a plan keep of a TCP sender

`heeded` reads one successful `tcp::feedback`: it is the step of the TCP specification.
`Heeded.counted` says that the sender keeps its counters, `Heeded.idle` that a sender which is
done stays so and sends nothing. `Heeded.timer` and `timed` follow the sender's timer through
the acknowledgment and through `tcp::prepare`. -/

namespace DispatchProof.TcpCounts

open Aeneas Aeneas.Std Result RustTime Sizes HostArm
open TcpProof.Host (Gen Sender Action Note Key ActionResult Valid onAck report arrived word)

private theorem went {α E : Type} {r : core.result.Result α E} {v : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  rw [run]

/-- **A successful acknowledgment.** The sender `s` takes the action `a` of the specification
    and becomes `t`. -/
structure Heeded (node : event.NodeId) (key : Key) (flow : event.FlowId) (h : scalar.tcp.Ack) (stage : Bool)
    (g g' : Gen) (note : Note) (s t : Sender) (a : Action) (n : U64) : Prop where
  kind : g.kind = .Tcp s
  told : note = report node key flow s t a (TcpProof.Admit.scheduled g.next_emission.status) stage
  after : g' = TcpProof.Host.stored (arrived g n) t
  count : n.val = g.feedback.arrivals.val + 1
  step : ActionResult s t a key.time_ns.val (onAck s h key.time_ns)

/-- A successful acknowledgment had room for its count. -/
private theorem counts {DCTCP : Bool} {node : event.NodeId} {key : Key} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {g g' : Gen} {note : Note} {s : Sender} (kind : g.kind = .Tcp s)
    (run : scalar.tcp.feedback DCTCP node key flow h stage g = ok (.Ok note, g')) :
    g.feedback.arrivals.val < word := by
  by_contra full
  have none' : U64.checked_add g.feedback.arrivals 1#u64 = none := by
    have sum := TcpProof.Admit.add_opt g.feedback.arrivals 1#u64
    rw [ite_eq_right (by change ¬(_ + 1 ≤ word); omega)] at sum
    exact Option.map_eq_none_iff.mp sum
  simp [scalar.tcp.feedback, kind, scalar.apply_generator_feedback, none', lift, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    uncurry] at run

/-- **`tcp::feedback` is the step of the specification**, for a valid sender of the flow's kind. -/
theorem heeded {DCTCP : Bool} {node : event.NodeId} {key : Key} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {g g' : Gen} {note : Note} {s : Sender} (kind : g.kind = .Tcp s) (valid : Valid s)
    (mode : TcpProof.mode s.control = DCTCP)
    (run : scalar.tcp.feedback DCTCP node key flow h stage g = ok (.Ok note, g')) :
    ∃ a t n, Heeded node key flow h stage g g' note s t a n := by
  obtain ⟨a, t, n, run', count, step, _⟩ := TcpProof.Host.feedback node key flow h stage g s kind valid (counts kind run)
  rw [mode] at run'
  have eq := Completion.same (run.symm.trans run')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  exact ⟨a, t, n, kind, eq.1, eq.2, count, step⟩

section

variable {node : event.NodeId} {key : Key} {flow : event.FlowId} {h : scalar.tcp.Ack} {stage : Bool} {g g' : Gen}
  {note : Note} {s t : Sender} {a : Action} {n : U64}

/-- The acknowledged bytes never shrink. If they stay, so does the timer, or it is released. -/
theorem Heeded.grows (H : Heeded node key flow h stage g g' note s t a n) : s.highest_ack.val ≤ t.highest_ack.val := by
  have detail := H.step.detail
  generalize it : onAck s h key.time_ns = i at detail
  cases i with
  | none => rw [show t = s from detail]
  | some i =>
    cases i with
    | progress _ _ _ ack _ =>
      have ack' : t.highest_ack.val = ack := detail.1
      unfold onAck TcpHost.feedback at it
      dsimp only at it
      split at it
      · cases it; omega
      · split at it <;> cases it
    | duplicate => rw [show t.highest_ack = s.highest_ack from detail.1]
    | expiry => exact detail.elim

/-- **The timer after an acknowledgment**: it stays, or the acknowledgment releases it. -/
theorem Heeded.timer (H : Heeded node key flow h stage g g' note s t a n) :
    (t.active_timer = s.active_timer ∧ note.superseded = none ∧ t.highest_ack = s.highest_ack) ∨
      (t.active_timer = none ∧ note.superseded = s.active_timer) := by
  have cancel : note.superseded = a.superseded := by rw [H.told]; rfl
  have timer := H.step.timer
  rw [cancel, H.step.cancel, timer]
  split
  · exact .inr ⟨rfl, rfl⟩
  · rename_i keep
    refine .inl ⟨rfl, rfl, ?_⟩
    have detail := H.step.detail
    generalize onAck s h key.time_ns = i at detail keep
    cases i with
    | none => rw [show t = s from detail]
    | some i =>
      cases i with
      | progress => exact absurd rfl keep
      | duplicate => exact detail.1
      | expiry => exact detail.elim

/-- **An acknowledgment that ends the flow** acknowledges its last byte, and releases the timer. -/
theorem Heeded.finished (H : Heeded node key flow h stage g g' note s t a n) (done : note.stage_completed = true) :
    t.total_bytes.val ≤ t.highest_ack.val ∧ 0 < t.highest_ack.val ∧ t.active_timer = none ∧ note.superseded = s.active_timer := by
  rw [H.told] at done
  simp only [report, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at done
  obtain ⟨_, k, through', all⟩ := done
  have all : t.total_bytes.val ≤ k.val := all
  have detail := H.step.detail
  have timer := H.step.timer
  have cancel := H.step.cancel
  have row := H.step.row
  have told : note.superseded = a.superseded := by rw [H.told]; rfl
  obtain ⟨before, sample, flight, ece, is⟩ : ∃ before sample flight ece, onAck s h key.time_ns = some (.progress before sample flight k.val ece) := by
    rw [← row]
    unfold TcpProof.Host.through at through'
    split at through' <;> cases through' <;> rename_i eq <;> rw [eq] <;> exact ⟨_, _, _, _, rfl⟩
  have above : s.highest_ack.val < k.val := by
    unfold onAck TcpHost.feedback at is
    dsimp only at is
    split at is
    · rename_i less
      simp only [Option.some.injEq, TcpHost.Input.progress.injEq] at is
      omega
    · split at is <;> cases is
  rw [is] at detail timer cancel
  have acked : t.highest_ack.val = k.val := detail.1
  exact ⟨by omega, by omega, timer.trans rfl, told.trans (cancel.trans rfl)⟩

/-- An acknowledgment keeps the kind of the controller. -/
theorem mode_kept {s t : Sender} {now : ℕ} {i : Option TcpHost.Input}
    (ctrl : TcpProof.controlOf t.control = (TcpProof.Host.update s now i).1) :
    TcpProof.mode t.control = TcpProof.mode s.control := by
  unfold TcpProof.Host.update at ctrl
  generalize t.control = c' at *
  generalize s.control = c at *
  cases i with
  | none => cases c <;> cases c' <;> first | rfl | cases ctrl
  | some i => cases i <;> cases c <;> cases c' <;> first | rfl | cases ctrl

/-- **An acknowledgment keeps the counters.** -/
theorem Heeded.counted {sel : Option roce_selective.HostSelectiveRoceState} (H : Heeded node key flow h stage g g' note s t a n)
    (counted : Counted sel g) : Counted sel g' ∧ fixedOf g' = fixedOf g := by
  obtain ⟨T, done⟩ := (counted_tcp H.kind).mp counted
  have valid := H.step.state
  have frame := H.step.frame
  have rto : 0 < t.rto_ns.val := by
    have detail := H.step.detail
    generalize onAck s h key.time_ns = i at detail
    cases i with
    | none => rw [show t = s from detail]; exact T.rto
    | some i =>
      cases i with
      | progress =>
        rw [detail.2.2.2.2]
        unfold TcpSpec.Estimator.rto TcpSpec.maxRto TcpSpec.minRto
        omega
      | duplicate => rw [detail.2.2.2]; exact T.rto
      | expiry => exact detail.elim
  rw [H.after]
  refine ⟨(counted_tcp (t := t) rfl).mpr ⟨⟨valid.sent, ?_, ?_, rto, fun timer at' => ?_, valid⟩, fun idle => ?_⟩, ?_⟩
  · change g.bytes_emitted = _
    rw [frame.next]; exact T.sent
  · have := valid.flight; have := valid.ack; omega
  · rcases H.timer with ⟨same, _, ack⟩ | ⟨none', _⟩
    · rw [same] at at'; rw [ack, frame.next]; exact T.timer timer at'
    · rw [none'] at at'; cases at'
  · rw [frame.total]; exact Nat.le_trans (done idle) H.grows
  · unfold fixedOf
    rw [H.kind]
    simp only [TcpProof.Host.stored, arrived, frame.total, frame.mss, mode_kept H.step.ctrl]

/-- **A sender that is done takes no acknowledgment**: it stays done and sends nothing. -/
theorem Heeded.idle {sel : Option roce_selective.HostSelectiveRoceState} (H : Heeded node key flow h stage g g' note s t a n)
    (counted : Counted sel g) (idle : Idle g) : Idle g' ∧ note.request = none := by
  obtain ⟨T, done⟩ := (counted_tcp H.kind).mp counted
  refine ⟨by rw [H.after]; exact idle, ?_⟩
  have none' : onAck s h key.time_ns = none := by
    have all := done idle
    have within := T.within
    unfold onAck TcpHost.feedback
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have row := H.step.row
  rw [none'] at row
  rw [H.told]
  simp [report, TcpProof.Host.request, Option.map_eq_none_iff.mp row]

/-- **A sender that has sent nothing takes no acknowledgment**: it still waits and sends
    nothing. -/
theorem Heeded.unsent {sel : Option roce_selective.HostSelectiveRoceState} (H : Heeded node key flow h stage g g' note s t a n)
    (counted : Counted sel g) (unsent : Unsent g) : Unsent g' ∧ note.request = none := by
  obtain ⟨T, _⟩ := (counted_tcp H.kind).mp counted
  have zero := unsent.2 _ H.kind
  have flight := T.flight
  refine ⟨?_, ?_⟩
  · rw [H.after]
    refine ⟨unsent.1, fun u is => ?_⟩
    obtain rfl := image.FlowGeneratorKind.Tcp.inj is
    rw [H.step.frame.next]; exact zero
  have none' : onAck s h key.time_ns = none := by
    unfold onAck TcpHost.feedback
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have row := H.step.row
  rw [none'] at row
  rw [H.told]
  simp [report, TcpProof.Host.request, Option.map_eq_none_iff.mp row]

/-- The sender of the flow after an acknowledgment. -/
theorem Heeded.sender (H : Heeded node key flow h stage g g' note s t a n) : g'.kind = .Tcp t ∧ g'.flow = g.flow := by
  rw [H.after]; exact ⟨rfl, rfl⟩

end

/-! ## The timer of a plan -/

/-- What filling the window keeps of the timer. -/
private def Clock (s t : image.TcpGenerator) : Prop := t.active_timer = s.active_timer ∧ t.rto_ns = s.rto_ns

private theorem filling (x : scalar.tcp.Source) : ∀ sender cursor count bytes packets,
    Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res => Clock sender res.2.1 := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets,
      Holds (loop sender cursor count bytes packets) fun res => Clock sender res.2.1) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets
    unwind
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ih _ _ _ _ _

private theorem due {now rto deadline : U64} {o : Option U64} {r : core.result.Result U64 scalar.ExecutionError} {e}
    (some' : 0 < rto.val) (sum : lift (U64.checked_add now rto) = ok o) (got : core.option.Option.ok_or o e = ok r)
    (went' : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue deadline)) : now.val < deadline.val := by
  obtain rfl := went went'
  cases o with
  | none => simp [core.option.Option.ok_or] at got
  | some v =>
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at got
    subst got
    have spec := U64.checked_add_bv_spec now rto
    simp only [lift, ok.injEq] at sum
    rw [sum] at spec
    have := spec.2.1
    omega

/-- What `arm` does: nothing, or it starts a timer that is due later. -/
private theorem arming {x : scalar.tcp.Source} {t : image.TcpGenerator} {reserved : Bool} (rto : 0 < t.rto_ns.val) :
    Holds (scalar.tcp.arm x t reserved) fun res => ∀ o, res.1 = .Ok o →
      (o = none ∧ res.2.active_timer = t.active_timer) ∨
        ∃ e, o = some e ∧ t.active_timer = none ∧ res.2.active_timer = some e ∧ x.now.val < e.deadline_ns.val := by
  unfold scalar.tcp.arm
  dsimp only
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact .inl ⟨rfl, rfl⟩)
    | (cases eq
       refine .inr ⟨_, rfl, ?_, rfl, ?_⟩
       · have off : ¬core.option.Option.is_some t.active_timer = true := ‹_›
         cases at' : t.active_timer with
         | none => rfl
         | some e => rw [at'] at off; exact absurd rfl off
       · exact due rto ‹_› ‹_› ‹_›)

/-- Setting the status keeps the sender. -/
private theorem kept {A B C : Type} {reserved : Bool} {f : image.GeneratorStatus → A} {e : A} {b : B} {t : C}
    {status : Result image.GeneratorStatus} {x : A × B × C}
    (run : (if reserved = true then ok (e, b, t) else do let gs ← status; ok (f gs, b, t)) = ok x) : x.2.2 = t := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

private theorem kept2 {A C : Type} {reserved : Bool} {f : image.GeneratorStatus → A} {e : A} {t : C}
    {status : Result image.GeneratorStatus} {x : A × C}
    (run : (if reserved = true then ok (e, t) else do let gs ← status; ok (f gs, t)) = ok x) : x.2 = t := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

private theorem kept6 {A B C D F : Type} {reserved : Bool} {f : image.GeneratorStatus → D} {e : D} {a : A} {b : B} {c : C}
    {t : image.TcpGenerator} {ps : F} {status : Result image.GeneratorStatus}
    {x : A × B × D × C × image.TcpGenerator × F}
    (run : (if reserved = true then ok (a, b, e, c, t, ps) else do let gs ← status; ok (a, b, f gs, c, t, ps)) = ok x) :
    x.2.2.2.2.1 = t := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

/-- **The timer of a plan**: the sender's timer stays, or the sender had none and arms the
    plan's timer, which is due later. -/
theorem timed {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator}
    (kind : g.kind = .Tcp s) (rto : 0 < s.rto_ns.val)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    ∃ t, g'.kind = .Tcp t ∧ ((plan.timer = none ∧ t.active_timer = s.active_timer) ∨
      ∃ e, plan.timer = some e ∧ s.active_timer = none ∧ t.active_timer = some e ∧ x.now.val < e.deadline_ns.val) := by
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → ∃ t, res.2.1.kind = .Tcp t ∧ ((plan.timer = none ∧ t.active_timer = s.active_timer) ∨
        ∃ e, plan.timer = some e ∧ s.active_timer = none ∧ t.active_timer = some e ∧ x.now.val < e.deadline_ns.val) := by
    unfold scalar.tcp.prepare scalar.tcp.fill
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         have kind' : g.kind = .Tcp _ := ‹_›
         cases kind.symm.trans kind'
         have stored := ‹scalar.tcp.store _ _ = _›
         unfold scalar.tcp.store at stored
         cases Completion.same stored
         refine ⟨_, rfl, ?_⟩
         first
           | (have b := kept6 ‹_›
              obtain ⟨same', time⟩ := filling x _ _ _ _ _ _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _›
              have made := arming (by rw [time]; exact rto) _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [same'] at made
              rw [b]; exact made)
           | (have b := kept ‹_›
              have made := fun live => arming live _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [b]; exact made rto)
           | (have b := kept2 ‹_›
              have made := fun live => arming live _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [b]; exact made rto))
  exact all _ run _ rfl

end DispatchProof.TcpCounts
