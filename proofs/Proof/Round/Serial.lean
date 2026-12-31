import Proof.Round.Whole
import Proof.Dispatch.Production
import Proof.Dispatch.Routed
import Proof.Dispatch.SwiftRoutes

/-! # The serial engine up to a horizon

`steps_before`: from any point of its run, the driver of the serial engine first handles the events before a horizon, and the rest of its log starts
after them. These calls are the steps of `Serial`, and each step is one of the model (`Backed`). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof

variable {H M A Y : Type} {R : StateFamily} {c : Containers H M A} {d : Driver A State Y} {image : SimulationImage R} {body : Body R} {v : View R State}
  {HPCC S F T : Bool} {horizon : Nat}

/-! ## The replaced timer -/

theorem erase_first {p : Event → Bool} {a : Event} : ∀ {es : List Event}, es.find? p = some a → es.eraseP p = es.erase a
  | [], h => by cases h
  | e :: es, h => by
    have here := List.find?_some h
    by_cases is : p e = true
    · rw [List.find?_cons_of_pos is] at h; cases h; simp [is]
    · have ne : e ≠ a := fun eq => is (eq ▸ here)
      rw [List.find?_cons_of_neg is] at h
      rw [List.eraseP_cons_of_neg is, List.erase_cons_tail (by simpa using ne), erase_first h]

/-- **The pending events after a call are those of the model.** -/
theorem settle_commit {m : Mark} {before : MachineState R} {a : Raw} {b : Reply} {f : Frame R} {es : List Event} (called : Called image body m before a b f)
    (effects : Effects image before f) (head : before.pending = project m a :: es) :
    settle m b.output.val b.request.toList (before.pending.erase (project m a)) = (commit image before b f).pending := by
  rw [committed called]
  change _ = insertEvents f.result.children (dispatchResidue f.parent f.result.supersededTimer before.pending)
  rw [settle, called.output.1]
  congr 1
  have request := called.returned.request
  change Request b.request (project m a) f.result.supersededTimer at request
  cases h : b.request with
  | none =>
    cases h' : f.result.supersededTimer with
    | none => rw [called.parent]; rfl
    | some timer => rw [h, h'] at request; exact request.elim
  | some t =>
    cases h' : f.result.supersededTimer with
    | none => rw [h, h'] at request; exact request.elim
    | some timer =>
      rw [h, h'] at request
      obtain ⟨target, payload, deadline⟩ := request
      have plain := TimerAction.not_expiry effects.timers.1 (by simp [h'])
      have there := effects.timers.2.1
      rw [h'] at there
      cases found : cancelledTimer f.parent (some timer) before.pending with
      | none => simp [found] at there
      | some stale =>
        rw [dispatchResidue, found]
        change withdraw t _ = (before.pending.erase f.parent).erase stale
        rw [called.parent] at plain found ⊢
        change before.pending.find? (fun e => decide (timer.carries (project m a).target e)) = some stale at found
        have same : (fun e : Event => decide (timer.carries (project m a).target e)) = fun e => decide (e.kind = .retransmissionTimeout ∧ e.target = t.target.val ∧
            e.payload = t.payload.val ∧ e.key.timeNs = t.deadline_ns.val ∧ e.key.phase = eventPhase .retransmissionTimeout ∧ e.key.originNode = t.target.val) := by
          funext e
          refine decide_eq_decide.mpr ?_
          unfold ArmedTimer.carries
          rw [target, payload, deadline]
          tauto
        rw [same, head, List.find?_cons_of_neg (by rw [decide_eq_true_eq]; exact fun h => plain h.1)] at found
        rw [head, List.erase_cons_head]
        exact erase_first found

/-! ## One step -/

/-- **What the run of the serial engine knows of a step**: the model takes the same step, from the state `before` with the frame `f`. `I` is a further
    fact about each state of the run. -/
structure Backed (c : Containers H M A) (d : Driver A State Y) (image : SimulationImage R) (body : Body R) (v : View R State) (I : State → Prop) (s : Step) (before : MachineState R)
    (b : Reply) (f : Frame R) : Prop where
  queue : ∃ q, Represents c image q before
  sync : Synced image v s.before before
  kept : I s.before
  pending : s.pending = before.pending
  least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project c.marks s.parent) before.pending
  called : Called image body c.marks before s.parent b f
  output : b.output.val = s.children
  timers : s.timers = b.request.toList
  effects : Effects image before f
  after : Synced image v s.after (commit image before b f)
  next : s.next c.marks = (commit image before b f).pending

/-- The driver enters the dispatcher that `Calls` names. -/
def Runs (HPCC S F T : Bool) (d : Driver A State Y) : Prop := Into.Enters d (if F then Into.swiftly S T else Into.shipped HPCC S T)

theorem Runs.of (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC S F T) : Runs HPCC S F T d := by
  cases F with
  | false => exact Into.enters ops
  | true => exact Into.enters_swift ops

theorem Runs.calls (runs : Runs HPCC S F T d) {x y : State} {n : Node} {h : model.TransitionHandler} {a : Raw} {old out : Children}
    (target : scalar.dispatch_target x.image.nodes.deref a = ok (.Ok (n, h))) (run : d.ops.dispatch_into x n h a old = ok (.Ok (), y, out)) :
    Calls HPCC S F T n a x y out.val := by
  rw [runs] at run
  refine ⟨h, out, target, ?_, rfl⟩
  cases F with
  | true => exact run
  | false =>
    simp only [Bool.false_eq_true, ite_false, Into.shipped] at run ⊢
    obtain ⟨⟨r, z, cs, list⟩, call, run⟩ := Completion.bound run
    cases Completion.same run
    exact ⟨_, call⟩

theorem late_of {stop : Nat} {cut : Option Nat} (within : ∀ t ∈ cut, horizon ≤ t) (stops : horizon ≤ stop + 1) {e : Event}
    (no : ¬FelSpec.Eligible stop cut e) : horizon ≤ e.key.timeNs := by
  by_contra early
  refine no ⟨?_, ?_⟩
  · change e.key.timeNs ≤ stop; omega
  · cases cut with
    | none => trivial
    | some t => exact (EventKey.lt_timeBoundary_iff ..).mpr (by have := within t rfl; change e.key.timeNs < t; omega)

/-! ## The steps before a horizon -/

/-- **The driver first handles the events before `horizon`.** From any point of its run: these calls are steps of `Serial`, each is a step of the model, and
    from there the run goes on with the rest of the log. The horizon is not behind the end of the run. Each call keeps the fact `I` (`keeps`). -/
theorem steps_before {I : State → Prop}
    (keeps : ∀ {x y : State} {s : MachineState R} {a : Raw} {b : Reply} {f : Frame R}, Synced image v x s → IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project c.marks a) s.pending →
      Called image body c.marks s a b f → Synced image v y (commit image s b f) → v.tells x y f.parent f.result.observedPackets → I x → I y)
    (binding : Binding c d image body v) (runs : Runs HPCC S F T d) (takes : Into.Takes d)
    (fixed : ∀ {x s}, Synced image v x s → x.image.nodes.deref = d.nodes) (within : ∀ t ∈ d.cut, horizon ≤ t) (stops : horizon ≤ image.stopTimeNs + 1)
    {q last : Queue H M} {x final : State} {y : Y} {old : Children} {ts : Timers} {log : List (Visit H M State)} {before : MachineState R}
    (calls : DispatchProof.Calls c d q x y old ts log last final) (memory : ∀ visit ∈ log, StorageOK c visit)
    (start : Represents c image q before) (sync : Synced image v x before) (now : I x) :
    ∃ done rest steps q' x' y' old' ts' after, log = done ++ rest ∧ Serial c.marks HPCC S F T horizon x before.pending steps x' after.pending ∧
      (∀ s ∈ steps, ∃ before b f, Backed c d image body v I s before b f) ∧ DispatchProof.Calls c d q' x' y' old' ts' rest last final ∧
      Represents c image q' after ∧ Synced image v x' after ∧ I x' := by
  induction calls generalizing before with
  | @done q x y old ts guard =>
    refine ⟨[], [], [], q, x, y, old, ts, before, rfl, .over fun e mem => ?_, by simp, .done guard, start, sync, now⟩
    rw [binding.stop] at guard
    exact late_of within stops (stopped c start.model start.size guard e mem)
  | @step q x y old ts a popped n h shown children y' next requests mid out rest last final guard pop select invoke observe take retire insert tail ih =>
    have guard' := guard
    rw [binding.stop] at guard'
    obtain ⟨head, live, _⟩ := selected c start.model start.size guard' pop
    by_cases early : a.key.time_ns.val < horizon
    · have storage := memory _ List.mem_cons_self
      obtain ⟨b, f, call, output, timers, valid, _, told⟩ :=
        bind_handler binding.protocol binding.slots binding.nodes binding.handlers sync start.machine live select invoke take
      have removed := retire.one timers
      have effects := call.effects binding.protocol start guard' pop removed
      have tick : Dispatch c image body d.cut q before a popped b f :=
        ⟨guard', pop, call, effects, publication_space start guard' pop call effects removed (by rw [output]; exact storage.fits)⟩
      rw [← output] at insert
      have after := (iteration binding.protocol.laws start tick removed insert).2
      obtain ⟨done, rest, steps, q', x', y'', old', ts', last', split, serial, backed, tail', start', sync', now'⟩ :=
        ih (fun visit mem => memory visit (List.mem_cons_of_mem _ mem)) after valid (keeps sync live call valid told now)
      rw [takes] at take
      obtain ⟨rfl, handed⟩ := Into.take take
      let s : Step := ⟨x, before.pending, a, shown, children.val⟩
      have held : s.timers = b.request.toList := handed.symm.trans timers
      have pending : s.next c.marks = (commit image before b f).pending := by
        change settle c.marks children.val s.timers _ = _
        rw [held, ← output]
        exact settle_commit call effects head
      refine ⟨_ :: done, rest, s :: steps, q', x', y'', old', ts', last', by rw [split]; rfl, ?_, List.forall_mem_cons.mpr ⟨⟨before, b, f, ?_⟩, backed⟩,
        tail', start', sync', now'⟩
      · exact .step s n ⟨rfl, rfl⟩ (by rw [head]; rfl) early (runs.calls (by rw [fixed sync]; exact select) invoke) (pending ▸ serial)
      · exact ⟨⟨q, start⟩, sync, now, rfl, live, call, output, held, effects, valid, pending⟩
    · refine ⟨[], _, [], q, x, y, old, ts, before, rfl, .over fun e mem => ?_, by simp, .step guard pop select invoke observe take retire insert tail, start, sync, now⟩
      have least : (project c.marks a).key ≤ e.key := by
        have order := start.machine.1
        rw [head] at order mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact EventKey.le_refl _
        · exact EventKey.lt_implies_le ((List.pairwise_cons.mp order).1 e mem)
      exact Nat.le_trans (Nat.le_of_not_lt early) (time_le least)

end RoundProof
