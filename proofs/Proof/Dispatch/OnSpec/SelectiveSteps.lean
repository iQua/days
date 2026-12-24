import Proof.Dispatch.OnSpec.Stalled
import Proof.Dispatch.Occurs
import Proof.Dispatch.SelectiveFeedback
import Proof.Dispatch.SelectiveTimeout
import Proof.Dispatch.SelectiveKeeps
import Proof.Selective.Resume
import Proof.Selective.Start

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Sizes
open SelectiveSpec SelectiveProof

variable {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}

theorem leaves_of (live : Live g r s) {b : Bool} (run : scalar.selective.should_remove_pause_park g r s = ok b) (size : Nat) :
    b = !(waitsOn (selectiveConfig r s size) (selectiveSenderState g r s)) := by
  unfold scalar.selective.should_remove_pause_park at run
  rw [has_send_work_refines (g := g) (ackSize := size) live.valid.inv] at run
  have off : s.exhausted = true → hasSendWork (selectiveConfig r s size) (selectiveSenderState g r s) = false := fun off => by
    unfold hasSendWork; rw [show (selectiveSenderState g r s).exhausted = s.exhausted from rfl, off]; rfl
  unfold waitsOn
  cases armed : r.pacer_armed <;> cases ends : s.exhausted <;> cases st : g.next_emission.status <;>
    cases work : hasSendWork (selectiveConfig r s size) (selectiveSenderState g r s) <;>
    simp_all [selectiveSenderState, selectivePacer, PfcControl.Grid.status]

/-- The note about the end of a stage changes nothing that the link reads. -/
private theorem noted_leaves {m : Result (image.RoceGenerator × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64))} {v}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {b : Bool}
    (run : m = ok v) (all : Holds m fun v => ∃ t, v.1 = r ∧ v.2.1 = { s with first_send_time_ns := t })
    (was : scalar.selective.should_remove_pause_park g r s = ok b) : scalar.selective.should_remove_pause_park g v.1 v.2.1 = ok b := by
  obtain ⟨t, one, two⟩ := all _ run
  rw [one, two, ← was]
  unfold scalar.selective.should_remove_pause_park roce_selective.has_send_work roce_selective.is_complete
  rfl

private theorem noted_sender {m : Result (image.RocePacer × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64))} {v}
    {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} (run : m = ok v)
    (all : Holds m fun v => v.1 = r.pacer ∧ ∃ t, v.2.1 = { s with first_send_time_ns := t }) :
    ∃ t, { r with pacer := v.1 } = r ∧ v.2.1 = { s with first_send_time_ns := t } := by
  obtain ⟨one, t, two⟩ := all _ run
  exact ⟨t, by rw [one], two⟩

private theorem paced_leaves {m : Result (image.RocePacer × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64))} {v}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {b : Bool} (run : m = ok v)
    (all : Holds m fun v => v.1 = r.pacer ∧ ∃ t, v.2.1 = { s with first_send_time_ns := t })
    (was : scalar.selective.should_remove_pause_park g r s = ok b) :
    scalar.selective.should_remove_pause_park g { r with pacer := v.1 } v.2.1 = ok b :=
  noted_leaves (m := ok ({ r with pacer := v.1 }, v.2.1, v.2.2)) rfl (Holds.pure (noted_sender run all)) was

theorem ack_leaves {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {header : roce_selective.RoceSelectiveAckHeader}
    {cls : U8} {stop : U64} {stage : Bool} :
    Holds (scalar.selective.feedback_ack g r s node a packet header cls stop stage false) fun v => ∀ res, v.1 = .Ok res →
      scalar.selective.should_remove_pause_park v.2.1 v.2.2.1 v.2.2.2 = ok res.remove_pause_park := by
  unfold scalar.selective.feedback_ack
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | cases eq
  all_goals first
    | (cases same ‹scalar.selective.snapshot false _ _ _ = ok (some _)›; done)
    | (rename_i was v run _ _
       refine noted_leaves run ?_ was
       follow
       all_goals first
         | exact ⟨_, rfl, rfl⟩
         | (refine noted_sender (by assumption) ?_
            follow
            all_goals exact ⟨rfl, _, rfl⟩))
    | (rename_i was v run _ _
       refine paced_leaves run ?_ was
       follow
       all_goals exact ⟨rfl, _, rfl⟩)

theorem nack_leaves {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader}
    {cls : U8} {stop : U64} :
    Holds (scalar.selective.feedback_nack g r s node a packet header cls stop false) fun v => ∀ res, v.1 = .Ok res →
      scalar.selective.should_remove_pause_park v.2.1 v.2.2.1 v.2.2.2 = ok res.remove_pause_park := by
  unfold scalar.selective.feedback_nack
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | cases eq
  all_goals assumption

theorem timeout_leaves {node : event.NodeId} {a : Raw} {flow : event.FlowId} {cls : U8} {stop : U64} :
    Holds (scalar.selective.timeout g r s node a flow cls stop false) fun v => ∀ res, v.1 = .Ok (some res) →
      scalar.selective.should_remove_pause_park v.2.1 v.2.2.1 v.2.2.2 = ok res.remove_pause_park := by
  unfold scalar.selective.timeout
  follow
  all_goals intro u eq
  all_goals first
    | (cases eq; done)
    | cases eq
  all_goals assumption

/-! ## The link -/

/-- **What a step of the pair at `position` does to the link**: the pair enters the set of its class or leaves it, as `now` says.
    Nothing else of the link changes. -/
def Moves (link link' : Option image.HostPfcState) (cls : U8) (position : Usize) (now : Prop → Prop) : Prop :=
  link = none ∧ link' = none ∨ ∃ l sets, link = some l ∧ link' = some { l with pause_parked := sets } ∧
    Edits l.pause_parked sets cls position.val now

theorem Moves.rests (link : Option image.HostPfcState) (cls : U8) (position : Usize) {now : Prop → Prop} (same' : ∀ p, now p ↔ p) :
    Moves link link cls position now := by
  cases link with
  | none => exact .inl ⟨rfl, rfl⟩
  | some l => exact .inr ⟨l, _, rfl, rfl, (Edits.refl _ _ _).as fun p => (same' p).symm⟩

theorem unparks {link link' : Option image.HostPfcState} {cls : U8} {position : Usize} {leaves : Bool} {now : Prop → Prop}
    (run : scalar.host.unpark link leaves cls position = ok link') (how : ∀ p, now p ↔ p ∧ leaves = false) :
    Moves link link' cls position now := by
  cases leaves with
  | false => cases same run; exact .rests _ _ _ fun p => by simp [how]
  | true =>
    have run : scalar.host.timeout.unpark link cls position = ok link' := by
      unfold scalar.host.timeout.unpark; exact run
    cases link with
    | none => cases same run; exact .inl ⟨rfl, rfl⟩
    | some l =>
      cases link' with
      | none =>
        unfold scalar.host.timeout.unpark at run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        cases same run
      | some l' =>
        obtain ⟨_, eq, is, edit⟩ := unparked run _ rfl
        cases eq
        exact .inr ⟨l, _, rfl, congrArg some is, edit.as fun p => by simp [how]⟩

/-! ## Feedback -/

/-- The result of the specification for an ACK or a NACK. -/
def responseOf (said : SelectiveSaid) (c : Config) (rate now due : Nat) (r : image.RoceGenerator) (within : Bool) (floor : Option Nat)
    (x : SelectiveSenderState) : Option SelectiveSenderResult :=
  match said with
  | .ack header => onAck c rate now due (ackOf r header) within floor x
  | .nack header => onNack c rate now due (nackOf r header) within floor x

/-- **What feedback does to the rate controller.** It first applies its instants up to now, if the message is not complete and the
    sender still tries. The end of the message, or of the retries, freezes it. An echo of a CE mark cuts the rate. -/
def rateAfter (said : SelectiveSaid) (c : Config) (r : image.RoceGenerator) (x x' : SelectiveSenderState) (now : Nat) :
    LeanGuard.Days.Dcqcn.State :=
  let ends := match said with
    | .ack _ => !isComplete c x && isComplete c x'
    | .nack _ => !x.exhausted && x'.exhausted
  let tries := match said with
    | .ack _ => !x.exhausted
    | .nack _ => !x'.exhausted
  reactTo r (ends && RoceProof.enabled r) (said.echo && !isComplete c x' && tries && RoceProof.enabled r) now
    (if isComplete c x || x.exhausted then DcqcnProof.state r.controller
      else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config) (DcqcnProof.state r.controller) now).1)

/-- **An ACK or a NACK is a step of the specification of selective recovery.** `size` is the size of an ACK, which the sender does
    not read. `Reacted` says that the state, the next tick and the configuration of the pair are those of the result. The pair
    leaves the set of its class unless it still waits. The flow, the token and the size of the pair stay (`fixedOf`). -/
def SelectiveFedOnSpec (stop : U64) (cls : U8) (said : SelectiveSaid) (pfc : Option image.HostPfcState) (position : Usize)
    (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) (a : Raw)
    (out : SelectiveReaction) (r' : image.RoceGenerator) (s' : roce_selective.RoceSelectiveSenderState) : Prop :=
  fixedOf out.generator = fixedOf g ∧ ∀ size, let c := selectiveConfig r s size
    let x := selectiveSenderState g r s
    ∃ within result, responseOf said c (rate r') a.key.time_ns.val (due r') r within (floor g r) x = some result ∧
      SelectiveProof.Reacted g out.generator r r' s s' stop.val within out.timers.tick_ns result ∧
      ⟨out.timers.superseded_ns.map UScalar.val, out.timers.timer_ns.map UScalar.val⟩ = result.timerChange ∧
      SelectiveProof.Controlled r r'.controller (rateAfter said c r x result.state a.key.time_ns.val) ∧
      Moves pfc out.pfc cls position fun was => was ∧ waitsOn c result.state = true

theorem _root_.SelectiveProof.Live.feeds {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {said : SelectiveSaid} {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState} {position : Usize}
    {a : Raw} {out : SelectiveReaction} {back} (live : Live g r s) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel packet.flow = ok (some s, back))
    (run : SelectiveReacts node net packet said sel pfc position g a out) :
    ∃ r' s' cls, scalar.image_flow_priority net packet.flow = ok (.Ok cls) ∧
      SelectiveFedOnSpec net.stop_time_ns cls said pfc position g r s a out r' s' ∧ out.selective = back (some s') ∧
      out.generator.kind = .Roce r' ∧ Live out.generator r' s' ∧ s'.flow = s.flow ∧ out.token = r'.pacing_timer_payload := by
  obtain ⟨flow, r0, s0, back0, res, r', s', known, kind', found', react, parks, stored, token, timers, _⟩ := run
  cases kind.symm.trans kind'
  have e := same (found.symm.trans found')
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have class' : scalar.image_flow_priority net packet.flow = ok (.Ok flow.priority) := by
    unfold scalar.image_flow_priority; rw [known]; simp [core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_, _, steps, _, lands⟩ := SelectiveSaid.reaches _ react _ rfl
  have same' : fixedOf out.generator = fixedOf g := by
    obtain ⟨moves, ⟨r2, kind2, clock⟩, -⟩ := lands _ rfl
    simp only [clockOf, Prod.mk.injEq] at clock
    have flow' : out.generator.flow = g.flow := moves.flow
    have is' : out.generator.kind = .Roce r2 := kind2
    simp only [fixedOf, kind, is', flow', clock, steps.token, steps.mtu, steps.total]
  have spec : SelectiveFedOnSpec net.stop_time_ns flow.priority said pfc position g r s a out r' s' := by
    refine ⟨same', fun size => ?_⟩
    intro c x
    have leaves : ∀ {within result}, SelectiveProof.Reacted g out.generator r r' s s' net.stop_time_ns.val within res.timers.tick_ns result →
        scalar.selective.should_remove_pause_park out.generator r' s' = ok res.remove_pause_park →
        Moves pfc out.pfc flow.priority position fun was => was ∧ waitsOn c result.state = true := fun reacted removed => by
      refine unparks parks fun p => ?_
      rw [leaves_of reacted.live removed size, reacted.config, reacted.state]
      simp [c]
    cases said with
    | ack header =>
      obtain ⟨within, result, spec, reacted, change, control⟩ := ack_refines size live react
      have ends : result.state.exhausted = s'.exhausted := (congrArg SelectiveSenderState.exhausted reacted.state).symm
      refine ⟨within, result, spec, timers ▸ reacted, timers ▸ change, ?_, leaves reacted (ack_leaves _ react _ rfl)⟩
      exact control
    | nack header =>
      obtain ⟨within, result, spec, reacted, change, control⟩ := nack_refines size live react
      have ends : result.state.exhausted = s'.exhausted := (congrArg SelectiveSenderState.exhausted reacted.state).symm
      refine ⟨within, result, spec, timers ▸ reacted, timers ▸ change, ?_, leaves reacted (nack_leaves _ react _ rfl)⟩
      unfold rateAfter
      dsimp only
      rw [ends]
      exact control
  obtain ⟨_, _, _, reacted, _⟩ := spec.2 0
  have named : s'.flow = s.flow := by
    exact (congrArg (·.flow) (lands _ rfl).2.2.2.1).trans steps.flow
  exact ⟨r', s', _, class', spec, stored, reacted.kind, reacted.live, named, token⟩

/-! ## The timeout -/

/-- **A live timer that is due is a timeout of the specification.** It asks for every packet again that is not acknowledged, or it
    ends the last retry and stops the sender. The flow, the token and the size of the pair stay. -/
def SelectiveTimedOutOnSpec (stop : U64) (cls : U8) (pfc : Option image.HostPfcState) (position : Usize)
    (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) (a : Raw)
    (new : Renewal) (r' : image.RoceGenerator) (s' : roce_selective.RoceSelectiveSenderState) : Prop :=
  fixedOf new.generator = fixedOf g ∧ ∀ size, let c := selectiveConfig r s size
    let x := selectiveSenderState g r s
    let moved := (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config) (DcqcnProof.state r.controller)
      (LeanGuard.Days.Dcqcn.later a.key.time_ns.val 1)).1
    liveTimeout x a.key.time_ns.val s.timer_generation.val = true ∧ r.pacing_timer_payload = a.payload ∧
    ∃ within, let result := onTimeout c (rate r') a.key.time_ns.val s.timer_generation.val within x
      SelectiveProof.Reacted g new.generator r r' s s' stop.val within new.tick result ∧
      ⟨none, new.deadline.map UScalar.val⟩ = result.timerChange ∧
      SelectiveProof.Controlled r r'.controller (if s'.exhausted && RoceProof.enabled r
        then (LeanGuard.Days.Dcqcn.settle (DcqcnProof.cfg r.controller.config) moved a.key.time_ns.val).1 else moved) ∧
      Moves pfc new.pfc cls position fun was => was ∧ waitsOn c result.state = true

theorem _root_.SelectiveProof.Live.expires {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState} {position : Usize}
    {a : Raw} {new : Renewal} {back} (live : Live g r s) (kind : g.kind = .Roce r) (busy : ¬Idle g)
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back))
    (run : selectiveQp net flow pfc sel position g a (some new)) :
    ∃ r' s' cls, scalar.image_flow_priority net flow = ok (.Ok cls) ∧
      SelectiveTimedOutOnSpec net.stop_time_ns cls pfc position g r s a new r' s' ∧ new.selective = back (some s') ∧
      new.generator.kind = .Roce r' ∧ Live new.generator r' s' ∧ s'.flow = s.flow := by
  obtain ⟨r0, s0, back0, kind', found', _, cls, res, r', s', class', late, parks, stored, tick, deadline⟩ := run
  cases kind.symm.trans kind'
  have e := same (found.symm.trans found')
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have spec : SelectiveTimedOutOnSpec net.stop_time_ns cls pfc position g r s a new r' s' := by
    obtain ⟨flow', is', _, size', token', _⟩ := selective_timeout busy _ late _ rfl
    refine ⟨by dsimp only at flow' is' size' token'; simp only [fixedOf, kind, is', flow', token'.1, size'.1, size'.2], fun size => ?_⟩
    intro c x moved
    obtain ⟨alive, token, within, reacted, change, control⟩ := timeout_refines size live late
    refine ⟨alive, token, within, tick ▸ reacted, deadline ▸ change, control, ?_⟩
    have removed := timeout_leaves _ late _ rfl
    have parks : scalar.host.unpark pfc res.remove_pause_park cls position = ok new.pfc := by
      cases leaves : res.remove_pause_park <;> rw [leaves] at parks
      · exact parks
      · exact parks
    refine unparks parks fun p => ?_
    rw [leaves_of reacted.live removed size, reacted.config, reacted.state]
    simp [c, x]
  obtain ⟨_, _, _, reacted, _⟩ := spec.2 0
  exact ⟨r', s', _, class', spec, stored, reacted.kind, reacted.live, (selective_timeout busy _ late _ rfl).2.2.1.flow⟩

/-- A timer that is out of date is none of the specification. -/
theorem _root_.SelectiveProof.Live.stale {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState} {position : Usize} {a : Raw}
    (run : selectiveQp net flow pfc sel position g a none) :
    ∃ r s, g.kind = .Roce r ∧ recordFor sel flow = some s ∧
      (liveTimeout (selectiveSenderState g r s) a.key.time_ns.val s.timer_generation.val && decide (r.pacing_timer_payload = a.payload)) = false := by
  obtain ⟨r, s, back, kind, found, run⟩ := run
  dsimp only at run
  rw [live_selective_timeout_refines (g := g), ok.injEq] at run
  exact ⟨r, s, kind, recordFor_some found, run⟩

/-! ## The restart -/

/-- **A pair that waited for the link starts again**, by a step of the specification. `within` says whether its next tick is
    before the stop time. -/
def SelectiveRestartedOnSpec (stop : U64) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (s : roce_selective.RoceSelectiveSenderState) (a : Raw) (o : Option (event.PayloadId × U64)) (g' : image.FlowGeneratorState)
    (r' : image.RoceGenerator) : Prop :=
  ∀ size, let c := selectiveConfig r s size
    let x := selectiveSenderState g r s
    ∃ t within, SelectiveProof.Reacted g g' r r' s s stop.val within t (onResume c (rate r') a.key.time_ns.val within x) ∧
      o = t.map (fun t => (r.pacing_timer_payload, t)) ∧
      SelectiveProof.Controlled r r'.controller (if isComplete c x || s.exhausted then DcqcnProof.state r.controller
        else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config) (DcqcnProof.state r.controller) a.key.time_ns.val).1)

theorem _root_.SelectiveProof.Live.restarts {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)}
    {ctx : C} {a : Raw} {stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {o : Option (event.PayloadId × U64)} {back}
    (live : Live g r s) (kind : g.kind = .Roce r) (found : scalar.selective.find_sender_mut sel g.flow = ok (some s, back))
    (run : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) :
    ∃ r', SelectiveRestartedOnSpec stop g r s a o g' r' ∧ g'.kind = .Roce r' ∧ Live g' r' s := by
  unfold scalar.pfc.resume.restart_one at run
  obtain ⟨found', look, run⟩ := bound run
  obtain rfl := found_same look found
  have spec := fun size => resume_refines size live kind run
  obtain ⟨r', _, _, reacted, _⟩ := spec 0
  refine ⟨r', fun size => ?_, reacted.kind, reacted.live⟩
  obtain ⟨r1, t, within, reacted', rest⟩ := spec size
  cases reacted.kind.symm.trans reacted'.kind
  exact ⟨t, within, reacted', rest⟩

/-! ## The pacing tick -/

/-- A tick that the link stops puts the pair into the set of its class, if it has data to send. -/
theorem gate_moves {net : image.SimulationImage} {a : Raw} {flow : event.FlowId} {pfc pfc' : Option image.HostPfcState}
    {position : Usize} {o : Option scalar.selective.SelectiveTick} {cls : U8} (inv : SelectiveProof.SenderInv g r s) (size : Nat)
    (class' : scalar.image_flow_priority net flow = ok (.Ok cls))
    (run : scalar.selective.gate_tick a flow position g r s pfc net none = ok (.Ok o, g', pfc')) :
    Moves pfc pfc' cls position fun was =>
      was ∨ o.isSome = true ∧ hasSendWork (selectiveConfig r s size) (selectiveSenderState g r s) = true := by
  cases pfc with
  | none => cases same run; exact .inl ⟨rfl, rfl⟩
  | some l =>
  unfold scalar.selective.gate_tick at run
  obtain ⟨⟨parts, back⟩, open', run⟩ := bound run
  rcases link_parts open' with ⟨rfl, back'⟩ | ⟨credit, rfl, wrote⟩
  · cases same run
    rw [back']
    exact .rests _ _ _ fun p => by simp
  obtain ⟨cls', known, run⟩ := bound run
  cases same (known.symm.trans class')
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨s1, blocked⟩, look, run⟩ := bound run
  have own : s1 = r := by
    cases credit with
    | none =>
      obtain ⟨_, _, look⟩ := bound look
      obtain ⟨_, _, look⟩ := bound look
      obtain ⟨_, _, look⟩ := bound look
      cases same look; rfl
    | some k =>
      obtain ⟨o1, _, look⟩ := bound look
      obtain ⟨⟨_, _⟩, inner, look⟩ := bound look
      cases same look
      cases o1 with
      | none => cases same inner; rfl
      | some _ =>
        obtain ⟨_, _, inner⟩ := bound inner
        obtain ⟨_, _, inner⟩ := bound inner
        cases same inner; rfl
  subst own
  cases blocked with
  | false =>
    simp only [uncurry, Bool.false_eq_true, ite_false] at run
    cases same run
    rw [wrote]
    exact .rests _ _ _ fun p => by simp
  | true =>
    simp only [uncurry, ite_true] at run
    obtain ⟨b, work, run⟩ := bound run
    rw [has_send_work_refines (ackSize := size) inv, ok.injEq] at work
    obtain ⟨sets, put, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    rw [wrote, work]
    cases b with
    | true => exact .inr ⟨l, _, rfl, rfl, (stored (by simpa only [ite_true] using put)).as fun p => by simp⟩
    | false => cases same put; exact .rests _ _ _ fun p => by simp

/-- The packet of a tick. -/
def carried' (flow : event.FlowId) (now : U64) (e : roce.RoceEmission) : image.PacketDescriptor :=
  ⟨e.payload, flow, e.bytes, false, .RoceData ⟨e.psn, now, e.retransmission⟩⟩

/-- **A pacing tick is a step of the specification of selective recovery.** The rate controller first applies its instants up to
    now. A closed link stops the pair, and the pair joins the set of its class if it has data to send. An open one lets it send,
    or leaves it at its closed window. `Ticked` holds the state, the packet, the timer and the next tick. -/
def SelectiveTickedOnSpec (net : image.SimulationImage) (flow : event.FlowId) (cls : U8) (position : Usize) (count : U64)
    (pfc pfc' : Option image.HostPfcState) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (s : roce_selective.RoceSelectiveSenderState) (a : Raw) (next sourced next' sourced' : U64) (step : scalar.host.pair.Tick)
    (g' : image.FlowGeneratorState) (r' : image.RoceGenerator) (s' : roce_selective.RoceSelectiveSenderState) : Prop :=
  ∀ size, ∃ advance ctrl did, let r₀ := { r with controller := ctrl, pacer_armed := false }
    let c := selectiveConfig r s size
    let x := selectiveSenderState g r₀ s
    let out := onTick c (rate r₀) a.key.time_ns.val (due r₀)
      (decide (a.key.time_ns.val + r.pacer.pacing_interval_ns.val ≤ net.stop_time_ns.val)) x
    PfcControl.HostRole.Armed a g r ∧
    PfcControl.HostRole.Advanced a flow false (isComplete c x || s.exhausted) r.controller ctrl advance ∧
    (Stops c x net flow pfc ∧
        Ticked g g' r₀ r' s s' size a.target count next sourced next' sourced' did (onBlockedTick c (rate r₀) x) none ∨
      ¬Stops c x net flow pfc ∧
        Ticked g g' r₀ r' s s' size a.target count next sourced next' sourced' did out (tickFloor c (rate r₀) a.key.time_ns.val out)) ∧
    step.tick_ns = did.tick_ns ∧ step.timer_ns = did.timer_ns ∧ step.data = did.emission.map (carried' flow a.key.time_ns) ∧
    selectiveConfig r' s' size = c ∧
    Moves pfc pfc' cls position fun was => was ∨ Stops c x net flow pfc ∧ hasSendWork c x = true

theorem _root_.SelectiveProof.Live.ticks {net : image.SimulationImage} {flow : event.FlowId} {position : Usize}
    {count next sourced next' sourced' : U64} {pfc pfc' : Option image.HostPfcState}
    {sel sel' : Option roce_selective.HostSelectiveRoceState} {a : Raw} {rows rows' : scalar.host.RoceRows} {cls : U8}
    {step : scalar.host.pair.Tick} {back} (live : Live g r s) (kind : g.kind = .Roce r) (class' : scalar.image_flow_priority net flow = ok (.Ok cls))
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back))
    (run : scalar.host.pair.selective_repeat
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g next sourced pfc sel rows = ok (.Ok step, g', next', sourced', pfc', sel', rows')) :
    ∃ r' s', SelectiveTickedOnSpec net flow cls position count pfc pfc' g r s a next sourced next' sourced' step g' r' s' ∧
      sel' = back (some s') ∧ g'.kind = .Roce r' ∧ Live g' r' s' ∧ s'.flow = s.flow := by
  unfold scalar.host.pair.selective_repeat at run
  dsimp only at run
  obtain ⟨o, armed, run⟩ := bound run
  cases o with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  have armed := armed_tick kind armed
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  rw [kind] at run
  dsimp only at run
  rw [found, bind_ok] at run
  dsimp only [uncurry] at run
  rw [show scalar.selective.snapshot false g r s = ok none from rfl, bind_ok] at run
  obtain ⟨b, done, run⟩ := bound run
  obtain ⟨⟨s0, frozen⟩, pick, run⟩ := bound run
  obtain ⟨live0, _⟩ := live.arrived armed.tick
  rw [is_complete_refines (g := g) (ackSize := 0) live0.valid.inv, ok.injEq] at done
  have picked : s0 = s ∧ frozen = (b || s.exhausted) := by
    cases b <;> cases same pick <;> simp
  obtain ⟨rfl, rfl⟩ := picked
  dsimp only [uncurry] at run
  obtain ⟨⟨o1, dc⟩, phase, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r1, g1, r', s', n1, v1, link1⟩, tick, run⟩ := bound run
  dsimp only [uncurry] at run
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok did =>
  simp only [bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨data, carries, run⟩ := bound run
  cases same run
  obtain ⟨ctrl, advance, phase', advanced⟩ := PfcControl.HostRole.phase_one_refines a flow false (b || s0.exhausted)
    r.controller fun _ => live.ready.when_due _
  have e := same (phase.symm.trans phase')
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have ready : RoceProof.Ready { r with controller := dc } :=
    live.ready.advance advanced (RoceProof.same_config r dc advanced.1) rfl
  have control : SelectiveProof.Controlled r dc (DcqcnProof.state dc) := ⟨advanced.1, rfl, ready⟩
  have free : r.window_parked = false := (live.arrived armed.tick).2
  have live0 : Live g { r with controller := dc, pacer_armed := false } s0 :=
    ((control.live live).arrived (by exact armed.tick)).1
  have config := fun size : Nat => control.selective (s := s0) size
  have opened : ∃ o g2, scalar.selective.gate_tick a flow position g { r with controller := dc, pacer_armed := false } s0 pfc net none =
      ok (.Ok o, g2, pfc') := by
    unfold scalar.selective.tick at tick
    obtain ⟨⟨o, g2, link2⟩, gate, tick⟩ := bound tick
    dsimp only [uncurry] at tick
    cases o with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tick
    | Ok o =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at tick
    cases o with
    | some _ => cases same tick; exact ⟨_, _, gate⟩
    | none =>
      obtain ⟨⟨_, _, _, _, _, _⟩, _, tick⟩ := bound tick
      cases same tick; exact ⟨_, _, gate⟩
  obtain ⟨o, g2, gate⟩ := opened
  have spec : SelectiveTickedOnSpec net flow cls position count pfc pfc' g r s0 a next sourced next' sourced' ⟨did.tick_ns, did.timer_ns, data⟩ g' r' s' := by
    intro size
    have steps := tick_refines size live0.valid rfl free armed.time tick
    have stops := (gate_refines size live0.valid.inv live0.valid.cursor rfl gate).1
    have moves := gate_moves live0.valid.inv size class' gate
    have same' : selectiveConfig { r with controller := dc, pacer_armed := false } s0 size = selectiveConfig r s0 size := config size
    dsimp only at steps
    rw [same'] at steps stops moves
    refine ⟨o1, dc, did, armed, done ▸ advanced, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · by_cases shut : Stops (selectiveConfig r s0 size) (selectiveSenderState g { r with controller := dc, pacer_armed := false } s0) net flow pfc
      · exact .inl ⟨shut, steps.1 shut⟩
      · exact .inr ⟨shut, steps.2 shut⟩
    · cases e : did.emission with
      | none => rw [e] at carries; cases same carries; rfl
      | some e' => rw [e] at carries; obtain ⟨_, is, carries⟩ := bound carries; cases same is; cases same carries; rfl
    · have keeps : Frame g g' { r with controller := dc, pacer_armed := false } r' s0 s' := by
        by_cases shut : Stops (selectiveConfig r s0 size) (selectiveSenderState g { r with controller := dc, pacer_armed := false } s0) net flow pfc
        · exact (steps.1 shut).frame
        · exact (steps.2 shut).frame
      obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, _, rfl⟩⟩ := keeps
      exact same'
    · rw [stops] at moves; exact moves
  have after : Live g' r' s' ∧ g'.kind = .Roce r' ∧ s'.flow = s0.flow := by
    have named : Frame g g' { r with controller := dc, pacer_armed := false } r' s0 s' → s'.flow = s0.flow := fun frame => by
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := frame.selective
      rfl
    have steps := tick_refines 0 live0.valid rfl free armed.time tick
    dsimp only at steps
    by_cases shut : Stops (selectiveConfig { r with controller := dc, pacer_armed := false } s0 0)
        (selectiveSenderState g { r with controller := dc, pacer_armed := false } s0) net flow pfc
    · exact ⟨(steps.1 shut).live live0.ready, (steps.1 shut).kind, named (steps.1 shut).frame⟩
    · exact ⟨(steps.2 shut).live live0.ready, (steps.2 shut).kind, named (steps.2 shut).frame⟩
  exact ⟨r', s', spec, rfl, after.2.1, after.1, after.2.2⟩

end DispatchProof.OnSpec
