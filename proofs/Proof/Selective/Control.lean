import Proof.Roce.Control
import Proof.Selective.Tick

/-!
# The controller of a selective sender at a reply and at its timeout

A reply or a timeout first brings the controller up to the present. A step that ends the sender, because every packet is
acknowledged or because the retries are used up, freezes the controller. An echo cuts the rate, if the sender is not at its end. All
of that is `control` of the specification.
-/

namespace SelectiveSpec

open LeanGuard.Days

/-- The controller of the sender `x` that a step changes to `y`. `now` is the first ns that does not count: the time of a reply, and
one ns after the time of a timeout, because the timers of the controller come before it in that ns. -/
def control (c : Config) (x y : SelectiveSenderState) (config : Dcqcn.Config) (state : Dcqcn.State) (now : Nat) (echo : Bool) :
    Dcqcn.State × Dcqcn.Counts :=
  if c.sender.congestionControl = .none ∨ isComplete c x = true ∨ x.exhausted = true then (state, {})
  else if isComplete c y = true ∨ y.exhausted = true then Dcqcn.settle config state now
  else if echo then Dcqcn.onFeedback config state now
  else Dcqcn.materialize config state now

end SelectiveSpec

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce RustTime.dcqcn SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate Ready enabled Prior Action Acted Combined reacted reacted_off action_refines disabled)
open CardProof (ran pacerOf)
open DcqcnProof (counts cfg zeroAdvance)

variable {g g' : FlowGeneratorState} {r r₁ r' : RoceGenerator} {s s' : RoceSelectiveSenderState} {echo : Bool}

/-- The step ends the sender `s`, and its controller. -/
def finishes (r : RoceGenerator) (s s' : RoceSelectiveSenderState) : Bool := !ended r s && ended r s' && enabled r

/-- The step cuts the rate. -/
def cuts (r : RoceGenerator) (s s' : RoceSelectiveSenderState) (echo : Bool) : Bool :=
  !ended r s && !ended r s' && enabled r && echo

theorem finishes_live (h : finishes r s s' = true) : ended r s = false := by
  simp only [finishes, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1

theorem cuts_live (h : cuts r s s' echo = true) : ended r s = false := by
  simp only [cuts, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.1

theorem cuts_mode (h : cuts r s s' echo = true) : enabled r = true := by
  simp only [cuts, Bool.and_eq_true] at h; exact h.1.2

theorem finishes_apart (h : finishes r s s' = true) : cuts r s s' echo = false := by
  simp only [finishes, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [cuts, h.1.2]

theorem ended_iff (r : RoceGenerator) (s : RoceSelectiveSenderState) :
    ended r s = true ↔ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val ∨ s.exhausted = true := by
  simp [ended]

/-- The three cases of the Rust are the cases of the specification. -/
theorem control_split (g g' : FlowGeneratorState) (r r' : RoceGenerator) (s s' : RoceSelectiveSenderState) (echo : Bool) (now : U64)
    (ready : Ready r) :
    SelectiveSpec.control (conf r s) (selectiveSenderState g r s) (selectiveSenderState g' r' s') (cfg r.controller.config)
      (DcqcnProof.state r.controller) now.val echo = reacted r (ended r s) (finishes r s s') (cuts r s s' echo) now := by
  have x : (isComplete (conf r s) (selectiveSenderState g r s) = true ∨ (selectiveSenderState g r s).exhausted = true) ↔
      ended r s = true := by
    rw [ended_iff]; simp only [isComplete, decide_eq_true_eq]; rfl
  have y : (isComplete (conf r s) (selectiveSenderState g' r' s') = true ∨ (selectiveSenderState g' r' s').exhausted = true) ↔
      ended r s' = true := by
    rw [ended_iff]; simp only [isComplete, decide_eq_true_eq]; rfl
  unfold SelectiveSpec.control
  have z : (conf r s).sender.congestionControl = .none ↔ enabled r = false := disabled r
  simp only [x, y, z]
  cases off : enabled r with
  | false =>
    rw [show finishes r s s' = false by simp [finishes, off], show cuts r s s' echo = false by simp [cuts, off],
      reacted_off ready off]
    simp
  | true =>
    cases a : ended r s <;> cases b : ended r s' <;> simp [reacted, finishes, cuts, a, b, off]

/-- `dcqcn_materialize` at the start of the step, and its counts. -/
theorem prior_same {halt : Bool} {now : U64} {a x' : DcqcnAdvance} {c c' : DcqcnController}
    {o : Option (DcqcnController × DcqcnAdvance)} (prior : Prior halt r now a c)
    (first : scalar.dcqcn_materialize r.controller halt now = ok (o, c'))
    (count : (match (generalizing := false) o with
      | none => DcqcnAdvance.Insts.CoreDefaultDefault.default
      | some p => let (_, applied) := p; ok applied) = ok x') : c' = c ∧ x' = a := by
  rcases prior.run with ⟨mat, zero⟩ | mat
  · cases CardProof.same (first.symm.trans mat)
    exact ⟨rfl, by rw [zero]; exact CardProof.same (count.symm.trans DcqcnProof.default_eq)⟩
  · cases CardProof.same (first.symm.trans mat)
    exact ⟨rfl, (CardProof.same count).symm⟩

/-- The two calls after it: the freeze, and then the cut. -/
theorem action_calls {finish cut : Bool} {now : U64} {a k : DcqcnAdvance} {c d : DcqcnController}
    (act : Action finish cut now a c d k) (apart : finish = true → cut = false) :
    ∃ e y, (if finish then ∃ b, c.settle now = ok (b, e) ∧ Combined a b y else e = c ∧ y = a) ∧
      (if cut then ∃ b, e.on_feedback now = ok (b, d) ∧ Combined y b k else d = e ∧ k = y) := by
  unfold Action at act
  cases finish
  · exact ⟨c, a, ⟨rfl, rfl⟩, by simpa using act⟩
  · simp only [ite_true] at act
    exact ⟨d, k, by simpa using act, by simp [apart rfl]⟩

/-- The row of the controller for a step: one if the step changes or freezes the controller, or if a timer has come. -/
def controlRow (key : EventKey) (node : NodeId) (flow : FlowId) (full cut finish : Bool) (bound : U64) (before after : DcqcnController)
    (k : DcqcnAdvance) : Option DcqcnTransitionRecord :=
  if full && (cut || finish || (0 < (counts k).increaseFires + (counts k).decreaseCuts)) then
    some ⟨key, node, flow, if cut then .Feedback else .Advance, bound, k, finish, before, after⟩
  else none

/-- What a reply or a timeout does to its sender, up to its rows. `echo`: the reply has an echo. `bound`: see `control`. -/
structure Reacts (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (echo : Bool) (bound : U64)
    (tick : Option U64) (g' : FlowGeneratorState) (r' : RoceGenerator) (s' : RoceSelectiveSenderState) (k : DcqcnAdvance) : Prop where
  controller : (DcqcnProof.state r'.controller, counts k) = SelectiveSpec.control (conf r s) (selectiveSenderState g r s)
    (selectiveSenderState g' r' s') (cfg r.controller.config) (DcqcnProof.state r.controller) bound.val echo
  tick : tick.map (·.val) = (selectiveSenderState g r s).pacer.scheduled (selectiveSenderState g' r' s').pacer
  moved : Moved g r s g' r' s'

/-- **The end of a reply and of a timeout.** The call has changed `r` to `r₁` and `s` to `s'`, and the controller of `r₁` to `d`. -/
theorem reacted_spec {c d : DcqcnController} {a k : DcqcnAdvance} {bound by_ stop : U64} {tick : Option U64}
    {control : Option nscc.NsccSender} (stands : Stands g r s) (inv : SenderInv g r₁ s') (cursor : CursorLeMin s') (same : Applied { r with controller := c } r₁ s s')
    (rise : s.una_ord.val ≤ s'.una_ord.val)
    (acted : Acted r (ended r s) (finishes r s s') (cuts r s s' echo) bound a c d k)
    (run : scalar.selective.settle g { r₁ with controller := d } s' none by_ stop = ok (.Ok tick, g', r', control)) :
    control = none ∧ Stands g' r' s' ∧ r'.controller = d ∧
      selectiveSenderState g' r' s' = settle (conf r s) (rate r') by_.val stop.val (applied g r s r₁ s') ∧
      Reacts g r s echo bound tick g' r' s' k := by
  obtain ⟨⟨u, w, sender⟩, ⟨_, _, _, _, _, _, _, _, _, sel⟩, sticks⟩ := same
  have fixed : d.config = r.controller.config := acted.fixed.trans acted.prior.config
  have cfg' : conf { r₁ with controller := d } s' = conf r s := by
    rw [sender, sel]; simp [conf, selectiveConfig, senderConfig, fixed]
  have pair : senderConfig { r₁ with controller := d } = senderConfig r := by
    rw [sender]; simp [senderConfig, fixed]
  have pace : r₁.variable_window = true → 0 < d.config.maximum_rate_bps.val := by
    rw [fixed, ← show r₁.controller.config = r.controller.config by rw [sender]; exact acted.prior.config]
    exact inv.facts.rate
  have inv' : SenderInv g { r₁ with controller := d } s' := facts_iff.mpr {inv.facts with rate := pace}
  have live : s'.una_ord.val < totalPackets r₁.pacer.mtu_bytes.val r₁.pacer.total_bytes.val → s'.exhausted = false →
      g.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g.next_emission.status = .Scheduled) := by
    intro more up
    have flat : r₁.pacer = r.pacer ∧ r₁.pacer_armed = r.pacer_armed := by rw [sender]; exact ⟨rfl, rfl⟩
    rw [flat.2]
    rw [flat.1] at more
    exact stands.live (by omega) (Bool.eq_false_iff.mpr fun yes => by rw [sticks yes] at up; cases up)
  obtain ⟨rfl, stands', after, timer, settled⟩ := Stands.settled inv' cursor
    (acted.ready stands.ready cuts_mode pair rfl) sticks live run
  have here : r'.controller = d := by rw [settled.sender]
  have before : { selectiveSenderState g { r₁ with controller := d } s' with
      pacer := pacerOf s.exhausted g.next_emission r₁.pacer_armed } = applied g r s r₁ s' := by
    rw [show r₁.pacer_armed = r.pacer_armed by rw [sender]]; rfl
  refine ⟨rfl, stands', here, ?_, ?_, ?_, ⟨?_, by rw [here]; exact fixed, ?_, by rw [sel]; exact ⟨rfl, rfl, rfl⟩, settled.departure⟩⟩
  · rw [after, cfg', before]
    simp only [rate, here]
  · rw [here, control_split g g' r r' s s' echo bound stands.ready]
    exact acted.view
  · rw [timer, before]; rfl
  · rw [settled.sender, sender]
  · rw [settled.generator]

end SelectiveProof
