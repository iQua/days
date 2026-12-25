import Proof.Roce.Rate

/-!
# The controller of a sender at a reply

A reply first brings the controller up to the present, but not beyond it: its own ns is still to come. A reply that ends the
flow then freezes the controller. A CE echo cuts the rate, if the flow is not at its end. All of that is `control` of the
specification. The Rust adds up what the two calls of the controller count. This holds for Go-back-N and for selective recovery.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn

/-- Every byte is acknowledged, so the timers of the controller stand still. -/
def frozen (r : RoceGenerator) : Bool := decide (r.pacer.total_bytes.val ≤ r.snd_una.val)

/-- The first missing byte after a reply. -/
def frontier (r : RoceGenerator) (h : RoceAckHeader) : Nat := max r.snd_una.val h.acknowledgment.val

/-- The reply cuts the rate. -/
def feed (r : RoceGenerator) (h : RoceAckHeader) : Bool :=
  h.ce_echo && frontier r h < r.pacer.total_bytes.val && enabled r

/-- The reply ends the flow. -/
def freeze (r : RoceGenerator) (h : RoceAckHeader) : Bool :=
  r.snd_una.val < r.pacer.total_bytes.val && r.pacer.total_bytes.val ≤ frontier r h && enabled r

/-! ## Up to the present -/

def PrefixCall (s : DcqcnController) (halt : Bool) (b : U64)
    (a : DcqcnAdvance) (c : DcqcnController) : Prop :=
  (dcqcn_materialize s halt b = ok (none, c) ∧ a = zeroAdvance) ∨
    dcqcn_materialize s halt b = ok (some (s, a), c)

/-- The controller up to `now`, which is the first ns that does not count. `halt`: the sender is at its end. -/
structure Prior (halt : Bool) (r : RoceGenerator) (now : U64) (a : DcqcnAdvance) (c : DcqcnController) : Prop where
  run : PrefixCall r.controller halt now a c
  config : c.config = r.controller.config
  alpha : c.alpha_q63.val ≤ alphaOne
  ticks : a.alpha_ticks.val ≤ c.next_alpha_ns.val
  off : halt = true ∨ r.controller.armed = false → c = r.controller ∧ a = zeroAdvance
  early : halt = false → now.val ≤ due c
  view : halt = false → (state c, counts a) =
    materialize (cfg r.controller.config) (state r.controller) now.val

theorem prior_refines (halt : Bool) (r : RoceGenerator) (now : U64) (hv : Ready r) :
    ∃ a c, Prior halt r now a c := by
  have asleep (h : r.controller.armed = false) : now.val ≤ due r.controller := by
    simp only [due, hv.dormant h, increaseDue, decreaseDue, pristine,
      Bool.false_eq_true, ite_false, min_self]
    exact u64_le _
  by_cases skip : halt = true ∨ now.val ≤ due r.controller
  · have dormant := (skipped_iff r.controller halt now).mpr skip
    have le (live : halt = false) : now.val ≤ due r.controller :=
      skip.resolve_left (by simp [live])
    refine ⟨zeroAdvance, r.controller, .inl ⟨dormant, rfl⟩, rfl, hv.alpha, Nat.zero_le _,
      fun _ => ⟨rfl, rfl⟩, le, fun live => ?_⟩
    rw [materialize, dite_eq_left (by exact Or.inl (le live))]
    rfl
  · obtain ⟨a, c, run, same, spec, alpha, ticks, early⟩ :=
      materialize_spec _ now hv.valid hv.alpha
    obtain ⟨h, late⟩ := not_or.mp skip
    refine ⟨a, c, .inr ?_, same, alpha, ticks, ?_, fun _ => early, fun _ => spec⟩
    · obtain ⟨d, hd, dv⟩ := due_ns_refines r.controller
      change d.val = due r.controller at dv
      simp only [dcqcn_materialize, ite_eq_right h, hd, bind_ok, ge_iff_le, UScalar.le_equiv,
        dv, ite_eq_right late, run]
      rfl
    · exact fun off => (late (asleep (off.resolve_left h))).elim

theorem Prior.armed {halt : Bool} {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (h : Prior halt r now a c) (live : halt = false) : (state c).armed = (state r.controller).armed := by
  have eq := congrArg (fun x : State × Counts => x.1.armed) (h.view live)
  exact eq.trans (armed_materialize _ _ _ _)

/-! ## The sum of the counts -/

def Combined (a b k : DcqcnAdvance) : Prop :=
  a.alpha_ticks + b.alpha_ticks = ok k.alpha_ticks ∧
  a.increase_fires + b.increase_fires = ok k.increase_fires ∧
  a.decrease_cuts + b.decrease_cuts = ok k.decrease_cuts ∧
  counts k = (counts a).add (counts b)

def Room (a : DcqcnAdvance) (n : Counts) : Prop :=
  a.alpha_ticks.val + n.alphaTicks ≤ maxU64 ∧ n.increaseFires = 0 ∧ n.decreaseCuts = 0

theorem combine_counts {a b : DcqcnAdvance} (room : Room a (counts b)) :
    ∃ k, Combined a b k := by
  obtain ⟨u, hu, vu⟩ := add64 (x := a.alpha_ticks) (y := b.alpha_ticks) room.1
  have fi : b.increase_fires.val = 0 := room.2.1
  have cut : b.decrease_cuts.val = 0 := room.2.2
  obtain ⟨v, hv, vv⟩ := add64 (x := a.increase_fires) (y := b.increase_fires)
    (by rw [fi, Nat.add_zero]; exact u64_le _)
  obtain ⟨w, hw, vw⟩ := add64 (x := a.decrease_cuts) (y := b.decrease_cuts)
    (by rw [cut, Nat.add_zero]; exact u64_le _)
  exact ⟨⟨u,v,w⟩, hu, hv, hw, by simp only [counts, Counts.add, vu, vv, vw]⟩

def suffix (v : Config) (s : State) (b : Nat) :=
  if b = 0 then (s, 0) else alphaThrough v s (b - 1)

private theorem available (a : DcqcnAdvance) (v : Config) (s : State) (now : U64)
    (h : a.alpha_ticks.val ≤ s.nextAlphaNs) :
    a.alpha_ticks.val + (suffix v s now.val).2 ≤ maxU64 := by
  have bound := u64_le now
  have init := u64_le a.alpha_ticks
  unfold suffix alphaThrough
  split
  · exact init
  split
  · exact init
  · rename_i active
    have cmp : ¬(now.val - 1 < s.nextAlphaNs ∨ s.nextAlphaNs = maxU64) := by simpa using active
    have lim := Nat.div_le_self (now.val - 1 - s.nextAlphaNs) v.alphaIntervalNs
    dsimp only
    omega

def applyEdge (finish : Bool) (v : Config) (s : State) (b : Nat) :=
  if finish then settle v s b else onFeedback v s b

theorem prefix_edge {halt : Bool} {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (prefixRun : Prior halt r now a c) (live : halt = false) (finish : Bool) :
    let first := applyEdge finish (cfg c.config) (state c) now.val
    Room a first.2 ∧
      (first.1, (counts a).add first.2) =
        applyEdge finish (cfg r.controller.config) (state r.controller) now.val := by
  intro first
  have early := prefixRun.early live
  have alone : materialize (cfg r.controller.config) (state c) now.val = (state c, {}) := by
    rw [materialize, dite_eq_left (by exact Or.inl early)]
  have space := available a (cfg r.controller.config) (state c) now prefixRun.ticks
  cases active : r.controller.armed
  · obtain ⟨rfl, rfl⟩ := prefixRun.off (.inr active)
    cases finish <;> simp [first, applyEdge, settle, onFeedback, state, active, Room,
      zeroAdvance, counts, Counts.add]
  · have st : (state r.controller).armed = true := active
    have ct := (prefixRun.armed live).trans st
    unfold first applyEdge
    rw [prefixRun.config]
    cases finish <;> simp only [Bool.false_eq_true, ite_false, ite_true, settle, onFeedback,
      ct, st, Bool.not_true, alone, ← prefixRun.view live]
    all_goals
      refine ⟨⟨?_, rfl, rfl⟩, ?_⟩
      · simpa only [suffix, Nat.zero_add] using space
      · simp only [Counts.add, Nat.zero_add, Nat.add_zero]

/-! ## What the reply does with the controller -/

/-- The controller after a step. `halt`: the sender was at its end before, so its controller stands still. `finish`: the step
ends it. `cut`: the step brings an echo. -/
def reacted (r : RoceGenerator) (halt finish cut : Bool) (now : U64) : State × Counts :=
  if halt then (state r.controller, {})
  else if finish then settle (cfg r.controller.config) (state r.controller) now.val
  else if cut then onFeedback (cfg r.controller.config) (state r.controller) now.val
  else materialize (cfg r.controller.config) (state r.controller) now.val

def edgeCall (finish : Bool) (c : DcqcnController) (now : U64) :=
  if finish then c.settle now else c.on_feedback now

theorem call_edge {halt : Bool} {r : RoceGenerator} {now : U64}
    {a : DcqcnAdvance} {c : DcqcnController} (ready : Ready r) (prior : Prior halt r now a c)
    (live : halt = false) (finish : Bool) :
    ∃ b d k, edgeCall finish c now = ok (b, d) ∧ d.config = c.config ∧
      d.alpha_q63.val ≤ alphaOne ∧ Combined a b k ∧
      state d = (applyEdge finish (cfg c.config) (state c) now.val).1 ∧
      (state d, counts k) =
        applyEdge finish (cfg r.controller.config) (state r.controller) now.val := by
  have hv : validConfig (cfg c.config) = true := by rw [prior.config]; exact ready.valid
  have run : Refines c (edgeCall finish c now) (applyEdge finish (cfg c.config) (state c) now.val) := by
    cases finish
    · exact DcqcnProof.on_feedback_refines c now hv prior.alpha
    · exact DcqcnProof.settle_refines c now hv prior.alpha
  obtain ⟨b, d, run, fixed, alpha, view⟩ := run
  have h := prefix_edge prior live finish
  rw [← view] at h
  obtain ⟨k, hk⟩ := combine_counts h.1
  exact ⟨b, d, k, run, fixed, alpha, hk, congrArg Prod.fst view, by rw [hk.2.2.2]; exact h.2⟩

/-- The calls of the Rust after `dcqcn_materialize`, with their counts. -/
def Action (finish cut : Bool) (now : U64) (a : DcqcnAdvance) (c d : DcqcnController) (k : DcqcnAdvance) : Prop :=
  if finish then ∃ b, c.settle now = ok (b, d) ∧ Combined a b k
  else if cut then ∃ b, c.on_feedback now = ok (b, d) ∧ Combined a b k
  else d = c ∧ k = a

structure Acted (r : RoceGenerator) (halt finish cut : Bool) (now : U64)
    (a : DcqcnAdvance) (c d : DcqcnController) (k : DcqcnAdvance) : Prop where
  prior : Prior halt r now a c
  action : Action finish cut now a c d k
  fixed : d.config = c.config
  alpha : d.alpha_q63.val ≤ alphaOne
  view : (state d, counts k) = reacted r halt finish cut now

theorem action_refines (r : RoceGenerator) (halt finish cut : Bool) (now : U64) (ready : Ready r)
    (ends : finish = true → halt = false) (cuts : cut = true → halt = false) :
    ∃ a c d k, Acted r halt finish cut now a c d k := by
  obtain ⟨a, c, prior⟩ := prior_refines halt r now ready
  by_cases done : finish = true
  · obtain ⟨b, d, k, run, fix, alpha, plus, _, view⟩ := call_edge ready prior (ends done) true
    refine ⟨a, c, d, k, prior, ?_, fix, alpha, ?_⟩
    · rw [Action, ite_eq_left done]
      exact ⟨b, run, plus⟩
    · rw [reacted, ends done, ite_eq_right Bool.false_ne_true, ite_eq_left done]
      exact view
  by_cases fed : cut = true
  · obtain ⟨b, d, k, run, fix, alpha, plus, one, view⟩ := call_edge ready prior (cuts fed) false
    refine ⟨a, c, d, k, prior, ?_, fix, alpha, ?_⟩
    · rw [Action, ite_eq_right done, ite_eq_left fed]
      exact ⟨b, run, plus⟩
    · rw [reacted, cuts fed, ite_eq_right Bool.false_ne_true, ite_eq_right done, ite_eq_left fed]
      exact view
  · refine ⟨a, c, c, a, prior, ?_, rfl, prior.alpha, ?_⟩
    · rw [Action, ite_eq_right done, ite_eq_right fed]
      exact ⟨rfl, rfl⟩
    · cases on : halt with
      | true => obtain ⟨rfl, rfl⟩ := prior.off (.inl on); rfl
      | false =>
        rw [reacted, ite_eq_right Bool.false_ne_true, ite_eq_right done, ite_eq_right fed]
        exact prior.view on

private theorem unchanged (v : Config) (s : State) (n : Nat) : (settle v s n).1.armed = s.armed := by
  unfold settle
  split
  · rfl
  · simp only [alphaThrough]
    split_ifs <;> exact armed_materialize _ _ _ _

private theorem activated (v : Config) (s : State) (n : Nat) : (onFeedback v s n).1.armed = true := by
  unfold onFeedback
  split
  · rfl
  · rename_i on
    have yes : s.armed = true := by simpa using on
    simp only [alphaThrough]
    split_ifs <;> exact (armed_materialize _ _ _ _).trans yes

/-- A step keeps a valid controller valid. Only a CE echo can start it. -/
theorem Acted.ready {r b : RoceGenerator} {halt finish cut : Bool} {now : U64} {x y : DcqcnAdvance} {c d : DcqcnController}
    (act : Acted r halt finish cut now x c d y) (valid : Ready r) (mode : cut = true → enabled r = true)
    (cfg' : senderConfig b = senderConfig r) (ctrl : b.controller = d) : Ready b := by
  have value : state d = (reacted r halt finish cut now).1 := congrArg Prod.fst act.view
  simp only [reacted] at value
  apply valid.follows cfg' ctrl (act.fixed.trans act.prior.config) act.alpha
  · intro off
    have inactive : (state d).armed = false := off
    rw [value] at inactive ⊢
    split_ifs at inactive ⊢
    · exact valid.dormant inactive
    · rw [unchanged] at inactive
      rw [settle, ite_eq_left (by simp [inactive]), valid.dormant inactive]
    · rw [activated] at inactive
      contradiction
    · rw [armed_materialize] at inactive
      rw [valid.dormant inactive, asleep]
  · intro off
    change (state d).armed = false
    rw [value]
    split_ifs with _ _ on
    · exact valid.fixed off
    · rw [unchanged]; exact valid.fixed off
    · rw [mode on] at off; cases off
    · rw [armed_materialize]; exact valid.fixed off

/-! ## A reply with Go-back-N -/

def controlAt (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader) (now : U64) :=
  RoceSpec.control (senderConfig r) (senderState g r) (cfg r.controller.config)
    (state r.controller) now.val h.acknowledgment.val h.ce_echo

theorem disabled (r : RoceGenerator) :
    (senderConfig r).congestionControl = .none ↔ enabled r = false := by
  cases hr : r.congestion_control <;> simp [senderConfig, enabled, hr]

theorem feed_iff (r : RoceGenerator) (h : RoceAckHeader) :
    feed r h = true ↔ h.ce_echo = true ∧ frozen r = false ∧
      h.acknowledgment.val < r.pacer.total_bytes.val ∧ enabled r = true := by
  simp [feed, frozen, frontier, max_lt_iff, and_assoc]

theorem freeze_iff (r : RoceGenerator) (h : RoceAckHeader) :
    freeze r h = true ↔ frozen r = false ∧ r.pacer.total_bytes.val ≤ h.acknowledgment.val ∧
      enabled r = true := by
  simp [freeze, frozen, frontier]
  grind

theorem exclusive {r : RoceGenerator} {h : RoceAckHeader} (finish : freeze r h = true) :
    feed r h = false := by
  obtain ⟨_, bound, _⟩ := (freeze_iff r h).mp finish
  rw [Bool.eq_false_iff, ne_eq, feed_iff]
  exact fun t => (Nat.not_lt_of_ge bound) t.2.2.1

/-- A sender without congestion control has a controller that no step changes. -/
theorem reacted_off {r : RoceGenerator} (ready : Ready r) (off : enabled r = false) (halt : Bool) (now : U64) :
    reacted r halt false false now = (state r.controller, {}) := by
  have still := ready.dormant (ready.fixed off)
  rw [reacted, still, asleep]
  simp

theorem control_split {r : RoceGenerator} (g : FlowGeneratorState) (h : RoceAckHeader) (now : U64) (ready : Ready r) :
    controlAt g r h now = reacted r (frozen r) (freeze r h) (feed r h) now := by
  cases off : enabled r with
  | false =>
    rw [show freeze r h = false by simp [freeze, off], show feed r h = false by simp [feed, off], reacted_off ready off,
      controlAt, RoceSpec.control, ite_eq_left (Or.inl ((disabled r).mpr off))]
  | true =>
    simp only [controlAt, RoceSpec.control, reacted, disabled, off, frozen, freeze, feed, frontier,
      show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
      show (senderState g r).sndUna = r.snd_una.val from rfl]
    by_cases done : r.pacer.total_bytes.val ≤ r.snd_una.val
    · simp [done]
    · by_cases bound : r.pacer.total_bytes.val ≤ h.acknowledgment.val
      · simp [done, bound, Nat.lt_of_not_le done]
      · simp [done, bound, Nat.lt_of_not_le done, Nat.lt_of_not_le bound]

/-- The calls of the controller at a reply. -/
theorem control_refines (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader) (now : U64) (ready : Ready r) :
    ∃ a c d k, Acted r (frozen r) (freeze r h) (feed r h) now a c d k ∧ (state d, counts k) = controlAt g r h now := by
  obtain ⟨a, c, d, k, acted⟩ := action_refines r (frozen r) (freeze r h) (feed r h) now ready
    (fun yes => ((freeze_iff r h).mp yes).1) (fun yes => ((feed_iff r h).mp yes).2.1)
  exact ⟨a, c, d, k, acted, by rw [control_split g h now ready]; exact acted.view⟩

end RoceProof
