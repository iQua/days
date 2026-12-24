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

structure Prior (r : RoceGenerator) (now : U64) (a : DcqcnAdvance) (c : DcqcnController) : Prop where
  run : PrefixCall r.controller (frozen r) now a c
  config : c.config = r.controller.config
  alpha : c.alpha_q63.val ≤ alphaOne
  ticks : a.alpha_ticks.val ≤ c.next_alpha_ns.val
  off : frozen r = true ∨ r.controller.armed = false → c = r.controller ∧ a = zeroAdvance
  early : frozen r = false → now.val ≤ due c
  view : frozen r = false → (state c, counts a) =
    materialize (cfg r.controller.config) (state r.controller) now.val

theorem prior_refines (r : RoceGenerator) (now : U64) (hv : Ready r) :
    ∃ a c, Prior r now a c := by
  have asleep (h : r.controller.armed = false) : now.val ≤ due r.controller := by
    simp only [due, hv.dormant h, increaseDue, decreaseDue, pristine,
      Bool.false_eq_true, ite_false, min_self]
    exact u64_le _
  by_cases skip : frozen r = true ∨ now.val ≤ due r.controller
  · have dormant := (skipped_iff r.controller (frozen r) now).mpr skip
    have le (live : frozen r = false) : now.val ≤ due r.controller :=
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

theorem Prior.armed {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (h : Prior r now a c) (live : frozen r = false) : (state c).armed = (state r.controller).armed := by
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

theorem prefix_edge {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (prefixRun : Prior r now a c) (live : frozen r = false) (finish : Bool) :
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

/-! ## The reply itself -/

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

theorem control_split {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (g : FlowGeneratorState) (h : RoceAckHeader) (ready : Ready r) (prior : Prior r now a c) :
    controlAt g r h now =
      if freeze r h then applyEdge true (cfg r.controller.config) (state r.controller) now.val
      else if feed r h then applyEdge false (cfg r.controller.config) (state r.controller) now.val
      else (state c, counts a) := by
  simp only [controlAt, RoceSpec.control, disabled, feed_iff, freeze_iff, applyEdge, ite_true,
    Bool.false_eq_true, ite_false, show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
    show (senderState g r).sndUna = r.snd_una.val from rfl]
  by_cases off : enabled r = false ∨ r.pacer.total_bytes.val ≤ r.snd_una.val
  · have stop : frozen r = true ∨ r.controller.armed = false :=
      off.elim (fun h => .inr (ready.fixed h)) (fun h => .inl (decide_eq_true h))
    obtain ⟨hc, ha⟩ := prior.off stop
    rw [hc, ha, ite_eq_left off]
    have inactive : ¬(frozen r = false ∧ enabled r = true) := by
      simp [frozen]; grind
    split_ifs <;> first | rfl | grind
  · have live : frozen r = false := by simp [frozen]; omega
    have active : enabled r = true := Bool.eq_true_of_not_eq_false (not_or.mp off).1
    rw [ite_eq_right off, prior.view live]
    simp only [live, active, true_and, and_true]
    split <;> rename_i bound
    · rfl
    · simp [Nat.lt_of_not_ge bound]

def edgeCall (finish : Bool) (c : DcqcnController) (now : U64) :=
  if finish then c.settle now else c.on_feedback now

theorem call_edge {r : RoceGenerator} {now : U64}
    {a : DcqcnAdvance} {c : DcqcnController} (ready : Ready r) (prior : Prior r now a c)
    (live : frozen r = false) (finish : Bool) :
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

def Action (r : RoceGenerator) (h : RoceAckHeader) (now : U64)
    (a : DcqcnAdvance) (c d : DcqcnController) (k : DcqcnAdvance) : Prop :=
  if freeze r h then ∃ b, c.settle now = ok (b, d) ∧ Combined a b k
  else if feed r h then ∃ b, c.on_feedback now = ok (b, d) ∧ Combined a b k
  else d = c ∧ k = a

structure Acted (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader) (now : U64)
    (a : DcqcnAdvance) (c d : DcqcnController) (k : DcqcnAdvance) : Prop where
  prior : Prior r now a c
  action : Action r h now a c d k
  fixed : d.config = c.config
  alpha : d.alpha_q63.val ≤ alphaOne
  view : (state d, counts k) = controlAt g r h now

theorem action_refines (g : FlowGeneratorState)
    (r : RoceGenerator) (h : RoceAckHeader) (now : U64) (ready : Ready r) :
    ∃ a c d k, Acted g r h now a c d k := by
  obtain ⟨a, c, prior⟩ := prior_refines r now ready
  have spec := control_split g h ready prior
  unfold controlAt at spec
  by_cases done : freeze r h = true
  · obtain ⟨live, bound, _⟩ := (freeze_iff r h).mp done
    obtain ⟨b, d, k, run, fix, alpha, plus, _, view⟩ := call_edge ready prior live true
    refine ⟨a, c, d, k, prior, ?_, fix, alpha, ?_⟩
    · rw [Action, ite_eq_left done]
      exact ⟨b, run, plus⟩
    · rw [controlAt, spec, ite_eq_left done]
      exact view
  rw [ite_eq_right done] at spec
  by_cases fed : feed r h = true
  · have live := ((feed_iff r h).mp fed).2.1
    obtain ⟨b, d, k, run, fix, alpha, plus, one, view⟩ := call_edge ready prior live false
    refine ⟨a, c, d, k, prior, ?_, fix, alpha, ?_⟩
    · rw [Action, ite_eq_right done, ite_eq_left fed]
      exact ⟨b, run, plus⟩
    · rw [controlAt, spec, ite_eq_left fed]
      exact view
  · refine ⟨a, c, c, a, prior, ?_, rfl, prior.alpha, ?_⟩
    · rw [Action, ite_eq_right done, ite_eq_right fed]
      exact ⟨rfl, rfl⟩
    · rw [controlAt, spec, ite_eq_right fed]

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

/-- A reply keeps a valid controller valid. Only a CE echo can start it. -/
theorem Acted.ready {g : FlowGeneratorState} {r b : RoceGenerator} {h : RoceAckHeader} {now : U64}
    {x y : DcqcnAdvance} {c d : DcqcnController} (act : Acted g r h now x c d y)
    (valid : Ready r) (cfg' : senderConfig b = senderConfig r) (ctrl : b.controller = d) : Ready b := by
  have value : state d = (controlAt g r h now).1 := congrArg Prod.fst act.view
  simp only [controlAt, RoceSpec.control, disabled] at value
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
    rw [value, ite_eq_left (Or.inl off)]
    exact valid.fixed off

end RoceProof
