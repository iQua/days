import Proof.Dispatch.Lawful
import Proof.Dispatch.RoundStep

/-! # A run can be executed in rounds

`Execution.horizon` ([Lawful.lean](Lawful.lean)) says what rounds with the horizon `min (S + 1, G + L)` do if they are given. `Execution.rounds_exist` gives them.

The serial run executes the events below the horizon first. An event that one LP sends to another is not below it, so each
of these events was pending at the start of the round, or its own LP made it. So the LPs can execute them one LP after the
other, each in key order (`canonicalSerial_reorder`). [RoundStep.lean](RoundStep.lean) turns each of these steps into a step of the round. -/

namespace DispatchProof

open Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {S : StateFamily} {image : SimulationImage S} {step : TransitionRelation S}

private theorem time_le {a b : EventKey} (le : a ≤ b) : a.timeNs ≤ b.timeNs := by
  change EventKey.lexLE _ _ at le
  unfold EventKey.lexLE at le
  omega

/-! ## The events of a round, one LP after the other -/

private theorem key_lt_of {a b : Event} (order : List Event) (ordered : TargetKeyOrdered order) (left : a ∈ order) (right : b ∈ order)
    (same : a.target = b.target) (lt : a.key < b.key) : AppearsBefore a b order := by
  induction order with
  | nil => cases left
  | cons z zs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    rw [appearsBefore_cons_iff]
    rcases List.mem_cons.mp left with rfl | left'
    · rcases List.mem_cons.mp right with rfl | right
      · exact absurd lt (EventKey.lt_irrefl _)
      · exact .inl ⟨rfl, right⟩
    · rcases List.mem_cons.mp right with rfl | right
      · exact absurd (EventKey.lt_trans lt (first _ left' same.symm)) (EventKey.lt_irrefl _)
      · exact .inr (ih rest left' right)

/-- The events of the LPs `nodes`, one LP after the other. -/
def byLP (nodes : List NodeDescriptor) (events : List Event) : List Event :=
  nodes.flatMap fun n => events.filter fun e => decide (e.target = n.id)

private theorem byLP_ordered {nodes : List NodeDescriptor} {events : List Event} (once : (nodes.map NodeDescriptor.id).Nodup)
    (keyed : KeyOrdered events) : TargetKeyOrdered (byLP nodes events) := by
  induction nodes with
  | nil => exact .nil
  | cons n rest ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    refine List.pairwise_append.mpr ⟨List.Pairwise.imp (S := fun a b : Event => a.target = b.target → a.key < b.key) (fun lt _ => lt) (List.Pairwise.filter _ keyed), ih once, fun a left b right same => ?_⟩
    obtain ⟨m, mem, right⟩ := List.mem_flatMap.mp right
    have a' := of_decide_eq_true (List.mem_filter.mp left).2
    have b' := of_decide_eq_true (List.mem_filter.mp right).2
    exact absurd (List.mem_map.mpr ⟨m, mem, (b'.symm.trans same.symm).trans a'⟩) fresh

private theorem byLP_perm {nodes : List NodeDescriptor} {events : List Event} (once : (nodes.map NodeDescriptor.id).Nodup)
    (distinct : events.Nodup) (covered : ∀ e ∈ events, ∃ n ∈ nodes, e.target = n.id) : (byLP nodes events).Perm events := by
  refine (List.perm_ext_iff_of_nodup ?_ distinct).mpr fun e => ?_
  · clear covered
    induction nodes with
    | nil => exact .nil
    | cons n rest ih =>
      obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
      refine List.nodup_append.mpr ⟨distinct.filter _, ih once, fun a left b right same => ?_⟩
      obtain ⟨m, mem, right⟩ := List.mem_flatMap.mp right
      have a' := of_decide_eq_true (List.mem_filter.mp left).2
      have b' := of_decide_eq_true (List.mem_filter.mp right).2
      exact fresh (List.mem_map.mpr ⟨m, mem, (b'.symm.trans (congrArg Event.target same.symm)).trans a'⟩)
  · constructor
    · intro mem
      obtain ⟨n, _, mem⟩ := List.mem_flatMap.mp mem
      exact (List.mem_filter.mp mem).1
    · intro mem
      obtain ⟨n, node, at'⟩ := covered e mem
      exact List.mem_flatMap.mpr ⟨n, node, List.mem_filter.mpr ⟨mem, decide_eq_true at'⟩⟩

private theorem sent_by {before after : MachineState S} {events : List Event} (run : ExecutionInOrder image step before events after) :
    (∃ edges, RoundEmissionDelta before after edges ∧ ∀ p c, (p, c) ∈ edges → p ∈ events ∧ PotentialEmissionEdge step p c) ∧
      ∀ e ∈ events, ∃ n ∈ image.nodes, e.target = n.id := by
  induction run with
  | refl => exact ⟨⟨[], (List.append_nil _).symm, by simp⟩, by simp⟩
  | @step e before middle events after first _ ih =>
    obtain ⟨⟨edges, delta, sent⟩, nodes⟩ := ih
    obtain ⟨_, n, node, r, at', tr, _, _, _, _, _, _, made⟩ := first
    refine ⟨⟨r.children.map (fun child => (e, child)) ++ edges, ?_, fun p c mem => ?_⟩, List.forall_mem_cons.mpr ⟨⟨n, node, at'⟩, nodes⟩⟩
    · unfold RoundEmissionDelta at delta ⊢
      rw [delta, made, List.append_assoc]
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨child, inside, eq⟩ := List.mem_map.mp mem
        cases eq
        exact ⟨List.mem_cons_self, n, _, r, tr, inside⟩
      · exact (sent p c mem).imp_left (List.mem_cons_of_mem _)

/-! ## What a round has done so far -/

/-- `done`: the events that the round has executed. `edges`: what they have made. `gone`: the timers that they have removed. -/
structure Trace (start cpu : RoundState S) (s : MachineState S) (done : List Event) (edges : List (Event × Event))
    (gone : List Event) : Prop where
  emissions : RoundEmissionDelta start.machine cpu.machine edges
  cancelled : cpu.cancelled = start.cancelled ++ gone
  roots : ∀ e ∈ start.machine.pending, e ∈ done ∨ e ∈ gone ∨ e ∈ s.pending
  made : ∀ p c, (p, c) ∈ edges → p ∈ done ∧ (c ∈ done ∨ c ∈ gone ∨ c ∈ s.pending)
  reached : ∀ e, e ∈ done ∨ e ∈ s.pending → RecordedReachableEvent edges start.machine.pending e
  past : ∀ e ∈ done, e ∉ s.pending ∧ e.key ∈ s.allocatedKeys
  apart : ∀ e ∈ gone, e ∉ done ∧ e ∉ s.pending ∧ e.key ∈ s.allocatedKeys

private theorem reached_mono {edges more : List (Event × Event)} {roots : List Event} {e : Event}
    (h : RecordedReachableEvent edges roots e) : RecordedReachableEvent (edges ++ more) roots e := by
  induction h with
  | seed mem => exact .seed mem
  | child _ edge ih => exact .child ih (List.mem_append_left _ edge)

variable {bounds : BoundFamily} {start cpu cpu' : RoundState S} {s s' : MachineState S} {e : Event} {n : NodeDescriptor}
  {done : List Event} {edges : List (Event × Event)} {gone : List Event}

theorem Trace.first (state : RoundState S) : Trace state state state.machine [] [] [] :=
  ⟨(List.append_nil _).symm, (List.append_nil _).symm, fun _ mem => .inr (.inr mem), by simp, fun e mem => .seed (by simpa using mem),
    by simp, by simp⟩

theorem Trace.next (ids : UniqueNodeIds image) (det : TransitionDeterministic step) (h : Trace start cpu s done edges gone)
    (shadow : Shadow image bounds cpu s) (once : AvailableEventStep image step e s s')
    (taken : LocalRoundStep image step bounds n cpu e cpu') : ∃ edges' gone', Trace start cpu' s' (done ++ [e]) edges' gone' := by
  have wf := shadow.wellFormed
  obtain ⟨mem, m, nodeM, r, atM, tr, _, allocates, applies, _, _, pending', _⟩ := once
  obtain ⟨node, ⟨_, ⟨at', _⟩, _⟩, r', tr', _, _, _, _, _, _, made', _, _, _, _, _, cancelled'⟩ := taken
  obtain rfl := node_eq_of_unique_ids ids node nodeM (at'.symm.trans atM)
  rw [shadow.roles n node] at tr'
  obtain rfl := det _ _ _ _ _ tr tr'
  rw [shadow.progress.cancelledTimer_eq] at cancelled'
  have ahead := applies.2.2.2.2.2.2.1.2.2
  have nodup := canonicalPending_nodup wf.1
  have here : ∀ o, o ∈ s'.pending ↔ o ∈ r.children ∨ (o ≠ e ∧ cancelledTimer e r.supersededTimer s.pending ≠ some o ∧ o ∈ s.pending) :=
    fun o => by rw [pending', mem_insertEvents_iff, mem_dispatchResidue_iff nodup]
  have keys : ∀ o ∈ s.pending, o.key ∈ s.allocatedKeys := fun o mem => (wf.2.2.2.1 o mem).1
  have grown : ∀ k ∈ s.allocatedKeys, k ∈ s'.allocatedKeys := fun k mem => by rw [allocates.2.2.2.1]; exact List.mem_append_left _ mem
  have new : ∀ o ∈ r.children, o.key ∉ s.allocatedKeys := allocates.2.2.1
  have on : ∀ o ∈ s.pending, o ∈ done ++ [e] ∨ o ∈ gone ++ (cancelledTimer e r.supersededTimer s.pending).toList ∨ o ∈ s'.pending := by
    intro o mem
    by_cases is : o = e
    · exact .inl (by simp [is])
    by_cases stale : cancelledTimer e r.supersededTimer s.pending = some o
    · exact .inr (.inl (by simp [stale]))
    · exact .inr (.inr ((here o).mpr (.inr ⟨is, stale, mem⟩)))
  have carry : ∀ o, o ∈ done ∨ o ∈ gone ∨ o ∈ s.pending →
      o ∈ done ++ [e] ∨ o ∈ gone ++ (cancelledTimer e r.supersededTimer s.pending).toList ∨ o ∈ s'.pending := by
    rintro o (mem | mem | mem)
    · exact .inl (List.mem_append_left _ mem)
    · exact .inr (.inl (List.mem_append_left _ mem))
    · exact on o mem
  refine ⟨edges ++ r.children.map (fun child => (e, child)), gone ++ (cancelledTimer e r.supersededTimer s.pending).toList,
    ?_, ?_, fun o mem => carry o (h.roots o mem), ?_, ?_, ?_, ?_⟩
  · have := h.emissions
    unfold RoundEmissionDelta at this ⊢
    rw [made', this, List.append_assoc]
  · rw [cancelled', h.cancelled, List.append_assoc]
  · intro p c inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨parent, child⟩ := h.made p c inside
      exact ⟨List.mem_append_left _ parent, carry c child⟩
    · obtain ⟨child, inside, eq⟩ := List.mem_map.mp inside
      cases eq
      exact ⟨by simp, .inr (.inr ((here c).mpr (.inl inside)))⟩
  · intro o inside
    have now := h.reached e (.inr mem)
    rcases inside with inside | inside
    · rcases List.mem_append.mp inside with inside | inside
      · exact reached_mono (h.reached o (.inl inside))
      · rw [List.mem_singleton.mp inside]; exact reached_mono now
    · rcases (here o).mp inside with child | ⟨_, _, old⟩
      · exact .child (reached_mono now) (List.mem_append_right _ (List.mem_map_of_mem child))
      · exact reached_mono (h.reached o (.inr old))
  · intro o inside
    have old : o ∉ s'.pending ∧ o.key ∈ s.allocatedKeys := by
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨absent, key⟩ := h.past o inside
        exact ⟨fun mem => ((here o).mp mem).elim (fun child => new o child key) fun other => absent other.2.2, key⟩
      · rw [List.mem_singleton.mp inside]
        exact ⟨fun mem' => ((here e).mp mem').elim (fun child => new e child (keys e mem)) fun other => other.1 rfl, keys e mem⟩
    exact ⟨old.1, grown _ old.2⟩
  · intro o inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨past, absent, key⟩ := h.apart o inside
      refine ⟨fun mem' => ?_, fun mem' => ((here o).mp mem').elim (fun child => new o child key) fun other => absent other.2.2, grown _ key⟩
      rcases List.mem_append.mp mem' with mem' | mem'
      · exact past mem'
      · exact absent (List.mem_singleton.mp mem' ▸ mem)
    · have stale := Option.mem_toList.mp inside
      have old := (cancelledTimer_spec stale).1
      refine ⟨fun mem' => ?_, fun mem' => ((here o).mp mem').elim (fun child => new o child (keys o old)) fun other => other.2.1 stale,
        grown _ (keys o old)⟩
      rcases List.mem_append.mp mem' with mem' | mem'
      · exact (h.past o mem').1 old
      · have lt := ahead o inside
        rw [List.mem_singleton.mp mem'] at lt
        exact EventKey.lt_irrefl _ lt

/-- When nothing below the horizon is left, the executed events are the cut of the round. -/
theorem Trace.cut {horizon : Nat} (h : Trace start cpu s done edges gone) (empty : NoEligibleEvent (belowBound fun _ => horizon) s.pending)
    (inside : ∀ e ∈ done, belowBound (fun _ => horizon) e) :
    DrainedConsistentCut edges start.machine.pending done (fun _ => horizon) (· ∈ done) (cpu.cancelled.drop start.cancelled.length) := by
  rw [h.cancelled, List.drop_left]
  have all : ∀ e, RecordedReachableEvent edges start.machine.pending e → e ∈ done ∨ e ∈ gone ∨ e ∈ s.pending := by
    intro e reached
    cases reached with
    | seed mem => exact h.roots e mem
    | child _ edge => exact (h.made _ e edge).2
  have exact' : ∀ e, e ∈ done ↔ LiveReachableEvent edges start.machine.pending gone e ∧ belowBound (fun _ => horizon) e := by
    intro e
    rw [liveReachableEvent_iff]
    constructor
    · exact fun mem => ⟨⟨h.reached e (.inl mem), fun mem' => (h.apart e mem').1 mem⟩, inside e mem⟩
    · rintro ⟨⟨reached, live⟩, below⟩
      rcases all e reached with mem | mem | mem
      · exact mem
      · exact absurd mem live
      · exact absurd below (empty e mem)
  refine ⟨⟨fun e mem => ((exact' e).mp mem).1, fun later mem earlier live _ lt => ?_, fun parent child before _ => ?_⟩, fun _ => .rfl, exact'⟩
  · refine (exact' earlier).mpr ⟨live, ?_⟩
    have := (exact' later).mp mem |>.2
    rw [belowConstantTimeBound_iff] at this ⊢
    exact Nat.lt_of_le_of_lt (time_le (EventKey.lt_implies_le lt)) this
  · cases before with
    | direct edge => exact (h.made _ _ edge).1
    | tail edge _ => exact (h.made _ _ edge).1

/-! ## The drain -/

/-- What the drain needs of the transitions. The last part says that no event below the horizon goes from one LP to another. -/
structure Drains (image : SimulationImage S) (step : TransitionRelation S) (bounds : BoundFamily) (events : List Event) : Prop where
  ids : UniqueNodeIds image
  oracle : DescriptorOracleWellFormed image
  det : TransitionDeterministic step
  targets : GeneratedEventsRoleCorrect image step
  descriptors : TransitionDescriptorEffectsCoherent image step
  below : ∀ e ∈ events, belowBound bounds e
  far : ∀ e ∈ events, ∀ child, PotentialEmissionEdge step e child → child.target ≠ e.target →
    ¬ belowBound bounds child ∧ child.kind ≠ .retransmissionTimeout

/-- One LP drains: it executes its events `own`, and `rest` are those of the LPs after it. -/
private theorem drain_one {events own rest : List Event} {fin : MachineState S} (g : Drains image step bounds events) (node : n ∈ image.nodes)
    (shadow : Shadow image bounds cpu s) (trace : Trace start cpu s done edges gone) (run : ExecutionInOrder image step s (own ++ rest) fin)
    (empty : NoEligibleEvent (belowBound bounds) fin.pending) (part : ∀ e ∈ own, e ∈ events ∧ e.target = n.id) (keyed : KeyOrdered own)
    (others : ∀ e ∈ rest, e.target ≠ n.id) :
    ∃ cpu' s' edges' gone', SequentialDrainLP image step bounds n cpu own cpu' ∧ Shadow image bounds cpu' s' ∧
      Trace start cpu' s' (done ++ own) edges' gone' ∧ ExecutionInOrder image step s' rest fin := by
  -- An event of this LP below the horizon is executed, or an earlier event of this LP removes it.
  have left : ∀ {s : MachineState S} {own : List Event} {cpu : RoundState S}, Shadow image bounds cpu s → ExecutionInOrder image step s (own ++ rest) fin →
      ∀ o ∈ cpu.machine.pending, o.target = n.id → belowBound bounds o → o ∈ own ∨ ∃ p ∈ own, p.key < o.key := by
    intro s own cpu shadow run o mem at' below
    by_cases executed : o ∈ own ++ rest
    · exact .inl ((List.mem_append.mp executed).resolve_right fun mem => others o mem at')
    rcases pending_or_cancelled_of_not_mem_execution image step g.ids g.oracle g.targets g.descriptors o s fin _ shadow.wellFormed
      ((shadow.cover o).mpr (List.mem_append_left _ mem)) executed run with last | ⟨_, p, mem, same, lt⟩
    · exact absurd below (empty o last)
    · exact .inr ⟨p, (List.mem_append.mp mem).resolve_right fun mem => others p mem (same.trans at'), lt⟩
  induction own generalizing cpu s done edges gone with
  | nil =>
    exact ⟨cpu, s, edges, gone, .done fun o mem able => (left (own := []) shadow run o mem able.1 able.2).elim (by simp) (by simp), shadow,
      by simpa using trace, run⟩
  | cons e own ih =>
    obtain ⟨first, keyed⟩ := List.pairwise_cons.mp keyed
    obtain ⟨own', part⟩ := List.forall_mem_cons.mp part
    have least : ∀ o ∈ cpu.machine.pending, o.target = n.id → belowBound bounds o → e.key ≤ o.key := by
      have le : ∀ o ∈ e :: own, e.key ≤ o.key := fun o mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact EventKey.le_refl _
        · exact EventKey.lt_implies_le (first o mem)
      intro o mem at' below
      rcases left (own := e :: own) shadow run o mem at' below with mem | ⟨p, mem, lt⟩
      · exact le o mem
      · exact EventKey.le_trans (le p mem) (EventKey.lt_implies_le lt)
    cases run with
    | step once run =>
      obtain ⟨next, taken, shadow'⟩ := shadow.next g.ids g.oracle g.det g.targets g.descriptors once node own'.2 (g.below e own'.1) least (g.far e own'.1)
      obtain ⟨_, _, trace'⟩ := trace.next g.ids g.det shadow once taken
      obtain ⟨cpu', s', edges', gone', drain, shadow', trace', run'⟩ := ih shadow' trace' run part keyed
      exact ⟨cpu', s', edges', gone', .step taken drain, shadow', by simpa using trace', run'⟩

private theorem drain_all {events : List Event} {nodes : List NodeDescriptor} {fin : MachineState S} (g : Drains image step bounds events)
    (declared : ∀ n ∈ nodes, n ∈ image.nodes) (once : (nodes.map NodeDescriptor.id).Nodup) (keyed : KeyOrdered events)
    (shadow : Shadow image bounds cpu s) (trace : Trace start cpu s done edges gone) (run : ExecutionInOrder image step s (byLP nodes events) fin)
    (empty : NoEligibleEvent (belowBound bounds) fin.pending) :
    ∃ cpu' edges' gone', DrainLPsInOrder image step bounds (nodes.map NodeDescriptor.id) cpu (byLP nodes events) cpu' ∧
      Shadow image bounds cpu' fin ∧ Trace start cpu' fin (done ++ byLP nodes events) edges' gone' := by
  induction nodes generalizing cpu s done edges gone with
  | nil => cases run; exact ⟨cpu, edges, gone, .nil cpu, shadow, by simpa [byLP] using trace⟩
  | cons n rest ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    obtain ⟨node, declared⟩ := List.forall_mem_cons.mp declared
    obtain ⟨middle, s', _, _, drain, shadow', trace', run'⟩ := drain_one (rest := byLP rest events) g node shadow trace run empty
      (fun e mem => ⟨(List.mem_filter.mp mem).1, of_decide_eq_true (List.mem_filter.mp mem).2⟩) (List.Pairwise.filter _ keyed)
      fun e mem at' => by
        obtain ⟨m, inside, mem⟩ := List.mem_flatMap.mp mem
        exact fresh (List.mem_map.mpr ⟨m, inside, (of_decide_eq_true (List.mem_filter.mp mem).2).symm.trans at'⟩)
    obtain ⟨cpu', edges', gone', drains, shadow', trace'⟩ := ih declared once shadow' trace' run'
    exact ⟨cpu', edges', gone', .cons node drain drains, shadow', by simpa [byLP] using trace'⟩

/-! ## The round -/

/-- **A round for the events below the horizon.** The serial model executes the events `now` from the start of the round,
    in key order, and then nothing below the horizon is pending. Then there is a round that executes these events, and it ends
    in the state of the serial model. -/
theorem round_of_run (safety : ReplayAssumptions image step) (ready : PostExchangeStart image start)
    (valid : ConstantGlobalBoundsValid image step start.machine)
    (packets : ∀ parent child, PotentialEmissionEdge step parent child → child.target ≠ parent.target → child.kind ≠ .retransmissionTimeout)
    {now : List Event} {half : MachineState S} (run : ExecutionInOrder image step start.machine now half) (keyed : KeyOrdered now)
    (inside : ∀ e ∈ now, belowBound (constantGlobalBounds image start.machine) e)
    (empty : NoEligibleEvent (belowBound (constantGlobalBounds image start.machine)) half.pending) :
    ∃ drained finish, HorizonRound image step start drained finish ∧ drained.Perm now ∧ StrongMachineReplay image half finish.machine := by
  have ⟨ids, oracle, det, targets, advance, descriptors, observed⟩ := safety
  have wf := ready.2.1
  have far : ∀ e ∈ now, ∀ child, PotentialEmissionEdge step e child → child.target ≠ e.target →
      ¬ belowBound (constantGlobalBounds image start.machine) child ∧ child.kind ≠ .retransmissionTimeout := fun e mem child edge away =>
    ⟨valid child.target child ⟨rfl, e, (executionInOrder_potentiallyReachable image step _ _ _ _ (fun _ mem => .seed mem) run).1 e mem,
      edge, fun eq => away eq.symm⟩, packets e child edge away⟩
  obtain ⟨⟨edges, delta, sent⟩, covered⟩ := sent_by run
  have order := byLP_ordered ids keyed
  have perm := byLP_perm ids (canonicalPending_nodup keyed) covered
  -- A cause of an event below the horizon is an earlier event of the same LP.
  have cause : ∀ {a b}, RecordedCausalBefore edges a b → belowBound (constantGlobalBounds image start.machine) b →
      a.target = b.target ∧ a.key < b.key := by
    have one : ∀ {a b}, (a, b) ∈ edges → belowBound (constantGlobalBounds image start.machine) b → a.target = b.target ∧ a.key < b.key := by
      intro a b edge below
      obtain ⟨mem, edge⟩ := sent _ _ edge
      refine ⟨Decidable.byContradiction fun away => (far a mem b edge fun eq => away eq.symm).1 below, ?_⟩
      obtain ⟨n, state, r, tr, child⟩ := edge
      exact advance n _ state r tr _ child
    intro a b chain below
    induction chain with
    | direct edge => exact one edge below
    | tail edge _ ih =>
      obtain ⟨same, lt⟩ := ih below
      obtain ⟨same', lt'⟩ := one edge ((belowConstantTimeBound_iff _ _).mpr (Nat.lt_of_le_of_lt (time_le (EventKey.lt_implies_le lt))
        ((belowConstantTimeBound_iff _ _).mp below)))
      exact ⟨same'.trans same, EventKey.lt_trans lt' lt⟩
  -- The same events, one LP after the other.
  have canonical := executionInOrder_to_canonicalRestricted image step ids oracle targets descriptors _ _ _ _ wf keyed inside empty run
  obtain ⟨fin, grouped, _⟩ := canonicalSerial_reorder image step safety _ _ _ _ (byLP image.nodes now) edges wf canonical.1 delta
    ⟨perm, fun a left b right required => by
      have ⟨same, lt⟩ : a.target = b.target ∧ a.key < b.key := required.elim (fun chain => cause chain (inside b right)) fun near => ⟨near.1, near.2.2⟩
      exact key_lt_of _ order (perm.mem_iff.mpr left) (perm.mem_iff.mpr right) same lt⟩
  have back : StrongMachineReplay image half fin := by
    obtain ⟨sorted, fin', again, keyed', perm', same⟩ := executionInOrder_sort image step ids oracle targets descriptors det advance observed
      _ _ _ wf order grouped
    have eq : sorted = now := List.Perm.eq_of_pairwise (fun a b _ _ lt gt => absurd (EventKey.lt_trans lt gt) (EventKey.lt_irrefl _)) keyed' keyed (perm'.trans perm)
    rw [eq] at again
    have agree := order_agree ids det ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ run again
    exact strongMachineReplay_trans image agree.strong (strongMachineReplay_symm image same)
  have empty' : NoEligibleEvent (belowBound (constantGlobalBounds image start.machine)) fin.pending := back.2.2.2.2.2.2.1 ▸ empty
  -- The drain and the exchange.
  obtain ⟨drained, edges', gone', drain, shadow, trace⟩ := drain_all (nodes := image.nodes)
    ⟨ids, oracle, det, targets, descriptors, inside, far⟩ (fun _ mem => mem) ids keyed (.start ready) (.first start) grouped empty'
  obtain ⟨finish, exchange, ready'⟩ := shadow.exchange ids oracle
  have drain' : SequentialRoundDrain image step (constantGlobalBounds image start.machine) start (byLP image.nodes now) drained := ⟨_, .refl _, drain⟩
  refine ⟨byLP image.nodes now, finish, ⟨drained, edges', _, drain', trace.emissions,
    trace.cut empty' fun e mem => inside e (perm.mem_iff.mp (by simpa using mem)), exchange, ready'⟩, perm, ?_⟩
  obtain ⟨fin', replay, same⟩ := sequentialRoundDrain_materializes_scalar image step ids oracle targets descriptors det
    _ _ _ _ _ ready drain' exchange ready'
  have agree := order_agree ids det ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ grouped replay
  exact strongMachineReplay_trans image back (strongMachineReplay_trans image agree.strong same)

/-! ## The rounds of a run -/

/-- The part of a run to the stop that is below a horizon. -/
private theorem below_first {horizon stop : Nat} (le : horizon ≤ stop + 1) {here after : MachineState S} {post : List (Frame S)}
    (run : CanonicalSerialExecution image step (withinInclusiveStop stop) here (post.map Frame.parent) after)
    (empty : NoEligibleEvent (withinInclusiveStop stop) after.pending) :
    ∃ now later half, post = now ++ later ∧ (∀ f ∈ now, belowBound (fun _ => horizon) f.parent) ∧
      ExecutionInOrder image step here (now.map Frame.parent) half ∧ NoEligibleEvent (belowBound fun _ => horizon) half.pending ∧
      CanonicalSerialExecution image step (withinInclusiveStop stop) half (later.map Frame.parent) after := by
  have able : ∀ e : Event, belowBound (fun _ => horizon) e → withinInclusiveStop stop e := fun e below => by
    rw [belowConstantTimeBound_iff] at below
    unfold withinInclusiveStop
    omega
  induction post generalizing here with
  | nil => cases run; exact ⟨[], [], _, rfl, by simp, .refl _, fun e mem below => empty e mem (able e below), .refl _⟩
  | cons f rest ih =>
    by_cases early : belowBound (fun _ => horizon) f.parent
    · cases run with
      | step first run =>
        obtain ⟨now, later, half, rfl, all, head, none, tail⟩ := ih run
        exact ⟨f :: now, later, half, rfl, List.forall_mem_cons.mpr ⟨early, all⟩, .step first.2 head, none, tail⟩
    · refine ⟨[], f :: rest, here, rfl, by simp, .refl _, fun e mem below => early ?_, run⟩
      cases run with
      | step first _ =>
        exact (belowConstantTimeBound_iff _ _).mpr (Nat.lt_of_le_of_lt (time_le (first.1.2.2 e mem (able e below)))
          ((belowConstantTimeBound_iff _ _).mp below))

section Results

variable {H M A X Y : Type} {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {body : Body S} {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}
    {before after : MachineState S} {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)} {choice : Choice S}
    (ex : Execution c d image (pinned body cursor) v q before x y last final log frames after)
    (lawful : Lawful image choice body)

include ex lawful

/-- One round from a state that has the same contents as a state of the run. -/
private theorem Execution.next_round (positive : PositiveChannelBounds image)
    (carries : ∀ channel ∈ image.channels, channel.eventKind = .remoteArrival) {here : MachineState S} {post : List (Frame S)} {start : RoundState S}
    (run : CanonicalSerialExecution image (graph (pinned body cursor)) (withinInclusiveStop image.stopTimeNs) here (post.map Frame.parent) after)
    (empty : NoEligibleEvent (withinInclusiveStop image.stopTimeNs) after.pending)
    (wf : MachineWellFormed image here) (ready : PostExchangeStart image start) (same : StrongMachineReplay image here start.machine) :
    ∃ drained finish now later half, HorizonRound image (graph (pinned body cursor)) start drained finish ∧ post = now ++ later ∧
      drained.Perm (now.map Frame.parent) ∧
      CanonicalSerialExecution image (graph (pinned body cursor)) (withinInclusiveStop image.stopTimeNs) half (later.map Frame.parent) after ∧
      MachineWellFormed image half ∧ StrongMachineReplay image half finish.machine ∧
      ((∃ e ∈ start.machine.pending, withinInclusiveStop image.stopTimeNs e) → drained ≠ []) := by
  have safety := ex.replayable lawful
  have ⟨ids, oracle, _, targets, advance, descriptors, _⟩ := safety
  have certified : CertifiedBoundSoundness image (graph (pinned body cursor)) := fun _ _ _ _ tr => by
    obtain ⟨_, _, _, rfl, ret⟩ := tr
    exact lawful.channels ret.called.1
  have roles := EventProof.role_correct (realized (pinned body cursor))
  have valid := constantGlobalBoundsValid_of_channels image _ roles (EventProof.child_obligations (realized _)).1 certified _ ready
  have le : globalHorizon image start.machine ≤ image.stopTimeNs + 1 := by
    simp only [globalHorizon, stopExclusive]
    split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  obtain ⟨now, later, half, rfl, inside, head, none, tail⟩ := below_first le run empty
  obtain ⟨half', head', same'⟩ := executionInOrder_of_strongMachineReplay image _ ids _ _ _ _ same head
  have keyed := canonicalSerialExecution_keyOrdered image _ ids oracle targets descriptors advance _ _ _ _ wf run
  rw [List.map_append] at keyed
  obtain ⟨drained, finish, round, perm, last⟩ := round_of_run safety ready valid (fun p child edge away => by
      obtain ⟨n, state, r, tr, inside⟩ := edge
      have at' := (roles n p state r tr).1
      obtain ⟨channel, declared, carried, _⟩ := certified n p state r tr child inside fun eq => away (eq.trans at'.symm)
      rw [← carried.2.2.1, carries channel declared]
      simp)
    head' (List.pairwise_append.mp keyed).1 (fun e mem => by
      obtain ⟨f, there, rfl⟩ := List.mem_map.mp mem
      exact inside f there) (same'.2.2.2.2.2.2.1 ▸ none)
  refine ⟨drained, finish, now, later, half, round, rfl, perm, tail,
    executionInOrder_preserves_machineWellFormed image _ ids oracle targets descriptors here half _ wf head, strongMachineReplay_trans image same' last, fun left nothing => ?_⟩
  obtain ⟨e, mem, below⟩ := horizon_progress positive ready.2.1 left
  rw [nothing] at perm
  rw [List.nil_perm.mp perm] at head
  cases head
  exact none e (same.2.2.2.2.2.2.1 ▸ mem) below

/-- **A run can be executed in rounds**, if the caller did not set a stop before that of the image (`full`). From every point of the run to the
    stop there is a round with the horizon `min (S + 1, G + L)`. It executes at least one event if one is left up to the stop. And there are such
    rounds, one after the other, from the first state of the run to the stop. They end in the result of the run. So the
    premises of `Execution.horizon` about rounds can be met for every such run. An accepted image has positive channel delays
    and channels that carry only arrivals (`Passed.formed`). This is a theorem about the rounds of the model: it does not say that a
    parallel engine executes them. -/
theorem Execution.rounds_exist (full : ∀ cut, d.cut = some cut → image.stopTimeNs < cut) (positive : PositiveChannelBounds image)
    (carries : ∀ channel ∈ image.channels, channel.eventKind = .remoteArrival) :
    (∀ pre post mid, frames = pre ++ post →
      ExecutionInOrder image (graph (pinned body cursor)) before (pre.map Frame.parent) mid →
      ∃ drained finish, HorizonRound image (graph (pinned body cursor)) (barrier mid) drained finish ∧
        ((∃ e ∈ mid.pending, withinInclusiveStop image.stopTimeNs e) → drained ≠ [])) ∧
    ∃ finish, HorizonRounds image (graph (pinned body cursor)) (barrier before) finish ∧
      StoppedThroughInclusiveStop image finish ∧ SameMachineResult image after finish.machine := by
  have ⟨ids, oracle, det, targets, _, descriptors, _⟩ := ex.replayable lawful
  have serial := ex.serial.1
  have whole : FelSpec.Eligible image.stopTimeNs d.cut = withinInclusiveStop image.stopTimeNs := by
    funext e
    refine propext ⟨And.left, fun within => ⟨within, ?_⟩⟩
    cases at' : d.cut with
    | none => trivial
    | some cut => exact (belowConstantTimeBound_iff cut e).mpr (Nat.lt_of_le_of_lt within (full cut at'))
  rw [whole] at serial
  obtain ⟨serial, empty⟩ := serial
  refine ⟨fun pre post mid split reached => ?_, ?_⟩
  · rw [split, List.map_append] at serial
    obtain ⟨here, front, back⟩ := canonical_split serial
    have agree := order_agree ids det ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (canonicalSerialExecution_to_executionInOrder front) reached
    have ready := barrier_ready (executionInOrder_preserves_machineWellFormed image _ ids oracle targets descriptors before mid _ ex.start.machine reached)
    have wf := executionInOrder_preserves_machineWellFormed image _ ids oracle targets descriptors before here _ ex.start.machine
      (canonicalSerialExecution_to_executionInOrder front)
    obtain ⟨drained, finish, _, _, _, round, _, _, _, _, _, some⟩ := ex.next_round lawful positive carries back empty wf ready agree.strong
    exact ⟨drained, finish, round, some⟩
  · have rounds : ∀ size, ∀ {here : MachineState S} {post : List (Frame S)} {start : RoundState S}, post.length ≤ size →
        CanonicalSerialExecution image (graph (pinned body cursor)) (withinInclusiveStop image.stopTimeNs) here (post.map Frame.parent) after →
        MachineWellFormed image here → PostExchangeStart image start → StrongMachineReplay image here start.machine →
        ∃ finish, HorizonRounds image (graph (pinned body cursor)) start finish ∧ StoppedThroughInclusiveStop image finish ∧
          SameMachineResult image after finish.machine := by
      intro size
      induction size with
      | zero =>
        intro here post start short run wf ready same
        rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp short)] at run
        cases run
        exact ⟨start, .refl _, fun e mem => empty e (same.2.2.2.2.2.2.1 ▸ mem), strongMachineReplay_implies_result image _ _ same⟩
      | succ size ih =>
        intro here post start short run wf ready same
        by_cases left : ∃ e ∈ start.machine.pending, withinInclusiveStop image.stopTimeNs e
        · obtain ⟨drained, finish, now, later, half, round, rfl, perm, run', wf', same', some⟩ :=
            ex.next_round lawful positive carries run empty wf ready same
          have : now ≠ [] := fun none => some left (List.perm_nil.mp (by simpa [none] using perm))
          have := List.length_pos_iff.mpr this
          rw [List.length_append] at short
          obtain ⟨last, rounds, stopped, result⟩ := ih (by omega) run' wf' round.ready same'
          exact ⟨last, .step round rounds, stopped, result⟩
        · refine ⟨start, .refl _, fun e mem within => left ⟨e, mem, within⟩, ?_⟩
          have : post = [] := by
            cases post with
            | nil => rfl
            | cons f rest =>
              cases run with
              | step first _ => exact absurd ⟨f.parent, same.2.2.2.2.2.2.1 ▸ first.1.1, first.1.2.1⟩ left
          rw [this] at run
          cases run
          exact strongMachineReplay_implies_result image _ _ same
    exact rounds frames.length (Nat.le_refl _) serial ex.start.machine (barrier_ready ex.start.machine) (strongMachineReplay_refl image before)

end Results

end DispatchProof
