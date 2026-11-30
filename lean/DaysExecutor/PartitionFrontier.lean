import DaysExecutor.Proofs

namespace DaysExecutor

/-!
# The frontier after a complete exchange (P17 partition design, ruling R11(a))

The frontier of the post-exchange machine is the minimum of the drained machine's frontier and
the least key time among the flattened outboxes. The CPU backend computes its next frontier this
way, before the exchange is applied (`executor/src/cpu.rs`, the workers' round minima), and so does
the partitioned driver: each partition reports the least of its local minimum and its outgoing
frames' least times, and the next frontier is their minimum (`executor/src/partition/run.rs`,
`executor/src/cpu/partitioned.rs`). The frontier is a `min` fold, so which partition holds a
pending or exchanged event does not change it.
-/

theorem extendedMin_none_left (time : ExtendedTime) : extendedMin none time = time := by
  cases time <;> rfl

theorem extendedMin_none_right (time : ExtendedTime) : extendedMin time none = time := by
  cases time <;> rfl

theorem extendedMin_assoc (left middle right : ExtendedTime) :
    extendedMin (extendedMin left middle) right =
      extendedMin left (extendedMin middle right) := by
  cases left <;> cases middle <;> cases right <;> simp [extendedMin, Nat.min_assoc]

theorem extendedMin_comm (left right : ExtendedTime) :
    extendedMin left right = extendedMin right left := by
  cases left <;> cases right <;> simp [extendedMin, Nat.min_comm]

/-- A `min` fold over a list, starting from infinity. -/
def minFold (measure : α → ExtendedTime) (items : List α) : ExtendedTime :=
  items.foldl (fun current item => extendedMin current (measure item)) none

theorem foldl_extendedMin_init (measure : α → ExtendedTime) (items : List α)
    (initial : ExtendedTime) :
    items.foldl (fun current item => extendedMin current (measure item)) initial =
      extendedMin initial (minFold measure items) := by
  induction items generalizing initial with
  | nil => simp [minFold, extendedMin_none_right]
  | cons head tail ih =>
      simp only [minFold, List.foldl]
      rw [ih, ih (extendedMin none (measure head)), extendedMin_none_left,
        extendedMin_assoc]

theorem minFold_cons (measure : α → ExtendedTime) (head : α) (tail : List α) :
    minFold measure (head :: tail) = extendedMin (measure head) (minFold measure tail) := by
  simp only [minFold, List.foldl]
  rw [foldl_extendedMin_init, extendedMin_none_left]
  rfl

theorem minFold_append (measure : α → ExtendedTime) (left right : List α) :
    minFold measure (left ++ right) =
      extendedMin (minFold measure left) (minFold measure right) := by
  simp only [minFold, List.foldl_append]
  rw [foldl_extendedMin_init]
  rfl

theorem minFold_perm (measure : α → ExtendedTime) {left right : List α}
    (hperm : left.Perm right) :
    minFold measure left = minFold measure right := by
  unfold minFold
  apply hperm.foldl_eq'
  intro x _ y _ current
  rw [extendedMin_assoc, extendedMin_comm (measure x), ← extendedMin_assoc]

theorem minFold_extendedMin (first second : α → ExtendedTime) (items : List α) :
    minFold (fun item => extendedMin (first item) (second item)) items =
      extendedMin (minFold first items) (minFold second items) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      rw [minFold_cons, minFold_cons, minFold_cons, ih]
      cases first head <;> cases second head <;> cases minFold first tail <;>
        cases minFold second tail <;>
        simp [extendedMin, Nat.min_comm, Nat.min_left_comm]

theorem minFold_none (items : List α) : minFold (fun _ => (none : ExtendedTime)) items = none := by
  induction items with
  | nil => rfl
  | cons head tail ih => rw [minFold_cons, ih]; rfl

/-- A fold of values that are each `none` or `some time` is `none` or `some time`. -/
theorem minFold_none_or_some (measure : α → ExtendedTime) (time : Nat) (items : List α)
    (hvalues : ∀ item ∈ items, measure item = none ∨ measure item = some time) :
    minFold measure items = none ∨ minFold measure items = some time := by
  induction items with
  | nil => exact .inl rfl
  | cons head tail ih =>
      rw [minFold_cons]
      have htail := ih fun item hitem => hvalues item (.tail _ hitem)
      rcases hvalues head (.head _) with hhead | hhead <;> rw [hhead] <;>
        rcases htail with htail | htail <;> rw [htail] <;> simp [extendedMin]

/-- Such a fold is `some time` once one value is. -/
theorem minFold_eq_some_of_mem (measure : α → ExtendedTime) (time : Nat) (items : List α)
    (hvalues : ∀ item ∈ items, measure item = none ∨ measure item = some time)
    {witness : α} (hwitness : witness ∈ items) (hsome : measure witness = some time) :
    minFold measure items = some time := by
  induction items with
  | nil => simp at hwitness
  | cons head tail ih =>
      rw [minFold_cons]
      have htail := minFold_none_or_some measure time tail
        fun item hitem => hvalues item (.tail _ hitem)
      rcases List.mem_cons.mp hwitness with rfl | hmem
      · rw [hsome]
        rcases htail with htail | htail <;> rw [htail] <;> simp [extendedMin]
      · rw [ih (fun item hitem => hvalues item (.tail _ hitem)) hmem]
        rcases hvalues head (.head _) with hhead | hhead <;> rw [hhead] <;> simp [extendedMin]

theorem minimumEventTime_eq_minFold (events : List Event) :
    minimumEventTime events = minFold (fun event => some event.key.timeNs) events := rfl

theorem leastPendingTimeFor_cons (event : Event) (pending : List Event) (node : NodeId) :
    leastPendingTimeFor (event :: pending) node =
      extendedMin (if event.target = node then some event.key.timeNs else none)
        (leastPendingTimeFor pending node) := by
  unfold leastPendingTimeFor
  by_cases htarget : event.target = node
  · simp [htarget, minimumEventTime_eq_minFold, minFold_cons]
  · simp [htarget, extendedMin_none_left]

/--
When every pending event targets an image LP, the per-LP frontier fold equals the least time of
the whole pending list.
-/
theorem minimumLPFrontier_eq_minimumEventTime
    (image : SimulationImage State)
    (machine : MachineState State)
    (htargets : ∀ event ∈ machine.pending, ∃ node ∈ image.nodes, event.target = node.id) :
    minimumLPFrontier image machine = minimumEventTime machine.pending := by
  have hfold : ∀ pending : List Event,
      (∀ event ∈ pending, ∃ node ∈ image.nodes, event.target = node.id) →
      minFold (fun node => leastPendingTimeFor pending node.id) image.nodes =
        minimumEventTime pending := by
    intro pending
    induction pending with
    | nil =>
        intro _
        exact minFold_none image.nodes
    | cons event rest ih =>
        intro hall
        simp only [leastPendingTimeFor_cons]
        rw [minFold_extendedMin,
          ih fun other hother => hall other (.tail _ hother),
          show minimumEventTime (event :: rest) =
              extendedMin (some event.key.timeNs) (minimumEventTime rest) from
            minFold_cons _ _ _]
        obtain ⟨owner, howner, htarget⟩ := hall event (.head _)
        rw [minFold_eq_some_of_mem _ event.key.timeNs image.nodes
          (fun node _ => by by_cases h : event.target = node.id <;> simp [h])
          howner (by simp [htarget])]
  exact hfold machine.pending htargets

/--
Ruling R11(a): after a complete canonical exchange, the frontier is the minimum of the drained
machine's frontier and the least key time in the flattened outboxes.
-/
theorem minimumLPFrontier_after_completeCanonicalExchange
    (image : SimulationImage State)
    (drained next : RoundState State)
    (hexchange : CompleteCanonicalExchange image drained next)
    (hwellFormed : MachineWellFormed image next.machine) :
    minimumLPFrontier image next.machine =
      extendedMin (minimumLPFrontier image drained.machine)
        (minimumEventTime ((flattenedOutboxes image drained).map RemoteEnvelope.event)) := by
  obtain ⟨ordered, hperm, _, _, _, _, hpending, _⟩ := hexchange
  have hnext : ∀ event ∈ next.machine.pending,
      ∃ node ∈ image.nodes, event.target = node.id := fun event hevent =>
    let ⟨node, hnode, htarget, _⟩ := (hwellFormed.2.2.2.1 event hevent).2
    ⟨node, hnode, htarget⟩
  have hsplit : next.machine.pending.Perm
      (ordered.map RemoteEnvelope.event ++ drained.machine.pending) := by
    rw [hpending]
    exact insertEvents_perm_append _ _
  have hdrained : ∀ event ∈ drained.machine.pending,
      ∃ node ∈ image.nodes, event.target = node.id := fun event hevent =>
    hnext event (hsplit.symm.subset (List.mem_append_right _ hevent))
  rw [minimumLPFrontier_eq_minimumEventTime image next.machine hnext,
    minimumLPFrontier_eq_minimumEventTime image drained.machine hdrained,
    minimumEventTime_eq_minFold, minFold_perm _ hsplit, minFold_append,
    minFold_perm _ (hperm.map RemoteEnvelope.event).symm, extendedMin_comm]
  rfl

/--
The same at round level: a valid safe-horizon round's post-exchange frontier is the minimum of
its drained machine's frontier and the least time in its outboxes. `SafeHorizonRound` carries the
well-formed post-exchange start, so the round needs no further hypothesis.
-/
theorem safeHorizonRound_frontier_after_exchange
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (bounds : BoundFamily)
    (cut : Event → Prop)
    (start : RoundState State)
    (drainedEvents : List Event)
    (finish : RoundState State)
    (hround : SafeHorizonRound image transition bounds cut start drainedEvents finish) :
    ∃ afterDrain,
      SequentialRoundDrain image transition bounds start drainedEvents afterDrain ∧
        minimumLPFrontier image finish.machine =
          extendedMin (minimumLPFrontier image afterDrain.machine)
            (minimumEventTime
              ((flattenedOutboxes image afterDrain).map RemoteEnvelope.event)) := by
  obtain ⟨_, _, _, _, afterDrain, hdrain, _, _, _, hexchange, hpost⟩ := hround
  exact ⟨afterDrain, hdrain,
    minimumLPFrontier_after_completeCanonicalExchange image afterDrain finish hexchange
      hpost.2.1⟩

end DaysExecutor
