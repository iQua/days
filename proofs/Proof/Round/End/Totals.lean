import Proof.Round.End.Gathered

/-! # The records of all LPs together

`Kept` says that the workers together changed the records as the serial engine did. Here is what follows for the end of a run: the counters of all workers add up to the counters of the serial engine,
and all their departures and arrivals are those of the serial engine, in some order. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof RoundProof
open DispatchProof.Completion (ledger retainedIn)
open DispatchProof.Ledger
open QueueRecord (Records totalsOf)

/-! ## Dealing the elements of a list to nodes -/

/-- If each element of `l` belongs to one `i`, then the parts of all `i` together are `l`. -/
theorem dealt {ι α : Type} {p : ι → α → Bool} {is : List ι} (once : is.Nodup) : ∀ {l : List α}, (∀ a ∈ l, ∃ i ∈ is, p i a = true ∧ ∀ j ∈ is, p j a = true → j = i) →
    (is.flatMap fun i => l.filter (p i)).Perm l
  | [], _ => by simp
  | a :: l, own => by
    have ih := dealt once fun b mem => own b (List.mem_cons_of_mem _ mem)
    obtain ⟨i, mem, yes, alone⟩ := own a List.mem_cons_self
    obtain ⟨s, t, rfl⟩ := List.append_of_mem mem
    have once' := List.nodup_middle.mp once
    obtain ⟨out, _⟩ := List.nodup_cons.mp once'
    have other : ∀ j, j ∈ s ∨ j ∈ t → (a :: l).filter (p j) = l.filter (p j) := fun j at' => List.filter_cons_of_neg fun yes' => by
      have := alone j (by rcases at' with h | h <;> simp [h]) yes'
      exact out (this ▸ List.mem_append.mpr at')
    refine .trans ?_ (ih.cons a)
    simp only [List.flatMap_append, List.flatMap_cons, List.filter_cons_of_pos yes]
    rw [List.flatMap_congr fun j mem => other j (.inl mem), List.flatMap_congr fun j mem => other j (.inr mem)]
    exact List.perm_middle

/-! ## One change -/

/-- What a change counts. -/
def gain : Change → DaysExecutor.RunSummary
  | .record (.sourced p) => Trace.sourced p.size_bytes.val
  | .record (.departed p _) => Trace.departed p.size_bytes.val
  | .record (.arrived p _ d) => Trace.received d p.size_bytes.val
  | .record (.cut _ _ size) => Trace.received .Admitted size.val
  | .record (.noted _) => .zero
  | .stamp _ _ => .zero

/-- The rows of a change, in `Full` mode. -/
def leaves : Change → List (event.EventKey × scalar.PacketDeparture)
  | .record (.departed p k) => [(k, ⟨p.id, k.time_ns⟩)]
  | _ => []
def lands : Change → List (event.EventKey × scalar.PacketArrivalObservation)
  | .record (.arrived p k d) => [(k, ⟨p.id, k.time_ns, d⟩)]
  | .record (.cut p k _) => [(k, ⟨p.id, k.time_ns, .Trimmed⟩)]
  | _ => []

theorem same_gain {a b : Change} (same : Same a b) : gain a = gain b ∧ leaves a = leaves b ∧ lands a = lands b := by
  cases same with
  | stamp => exact ⟨rfl, rfl, rfl⟩
  | record alike => cases alike <;> (rename_i near; obtain ⟨_, rfl, _⟩ := near; exact ⟨rfl, rfl, rfl⟩)

/-- What a list of changes leaves. -/
structure Left (es : List Change) (r s : Records Unit) : Prop where
  full : s.full = r.full
  counts : ∀ f : DaysExecutor.RunSummary → Nat, f .zero = 0 → (∀ x y, f (x.add y) = f x + f y) →
    f (Trace.summary (totalsOf s.totals)) = f (Trace.summary (totalsOf r.totals)) + (es.map fun e => f (gain e)).sum
  departures : s.departures = r.departures ++ if r.full then es.flatMap leaves else []
  arrivals : s.arrivals = r.arrivals ++ if r.full then es.flatMap lands else []
  retained : r.full = false → s.retained = r.retained

private theorem count_is {p : Nat × Nat} {n : Nat} {c} (h : QueueSpec.count p n = some c) : c = QueueSpec.add p n := by
  unfold QueueSpec.count at h; split at h
  · cases h
  · exact (Option.some.inj h).symm

theorem does_leaves {e : Change} {r s : Records Unit} (does : e.Does r s) : Left [e] r s := by
  have sums : Trace.summary (totalsOf s.totals) = (Trace.summary (totalsOf r.totals)).add (gain e) := by
    cases does with
    | stamp => split <;> simp [gain, RunSummary.add, RunSummary.zero]
    | record one =>
      cases one with
      | sourced count =>
        simp only [QueueSpec.Totals.source, QueueSpec.count] at count
        split at count
        · cases count
        · exact congrArg Trace.summary (Option.some.inj count).symm
      | departed count =>
        simp only [QueueSpec.Totals.depart, QueueSpec.count] at count
        split at count
        · cases count
        · split <;> exact congrArg Trace.summary (Option.some.inj count).symm
      | arrived count =>
        have := Trace.receive_summary _ count
        split <;> exact this
      | cut count =>
        have := Trace.receive_summary .Admitted count
        split <;> exact this
      | noted => simp [Records.counted, gain, RunSummary.add, RunSummary.zero]
  refine ⟨?_, fun f zero add => by rw [sums, add]; simp, ?_, ?_, ?_⟩
  all_goals
    cases does with
    | stamp => cases full : r.full <;> simp [full, leaves, lands]
    | record one =>
      cases one <;> cases full : r.full <;> simp [full, Records.counted, Records.departed, Records.arrived, Records.observe, leaves, lands]

theorem changes_leave {es : List Change} {r s : Records Unit} (all : Changes es r s) : Left es r s := by
  induction all with
  | nil => exact ⟨rfl, fun f zero _ => by simp, by simp, by simp, fun _ => rfl⟩
  | cons one _ ih =>
    have one := does_leaves one
    refine ⟨ih.full.trans one.full, fun f zero add => ?_, ?_, ?_, fun off => (ih.retained (one.full.trans off)).trans (one.retained off)⟩
    · rw [ih.counts f zero add, one.counts f zero add]; simp [Nat.add_assoc]
    · rw [ih.departures, one.departures, one.full]; split <;> simp
    · rw [ih.arrivals, one.arrivals, one.full]; split <;> simp

/-! ## The records of all workers -/

section
variable {o : State × (Node → State)} {g : State} {z : Node → Seat}

/-- An LP has recorded nothing in `Summary` mode. -/
theorem nothing_retained {m : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global} (none' : ∀ i, retainedIn m i = none) : m.entries = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun e mem => ?_
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp (none' e.1)) e mem
  simp at this

/-- **The records of all workers together**, if all started with empty records and with the mode of the serial engine. -/
theorem kept_records (books : Kept o g z) (once : g.image.nodes.val.Nodup) (start : Unrecorded o.1 ∧ ∀ n ∈ g.image.nodes.val, Unrecorded (o.2 n))
    (mode : ∀ n ∈ g.image.nodes.val, (z n).state.observation_mode = g.observation_mode) :
    (∀ f : DaysExecutor.RunSummary → Nat, f .zero = 0 → (∀ x y, f (x.add y) = f x + f y) →
      f (Trace.summary (totalsOf g.summary)) = (g.image.nodes.val.map fun n => f (Trace.summary (totalsOf (z n).state.summary))).sum) ∧
    (g.image.nodes.val.flatMap fun n => (z n).state.departures.val).Perm g.departures.val ∧ (g.image.nodes.val.flatMap fun n => (z n).state.arrivals.val).Perm g.arrivals.val ∧
    (g.observation_mode = .Summary → (g.observed_packets.entries = [] ∧ g.departures.val = [] ∧ g.arrivals.val = []) ∧
      ∀ n ∈ g.image.nodes.val, (z n).state.observed_packets.entries = []) := by
  classical
  obtain ⟨all, all', serial, alike, inside, each⟩ := books
  have G := changes_leave serial
  have L := fun n mem => changes_leave (each n mem)
  have same : ∀ {β : Type} (f : Change → β), (∀ a b, Same a b → f a = f b) → all.map (fun c => f c.2) = all'.map fun c => f c.2 := fun f eq => by
    clear * - alike eq
    induction alike with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons, List.map_cons, ih, eq _ _ one.2]
  have deal : (g.image.nodes.val.flatMap fun n => all'.filter (·.1 = n)).Perm all' :=
    dealt (p := fun n c => decide (c.1 = n)) once fun c mem => ⟨c.1, inside c mem, by simp, fun j _ eq => (of_decide_eq_true eq).symm⟩
  have full : ∀ n ∈ g.image.nodes.val, (ledger (o.2 n)).full = (ledger o.1).full := fun n mem => by
    rw [← (L n mem).full, ← G.full]; simp only [ledger, mode n mem]
  have rows : ∀ {β : Type} (f : Change → List β), (∀ a b, Same a b → f a = f b) →
      (g.image.nodes.val.flatMap fun n => if (ledger (o.2 n)).full then ((all'.filter (·.1 = n)).map (·.2)).flatMap f else []).Perm (if (ledger o.1).full then (all.map (·.2)).flatMap f else []) := fun f eq => by
    rw [List.flatMap_congr fun n mem => by rw [full n mem]]
    split
    · have := deal.flatMap_right fun c => f c.2
      rw [List.flatMap_assoc] at this
      simp only [List.flatMap_map]
      refine this.trans (.of_eq ?_)
      simp only [List.flatMap_def]; rw [same f eq]
    · simp
  refine ⟨fun f zero add => ?_, ?_, ?_, fun summary => ?_⟩
  · have := G.counts f zero add
    rw [show f (Trace.summary (totalsOf (ledger o.1).totals)) = 0 from (congrArg f start.1.summary).trans zero, Nat.zero_add] at this
    refine this.trans ?_
    rw [List.map_map, show all.map ((fun e => f (gain e)) ∘ (·.2)) = _ from same (fun e => f (gain e)) fun a b h => by rw [(same_gain h).1]]
    rw [← (deal.map fun c => f (gain c.2)).sum_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg _ (List.map_congr_left fun n mem => ?_)
    have := (L n mem).counts f zero add
    rw [show f (Trace.summary (totalsOf (ledger (o.2 n)).totals)) = 0 from (congrArg f (start.2 n mem).summary).trans zero, Nat.zero_add] at this
    rw [show Trace.summary (totalsOf (z n).state.summary) = Trace.summary (totalsOf (ledger (z n).state).totals) from rfl, this, List.map_map]; rfl
  · refine .trans (.of_eq (List.flatMap_congr fun n mem => ?_)) ((rows leaves fun a b h => (same_gain h).2.1).trans (.of_eq ?_))
    · have := (L n mem).departures
      rwa [show (ledger (o.2 n)).departures = [] from (start.2 n mem).departures, List.nil_append] at this
    · have := G.departures
      rw [show (ledger o.1).departures = [] from start.1.departures, List.nil_append] at this
      exact this.symm
  · refine .trans (.of_eq (List.flatMap_congr fun n mem => ?_)) ((rows lands fun a b h => (same_gain h).2.2).trans (.of_eq ?_))
    · have := (L n mem).arrivals
      rwa [show (ledger (o.2 n)).arrivals = [] from (start.2 n mem).arrivals, List.nil_append] at this
    · have := G.arrivals
      rw [show (ledger o.1).arrivals = [] from start.1.arrivals, List.nil_append] at this
      exact this.symm
  · have off : (ledger o.1).full = false := by rw [← G.full]; simp [ledger, summary]
    refine ⟨⟨nothing_retained fun i => ?_, ?_, ?_⟩, fun n mem => nothing_retained fun i => ?_⟩
    · refine (congrFun (G.retained off) i).trans ?_
      change retainedIn o.1.observed_packets i = none
      unfold retainedIn; rw [start.1.observed]; rfl
    · have := G.departures
      rwa [show (ledger o.1).departures = [] from start.1.departures, off, ite_eq_right (by simp), List.append_nil] at this
    · have := G.arrivals
      rwa [show (ledger o.1).arrivals = [] from start.1.arrivals, off, ite_eq_right (by simp), List.append_nil] at this
    · refine (congrFun ((L n mem).retained ((full n mem).trans off)) i).trans ?_
      change retainedIn (o.2 n).observed_packets i = none
      unfold retainedIn; rw [(start.2 n mem).observed]; rfl

end

end EndCode
