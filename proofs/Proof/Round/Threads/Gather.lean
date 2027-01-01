import Proof.Round.Threads.Match
import Proof.Round.Relation

/-! # The merges of all workers

Each worker merges its batches, and together the workers merge all messages (`Merged`). -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof RoundCode
open DispatchProof.Completion (bound same)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {w w' : cpu.rounds.Worker H M} {x y z : Node → Seat} {pin : Node → Nat → Prop}
  {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {all : List Node} {m : Mark}

/-! ## The state of a worker -/

/-- Only the LPs of the worker count. -/
theorem Holds.congr (X : Holds c p w x pin) (eq : ∀ n ∈ nodes w, y n = x n) : Holds c p w y pin := by
  refine ⟨fun s lp at' => ?_, X.index, X.buffers, X.outgoing⟩
  rw [eq lp.node (List.mem_map_of_mem (List.mem_of_getElem? at'))]
  exact X.lps s lp at'

/-- The nodes of a worker have different ids. -/
theorem Holds.ids (X : Holds c p w x pin) : ((nodes w).map (·.id)).Nodup := by
  have X := (holds_iff.mp X).1
  refine (List.nodup_map_iff_inj_on X.nodup).mpr fun a one b two is => ?_
  obtain ⟨lp, mem, rfl⟩ := List.mem_map.mp one
  obtain ⟨lq, mem', rfl⟩ := List.mem_map.mp two
  obtain ⟨s, here⟩ := slot_of mem
  obtain ⟨s', there⟩ := slot_of mem'
  cases X.once here there is
  rw [here] at there; cases there; rfl

/-- A node belongs to its worker. -/
theorem Holds.owned (X : Holds c p w x pin) {n : Node} (mem : n ∈ nodes w) : Belongs p n.id w.worker := by
  obtain ⟨lp, mem', rfl⟩ := List.mem_map.mp mem
  obtain ⟨s, here⟩ := slot_of mem'
  exact ⟨s, (X.lps s lp here).1⟩

theorem belongs_once {i : event.NodeId} {a b : Usize} (one : Belongs p i a) (two : Belongs p i b) : a = b := by
  obtain ⟨s, one⟩ := one
  obtain ⟨t, two⟩ := two
  rw [one] at two; cases same two; rfl

/-! ## Merges, one after the other -/

theorem Merged.trans {a b : List Mail} (one : Merged m all a x y) (two : Merged m all b y z) : Merged m all (a ++ b) x z := by
  induction one with
  | done => exact two
  | more split member own merge _ ih =>
    exact .more (by rw [← List.append_assoc]; exact split.append_right b) member own merge (ih two)

theorem Merged.perm {a b : List Mail} (one : Merged m all a x y) (eq : a.Perm b) : Merged m all b x y := by
  cases one with
  | done => rw [List.nil_perm.mp eq]; exact .done
  | more split member own merge tail => exact .more (eq.symm.trans split) member own merge tail

theorem Merged.put {flight fs rest : List Mail} {n : Node} {y : Seat} (split : flight.Perm (fs ++ rest)) (member : n ∈ all) (own : ∀ f ∈ fs, f.event.target = n.id)
    (merge : Merge m n fs (x n) y) (tail : Merged m all rest (put x n y) z) : Merged m all flight x z := by
  refine .more split member own merge ?_
  unfold RoundCode.put at tail
  convert tail

theorem merge_nil {n : Node} {a b : Seat} (merge : Merge m n [] a b) : b = a := by
  obtain ⟨rs, l₀, bs, l₁, perm₀, noted, perm₁, blocks, cs, l, perm, chosen, enters⟩ := merge
  cases perm₀.eq_nil
  cases noted
  cases perm₁.eq_nil
  cases blocks
  cases perm.eq_nil
  cases chosen
  cases enters
  rfl

/-- Without a message nothing changes. -/
theorem Merged.nil (one : Merged m all [] x y) : y = x := by
  generalize is : ([] : List Mail) = l at one
  induction one with
  | done => rfl
  | more split _ _ merge _ ih =>
    subst is
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp split.symm.eq_nil
    rw [ih rfl, merge_nil merge, Function.update_eq_self]

/-- The events after the merge are the events before it and the messages. -/
theorem Merged.events {flight : List Mail} (one : Merged m all flight x y) (e : Event) :
    (∃ n ∈ all, e ∈ (y n).events) ↔ (∃ n ∈ all, e ∈ (x n).events) ∨ ∃ f ∈ flight, f.shown m = e := by
  have seat {n : Node} {fs : List Mail} {a b : Seat} (merge : Merge m n fs a b) : e ∈ b.events ↔ e ∈ a.events ∨ ∃ f ∈ fs, f.shown m = e := by
    obtain ⟨_, _, _, _, -, -, -, -, _, l, -, -, enters⟩ := merge
    obtain ⟨k, is⟩ : ∃ k : Seat, k = ⟨l, a.events⟩ := ⟨_, rfl⟩
    rw [← is] at enters
    rw [show a.events = k.events by rw [is]]
    clear is
    induction enters with
    | nil => simp
    | cons _ _ ih =>
      refine ih.trans ?_
      rw [mem_insertEvents_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp]
      constructor
      · rintro ((rfl | h) | h); exacts [.inr (.inl rfl), .inl h, .inr (.inr h)]
      · rintro (h | rfl | h); exacts [.inl (.inr h), .inl (.inl rfl), .inr h]
  induction one with
  | done => simp
  | @more flight fs rest n x y z split member _ merge _ ih =>
    refine ih.trans ?_
    have one := seat merge
    constructor
    · rintro (⟨k, mem, h⟩ | ⟨f, mem, h⟩)
      · by_cases eq : k = n
        · subst eq
          rw [Function.update_self] at h
          exact (one.mp h).imp (fun h => ⟨k, mem, h⟩) fun ⟨f, mem, h⟩ => ⟨f, split.mem_iff.mpr (List.mem_append_left _ mem), h⟩
        · rw [Function.update_of_ne eq] at h; exact .inl ⟨k, mem, h⟩
      · exact .inr ⟨f, split.mem_iff.mpr (List.mem_append_right _ mem), h⟩
    · rintro (⟨k, mem, h⟩ | ⟨f, mem, h⟩)
      · by_cases eq : k = n
        · subst eq; exact .inl ⟨k, mem, by rw [Function.update_self]; exact one.mpr (.inl h)⟩
        · exact .inl ⟨k, mem, by rw [Function.update_of_ne eq]; exact h⟩
      · rcases List.mem_append.mp (split.mem_iff.mp mem) with mem | mem
        · exact .inl ⟨n, member, by rw [Function.update_self]; exact one.mpr (.inr ⟨f, mem, h⟩)⟩
        · exact .inr ⟨f, mem, h⟩

/-! ## What a run with HPCC needs stays true -/

theorem _root_.RoundProof.Suited.sub {ns ks : List Node} (s : Suited HPCC S ns x) (part : ∀ k ∈ ks, k ∈ ns) : Suited HPCC S ks x := fun on => ⟨(s on).1, fun k mem => (s on).2 k (part k mem)⟩

theorem _root_.RoundProof.Suited.turned {W : Node → Bool} {h : Nat} {pin : Node → Nat → Prop} {fs : Node → List Mail} (s : Suited HPCC S all x)
    (turns : ∀ k ∈ all, Turns m HPCC S (W k) PORTS h (pin k) k (x k) (fs k) (y k)) : Suited HPCC S all y := fun on =>
  ⟨(s on).1, fun k mem => by rw [turns_image (turns k mem)]; exact ⟨((s on).2 k mem).1, turns_mine (turns k mem) ((s on).2 k mem).2⟩⟩

theorem _root_.RoundProof.Suited.merged {flight : List Mail} (one : Merged m all flight x y) (s : Suited HPCC S all x) : Suited HPCC S all y := by
  induction one with
  | done => exact s
  | @more flight fs rest n x y z _ _ own merge _ ih =>
    refine ih fun on => ?_
    obtain ⟨off, each⟩ := s on
    refine ⟨off, fun k mem => ?_⟩
    by_cases eq : k = n
    · subst eq; rw [Function.update_self, merge_image merge]; exact ⟨(each k mem).1, merge_mine merge own (each k mem).2⟩
    · rw [Function.update_of_ne eq]; exact each k mem

/-- Merging changes queues and side tables but preserves the shared image of every LP. -/
theorem _root_.RoundProof.Merged.image {flight : List Mail} (one : Merged m all flight x y) (k : Node) :
    (y k).state.image = (x k).state.image := by
  induction one with
  | done => rfl
  | @more flight fs rest n x y z _ _ _ merge _ ih =>
    rw [ih]
    by_cases eq : k = n
    · subst eq; rw [Function.update_self, merge_image merge]
    · rw [Function.update_of_ne eq]

/-! ## A worker -/

open Classical in
/-- The messages of a batch, one LP after the other. -/
theorem merged_nodes : ∀ {l : List Node} {fs : List Mail} {x : Node → Seat}, (l.map (·.id)).Nodup →
    (∀ n ∈ l, n ∈ all ∧ Merge m n (fs.filter fun f => f.event.target = n.id) (x n) (y n)) → (∀ f ∈ fs, ∃ n ∈ l, n.id = f.event.target) →
    Merged m all fs x fun n => if n ∈ l then y n else x n := by
  intro l
  induction l with
  | nil =>
    intro fs x _ _ every
    have : fs = [] := List.eq_nil_iff_forall_not_mem.mpr fun f mem => by obtain ⟨_, no, _⟩ := every f mem; cases no
    subst this
    simp only [List.not_mem_nil, ite_false]; exact .done
  | cons n l ih =>
    intro fs x once merges every
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    have other {k : Node} (mem : k ∈ l) : k.id ≠ n.id := fun eq => new (List.mem_map.mpr ⟨k, mem, eq⟩)
    have ne {k : Node} (mem : k ∈ l) : k ≠ n := fun eq => other mem (congrArg _ eq)
    refine Merged.put (fs := fs.filter fun f => f.event.target = n.id) (rest := fs.filter fun f => !decide (f.event.target = n.id)) (List.filter_append_perm _ _).symm (merges n List.mem_cons_self).1
      (fun f mem => by simpa using (List.mem_filter.mp mem).2) (merges n List.mem_cons_self).2 ?_
    have rest := ih (fs := fs.filter fun f => !decide (f.event.target = n.id)) (x := put x n (y n)) once (fun k mem => ?_) (fun f mem => ?_)
    · refine cast (congrArg (Merged m all _ _) (funext fun k => ?_)) rest
      by_cases here : k ∈ l
      · simp [here]
      · by_cases eq : k = n
        · subst eq; simp [here, put_self]
        · simp [here, eq, put_other eq]
    · obtain ⟨member, merge⟩ := merges k (List.mem_cons_of_mem _ mem)
      refine ⟨member, ?_⟩
      rw [put_other (ne mem), List.filter_filter]
      refine cast (congrArg (fun l => Merge m k l _ _) (List.filter_congr fun f _ => ?_)) merge
      by_cases is : f.event.target = k.id
      · simp [is, other mem]
      · simp [is]
    · obtain ⟨mem, no⟩ := List.mem_filter.mp mem
      obtain ⟨k, at', is⟩ := every f mem
      rcases List.mem_cons.mp at' with rfl | at'
      · simp [is] at no
      · exact ⟨k, at', is⟩

/-- The batch carries these messages. It has no path choice in a run without spraying, no record without HPCC and no reply row with port options off. -/
def Good (HPCC S PORTS : Bool) (b : cpu.rounds.Batch) (fs : List Mail) : Prop := Carries b fs ∧ (S = false → sprayed b = []) ∧ (HPCC = false → telemetry b = []) ∧
  (PORTS = false → RoundProof.options b = [])

/-- **One worker merges its batches.** -/
theorem merged_worker (push : Pushes c) (links : Links L out said) {bs : List cpu.rounds.Batch} {B : Bool} (merging : Merging c p HPCC S B L w bs w')
    (mode : nodes w ≠ [] → B = PORTS) : ∀ {x : Node → Seat} {gss : List (List Mail)},
    Holds c p w x pin → List.Forall₂ (Good HPCC S PORTS) bs gss → (∀ n ∈ nodes w, n ∈ all) →
    ∃ z, Merged c.marks all gss.flatten x z ∧ Holds c p w' z pin ∧ (∀ n, n ∉ nodes w → z n = x n) ∧ nodes w' = nodes w := by
  classical
  induction merging with
  | done => intro x gss X good _; cases good; exact ⟨x, .done, X, fun _ _ => rfl, rfl⟩
  | aside _ _ _ ih => intro x gss X good inside; exact ih mode (x := x) ⟨X.lps, X.index, X.buffers, X.outgoing⟩ good inside
  | @batch w w₁ w' b bs past t t₁ _ run _ ih =>
    intro x gss X good inside
    cases good with
    | cons one good =>
    obtain ⟨y, merges, Y, _, _, every, stays, _⟩ := RoundCode.merge_batch L out said push links X one.1 one.2.1 one.2.2.1
      (fun off busy => one.2.2.2 ((mode (by simpa [nodes] using busy)).symm.trans off)) run
    have nodes₁ : nodes w₁ = nodes w := stays.2.1
    have merged := merged_nodes (y := y) (Holds.ids X) (fun n mem => ⟨inside n mem, by
      obtain ⟨lp, mem', rfl⟩ := List.mem_map.mp mem; exact merges lp mem'⟩) fun f mem => by
        obtain ⟨lp, mem', is⟩ := every f mem; exact ⟨_, List.mem_map_of_mem mem', is⟩
    obtain ⟨z, rest, Z, same', nodes₂⟩ := ih (fun active => mode (nodes₁ ▸ active)) (x := fun n => if n ∈ nodes w then y n else x n)
      (Holds.congr Y fun n mem => by rw [nodes₁] at mem; simp [mem]) good fun n mem => inside n (nodes₁ ▸ mem)
    refine ⟨z, Merged.trans merged rest, Z, fun n no => ?_, nodes₂.trans nodes₁⟩
    rw [same' n (by rw [nodes₁]; exact no)]; simp [no]

/-- **All workers merge their batches.** -/
theorem merged_workers {k : Nat} (push : Pushes c) (links : Links L out said) {W W' : Fin k → cpu.rounds.Worker H M} {bs : Fin k → List cpu.rounds.Batch}
    {gss : Fin k → List (List Mail)} {B : Fin k → Bool} (merging : ∀ v, Merging c p HPCC S (B v) L (W v) (bs v) (W' v)) (mode : ∀ v, nodes (W v) ≠ [] → B v = PORTS)
    (good : ∀ v, List.Forall₂ (Good HPCC S PORTS) (bs v) (gss v))
    (inside : ∀ v, ∀ n ∈ nodes (W v), n ∈ all) (apart : ∀ v u, ∀ n, n ∈ nodes (W v) → n ∈ nodes (W u) → v = u) : ∀ {l : List (Fin k)} {x : Node → Seat}, l.Nodup →
    (∀ v ∈ l, Holds c p (W v) x pin) → ∃ z, Merged c.marks all (l.flatMap fun v => (gss v).flatten) x z ∧ (∀ v ∈ l, Holds c p (W' v) z pin ∧ nodes (W' v) = nodes (W v)) ∧
      ∀ n, (∀ v ∈ l, n ∉ nodes (W v)) → z n = x n := by
  intro l
  induction l with
  | nil => intro x _ _; exact ⟨x, .done, by simp, fun _ _ => rfl⟩
  | cons v l ih =>
    intro x once holds
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    obtain ⟨y, one, Y, same', nodes'⟩ := merged_worker push links (merging v) (mode v) (holds v List.mem_cons_self) (good v) (inside v)
    have ne {u : Fin k} (mem : u ∈ l) : v ≠ u := fun eq => new (eq ▸ mem)
    obtain ⟨z, rest, all', same₂⟩ := ih (x := y) once fun u mem => Holds.congr (holds u (List.mem_cons_of_mem _ mem)) fun n here =>
      same' n fun there => ne mem (apart v u n there here)
    refine ⟨z, Merged.trans one rest, fun u mem => ?_, fun n no => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨Holds.congr Y fun n here => ?_, nodes'⟩
        rw [nodes'] at here
        exact same₂ n fun u mem there => ne mem (apart _ u n here there)
      · exact all' u mem
    · rw [same₂ n fun u mem => no u (List.mem_cons_of_mem _ mem), same' n (no v List.mem_cons_self)]

end ThreadCode
