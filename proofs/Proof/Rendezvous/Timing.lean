import Proof.Rendezvous.Lower

/-! The waits that `lower` leaves out change no start: in every run that keeps the waits it
returns, a stage also starts after everything that the specification lets it wait for. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open scenario.compile.rendezvous (Wait)

/-- A run in time. `start` is the instant at which a stage starts, `there` the one at which its
last byte is delivered, and `done` the one at which it is acknowledged, or a delay is over. -/
structure Run where
  start : Atom → Nat
  there : Atom → Nat
  done : Atom → Nat
  delivers : ∀ a, start a ≤ there a
  acknowledges : ∀ a, there a ≤ done a

/-- Every stage of the collective starts after the stages that `own` and `incoming` name. -/
def Run.Keeps (r : Run) (os : List (Atom × List Atom × List Atom)) : Prop :=
  ∀ o ∈ os, (∀ a ∈ o.2.1, r.done a ≤ r.start o.1) ∧ ∀ a ∈ o.2.2, r.there a ≤ r.start o.1

/-- The waits of the lowered stages, as the engines apply them. -/
def lowered (v : List RStage) : List (Atom × List Atom × List Atom) :=
  v.map fun s => (atomOf s.message.val s.identity, s.local.val.flatMap atomsOf,
    s.inbound.val.flatMap atomsOf)

/-- The waits of the specification. -/
def specified (os : List Out) : List (Atom × List Atom × List Atom) :=
  os.map fun o => (o.atom, o.own, o.incoming)

/-- A message waits for the acknowledgement only of earlier messages of its own connection. Each
rank sends the messages of a channel in their order, so this holds in every algorithm. -/
def Forward (D : Exchange) : Prop :=
  ∀ k < D.lines.length, ∀ n < (D.sizes k).length, ∀ p ∈ D.acked (D.global k n),
    ∀ m, D.place p = some (k, m) → m < n

theorem messageOf_first {c : Config} {l : List Nat} {j : Nat} :
    first c l (messageOf c l j) ≤ j := by
  simp only [messageOf]
  cases e : (List.range l.length).find? fun m => decide (j < first c l (m + 1)) with
  | none => simp [first]
  | some m =>
    cases m with
    | zero => simp [first]
    | succ m =>
      have before := (List.find?_eq_some_iff_append.1 e).2
      obtain ⟨front, back, split, none⟩ := before
      have len : front.length = m + 1 := by
        have lt : front.length < (List.range l.length).length := by rw [split]; simp
        have := List.getElem_of_eq split lt
        simpa using this
      have mem : m ∈ front := by
        have lt : m < (List.range l.length).length := by
          rw [split]; simp; omega
        have := List.getElem_of_eq split lt
        rw [List.getElem_append_left (by omega)] at this
        simp only [List.getElem_range] at this
        exact this ▸ List.getElem_mem _
      simpa using none m mem

/-- If a run is `width` chunks long, the instants of its last `width` chunks bound the others. -/
theorem covered_le {T : Nat → Nat} {w : Nat} (hw : 1 ≤ w) {e : Nat}
    (step : ∀ i, i + w < e → T i ≤ T (i + w)) (i : Nat) (hi : i < e) :
    ∃ j, e - w ≤ j ∧ j < e ∧ T i ≤ T j := by
  by_cases h : i + w < e
  · obtain ⟨j, lo, hj, le⟩ := covered_le hw step (i + w) h
    exact ⟨j, lo, hj, Nat.le_trans (step i h) le⟩
  · exact ⟨i, by omega, hi, Nat.le_refl _⟩
termination_by e - i

/-- `T` does not decrease from a chunk to the one that uses its slot, or that is copied next. -/
def Spaced (c : Config) (D : Exchange) (T : Atom → Nat) (t : RTask) : Prop :=
  ∀ k < D.lines.length, ∀ i, i + width c t < total c (D.sizes k) →
    T (.chunk k (taskOf t i)) ≤ T (.chunk k (taskOf t (i + width c t)))

/-- Waiting for `v` is waiting for all of `A`. -/
theorem Stands.wait {c : Config} (hs : 1 ≤ c.slots) {D : Exchange} {v : List Wait} {A : List Atom}
    (h : Stands c v A) (known : ∀ a ∈ A, D.Known c a) {T : Atom → Nat} {now : Nat}
    (spaced : ∀ t k i, Atom.chunk k (taskOf t i) ∈ A → Spaced c D T t)
    (waits : ∀ a ∈ v.flatMap atomsOf, T a ≤ now) : ∀ a ∈ A, T a ≤ now := by
  intro a ha
  obtain ⟨w, hw, named | ⟨t, k, f, e, i, rfl, rfl, lt, wide⟩⟩ := h.full a ha
  · exact waits a (List.mem_flatMap.2 ⟨w, hw, named⟩)
  · have pos : 1 ≤ width c t := by cases t <;> simp [width, hs]
    have mem : ∀ j, f.val ≤ j → j < e.val →
        Atom.chunk k.val (taskOf t j) ∈ v.flatMap atomsOf := fun j lo hi =>
      List.mem_flatMap.2 ⟨_, hw, List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨lo, by omega⟩, rfl⟩⟩
    obtain ⟨hk, hlast⟩ := known _ (h.sound _ (mem (e.val - 1) (by omega) (by omega)))
    have index : (taskOf t (e.val - 1)).index = e.val - 1 := by cases t <;> rfl
    rw [index] at hlast
    obtain ⟨j, lo, hj, le⟩ := covered_le (T := fun i => T (.chunk k.val (taskOf t i))) pos
      (e := e.val) (fun i hi => spaced t _ _ ha k.val hk i (by omega)) i (by omega)
    exact Nat.le_trans le (waits _ (mem j (by omega) hj))

/-- If the last chunk that `A` names before `n` is chunk `i`, one of `v` is chunk `i` too. -/
theorem Stands.newest {c : Config} (hs : 1 ≤ c.slots) {v : List Wait} {A : List Atom}
    (h : Stands c v A) (t : RTask) (k i : Nat) (mem : Atom.chunk k (taskOf t i) ∈ A)
    (near : ∀ j, Atom.chunk k (taskOf t j) ∈ A → j < i + width c t) :
    Atom.chunk k (taskOf t i) ∈ v.flatMap atomsOf := by
  obtain ⟨w, hw, named | ⟨u, q, f, e, j, rfl, same, lt, wide⟩⟩ := h.full _ mem
  · exact List.mem_flatMap.2 ⟨w, hw, named⟩
  · simp only [Atom.chunk.injEq] at same
    obtain ⟨rfl, same⟩ := same
    obtain ⟨rfl, rfl⟩ := taskOf_inj same
    have pos : 1 ≤ width c t := by cases t <;> simp [width, hs]
    have := near (e.val - 1) (h.sound _ (List.mem_flatMap.2 ⟨_, hw, List.mem_map.2
      ⟨e.val - 1, List.mem_range'_1.2 ⟨by omega, by omega⟩, rfl⟩⟩))
    omega

/-! ## What a run keeps -/

section
variable {c : Config} {D : Exchange} {r : Run} {v : List RStage}

/-- The waits of a stage of the specification, as the lowered stage has them. -/
theorem keeps_out (same : List.Forall₂ (Same c D) v (D.outs c)) (keeps : r.Keeps (lowered v))
    {o : Out} (ho : o ∈ D.outs c) : ∃ own incoming, Stands c own o.own ∧
      Stands c incoming o.incoming ∧ (∀ a ∈ own.flatMap atomsOf, r.done a ≤ r.start o.atom) ∧
      ∀ a ∈ incoming.flatMap atomsOf, r.there a ≤ r.start o.atom := by
  obtain ⟨s, hs, m⟩ : ∃ s ∈ v, Same c D s o := by
    clear keeps
    generalize D.outs c = os at same ho
    induction same with
    | nil => simp at ho
    | cons h _ ih =>
      rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨s, hs, m⟩ := ih ho
        exact ⟨s, List.mem_cons_of_mem _ hs, m⟩
  have := keeps _ (List.mem_map_of_mem hs)
  simp only [m.atom] at this
  exact ⟨_, _, m.own, m.incoming, this.1, this.2⟩

theorem task_out {k : Nat} (hk : k < D.lines.length) {t : Task} (ht : t ∈ tasks c (D.sizes k)) :
    D.task c k t ∈ D.outs c :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map_of_mem ht⟩)

theorem task_mem {sizes : List Nat} {t : RTask} {i : Nat} (hi : i < total c sizes)
    (h : t = .Copy → c.consumeNs ≠ 0) : taskOf t i ∈ tasks c sizes := by
  simp only [tasks, List.mem_append, List.mem_map, List.mem_range]
  cases t
  · exact .inl (.inl ⟨i, hi, rfl⟩)
  · exact .inl (.inr ⟨i, hi, rfl⟩)
  · exact .inr (by simpa [h rfl, taskOf] using hi)

variable (hs : 1 ≤ c.slots) (hf : Forward D) (same : List.Forall₂ (Same c D) v (D.outs c))
  (keeps : r.Keeps (lowered v))

include hs hf same keeps

/-- Chunk `i + slots` starts after chunk `i` is acknowledged. -/
theorem data_after (k : Nat) (hk : k < D.lines.length) (i : Nat)
    (hi : i + c.slots < total c (D.sizes k)) :
    r.done (.chunk k (.data i)) ≤ r.start (.chunk k (.data (i + c.slots))) := by
  obtain ⟨own, _, so, -, keep, -⟩ := keeps_out same keeps
    (task_out hk (task_mem (t := .Data) hi (by simp)))
  refine keep _ (so.newest hs .Data k i ?_ ?_)
  · simp only [taskOf, Exchange.task, needs, Needs.own, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨i, by simp only [through, List.mem_range'_1]; omega, rfl⟩)
  · intro j hj
    simp only [taskOf, Exchange.task, needs, Needs.own, List.map_nil, List.append_nil,
      List.mem_append, List.mem_map, List.mem_flatMap, Exchange.followed, List.mem_eraseDups] at hj
    simp only [width]
    rcases hj with ⟨a, ha, e⟩ | ⟨_, ⟨n, ⟨a, ha, rfl⟩, rfl⟩, hj⟩
    · simp only [Atom.chunk.injEq, Task.data.injEq, true_and] at e
      have := through_lt ha
      omega
    · have near : a < i + c.slots + 1 := through_lt ha
      have inside : a < total c (D.sizes k) := by omega
      have before := messageOf_first (c := c) (l := D.sizes k) (j := a)
      simp only [Exchange.gateOwn, List.mem_append, List.mem_flatMap] at hj
      rcases hj with ⟨p, hp, hj⟩ | ⟨p, hp, hj⟩
      · cases e : D.place p with
        | none => simp [Exchange.ackedOwn, Exchange.completion, e] at hj
        | some km =>
          obtain ⟨q, m⟩ := km
          simp only [Exchange.ackedOwn, Exchange.completion, e, completionNeeds, Needs.own,
            List.map_nil, List.append_nil, List.mem_map, Atom.chunk.injEq, Task.data.injEq] at hj
          obtain ⟨b, hb, rfl, rfl⟩ := hj
          have lt := hf _ hk _ (messageOf_known inside) p hp m e
          have up : ∀ x y, x ≤ y → first c (D.sizes q) x ≤ first c (D.sizes q) y := by
            intro x y h
            induction h with
            | refl => exact Nat.le_refl _
            | step _ ih => exact Nat.le_trans ih (first_mono _ _ _)
          have := up (m + 1) _ (Nat.succ_le_of_lt lt)
          have := through_lt hb
          omega
      · cases e : D.place p with
        | none => simp [Exchange.deliveredOwn, Exchange.delivery, e] at hj
        | some km =>
          by_cases z : c.consumeNs = 0 <;>
            simp [Exchange.deliveredOwn, Exchange.delivery, e, deliveryNeeds, consumedNeeds,
              Needs.own, z] at hj

omit hf in
/-- A chunk starts after its CTS is there. -/
theorem data_after_cts (k : Nat) (hk : k < D.lines.length) (i : Nat)
    (hi : i < total c (D.sizes k)) :
    r.there (.chunk k (.cts i)) ≤ r.start (.chunk k (.data i)) := by
  obtain ⟨_, incoming, -, si, -, keep⟩ := keeps_out same keeps
    (task_out hk (task_mem (t := .Data) hi (by simp)))
  refine keep _ (si.newest hs .Cts k i ?_ ?_)
  · simp only [taskOf, Exchange.task, needs, Needs.incoming, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨i, by simp only [through, List.mem_range'_1]; omega, rfl⟩)
  · intro j hj
    simp only [taskOf, Exchange.task, needs, Needs.incoming, List.map_nil, List.append_nil,
      List.mem_append, List.mem_map, List.mem_flatMap, Exchange.gateIncoming] at hj
    simp only [width]
    rcases hj with ⟨a, ha, e⟩ | ⟨_, _, p, _, hj⟩
    · simp only [Atom.chunk.injEq, Task.cts.injEq, true_and] at e
      have := through_lt ha
      omega
    · cases e : D.place p with
      | none => simp [Exchange.deliveredIncoming, Exchange.delivery, e] at hj
      | some km =>
        by_cases z : c.consumeNs = 0 <;>
          simp [Exchange.deliveredIncoming, Exchange.delivery, e, deliveryNeeds, consumedNeeds,
            Needs.incoming, z] at hj

omit hf in
/-- A delay starts after its chunk is there and the delay before it is over. -/
theorem copy_after (k : Nat) (hk : k < D.lines.length) (i : Nat) (hi : i < total c (D.sizes k))
    (z : c.consumeNs ≠ 0) :
    r.there (.chunk k (.data i)) ≤ r.start (.chunk k (.copy i)) ∧
      ∀ j, i = j + 1 → r.done (.chunk k (.copy j)) ≤ r.start (.chunk k (.copy i)) := by
  obtain ⟨own, incoming, so, si, keep, keep'⟩ := keeps_out same keeps
    (task_out hk (task_mem (t := .Copy) hi (fun _ => z)))
  constructor
  · refine keep' _ (si.newest hs .Data k i ?_ ?_)
    · simp [taskOf, Exchange.task, needs, Needs.incoming]
    · intro j hj
      simp only [taskOf, Exchange.task, Exchange.followed, needs, Needs.incoming, List.map_nil,
        List.nil_append, List.flatMap_nil, List.append_nil, List.map_cons, List.mem_singleton,
        Atom.chunk.injEq, Task.data.injEq, true_and] at hj
      simp only [width]; omega
  · rintro j rfl
    refine keep _ (so.newest hs .Copy k j ?_ ?_)
    · simp [taskOf, Exchange.task, Exchange.followed, needs, Needs.own, through]
    · intro n hn
      simp only [taskOf, Exchange.task, Exchange.followed, needs, Needs.own, List.map_nil,
        List.nil_append, List.flatMap_nil, List.append_nil, List.mem_map, Atom.chunk.injEq,
        Task.copy.injEq, true_and] at hn
      obtain ⟨a, ha, rfl⟩ := hn
      have := through_lt ha
      simp only [width]; omega

omit hf in
/-- The CTS of chunk `i + slots` starts after chunk `i` is there. -/
theorem cts_after (k : Nat) (hk : k < D.lines.length) (i : Nat)
    (hi : i + c.slots < total c (D.sizes k)) :
    r.there (.chunk k (.data i)) ≤ r.start (.chunk k (.cts (i + c.slots))) := by
  obtain ⟨own, incoming, so, si, keep, keep'⟩ := keeps_out same keeps
    (task_out hk (task_mem (t := .Cts) hi (by simp)))
  have e : i + c.slots + 1 - c.slots = i + 1 := by omega
  by_cases z : c.consumeNs = 0
  · refine keep' _ (si.newest hs .Data k i ?_ ?_)
    · simp only [taskOf, Exchange.task, Exchange.followed, needs, consumedNeeds, z, ↓reduceIte,
        Needs.incoming, e, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨i, by simp only [through, List.mem_range'_1]; omega, rfl⟩)
    · intro j hj
      simp only [taskOf, Exchange.task, Exchange.followed, needs, consumedNeeds, z, ↓reduceIte,
        Needs.incoming, e, List.map_nil, List.nil_append, List.flatMap_nil, List.append_nil,
        List.mem_map, Atom.chunk.injEq, Task.data.injEq, true_and] at hj
      obtain ⟨a, ha, rfl⟩ := hj
      have := through_lt ha
      simp only [width]; omega
  · have copied : r.done (.chunk k (.copy i)) ≤ r.start (.chunk k (.cts (i + c.slots))) := by
      refine keep _ (so.newest hs .Copy k i ?_ ?_)
      · simp only [taskOf, Exchange.task, Exchange.followed, needs, consumedNeeds, z, ↓reduceIte,
          Needs.own, e, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨i, by simp only [through, List.mem_range'_1]; omega, rfl⟩)
      · intro j hj
        simp only [taskOf, Exchange.task, Exchange.followed, needs, consumedNeeds, z, ↓reduceIte,
          Needs.own, e, List.map_nil, List.nil_append, List.flatMap_nil, List.append_nil,
          List.mem_map, Atom.chunk.injEq, Task.copy.injEq, true_and] at hj
        obtain ⟨a, ha, rfl⟩ := hj
        have := through_lt ha
        simp only [width]; omega
    have := (copy_after hs same keeps k hk i (by omega) z).1
    have := r.delivers (.chunk k (.copy i))
    have := r.acknowledges (.chunk k (.copy i))
    omega

omit hs hf same keeps in
/-- A stage waits at its own host for chunks and delays, and for CTS messages and chunks of other
hosts. -/
theorem gate_kinds (i : Nat) :
    (∀ t k j, Atom.chunk k (taskOf t j) ∈ D.gateOwn c i →
      (t = .Copy → c.consumeNs ≠ 0) ∧ t ≠ .Cts) ∧
      ∀ t k j, Atom.chunk k (taskOf t j) ∈ D.gateIncoming c i → t ≠ .Copy := by
  constructor <;> intro t k j h
  · simp only [Exchange.gateOwn, List.mem_append, List.mem_flatMap] at h
    rcases h with ⟨p, -, h⟩ | ⟨p, -, h⟩
    · cases e : D.place p with
      | none => simp [Exchange.ackedOwn, Exchange.completion, e] at h
      | some km =>
        cases t <;> simp [Exchange.ackedOwn, Exchange.completion, e, completionNeeds, Needs.own,
          taskOf] at h ⊢
    · cases e : D.place p with
      | none => simp [Exchange.deliveredOwn, Exchange.delivery, e] at h
      | some km =>
        by_cases z : c.consumeNs = 0 <;> cases t <;>
          simp [Exchange.deliveredOwn, Exchange.delivery, e, deliveryNeeds, consumedNeeds,
            Needs.own, z, taskOf] at h ⊢
  · simp only [Exchange.gateIncoming, List.mem_flatMap] at h
    obtain ⟨p, -, h⟩ := h
    cases e : D.place p with
    | none => simp [Exchange.deliveredIncoming, Exchange.delivery, e] at h
    | some km =>
      by_cases z : c.consumeNs = 0 <;> cases t <;>
        simp [Exchange.deliveredIncoming, Exchange.delivery, e, deliveryNeeds, consumedNeeds,
          Needs.incoming, z, taskOf] at h ⊢

omit hs hf same keeps in
theorem out_kinds {o : Out} (ho : o ∈ D.outs c) :
    (∀ t k j, Atom.chunk k (taskOf t j) ∈ o.own → (t = .Copy → c.consumeNs ≠ 0) ∧ t ≠ .Cts) ∧
      ∀ t k j, Atom.chunk k (taskOf t j) ∈ o.incoming → t ≠ .Copy := by
  simp only [Exchange.outs, Exchange.insides, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at ho
  rcases ho with ⟨s, -, rfl⟩ | ⟨q, -, u, hu, rfl⟩
  · exact gate_kinds s.2
  · have base : (∀ t k j, Atom.chunk k (taskOf t j) ∈ (needs c (D.sizes q) u).own q →
        (t = .Copy → c.consumeNs ≠ 0) ∧ t ≠ .Cts) ∧
        ∀ t k j, Atom.chunk k (taskOf t j) ∈ (needs c (D.sizes q) u).incoming q → t ≠ .Copy := by
      by_cases z : c.consumeNs = 0
      · constructor <;> intro t k j h <;> cases u <;> cases t <;>
          simp [needs, consumedNeeds, z, Needs.own, Needs.incoming, taskOf, tasks] at h hu ⊢
      · constructor <;> intro t k j h <;> cases u <;> cases t <;>
          simp [needs, consumedNeeds, z, Needs.own, Needs.incoming, taskOf] at h ⊢
    constructor <;> intro t k j h
    · rcases List.mem_append.1 h with h | h
      · exact base.1 t k j h
      · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
        exact (gate_kinds i).1 t k j h
    · rcases List.mem_append.1 h with h | h
      · exact base.2 t k j h
      · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
        exact (gate_kinds i).2 t k j h

omit hs hf same keeps in
theorem out_known (hd : Linked D) {o : Out} (ho : o ∈ D.outs c) :
    (∀ a ∈ o.own, D.Known c a) ∧ ∀ a ∈ o.incoming, D.Known c a := by
  simp only [Exchange.outs, Exchange.insides, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_filter] at ho
  rcases ho with ⟨s, ⟨hs, -⟩, rfl⟩ | ⟨q, hq, u, hu, rfl⟩
  · have := List.mem_zipIdx hs
    exact gate_known c D hd s.2 (by omega)
  · refine task_known c D hd q u hq ?_
    simp only [tasks, List.mem_append, List.mem_map, List.mem_range] at hu
    rcases hu with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hu
    · exact hi
    · exact hi
    · by_cases z : c.consumeNs = 0 <;> simp [z] at hu
      obtain ⟨i, hi, rfl⟩ := hu
      exact hi

/-- In every run that keeps the waits that `lower` returns, each stage starts after everything
that the specification lets it wait for. The other direction is `Stands.sound`. -/
theorem keeps_specified (hd : Linked D) : r.Keeps (specified (D.outs c)) := by
  have done : ∀ t, (t = .Copy → c.consumeNs ≠ 0) → t ≠ .Cts → Spaced c D r.done t := by
    intro t copy ne k hk i hi
    cases t with
    | Cts => exact absurd rfl ne
    | Data =>
      have := data_after hs hf same keeps k hk i hi
      have := r.delivers (.chunk k (.data (i + c.slots)))
      have := r.acknowledges (.chunk k (.data (i + c.slots)))
      simp only [taskOf, width]; omega
    | Copy =>
      have := (copy_after hs same keeps k hk (i + 1) hi (copy rfl)).2 i rfl
      have := r.delivers (.chunk k (.copy (i + 1)))
      have := r.acknowledges (.chunk k (.copy (i + 1)))
      simp only [taskOf, width]; omega
  have there : ∀ t, t ≠ .Copy → Spaced c D r.there t := by
    intro t ne k hk i hi
    cases t with
    | Copy => exact absurd rfl ne
    | Data =>
      have := data_after hs hf same keeps k hk i hi
      have := r.acknowledges (.chunk k (.data i))
      have := r.delivers (.chunk k (.data (i + c.slots)))
      simp only [taskOf, width]; omega
    | Cts =>
      simp only [width] at hi
      have := data_after_cts hs same keeps k hk i (by omega)
      have := r.delivers (.chunk k (.data i))
      have := cts_after hs same keeps k hk i hi
      have := r.delivers (.chunk k (.cts (i + c.slots)))
      simp only [taskOf, width]; omega
  intro o ho
  simp only [specified, List.mem_map] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  obtain ⟨own, incoming, so, si, keep, keep'⟩ := keeps_out same keeps ho
  have known := out_known hd ho
  have kinds := out_kinds ho
  exact ⟨so.wait hs known.1 (fun t k i h => done t (kinds.1 t k i h).1 (kinds.1 t k i h).2) keep,
    si.wait hs known.2 (fun t k i h => there t (kinds.2 t k i h)) keep'⟩

end

/-- The stages that `lower` returns, in time: the runs that keep their waits are exactly the runs
that keep the waits of the specification. -/
theorem lower_keeps {c : RConfig} (hv : (configOf c).valid = true) {D : Exchange} (hd : Linked D)
    (hf : Forward D) {v : List RStage}
    (same : List.Forall₂ (Same (configOf c) D) v (D.outs (configOf c))) (r : Run) :
    r.Keeps (lowered v) ↔ r.Keeps (specified (D.outs (configOf c))) := by
  refine ⟨fun k => keeps_specified (slots_range hv).1 hf same k hd, ?_⟩
  clear hd hf
  generalize D.outs (configOf c) = os at same
  intro keep
  induction same with
  | nil => simp [Run.Keeps, lowered]
  | cons h _ ih =>
    simp only [Run.Keeps, lowered, specified, List.map_cons, List.forall_mem_cons] at keep ih ⊢
    refine ⟨?_, ih keep.2⟩
    rw [h.atom]
    exact ⟨fun a ha => keep.1.1 a (h.own.sound a ha), fun a ha => keep.1.2 a (h.incoming.sound a ha)⟩

end RendezvousProof
