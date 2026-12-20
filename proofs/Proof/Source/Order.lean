import Proof.Source.Inject

/-! On a queue in injection order, the shipped placement is the
specification's `inject`, and the queue stays in injection order. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open SourceSpec

theorem key_le_iff (a b : Key) : a.le b ↔
    (if a.control then 0 else 1) < (if b.control then 0 else 1) ∨
    (if a.control then 0 else 1) = (if b.control then 0 else 1) ∧
      ((if a.timed then 1 else 0) < (if b.timed then 1 else 0) ∨
       (if a.timed then 1 else 0) = (if b.timed then 1 else 0) ∧
        (a.time < b.time ∨ a.time = b.time ∧ (a.flow < b.flow ∨ a.flow = b.flow ∧ a.id ≤ b.id))) := by
  simp only [Key.le, Key.tuple, lex5]

theorem key_trans {a b c : Key} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  rw [key_le_iff] at *
  cases ha : a.control <;> cases ht : a.timed <;> cases hb : b.control <;> cases hbt : b.timed <;>
    cases hc : c.control <;> cases hct : c.timed <;>
    simp only [ha, ht, hb, hbt, hc, hct, Bool.false_eq_true, ↓reduceIte, true_and] at h1 h2 ⊢ <;>
    omega

theorem key_total (a b : Key) : a.le b ∨ b.le a := by
  rw [key_le_iff, key_le_iff]
  cases ha : a.control <;> cases ht : a.timed <;> cases hb : b.control <;> cases hbt : b.timed <;>
    simp only [ha, ht, hb, hbt, Bool.false_eq_true, ↓reduceIte, true_and] <;> omega

theorem mem_takeWhile {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l.takeWhile p → p x = true := by
  intro l; induction l with
  | nil => simp
  | cons a t ih =>
    intro x h
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact ih x h
    · rw [List.takeWhile_cons_of_neg ha] at h; simp at h

theorem takeWhile_all {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true) → l.takeWhile p = l := by
  intro l; induction l with
  | nil => simp
  | cons a t ih =>
    intro h
    rw [List.takeWhile_cons_of_pos (h a (by simp)), ih (fun x hx => h x (by simp [hx]))]

variable (look : PayloadId → Option ResidentPacket) (k : Key)

/-- The resident keys of a queue. -/
def Keys (q : List PayloadId) (keys : List Key) : Prop :=
  q.map (fun x => (look x).map keyOf) = keys.map some

theorem takeWhile_keys (g : Bool → Bool) :
    ∀ (q : List PayloadId) (keys : List Key), Keys look q keys →
      (q.takeWhile (fun x => g (before look k x))).length =
        (keys.takeWhile (fun a => g (decide (a.le k)))).length := by
  intro q
  induction q with
  | nil => intro keys h; cases keys <;> simp_all [Keys]
  | cons x xs ih =>
    intro keys h
    cases keys with
    | nil => simp [Keys] at h
    | cons a rest =>
      simp only [Keys, List.map_cons, List.cons.injEq] at h
      obtain ⟨hx, hrest⟩ := h
      have hb : before look k x = decide (a.le k) := by
        cases hl : look x with
        | none => simp [hl] at hx
        | some r => simp only [hl, Option.map_some, Option.some.injEq] at hx; simp [before, hl, hx]
      by_cases hg : g (decide (a.le k)) = true
      · simp only [List.takeWhile_cons, hb, hg, ↓reduceIte, List.length_cons, ih rest hrest]
      · simp only [List.takeWhile_cons, hb, hg, Bool.false_eq_true, ↓reduceIte,
          List.length_nil]

theorem keys_reverse {q : List PayloadId} {keys : List Key} (h : Keys look q keys) :
    Keys look q.reverse keys.reverse := by
  simp only [Keys, List.map_reverse] at *; rw [h]

/-- In a sorted list, every key after the run at or below `k` lies above it. -/
theorem drop_above (keys : List Key) (sorted : Sorted keys) :
    ∀ y ∈ keys.dropWhile (fun a => decide (a.le k)), ¬ y.le k := by
  induction keys with
  | nil => simp
  | cons a rest ih =>
    have hs : Sorted rest := (List.pairwise_cons.mp sorted).2
    have hle : ∀ y ∈ rest, a.le y := (List.pairwise_cons.mp sorted).1
    by_cases ha : a.le k
    · rw [List.dropWhile_cons_of_pos (by simp [ha])]; exact ih hs
    · rw [List.dropWhile_cons_of_neg (by simp [ha])]
      intro y hy hyk
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha hyk
      · exact ha (key_trans (hle y hy) hyk)

theorem place_sorted_length (keys : List Key) (sorted : Sorted keys) :
    keys.length - (keys.reverse.takeWhile (fun a => !decide (a.le k))).length =
      (keys.takeWhile (fun a => decide (a.le k))).length := by
  have split := List.takeWhile_append_dropWhile (p := fun a => decide (a.le k)) (l := keys)
  set T := keys.takeWhile (fun a => decide (a.le k))
  set D := keys.dropWhile (fun a => decide (a.le k))
  have hD := drop_above k keys sorted
  have hT : ∀ y ∈ T, y.le k := fun y hy => by
    simpa using mem_takeWhile _ _ _ hy
  rw [← split, List.reverse_append, List.takeWhile_append]
  have hall : ∀ y ∈ D.reverse, (!decide (y.le k)) = true := by
    intro y hy; simp [hD y (List.mem_reverse.mp hy)]
  rw [takeWhile_all _ _ hall]
  simp only [List.length_reverse, ↓reduceIte, List.length_append]
  cases hTr : T.reverse with
  | nil => simp
  | cons t ts =>
    have : t ∈ T := List.mem_reverse.mp (by rw [hTr]; simp)
    rw [List.takeWhile_cons_of_neg (by simp [hT t this])]
    simp

/-- On a sorted queue of resident packets, both scans place a sourced packet where `inject` does,
and the queue stays sorted. -/
theorem place_sorted (packet : PacketDescriptor) (time : U64) (q : List PayloadId)
    (keys : List Key) (hk : Keys look q keys) (sorted : Sorted keys) :
    let k := sourced packet time
    let p := place look packet time q
    keys.take p ++ k :: keys.drop p = inject keys k ∧ Sorted (inject keys k) := by
  intro k p
  have hlen : q.length = keys.length := by
    have := congrArg List.length hk; simpa using this
  have hp : p = (keys.takeWhile (fun a => decide (a.le k))).length := by
    simp only [p, place]
    split_ifs
    · exact takeWhile_keys look k id q keys hk
    · rw [takeWhile_keys look k (fun b => !b) q.reverse keys.reverse (keys_reverse look hk), hlen]
      exact place_sorted_length k keys sorted
  have split := List.takeWhile_append_dropWhile (p := fun a => decide (a.le k)) (l := keys)
  set T := keys.takeWhile (fun a => decide (a.le k))
  set D := keys.dropWhile (fun a => decide (a.le k))
  have htake : keys.take p = T := by
    rw [hp, ← split, List.take_left' rfl]
  have hdrop : keys.drop p = D := by
    rw [hp, ← split, List.drop_left' rfl]
  refine ⟨by rw [htake, hdrop]; rfl, ?_⟩
  have hD := drop_above k keys sorted
  have hT : ∀ y ∈ T, y.le k := fun y hy => by simpa using mem_takeWhile _ _ _ hy
  have sT : Sorted T := sorted.sublist (List.takeWhile_prefix _).sublist
  have sD : Sorted D := sorted.sublist (List.dropWhile_suffix _).sublist
  simp only [Sorted, inject, List.pairwise_append, List.pairwise_cons]
  refine ⟨sT, ⟨fun y hy => ?_, sD⟩, fun a ha b hb => ?_⟩
  · rcases key_total k y with h | h
    · exact h
    · exact absurd h (hD y hy)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hT a ha
    · have : a ∈ keys := (List.takeWhile_prefix _).subset ha
      have : b ∈ keys := (List.dropWhile_suffix _).subset hb
      rw [← split] at sorted
      exact (List.pairwise_append.mp sorted).2.2 a ha b hb

end SourceProof
