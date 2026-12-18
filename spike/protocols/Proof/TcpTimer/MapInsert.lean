import Proof.TcpTimer.Witness

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event
open RustTcpTimer.alloc.collections.btree.map

def smaller (k : EventKey) (xs : List Entry) := xs.filter fun x => decide (key x.1 < key k)
def larger (k : EventKey) (xs : List Entry) := xs.filter fun x => decide (key k < key x.1)
def oldValue (k : EventKey) (xs : List Entry) :=
  (xs.find? fun x => decide (key x.1 = key k)).map Prod.snd

def store (e : Event) (xs : List Entry) : List Entry :=
  smaller e.key xs ++ (e.key, e) :: larger e.key xs

theorem key_injective {a b : EventKey} (h : key a = key b) : a = b := by
  cases a
  cases b
  simpa [key, UScalar.eq_equiv] using h

private theorem different {x y : DaysExecutor.EventKey} (h : x < y) : x ≠ y := by
  rintro rfl
  exact DaysExecutor.EventKey.lt_irrefl _ h

private theorem reverse_false {x y : DaysExecutor.EventKey} (h : x < y) : ¬ y < x :=
  fun rev => DaysExecutor.EventKey.lt_irrefl _ (DaysExecutor.EventKey.lt_trans h rev)

theorem partition_before_all {k : EventKey} {xs : List Entry} (h : ∀ x ∈ xs, key k < key x.1) :
    smaller k xs = [] ∧ larger k xs = xs ∧ oldValue k xs = none := by
  have miss : (xs.find? fun x => decide (key x.1 = key k)) = none := by
    apply List.find?_eq_none.mpr
    intro x hx
    exact fun eq => (different (h x hx)).symm (of_decide_eq_true eq)
  exact ⟨List.filter_eq_nil_iff.mpr (fun x hx h' => reverse_false (h x hx) (of_decide_eq_true h')),
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx)), by simp [oldValue, miss]⟩

theorem insert_map (e : Event) (xs : List Entry) (hs : Ordered xs) :
    BTreeMap.insert allocator order xs e.key e = ok (oldValue e.key xs, store e xs) ∧
    xs = smaller e.key xs ++ ((oldValue e.key xs).map (e.key, ·)).toList ++ larger e.key xs := by
  induction xs with
  | nil => simp [BTreeMap.insert, oldValue, store, smaller, larger]
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hs
    obtain ⟨step, partition⟩ := ih tail
    simp only [BTreeMap.insert, cmp_refines, bind_ok]
    rcases DaysExecutor.EventKey.lt_trichotomy (key k) (key e.key) with h | h | h
    · unfold store smaller larger oldValue at *
      simp [h, different h, reverse_false h, step]
      simpa only [Option.map_map, List.append_assoc] using partition
    · have eq := key_injective h
      subst k
      obtain ⟨no, all, _⟩ := partition_before_all (k := e.key) head
      unfold smaller at no
      unfold larger at all
      simp [oldValue, store, smaller, larger, DaysExecutor.EventKey.lt_irrefl, no, all]
    · have all : ∀ x ∈ (k, v) :: xs, key e.key < key x.1 :=
        List.forall_mem_cons.mpr ⟨h, fun y hy => DaysExecutor.EventKey.lt_trans h (head y hy)⟩
      obtain ⟨no, rest, absent⟩ := partition_before_all all
      simp only [store, reverse_false h, (different h).symm, ite_false, no, rest, absent]
      simp

theorem store_ordered (e : Event) (xs : List Entry) (hs : Ordered xs) :
    Ordered (store e xs) := by
  have left : ∀ x ∈ smaller e.key xs, key x.1 < key e.key :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have right : ∀ x ∈ larger e.key xs, key e.key < key x.1 :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  refine List.pairwise_append.mpr ⟨hs.filter _, List.pairwise_cons.mpr ⟨right, hs.filter _⟩, ?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact left x hx
  · exact DaysExecutor.EventKey.lt_trans (left x hx) (right y hy)

private theorem member {x : Entry} {e : Event} {xs : List Entry} (hx : x ∈ store e xs) :
    x = (e.key, e) ∨ x ∈ xs := by
  rcases List.mem_append.mp hx with left | right
  · exact .inr (List.mem_filter.mp left).1
  rcases List.mem_cons.mp right with head | tail
  · exact .inl head
  · exact .inr (List.mem_filter.mp tail).1

theorem store_indexed (e : Event) (xs : List Entry) (ix : Indexed xs) :
    Indexed (store e xs) := by
  intro x hx
  rcases member hx with rfl | old
  · exact fun _ => rfl
  · exact ix _ old

theorem store_phased (e : Event) (xs : List Entry) (ph : Phased xs)
    (canonical : event_phase e.kind = ok e.key.phase) :
    Phased (store e xs) := by
  intro x hx
  rcases member hx with rfl | old
  · intro _
    obtain ⟨p, hp, phase⟩ := phase_refines e.kind
    rw [canonical] at hp
    have eq : p = e.key.phase := by simpa using hp.symm
    rw [eq] at phase
    exact phase
  · exact ph _ old

theorem old_stored (e : Event) (xs : List Entry) : oldValue e.key (store e xs) = some e := by
  have miss : ((smaller e.key xs).find? fun x => decide (key x.1 = key e.key)) = none := by
    apply List.find?_eq_none.mpr
    intro x hx eq
    have lt : key x.1 < key e.key := of_decide_eq_true (List.mem_filter.mp hx).2
    exact different lt (of_decide_eq_true eq)
  simp [oldValue, store, List.find?_append, miss]

theorem count_fresh (e : Event) (xs : List Entry) (hs : Ordered xs)
    (fresh : oldValue e.key xs = none) (p : Entry → Bool) :
    (store e xs).countP p = xs.countP p + if p (e.key, e) then 1 else 0 := by
  have split := (insert_map e xs hs).2
  rw [fresh] at split
  have count := congrArg (List.countP p) split
  simp only [Option.map_none, Option.toList_none, List.append_nil, List.countP_append] at count
  rw [count, store, List.countP_append, List.countP_cons, Nat.add_assoc]

end TcpTimerProof
