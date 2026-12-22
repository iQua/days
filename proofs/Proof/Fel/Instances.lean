import Proof.Fel.Loader
import Proof.Fel.Collect
import Proof.Fel.Retire
import Proof.Fel.Select

/-! # Concrete inhabitants for the library contracts

The binary heap may be stored in *any* order. An ordered list is one
possible implementation. The map uses that same representation but
replaces an existing key. The actual library implementations stay trusted.
-/

namespace FelProof.Live.Lists

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

abbrev L := List Raw

def drain (xs : L) : Result (alloc.vec.Vec Raw) :=
  if h : xs.length ≤ Usize.max then ok (.from xs h) else fail .panic

def heap : fel.PendingHeap L where
  len := fun xs => do
    let v ← drain xs
    ok v.len
  into_vec := drain
  push := fun xs a => ok (place a xs)
  first_key := fun xs => ok (xs.head?.map event.Event.key)
  pop := fun xs => ok (xs.head?, xs.tail)
  with_capacity := fun _ => ok []
  into_events := drain
  take_vec := fun xs => do
    let v ← drain xs
    ok (v, [])
  from_vec := fun v => ok (v.val.foldr place [])

def same (k : event.EventKey) (a : Raw) : Bool := decide (key a.key = key k)

def timers : fel.TimerMap L where
  insert := fun xs k a => ok (xs.find? (same k), place a (xs.eraseP (same k)))
  first_key := fun xs => ok (xs.head?.map event.Event.key)
  take_first := fun xs => ok (xs.head?, xs.tail)
  new := ok []
  len := fun xs => do
    let v ← drain xs
    ok v.len
  append_to := fun xs v => drain (v.val ++ xs)

private theorem full (xs : L) (h : xs.length ≤ Usize.max) : drain xs = ok (.from xs h) := by
  simp [drain, h]

theorem place_perm (a : Raw) (xs : L) : (place a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b xs ih =>
    unfold place
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap ..)

theorem sorted_perm (xs : L) : (xs.foldr place []).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact (place_perm a _).trans (ih.cons a)

theorem sorted_order (m : Mark) (xs : L) : Ordered ((xs.foldr place []).map (project m)) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.foldr_cons, place_project]
    exact Ordered.insert ih _

private theorem absent (xs : L) (k : event.EventKey) :
    (∀ b ∈ xs, ¬ same k b) ↔ key k ∉ keys xs := by
  simp [keys, same]

def store : Store L L where
  heap := heap
  map := timers
  hs := id
  ts := id
  size := by
    intro xs h
    change xs.length ≤ Usize.max at h
    refine ⟨(alloc.vec.Vec.from xs h).len, ?_, ?_⟩
    · simp [heap, drain, h]
    · simp
  drain := by
    intro xs h
    change xs.length ≤ Usize.max at h
    exact ⟨.from xs h, by simp [heap, drain, h], by simp⟩
  push := fun _ _ _ => ⟨_, rfl, .refl _, fun _ h => h, fun _ => rfl⟩
  add := by
    intro xs a h
    have no := (absent xs a.key).mpr h
    have hit := List.find?_eq_none.mpr no
    exact ⟨place a xs, by simp only [timers, hit, List.eraseP_of_forall_not no], rfl⟩
  replace := by
    intro xs a h
    have ne : xs.find? (same a.key) ≠ none := by
      intro nil
      exact (absent xs a.key).mp (List.find?_eq_none.mp nil) h
    obtain ⟨old, found⟩ := Option.ne_none_iff_exists'.mp ne
    exact ⟨old, place a (xs.eraseP (same a.key)), by simp only [timers, found]⟩
  firstHeap := fun _ => rfl
  firstMap := fun _ => rfl
  pop := fun _ => ⟨_, rfl, rfl⟩
  take := fun _ => ⟨_, rfl, rfl⟩
  room := fun _ => ⟨_, rfl, rfl⟩
  fresh := ⟨_, rfl, rfl⟩
  collect := by
    intro xs h
    exact ⟨_, full xs h, by simp⟩
  detach := by
    intro xs h
    exact ⟨.from xs h, [], by change (do let v ← drain xs; ok (v, ([] : L))) = _; rw [full xs h]; simp, by simp⟩
  heapify := fun v => ⟨_, rfl, sorted_perm _, fun m => sorted_order m _⟩
  count := by
    intro xs h
    refine ⟨(alloc.vec.Vec.from xs h).len, ?_, by simp⟩
    change (do let v ← drain xs; ok v.len) = _
    rw [full xs h]; simp
  flush := by
    intro xs v h
    exact ⟨_, full _ (by simpa using h), by simp⟩

def sort : Sorter Unit where
  call_once _ v := drain (v.val.foldr place [])

theorem sorts : Sorts sort () := by
  intro v
  have perm := sorted_perm v.val
  have fits : (v.val.foldr place []).length ≤ Usize.max := by rw [perm.length_eq]; exact v.property
  refine ⟨_, full _ fits, by simpa using perm, ?_⟩
  simpa using List.pairwise_map.mp (sorted_order (fun _ => false) v.val)

def search : Search store.ts where
  ops := {
    first_matching := fun f xs lo hi state => do
      let answer ← xs.findM? (inBounds f state lo hi)
      ok (answer.map event.Event.key)
    remove_key := fun xs k => ok (xs.find? (same k), xs.eraseP (same k)) }
  first := by
    intro F f state xs lo hi p _ test
    change (do
      let answer ← xs.findM? (inBounds f state lo hi)
      ok (answer.map event.Event.key)) = ok ((xs.find? p).map event.Event.key)
    induction xs with
    | nil => simp [List.findM?, pure_tc_eq]
    | cons a xs ih =>
      cases h : p a <;> simp [List.findM?, test, h, ih, pure_tc_eq]
  remove := by
    intro xs before a rest split fresh
    change xs = _ at split
    subst xs
    have no := (absent before a.key).mpr fresh
    have none := List.find?_eq_none.mpr no
    refine ⟨before ++ rest, ?_, rfl⟩
    simp [List.find?_append, none, List.eraseP_append_right _ no, same]

def zero : Radix L L where
  last_time_ns := 0#u64
  current := []
  buckets := Array.make 64#usize (List.replicate 64 (alloc.vec.Vec.from [] (by simp)))
  bucket_min := Array.make 64#usize (List.replicate 64 core.num.U64.MAX)
  non_empty := 0#u64
  timers := []

def allocate : Allocate Unit L L where
  call_once _ _ := ok ({heap := [], timers := []}, zero)

def copy : core.marker.Copy Unit := ⟨core.clone.CloneUnit⟩

theorem empty_bins (m : Mark) : Placed m zero [] := by
  have eq : cache zero = vacant := by
    unfold cache vacant
    congr 1
    funext i
    by_cases hi : i < 64 <;>
      simp only [zero, Array.make_val, List.getElem?_replicate, hi, ↓reduceIte, Option.map_some,
        Option.map_none, Option.getD_some, Option.getD_none]; rfl
  constructor
  · intro i h
    simp only [zero, Array.make_val, List.getElem_replicate]; simp [bin]
  · rw [eq]; exact cached_empty

theorem allocates (m : Mark) : Allocates store m allocate () :=
  ⟨_, zero, rfl, rfl, rfl, rfl, empty_bins m⟩

/-- Buffers without spare space. -/
def storage : Storage L L where
  trailing_zeros := fun w => ok ⟨BitVec.ofNat 32 w.bv.ctz.toNat⟩
  capacity := fun v => ok v.len
  bucket_capacity := fun _ _ => ok 0#usize
  reserve_exact := fun v _ => ok v
  reserve_current := fun v _ => ok v
  truncate := fun v n => drain (v.val.take n.val)
  shrink_to_fit := ok

theorem bit_scan : BitScan storage := by
  intro w nz
  have nonzero : w.bv ≠ 0 := mt (UScalar.eq_equiv_bv_eq w 0#u64).mpr nz
  have hi := BitVec.lt_of_getLsbD (ctz_first w.bv nonzero).1
  refine ⟨_, rfl, ?_⟩
  change (BitVec.ofNat 32 w.bv.ctz.toNat).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem buffered : Buffered storage where
  capacity := fun _ => ⟨_, rfl⟩
  bucket := fun _ _ _ => ⟨_, rfl⟩
  reserve := fun _ _ _ => rfl
  current := fun _ _ _ => rfl
  truncate := fun v n => ⟨_, full _ (by have := v.property; simp), by simp⟩
  shrink := fun _ => rfl

end FelProof.Live.Lists
