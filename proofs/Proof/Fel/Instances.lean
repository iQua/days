import Proof.Fel.Loader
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

def same (k : event.EventKey) (a : Raw) : Bool := decide (key a.key = key k)

def timers : fel.TimerMap L where
  insert := fun xs k a => ok (xs.find? (same k), place a (xs.eraseP (same k)))
  first_key := fun xs => ok (xs.head?.map event.Event.key)
  take_first := fun xs => ok (xs.head?, xs.tail)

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
  ⟨_, zero, rfl, rfl, rfl, empty_bins m⟩

private def callback {S X Y : Type} (f : S → X → Result (Y × S)) : core.ops.function.FnMut S X Y where
  FnOnceInst := { call_once := fun s x => do
    let (y, _) ← f s x
    ok y }
  call_mut := f

def loader (m : Mark) : Loader L (List EventKey) (Queue L L) Unit store m where
  next := callback fun xs _ => ok (xs.head?, xs.tail)
  fresh := callback fun xs k => ok (decide (key k ∉ xs), key k :: xs)
  put := callback fun s a => fel.ScalarFutureEvents.insert_with heap timers allocate s a ()
  source := id
  seen := id
  queue := id
  alloc := allocate
  env := ()
  vacant := allocates m
  read := fun _ => ⟨_, rfl, rfl⟩
  check := fun _ _ => ⟨_, rfl, fun _ => .refl _⟩
  bind := fun _ _ _ out call => ⟨out, call, rfl⟩

def storage (pull : Radix L L → Usize → U64 → Result (Radix L L)) : Storage L L where
  trailing_zeros := fun w => ok ⟨BitVec.ofNat 32 w.bv.ctz.toNat⟩
  pull_next_bucket := pull

theorem bit_scan (pull : Radix L L → Usize → U64 → Result (Radix L L)) : BitScan (storage pull) := by
  intro w nz
  have nonzero : w.bv ≠ 0 := mt (UScalar.eq_equiv_bv_eq w 0#u64).mpr nz
  have hi := BitVec.lt_of_getLsbD (ctz_first w.bv nonzero).1
  refine ⟨_, rfl, ?_⟩
  change (BitVec.ofNat 32 w.bv.ctz.toNat).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end FelProof.Live.Lists
