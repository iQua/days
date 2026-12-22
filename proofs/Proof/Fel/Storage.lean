import Proof.Fel.CacheSteps
import Proof.Fel.Boundary
import Proof.Fel.Observations

/-! # Container observations at the Rust queue boundary

Heap and map are read in removal order. The mark is arbitrary external
metadata. The vector representation, bit word and array of minima are
from the extraction itself. No operation on buckets is assumed here.
-/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

abbrev Raw := event.Event
abbrev Mark := Raw → Bool
abbrev Small := fel.FutureEvents
abbrev Radix := fel.RadixFutureEvents
abbrev Queue := fel.ScalarFutureEvents

def project (m : Mark) (a : Raw) : Event := wire a (m a)

@[simp] theorem project_key (m : Mark) (a : Raw) : (project m a).key = key a.key := rfl
@[simp] theorem project_kind (m : Mark) (a : Raw) : (project m a).kind = kind a.kind := rfl

theorem fits (m : Mark) (a : Raw) : (project m a).key.timeNs < 2^64 := a.key.time_ns.bv.isLt

def keys (xs : List Raw) := xs.map (fun a => key a.key)

@[simp] theorem project_keys (m : Mark) (xs : List Raw) :
    (xs.map (project m)).map Event.key = keys xs := by
  simp [keys, Function.comp_def]

/-- Express ordered insertion on raw records. Only used at a fresh key. -/
def place (a : Raw) : List Raw → List Raw
  | [] => [a]
  | b :: xs => if key a.key ≤ key b.key then a :: b :: xs else b :: place a xs

theorem place_project (m : Mark) (a : Raw) (xs : List Raw) :
    (place a xs).map (project m) = insertEvent (project m a) (xs.map (project m)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases le : key a.key ≤ key b.key <;> simp [place, insertEvent, le, ih]

/-- A heap preserves every occurrence, including ties. Its sequence of
    removals agrees with ordered insertion up to tie order. -/
structure Pushed (a : Raw) (before after : List Raw) : Prop where
  perm : after.Perm (place a before)
  order : ∀ m, Ordered ((place a before).map (project m)) → Ordered (after.map (project m))
  unique : (keys (a :: before)).Nodup → after = place a before

/-- A BinaryHeap under the reversed Pending order, and an ordered timer map.
    No stable ordering of equal heap entries is required. A failing timer
    insertion may change the map since the failed run is abandoned. -/
structure Store (H M : Type) where
  heap : fel.PendingHeap H
  map : fel.TimerMap M
  hs : H → List Raw
  ts : M → List Raw
  size : ∀ h, (hs h).length ≤ Usize.max → ∃ n, heap.len h = ok n ∧ n.val = (hs h).length
  drain : ∀ h, (hs h).length ≤ Usize.max → ∃ v, heap.into_vec h = ok v ∧ v.val.Perm (hs h)
  push : ∀ h a, (hs h).length < Usize.max →
    ∃ h', heap.push h a = ok h' ∧ Pushed a (hs h) (hs h')
  add : ∀ t (a : Raw), key a.key ∉ keys (ts t) →
    ∃ t', map.insert t a.key a = ok (none, t') ∧ ts t' = place a (ts t)
  replace : ∀ t (a : Raw), key a.key ∈ keys (ts t) →
    ∃ old t', map.insert t a.key a = ok (some old, t')
  firstHeap : ∀ h, heap.first_key h = ok ((hs h).head?.map event.Event.key)
  firstMap : ∀ t, map.first_key t = ok ((ts t).head?.map event.Event.key)
  pop : ∀ h, ∃ h', heap.pop h = ok ((hs h).head?, h') ∧ hs h' = (hs h).tail
  take : ∀ t, ∃ t', map.take_first t = ok ((ts t).head?, t') ∧ ts t' = (ts t).tail
  room : ∀ n, ∃ h, heap.with_capacity n = ok h ∧ hs h = []
  fresh : ∃ t, map.new = ok t ∧ ts t = []
  collect : ∀ h, (hs h).length ≤ Usize.max → ∃ v, heap.into_events h = ok v ∧ v.val.Perm (hs h)
  detach : ∀ h, (hs h).length ≤ Usize.max →
    ∃ v h', heap.take_vec h = ok (v, h') ∧ v.val.Perm (hs h)
  heapify : ∀ v : alloc.vec.Vec Raw, ∃ h, heap.from_vec v = ok h ∧ (hs h).Perm v.val ∧
    ∀ m, Ordered ((hs h).map (project m))
  count : ∀ t, (ts t).length ≤ Usize.max → ∃ n, map.len t = ok n ∧ n.val = (ts t).length
  flush : ∀ t (v : alloc.vec.Vec Raw), v.val.length + (ts t).length ≤ Usize.max →
    ∃ w, map.append_to t v = ok w ∧ w.val.Perm (v.val ++ ts t)

variable {H M : Type}

def Store.small (c : Store H M) (m : Mark) (s : Small H M) : Layout :=
  { heap := (c.hs s.heap).map (project m), timers := (c.ts s.timers).map (project m) }

def Store.radix (c : Store H M) (m : Mark) (r : Radix H M) (xs : Entries) : Layout :=
  { floor := some r.last_time_ns.val, heap := (c.hs r.current).map (project m),
    timers := (c.ts r.timers).map (project m), later := xs }

/-- As in Cached, the minimum function is total. Out-of-range bins are empty. -/
def cache (r : Radix H M) : Cache :=
  ⟨r.non_empty.bv, fun i => ((r.bucket_min.val[i]?).map (fun t => t.val)).getD (2^64 - 1)⟩

structure Placed (m : Mark) (r : Radix H M) (xs : Entries) : Prop where
  bins : ∀ i (h : i < r.buckets.val.length),
    ((r.buckets.val[i]'h).val.map (project m)).Perm (bin xs i)
  cached : Cached (cache r) xs

/-- The index bound follows from occupancy, including for bins whose
    actual minimum equals the empty sentinel. -/
theorem Placed.bound {m : Mark} {r : Radix H M} {xs : Entries}
    (p : Placed m r xs) {x : Nat × Event} (mem : x ∈ xs) : x.1 < 64 := by
  have yes := (p.cached.present x.1).mpr (List.mem_map_of_mem mem)
  exact BitVec.lt_of_getLsbD yes

def Store.view (c : Store H M) (m : Mark) : Queue H M → Layout → Prop
  | .Small s, q => q = c.small m s
  | .Radix r, q => ∃ xs, Placed m r xs ∧ q = c.radix m r xs

def Store.models (c : Store H M) (m : Mark) (s : Queue H M) (p : List Event) : Prop :=
  ∃ q, c.view m s q ∧ Rep q p

theorem timeout (a : Raw) :
    event.EventKind.Insts.CoreCmpPartialEqEventKind.eq a.kind .RetransmissionTimeout =
      ok (decide (kind a.kind = .retransmissionTimeout)) := by
  cases a.kind <;> rfl

theorem non_timeout (a : Raw) :
    core.cmp.PartialEq.ne.trait_default event.EventKind.Insts.CoreCmpPartialEqEventKind
      a.kind .RetransmissionTimeout = ok (decide (kind a.kind ≠ .retransmissionTimeout)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, timeout, ne_eq]

end FelProof.Live
