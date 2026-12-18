import Proof.EcmpRoute.Index
import Proof.Words
import Batteries.Tactic.OpenPrivate

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.ids RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private materializeHops.pairs from LeanGuard.Days.EcmpEventLog

abbrev Route := alloc.vec.Vec U64
abbrev Windows := RustEcmpRoute.core.slice.iter.Windows U32
abbrev next := @RustEcmpRoute.core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next U32

abbrev windows (s : Slice U32) : Windows := ⟨s, 2#usize, by simp⟩

def two (x y : U32) : Slice U32 := Slice.from [x, y] (by simp; scalar_tac)

def widen (x : U32) : U64 := UScalar.cast .U64 (UScalar.cast .Usize x)

def switchIds (xs : List U32) := xs.map UScalar.val

def switchEdges (xs : List U32) : List Edge :=
  materializeHops.pairs ((switchIds xs).map Endpoint.switch)

def imageLinks (ids : StableIds) (edges : List Edge) : Option (List U64) :=
  edges.mapM (lookup ids.links)

def Encodes (run : Result Route) : Option (List U64) → Prop
  | none => run = fail .panic
  | some result => ∃ out, run = ok out ∧ out.val = result

theorem window_pair (s : Slice U32) (x y : U32) (xs : List U32) (h : s.val = x :: y :: xs) :
    ∃ tail : Slice U32, tail.val = y :: xs ∧
      next (windows s) = ok (some (two x y), windows tail) := by
  let tail := Slice.from s.val.tail (by
    rw [List.length_tail]
    exact Nat.le_trans (Nat.sub_le _ _) s.property)
  refine ⟨tail, by simp [tail, h], ?_⟩
  have fit : (2#usize).val ≤ s.val.length := by simp [h]
  simp only [next, RustEcmpRoute.core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
    windows]
  rw [ite_eq_left fit]
  congr 3
  apply Slice.ext
  simp [two, h]

theorem window_done (s : Slice U32) (h : s.val.length < 2) :
    next (windows s) = ok (none, windows s) := by
  have miss : ¬ (2#usize).val ≤ s.val.length := by simpa using Nat.not_le.mpr h
  simp only [next, RustEcmpRoute.core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
    windows]
  rw [ite_eq_right miss]

private theorem route_step (s tail : Slice U32) (ids : StableIds) (route : Route) (x y : U32)
    (step : next (windows s) = ok (some (two x y), windows tail)) :
    image_route_loop (windows s) ids route = (do
      let link ← ids.link ⟨.Switch (widen x), .Switch (widen y)⟩
      let out ← route.push link
      image_route_loop (windows tail) ids out) := by
  unfold next at step
  rw [image_route_loop.eq_1, step]
  simp [Slice.index_usize, two, (node_index x).1, (node_index y).1,
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.result.Result.expect,
    lift, widen]

private theorem no_windows (s : Slice U32) (ids : StableIds) (route : Route)
    (short : s.val.length < 2) :
    Encodes (image_route_loop (windows s) ids route)
      ((imageLinks ids (switchEdges s.val)).map (route.val ++ ·)) := by
  have empty : switchEdges s.val = [] := by
    cases h : s.val with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => simp [h] at short
  have done := window_done s short
  unfold next at done
  rw [image_route_loop.eq_1, done, empty]
  simp [imageLinks, Encodes]

theorem image_loop (s : Slice U32) (ids : StableIds) (route : Route)
    (room : route.val.length + (s.val.length - 1) ≤ Usize.max) :
    Encodes (image_route_loop (windows s) ids route)
      ((imageLinks ids (switchEdges s.val)).map (route.val ++ ·)) := by
  generalize path : s.val = xs
  induction xs generalizing s route with
  | nil =>
    rw [← path]
    exact no_windows s ids route (by simp [path])
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [← path]
      exact no_windows s ids route (by simp [path])
    | cons y ys =>
      obtain ⟨tail, remaining, step⟩ := window_pair s x y ys path
      have edges : switchEdges (x :: y :: ys) =
          (.switch x.val, .switch y.val) :: switchEdges (y :: ys) := by
        simp only [switchEdges, switchIds, List.map_cons, materializeHops.pairs]
      rw [route_step s tail ids route x y step, link_refines, edges]
      simp only [edge, endpoint, widen, (node_index x).2, (node_index y).2,
        imageLinks, List.mapM_cons]
      cases link : lookup ids.links (.switch x.val, .switch y.val) with
      | none => simp [Encodes]
      | some id =>
        simp only [bind_ok]
        rw [path] at room
        simp only [List.length_cons] at room
        obtain ⟨out, pushed, val⟩ := Protocols.success
          (alloc.vec.Vec.push_spec route id (by omega))
        rw [pushed, bind_ok]
        have capacity : out.val.length + (tail.val.length - 1) ≤ Usize.max := by
          rw [val, remaining]
          simp
          omega
        have rest := ih tail out capacity remaining
        unfold imageLinks at rest
        cases endPath : (switchEdges (y :: ys)).mapM (lookup ids.links) <;>
          simpa [endPath, val] using rest

end EcmpRouteProof
