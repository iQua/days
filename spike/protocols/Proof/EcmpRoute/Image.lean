import Proof.EcmpRoute.Windows

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.ids RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private materializeHops.pairs from LeanGuard.Days.EcmpEventLog

def pathEdges (src dst : U64) (xs : List U32) : List Edge :=
  materializeHops.pairs ([.host src.val] ++ (switchIds xs).map Endpoint.switch ++ [.host dst.val])

private theorem pair_count (xs : List Endpoint) :
    (materializeHops.pairs xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [materializeHops.pairs, List.length_cons, ih]
      simp

private theorem pair_last (dst : Endpoint) (x y : U32) (xs : List U32)
    (last : (x :: xs).getLast? = some y) :
    materializeHops.pairs (((switchIds (x :: xs)).map Endpoint.switch) ++ [dst]) =
      switchEdges (x :: xs) ++ [(.switch y.val, dst)] := by
  induction xs generalizing x with
  | nil =>
    simp at last
    subst y
    rfl
  | cons a rest ih =>
    rw [List.getLast?_cons_cons] at last
    have step := ih a last
    simp only [switchEdges, switchIds, List.map_cons, List.cons_append, materializeHops.pairs] at step ⊢
    exact congrArg (List.cons _) step

theorem path_edges (src dst : U64) (x y : U32) (xs : List U32)
    (last : (x :: xs).getLast? = some y) :
    pathEdges src dst (x :: xs) =
      (.host src.val, .switch x.val) :: switchEdges (x :: xs) ++ [(.switch y.val, .host dst.val)] := by
  simpa only [pathEdges, List.nil_append, List.cons_append, switchIds, List.map_cons,
    materializeHops.pairs, List.cons.injEq, true_and] using pair_last (.host dst.val) x y xs last

theorem path_length (src dst : U64) (xs : List U32) :
    (pathEdges src dst xs).length = xs.length + 1 := by
  simp [pathEdges, pair_count, switchIds]

theorem image_empty (src dst : U64) (s : Slice U32) (ids : StableIds) (empty : s.val = []) :
    image_route src dst s ids = fail .panic := by
  have bound : s.len.val + (1#usize).val ≤ Usize.max := by simp [empty]; scalar_tac
  obtain ⟨n, add, _⟩ := Protocols.success (Usize.add_spec bound)
  simp [image_route, add, RustEcmpRoute.core.slice.Slice.first, empty, core.option.Option.expect]

theorem image_overflow (src dst : U64) (s : Slice U32) (ids : StableIds)
    (full : s.val.length = Usize.max) :
    image_route src dst s ids = fail .integerOverflow := by
  have over : s.len + 1#usize = fail .integerOverflow := by
    change UScalar.tryMk .Usize (s.len.val + (1#usize).val) = _
    simp [UScalar.tryMk, UScalar.tryMkOpt, full, Usize.max, Usize.numBits]
  simp [image_route, over]

theorem map_length {α β : Type} (xs : List α) (f : α → Option β) (ys : List β)
    (run : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at run; subst ys; rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons, h] at run
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons, h, tail] at run
      | some rest =>
        simp [List.mapM_cons, h, tail] at run
        subst ys
        simp [ih rest tail]

private theorem start (src dst : U64) (s : Slice U32) (ids : StableIds)
    (x y : U32) (first : s.val.head? = some x) (last : s.val.getLast? = some y)
    (room : s.val.length < Usize.max) :
    image_route src dst s ids = (do
      let ingress ← ids.link ⟨.Host src, .Switch (widen x)⟩
      let initial ← (alloc.vec.Vec.new U64).push ingress
      let body ← image_route_loop (windows s) ids initial
      let egress ← ids.link ⟨.Switch (widen y), .Host dst⟩
      body.push egress) := by
  have bound : s.len.val + (1#usize).val ≤ Usize.max := by simpa using room
  obtain ⟨n, add, _⟩ := Protocols.success (Usize.add_spec bound)
  have win : RustEcmpRoute.core.slice.Slice.windows s 2#usize = ok (windows s) := by
    simp [RustEcmpRoute.core.slice.Slice.windows, windows]
  simp only [image_route, add, bind_ok, RustEcmpRoute.core.slice.Slice.first,
    RustEcmpRoute.core.slice.Slice.last, first, last, core.option.Option.expect, Result.ofOption,
    (node_index x).1, (node_index y).1, U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    lift, core.result.Result.expect, alloc.vec.Vec.with_capacity, win, widen]

/-- For any representable nonempty switch sequence, return exactly the
    directed link IDs along LeanGuard's consecutive endpoint pairs. A
    missing stable ID triggers the BTreeMap indexing panic. -/
theorem image_refines (src dst : U64) (s : Slice U32) (ids : StableIds)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max) :
    Encodes (image_route src dst s ids) (imageLinks ids (pathEdges src dst s.val)) := by
  obtain ⟨x, xs, path⟩ := List.exists_cons_of_ne_nil nonempty
  let y := (x :: xs).getLast (by simp)
  have last : (x :: xs).getLast? = some y := List.getLast?_eq_some_getLast (by simp)
  rw [start src dst s ids x y (by simp [path]) (by rw [path]; exact last) room,
    link_refines, link_refines, path, path_edges src dst x y xs last]
  simp only [edge, endpoint, widen, (node_index x).2, (node_index y).2, imageLinks,
    List.cons_append, List.mapM_cons, List.mapM_append, List.mapM_nil]
  cases ingress : lookup ids.links (.host src.val, .switch x.val) with
  | none => simp [Encodes]
  | some id =>
    have cap : (alloc.vec.Vec.new U64).val.length < Usize.max := by
      change 0 < Usize.max
      scalar_tac
    obtain ⟨initial, push, init⟩ := Protocols.success (alloc.vec.Vec.push_spec _ id cap)
    change initial.val = [id] at init
    simp only [bind_ok, push]
    have fit : initial.val.length + (s.val.length - 1) ≤ Usize.max := by
      rw [init, List.length_singleton]
      omega
    have body := image_loop s ids initial fit
    rw [path, imageLinks] at body
    cases middle : (switchEdges (x :: xs)).mapM (lookup ids.links) with
    | none =>
      simp [middle, Encodes] at body
      simp [body, Encodes]
    | some links =>
      simp only [middle, Option.map_some, Encodes] at body
      obtain ⟨route, run, val⟩ := body
      rw [run, bind_ok]
      cases egress : lookup ids.links (.switch y.val, .host dst.val) with
      | none => simp [Encodes]
      | some finalId =>
        have count := map_length _ _ _ middle
        have size : route.val.length < Usize.max := by
          rw [val, init, List.length_append, List.length_singleton, count, switchEdges, pair_count,
            List.length_map, switchIds, List.length_map, ← path]
          have pos : 0 < s.val.length := List.length_pos_iff.mpr nonempty
          omega
        obtain ⟨out, pushed, eq⟩ := Protocols.success (alloc.vec.Vec.push_spec _ finalId size)
        simp [pushed, Encodes, eq, val, init]

end EcmpRouteProof
