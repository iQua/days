import Proof.Endpoints.StructuralGrid
import Proof.Endpoints.StructuralShift

namespace EndpointProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.topos.build RustEndpoints.topos.build.grid
open GridSpec EndpointSpec

private def shifted (layout : List Entry) (s w : Nat) (across : Bool) (p : Pair) : Prop :=
  ∃ i j, (layout.map Prod.snd)[i]? = some p.1 ∧
    (layout.map Prod.snd)[j]? = some p.2 ∧ Shift (shiftPolicy across) s w i j

private theorem lookup (grid : Slice HostAttachment) (i : Usize) (hi : i.val < grid.length) :
    ((attachments grid.val).map Prod.snd)[i.val]? = some grid.val[i.val].host_id.val := by
  simp only [attachments, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]

private theorem emit (grid : Slice HostAttachment) (positions : Slice Usize)
    (width : Usize) (across : Bool) (k : Usize) (out : Vec (Usize × Usize)) {s : Nat}
    (rect : Rectangle (attachments grid.val) s width.val)
    (rule : if across then s % 2 = 0 else 2 ≤ width.val)
    (indices : (names positions.val).Perm (List.range grid.length))
    (enough : k.val ≤ grid.length) (upto : out.length ≤ k.val)
    (sources : (members out).map Prod.fst =
      ((names positions.val).map (hostAt (attachments grid.val))).take out.length)
    (built : ∀ p ∈ members out, shifted (attachments grid.val) s width.val across p) :
    ∃ final, prefix_loop grid positions width across k out = ok final ∧
      (members final).length = k.val ∧
      (members final).map Prod.fst =
        ((names positions.val).map (hostAt (attachments grid.val))).take k.val ∧
      ∀ p ∈ members final, shifted (attachments grid.val) s width.val across p := by
  rw [prefix_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val]
  by_cases h : out.length < k.val
  · have plen : positions.length = grid.length := by
      simpa only [names, List.length_map, List.length_range] using indices.length_eq
    have loc : out.len.val < positions.length := by rw [Vec.len_val]; omega
    let i := positions.val[out.len.val]
    have hi : i.val < grid.length :=
      List.mem_range.mp (indices.mem_iff.mp (List.mem_map.mpr ⟨i, List.getElem_mem loc, rfl⟩))
    obtain ⟨j, partner_run, hj, shift⟩ := grid_partner i grid.len width rect (grid_length grid) hi rule
    let pair := (grid.val[i.val].host_id, grid.val[j.val].host_id)
    obtain ⟨next, push, content⟩ := Protocols.success (Vec.push_spec out pair
      (Nat.lt_of_lt_of_le h (by scalar_tac)))
    have len : next.length = out.length + 1 := by simp [content]
    have extended : (members next).map Prod.fst =
        ((names positions.val).map (hostAt (attachments grid.val))).take next.length := by
      have bound : out.length < ((names positions.val).map (hostAt (attachments grid.val))).length := by
        simp only [List.length_map, names]
        exact loc
      rw [len, List.take_succ_eq_append_getElem bound, ← sources]
      have key : hostAt (attachments grid.val) i.val = pair.1.val := by
        rw [hostAt, lookup grid i hi]
        rfl
      simp only [members, content, List.map_append, List.map_singleton, List.getElem_map, names]
      rw [show positions.val[out.length] = i from rfl, key]
    have shifted_next : ∀ p ∈ members next, shifted (attachments grid.val) s width.val across p := by
      intro p hp
      simp only [members, content, List.map_append, List.map_singleton, List.mem_append,
        List.mem_singleton] at hp
      rcases hp with old | rfl
      · exact built _ old
      · exact ⟨i.val, j.val, lookup grid i hi, lookup grid j hj, shift⟩
    obtain ⟨final, run, done⟩ := emit grid positions width across k next rect rule indices enough
      (by omega) extended shifted_next
    refine ⟨final, ?_, done⟩
    simp only [h, ↓reduceIte, read_slice _ _ loc, bind_ok]
    change (do
      let dst ← partner i grid.len width across
      let a ← grid.index_usize i
      let b ← grid.index_usize dst
      let more ← out.push (a.host_id, b.host_id)
      prefix_loop grid positions width across k more) = ok final
    simp only [partner_run, bind_ok, read_slice _ _ hi, read_slice _ _ hj, push, run, pair]
  · have eq : out.length = k.val := by omega
    exact ⟨out, by simp [h], by simpa only [members, List.length_map] using eq, eq ▸ sources, built⟩
termination_by k.val - out.length
decreasing_by omega

private theorem positions_cover (layout : List Entry) :
    (List.range layout.length).map (hostAt layout) = layout.map Prod.snd := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, hostAt, List.getElem?_eq_getElem hj]
  rfl

private theorem located {layout : List Entry} {i x : Nat}
    (atIndex : (layout.map Prod.snd)[i]? = some x) : i < layout.length := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atIndex
  simpa using lt

private theorem same_index {layout : List Entry} {i j x : Nat}
    (unique : (layout.map Prod.snd).Nodup)
    (left : (layout.map Prod.snd)[i]? = some x) (right : (layout.map Prod.snd)[j]? = some x) :
    i = j := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp left
  exact (List.Nodup.getElem?_inj lt unique).mp (left.trans right.symm)

theorem grid_prefix {α : Type} {sort : GridSort α} {order : α}
    (valid : GridOrder sort order)
    (grid : Slice HostAttachment) (width k : Usize) (across : Bool)
    {entries : List Entry} {s : Nat}
    (unique : (entries.map Prod.snd).Nodup)
    (ranked : Ranked entries (attachments grid.val))
    (rect : Rectangle (attachments grid.val) s width.val)
    (enough : k.val ≤ grid.length) (rule : if across then s % 2 = 0 else 2 ≤ width.val) :
    ∃ positions out, sort.by_host order grid = ok positions ∧
      RustEndpoints.topos.build.grid.prefix grid positions.deref width across k = ok out ∧
      Structural entries (shiftPolicy across) k.val (members out) := by
  have perm := ranked.1.map Prod.snd
  have ids := unique.perm perm.symm
  obtain ⟨positions, sorted, indices, ordered⟩ := valid.hosts grid ids
  have val : positions.deref.val = positions.val := by simp [Vec.deref]
  rw [← val] at indices ordered
  obtain ⟨out, run, len, prefix_eq, pattern⟩ := emit grid positions.deref width across k
    (Vec.with_capacity _ k) rect rule indices enough (Nat.zero_le _) rfl (fun _ h => False.elim (List.not_mem_nil h))
  have all := indices.map (hostAt (attachments grid.val))
  rw [← grid_length grid, positions_cover] at all
  have sources : ((members out).map Prod.fst).Nodup := by
    rw [prefix_eq]
    exact (ids.perm all.symm).sublist (List.take_sublist _ _)
  have fits : GridSpec.refusal (shiftPolicy across) k.val s width.val = none := by
    have size := rect.size
    rw [grid_length] at size
    have small : ¬k.val > s * width.val := by omega
    cases across
    · change 2 ≤ width.val at rule
      simp [GridSpec.refusal, shiftPolicy, small, Nat.not_lt.mpr rule]
    · change s % 2 = 0 at rule
      simp [GridSpec.refusal, shiftPolicy, small, rule]
  refine ⟨positions, out, sorted, run, ⟨len, ?_⟩, sources, ?_,
    ⟨_, all.trans perm, ordered, prefix_eq⟩, ⟨_, s, _, ranked, rect, fits, pattern⟩⟩
  · intro p hp
    obtain ⟨i, j, src, dst, step⟩ := pattern p hp
    refine ⟨perm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i, src⟩),
      perm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨j, dst⟩), ?_⟩
    intro eq
    rw [eq] at src
    exact shift_moves rect rule step (same_index ids src dst)
  · have distinct : (members out).Pairwise (fun p q => p.1 ≠ q.1) :=
      List.pairwise_map.mp sources
    apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro p q hp hq diff eq
    obtain ⟨i, j, src, dst, step⟩ := pattern p hp
    obtain ⟨i', j', src', dst', step'⟩ := pattern q hq
    change p.2 = q.2 at eq
    rw [eq] at dst
    obtain rfl := same_index ids dst dst'
    obtain rfl := shift_injective rect (located src) (located src') step step'
    exact diff (Option.some.inj (src.symm.trans src'))

end EndpointProof
