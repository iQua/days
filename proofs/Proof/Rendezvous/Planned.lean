import Proof.Rendezvous.Connect

/-! `plan` returns the connections of the specification with their chunks, and each message's place
in them. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec

theorem wire_of {D : Exchange} {ms : List RMessage} (hm : Describes D ms) (i : Nat)
    (h : i < ms.length) (h' : i < D.stages.length) :
    wireOf ms[i] = connectionOf D.stages[i] := by
  obtain ⟨a, b, t, -⟩ := hm.message i h h'
  simp only [wireOf, lineOf, connectionOf, a, b, t]

theorem cast_index (i : Usize) (h : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt h

theorem cast_number (k : U32) : (UScalar.cast .Usize k).val = k.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have a := k.hBounds
  have b : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by omega)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  simp only [UScalarTy.U32_numBits_eq] at a
  omega

theorem plan_loop_refines {N : Type} (NI : scenario.compile.rendezvous.Numbers N)
    (read : N → U32 × U32 × U32 → Option U32) (ht : Table NI read) (c : RConfig) (D : Exchange)
    (pos : 0 < c.chunk_bytes.val) (ms : Slice RMessage) (hm : Describes D ms.val)
    (few : ms.val.length < 2 ^ 32) (fits : flowCount (configOf c) D.crosses D.stages < 2 ^ 32)
    (n : N) (lines : alloc.vec.Vec RLine) (places : alloc.vec.Vec (Option RPlace)) (i : Usize)
    (hi : i.val ≤ ms.val.length) (hn : Numbered read n (D.take i.val).lines)
    (hl : Lined (configOf c) (D.take i.val) lines.val) (len : places.val.length = i.val)
    (hp : Placed (configOf c) D places.val) :
    ∃ n' lines' places', scenario.compile.rendezvous.plan_loop NI c ms n lines places i =
        ok (n', lines', places') ∧ Planned (configOf c) D ⟨lines', places'⟩ := by
  rw [scenario.compile.rendezvous.plan_loop.eq_def]
  by_cases lt : i.val < ms.val.length
  · have lt' : i < Slice.len ms := by scalar_tac
    have ld : i.val < D.stages.length := hm.length ▸ lt
    obtain ⟨m, hmsg, mv⟩ := success (Slice.index_usize_spec ms i lt)
    have wire : wireOf m = connectionOf D.stages[i.val] := mv ▸ wire_of hm i.val lt ld
    obtain ⟨-, -, -, bytes, route, -, -, -⟩ := hm.message i.val lt ld
    rw [← mv] at bytes route
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp at jv
    have dec : ms.val.length - j.val < ms.val.length - i.val := by omega
    have large : 4294967295 ≤ Usize.max := by scalar_tac
    have placed : ∀ (o : Option RPlace) (p : alloc.vec.Vec (Option RPlace)),
        p.val = places.val ++ [o] →
        o.map (fun p => (p.connection.val, p.end.val)) =
          (D.place i.val).map (fun p => (p.1, first (configOf c) (D.sizes p.1) (p.2 + 1))) →
        Placed (configOf c) D p.val := by
      intro o p ep eo q hq
      by_cases old : q < places.val.length
      · simp only [ep, List.getElem_append_left old]; exact hp q old
      · have : q = i.val := by
          rw [ep, List.length_append, List.length_singleton] at hq; omega
        subst this
        simpa only [ep, ← len, List.getElem_concat_length] using eo
    by_cases r : m.routed = true
    · have cross : D.crosses D.stages[i.val].pos.rank D.stages[i.val].target = true := by
        rw [← route, r]
      have short := lines_length_le D i.val (by omega)
      obtain ⟨k, lines1, n1, hc, kv, hn1, l1v⟩ := connect_refines NI read ht n _ hn lines hl.count
        (by omega) m
      have snoc : (D.take (i.val + 1)).lines = if wireOf m ∈ (D.take i.val).lines then
          (D.take i.val).lines else (D.take i.val).lines ++ [wireOf m] := by
        rw [lines_snoc D i.val ld, cross, wire]
        by_cases mem : connectionOf D.stages[i.val] ∈ (D.take i.val).lines <;> simp [mem]
      rw [← snoc] at kv hn1
      have mem : wireOf m ∈ (D.take (i.val + 1)).lines := by rw [snoc]; split <;> simp_all
      have count1 : lines1.val.length = (D.take (i.val + 1)).lines.length := by
        rw [snoc, l1v]; split <;> simp [hl.count]
      have klt : k.val < lines1.val.length := by
        rw [count1, kv]; exact List.idxOf_lt_length_iff.2 mem
      have cv := cast_number k
      obtain ⟨⟨line, back⟩, hmut, lv, eb⟩ := success (alloc.vec.Vec.index_mut_usize_spec lines1
        (UScalar.cast .Usize k) (by rw [cv]; exact klt))
      have lv' : line = lines1.val[k.val] := by rw [lv]; simp only [cv]
      have iv := cast_index i (by omega)
      -- the connection has room, because all its chunks are stages of the collective
      have whole := place_end (configOf c) D i.val ld cross
      have inside := total_le (configOf c) D (D.lines.idxOf (connectionOf D.stages[i.val]))
        (List.idxOf_lt_length_iff.2 (line_mem D i.val ld cross))
      have part := first_le_total (configOf c)
        (D.sizes (D.lines.idxOf (connectionOf D.stages[i.val])))
        (((D.take i.val).pieces (connectionOf D.stages[i.val])).length + 1)
      obtain ⟨-, at_k, all⟩ := lined_open (configOf c) D i.val ld cross m wire lines.val hl k.val kv
        lines1.val l1v
      have before : line.chunks.val.map pairOf =
          cuts (configOf c) ((D.take i.val).pieces (wireOf m)) := by
        rw [lv', (all k.val klt).2.2, at_k]
      have grow : (cuts (configOf c) ((D.take (i.val + 1)).pieces (wireOf m))).length =
          line.chunks.val.length + chunkCount (configOf c) m.bytes.val := by
        rw [wire, pieces_snoc D i.val ld, ← wire, cuts_append, List.length_append, ← before]
        simp [wire, cuts, chunks_length, bytes]
      rw [← wire, grow] at whole
      rw [← wire] at inside part
      obtain ⟨chunks, hcut, chunksv⟩ := cut_refines (configOf c) c.chunk_bytes rfl pos
        (UScalar.cast .U32 i) line.chunks m.bytes (by omega)
      rw [iv] at chunksv
      obtain ⟨lined, now⟩ := lined_step (configOf c) D i.val ld cross m wire lines.val hl k.val kv
        lines1.val l1v klt chunks (by rw [chunksv, lv']; simp [cuts, bytes])
      have size : chunks.val.length = line.chunks.val.length +
          chunkCount (configOf c) m.bytes.val := by
        have := congrArg List.length chunksv
        simpa [chunks_length] using this
      let last := UScalar.cast .U32 (alloc.vec.Vec.len chunks)
      have lastv : last.val = chunks.val.length := by
        show (UScalar.cast .U32 (alloc.vec.Vec.len chunks)).val = _
        rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len_val]
        exact Nat.mod_eq_of_lt (by show chunks.val.length < _; omega)
      obtain ⟨p1, hp1, p1v⟩ := success (alloc.vec.Vec.push_spec places
        (some ({ connection := k, «end» := last } : RPlace)) (by omega))
      have mark : Placed (configOf c) D p1.val := by
        apply placed _ p1 p1v
        have pre := lines_prefix D (i.val + 1)
        obtain ⟨rest, hrest⟩ := pre
        have same : D.lines.idxOf (wireOf m) = k.val := by
          rw [kv, ← hrest, List.idxOf_append_of_mem mem]
        rw [place_some D i.val ld cross]
        simp only [Option.map_some, ← wire, same, lastv, size]
        rw [same] at whole
        rw [whole]
      have backv : (back { line with chunks := chunks }).val =
          lines1.val.set k.val { lines1.val[k.val] with chunks := chunks } := by
        rw [eb, alloc.vec.Vec.set_val_eq, cv, lv']
      obtain ⟨n', l', p', run, plan⟩ := plan_loop_refines NI read ht c D pos ms hm few fits n1
        (back { line with chunks := chunks }) p1 j (by omega) (by rw [jv]; exact hn1)
        (by rw [jv, backv]; exact lined) (by rw [p1v, List.length_append, jv, len]; rfl) mark
      refine ⟨n', l', p', ?_, plan⟩
      simp only [last] at hp1
      simp only [lt', ↓reduceIte, hmsg, bind_ok, r, hc, lift, alloc.vec.Vec.index_mut_slice_index,
        uncurry_apply_pair, hmut, hcut, hp1, hj, run]
    · have r' : m.routed = false := by simpa using r
      have cross : D.crosses D.stages[i.val].pos.rank D.stages[i.val].target = false := by
        rw [← route, r']
      obtain ⟨p1, hp1, p1v⟩ := success (alloc.vec.Vec.push_spec places none (by omega))
      have snoc : (D.take (i.val + 1)).lines = (D.take i.val).lines := by
        rw [lines_snoc D i.val ld, cross]; simp
      obtain ⟨n', l', p', run, plan⟩ := plan_loop_refines NI read ht c D pos ms hm few fits n lines
        p1 j (by omega) (by rw [jv, snoc]; exact hn)
        (by rw [jv]; exact lined_skip (configOf c) D i.val ld cross lines.val hl)
        (by rw [p1v, List.length_append, jv, len]; rfl)
        (placed none p1 p1v (by rw [place_none D i.val ld cross]; rfl))
      refine ⟨n', l', p', ?_, plan⟩
      simp only [lt', ↓reduceIte, hmsg, bind_ok, r', Bool.false_eq_true, hp1,
        uncurry_apply_pair, hj, run]
  · have ge : ¬ i < Slice.len ms := by scalar_tac
    have all : i.val = D.stages.length := by rw [← hm.length]; omega
    refine ⟨n, lines, places, by simp only [ge, ↓reduceIte], ?_, by rw [len, all], hp⟩
    rw [all, Exchange.take_all] at hl
    exact hl
termination_by ms.val.length - i.val
decreasing_by all_goals exact dec

/-- `plan` on an empty table. -/
theorem plan_refines {N : Type} (NI : scenario.compile.rendezvous.Numbers N)
    (read : N → U32 × U32 × U32 → Option U32) (ht : Table NI read) (c : RConfig) (D : Exchange)
    (pos : 0 < c.chunk_bytes.val) (ms : Slice RMessage) (hm : Describes D ms.val)
    (few : ms.val.length < 2 ^ 32) (fits : flowCount (configOf c) D.crosses D.stages < 2 ^ 32)
    (n : N) (empty : ∀ k, read n k = none) :
    ∃ n' p, scenario.compile.rendezvous.plan NI c ms n = ok (p, n') ∧
      Planned (configOf c) D p := by
  have none : (D.take 0).lines = [] := by simp [Exchange.take, Exchange.lines, connections]
  obtain ⟨n', l, p, run, plan⟩ := plan_loop_refines NI read ht c D pos ms hm few fits n
    (alloc.vec.Vec.new RLine) (alloc.vec.Vec.with_capacity (Option RPlace) (Slice.len ms)) 0#usize
    (by simp) (by intro k; simp [none, empty]) ⟨by simp [none], fun k h => by simp at h⟩
    (by simp [alloc.vec.Vec.with_capacity]) (by intro i h; simp [alloc.vec.Vec.with_capacity] at h)
  refine ⟨n', ⟨l, p⟩, ?_, plan⟩
  simp only [scenario.compile.rendezvous.plan, run, bind_ok, uncurry_apply_pair]

end RendezvousProof
