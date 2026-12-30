import Proof.Rendezvous.Plan

/-! `plan` finds the connections of the specification and cuts their messages. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec

/-- The connection of a message in Rust. -/
def wireOf (m : RMessage) : Connection := lineOf (m.channel, m.source, m.target)

def newLine (m : RMessage) : RLine := ⟨m.source, m.target, alloc.vec.Vec.new RChunk⟩

theorem idxOf_new {L : List Connection} {q : Connection} (h : q ∉ L) :
    (L ++ [q]).idxOf q = L.length := by
  rw [List.idxOf_append_of_notMem h]; simp

theorem connect_refines {N : Type} (NI : scenario.compile.rendezvous.Numbers N)
    (read : N → U32 × U32 × U32 → Option U32) (ht : Table NI read) (n : N) (L : List Connection)
    (hn : Numbered read n L) (lines : alloc.vec.Vec RLine) (len : lines.val.length = L.length)
    (room : L.length < 4294967295) (m : RMessage) :
    ∃ k lines' n', scenario.compile.rendezvous.connect NI lines n m = ok (k, lines', n') ∧
      let L' := if wireOf m ∈ L then L else L ++ [wireOf m]
      k.val = L'.idxOf (wireOf m) ∧ Numbered read n' L' ∧
      lines'.val = if wireOf m ∈ L then lines.val else lines.val ++ [newLine m] := by
  have found := hn (m.channel, m.source, m.target)
  by_cases old : wireOf m ∈ L
  · have old' : lineOf (m.channel, m.source, m.target) ∈ L := old
    simp only [old', ↓reduceIte, Option.map_eq_some_iff] at found
    obtain ⟨k, hk, kv⟩ := found
    refine ⟨k, lines, n, ?_, ?_⟩
    · simp only [scenario.compile.rendezvous.connect, ht.get, bind_ok, hk]
    · simp only [old, ↓reduceIte]
      exact ⟨kv, hn, trivial⟩
  · have old' : lineOf (m.channel, m.source, m.target) ∉ L := old
    simp only [old', ↓reduceIte, Option.map_eq_none_iff] at found
    have big : 4294967295 ≤ Usize.max := by scalar_tac
    let k := UScalar.cast .U32 (alloc.vec.Vec.len lines)
    have kv : k.val = L.length := by
      show (UScalar.cast .U32 (alloc.vec.Vec.len lines)).val = _
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len_val]
      show lines.val.length % _ = _
      rw [len]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨n', hput, rd⟩ := ht.put n (m.channel, m.source, m.target) k
    obtain ⟨v, hv, vv⟩ := success (alloc.vec.Vec.push_spec lines (newLine m) (by omega))
    refine ⟨k, v, n', ?_, ?_⟩
    · simp only [k] at hput
      simp only [newLine] at hv
      simp only [scenario.compile.rendezvous.connect, ht.get, bind_ok, found, lift, hput, hv, k]
    · simp only [old, ↓reduceIte]
      refine ⟨by rw [idxOf_new old, kv], ?_, vv⟩
      intro q
      rw [rd q]
      by_cases e : q = (m.channel, m.source, m.target)
      · subst e
        simp only [↓reduceIte, Option.map_some, kv]
        rw [ite_eq_left (List.mem_append_right _ (by simp [wireOf]))]
        exact congrArg some (idxOf_new old).symm
      · have ne : lineOf q ≠ wireOf m := fun h => e (lineOf_inj h)
        simp only [e, ↓reduceIte, hn q]
        by_cases inside : lineOf q ∈ L
        · simp [inside, List.idxOf_append_of_mem inside]
        · simp [inside, ne]

theorem lines_length_le (D : Exchange) : ∀ i ≤ D.stages.length, (D.take i).lines.length ≤ i
  | 0, _ => by simp [Exchange.take, Exchange.lines, connections]
  | i + 1, h => by
    have := lines_length_le D i (by omega)
    rw [lines_snoc D i (by omega)]
    split
    · simp only [List.length_append, List.length_singleton]; omega
    · omega

theorem line_prefix (D : Exchange) (i k : Nat) (h : k < (D.take i).lines.length) :
    (D.take i).line k = D.line k := by
  obtain ⟨r, hr⟩ := lines_prefix D i
  simp only [Exchange.line, List.getD_eq_getElem?_getD, ← hr, List.getElem?_append_left h]

theorem line_get (D : Exchange) (k : Nat) (h : k < D.lines.length) : D.line k = D.lines[k] := by
  simp [Exchange.line, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem idxOf_line (D : Exchange) (k : Nat) (h : k < D.lines.length) :
    D.lines.idxOf (D.line k) = k := by
  rw [line_get D k h]; exact (lines_nodup D).idxOf_getElem k h

/-- The next message, if it is routed: every line before its chunks are added. -/
theorem lined_open (c : Config) (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = true) (m : RMessage)
    (wire : wireOf m = connectionOf D.stages[i]) (old : List RLine) (hl : Lined c (D.take i) old)
    (k : Nat) (hk : k = (D.take (i + 1)).lines.idxOf (wireOf m)) (lines : List RLine)
    (hlines : lines = if wireOf m ∈ (D.take i).lines then old else old ++ [newLine m]) :
    lines.length = (D.take (i + 1)).lines.length ∧ (D.take (i + 1)).line k = wireOf m ∧
    ∀ (j : Nat) (hj : j < lines.length),
      lines[j].source.val = ((D.take (i + 1)).line j).source ∧
      lines[j].target.val = ((D.take (i + 1)).line j).target ∧
      lines[j].chunks.val.map pairOf = cuts c ((D.take i).pieces ((D.take (i + 1)).line j)) := by
  have snoc : (D.take (i + 1)).lines =
      if wireOf m ∈ (D.take i).lines then (D.take i).lines else (D.take i).lines ++ [wireOf m] := by
    rw [lines_snoc D i h, r, wire]
    by_cases mem : connectionOf D.stages[i] ∈ (D.take i).lines <;> simp [mem]
  have count : lines.length = (D.take (i + 1)).lines.length := by
    rw [snoc, hlines]; split <;> simp [hl.count]
  have mem : wireOf m ∈ (D.take (i + 1)).lines := by rw [snoc]; split <;> simp_all
  have at_k : (D.take (i + 1)).line k = wireOf m := by rw [hk]; exact line_of_mem _ _ mem
  have early : ∀ j, j < old.length → (D.take (i + 1)).line j = (D.take i).line j := by
    intro j hj
    rw [hl.count] at hj
    simp only [Exchange.line, List.getD_eq_getElem?_getD]
    rw [snoc]
    split
    · rfl
    · rw [List.getElem?_append_left hj]
  refine ⟨count, at_k, ?_⟩
  intro j hj
  by_cases prior : j < old.length
  · have same : lines[j] = old[j] := by
      subst hlines
      split
      · rfl
      · exact List.getElem_append_left prior
    rw [same, early j prior]
    exact hl.line j prior
  · have new : wireOf m ∉ (D.take i).lines := by
      intro z; rw [hlines, ite_eq_left z] at hj; exact prior hj
    have ej : j = old.length := by
      rw [hlines, ite_eq_right new] at hj
      simp only [List.length_append, List.length_singleton] at hj
      omega
    have same : lines[j] = newLine m := by
      subst hlines
      simp [new, ej]
    have lj : (D.take (i + 1)).line j = wireOf m := by
      simp only [Exchange.line, List.getD_eq_getElem?_getD, snoc, ite_eq_right new]
      rw [ej, hl.count]
      simp
    have none : (D.take i).pieces (wireOf m) = [] := by
      rw [wire] at new ⊢
      simp only [Exchange.pieces, Exchange.members, List.map_eq_nil_iff, List.filter_eq_nil_iff,
        decide_eq_true_eq]
      intro s hs e
      apply new
      have hs' : s.1 ∈ (D.take i).stages := by
        have := List.mem_map_of_mem (f := Prod.fst) hs
        rwa [List.zipIdx_map_fst] at this
      simp only [Exchange.lines, connections, List.mem_eraseDups, List.mem_map, List.mem_filter]
      refine ⟨s.1, ⟨hs', ?_⟩, e⟩
      have ends : s.1.pos.rank = D.stages[i].pos.rank ∧ s.1.target = D.stages[i].target := by
        simp only [connectionOf, Connection.mk.injEq] at e; exact e.2
      show D.crosses _ _ = true
      rw [ends.1, ends.2, r]
    rw [same, lj, none]
    exact ⟨rfl, rfl, by simp [newLine, cuts]⟩

/-- The next message, if it is routed: its chunks go to the end of its connection. -/
theorem lined_step (c : Config) (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = true) (m : RMessage)
    (wire : wireOf m = connectionOf D.stages[i]) (old : List RLine) (hl : Lined c (D.take i) old)
    (k : Nat) (hk : k = (D.take (i + 1)).lines.idxOf (wireOf m)) (lines : List RLine)
    (hlines : lines = if wireOf m ∈ (D.take i).lines then old else old ++ [newLine m])
    (lt : k < lines.length) (chunks : alloc.vec.Vec RChunk)
    (hc : chunks.val.map pairOf = lines[k].chunks.val.map pairOf ++
      cuts c [(i, D.stages[i].bytes)]) :
    Lined c (D.take (i + 1)) (lines.set k { lines[k] with chunks := chunks }) ∧
    chunks.val.map pairOf = cuts c ((D.take (i + 1)).pieces (wireOf m)) := by
  obtain ⟨count, at_k, all⟩ := lined_open c D i h r m wire old hl k hk lines hlines
  have grown : chunks.val.map pairOf = cuts c ((D.take (i + 1)).pieces (wireOf m)) := by
    rw [hc, (all k lt).2.2, at_k, pieces_snoc D i h, wire]
    simp [cuts_append]
  refine ⟨⟨by simp [count], ?_⟩, grown⟩
  intro j hj
  simp only [List.length_set] at hj
  by_cases e : k = j
  · subst e
    simp only [List.getElem_set_self]
    exact ⟨(all k lt).1, (all k lt).2.1, by rw [at_k]; exact grown⟩
  · simp only [List.getElem_set_ne e]
    refine ⟨(all j hj).1, (all j hj).2.1, ?_⟩
    rw [(all j hj).2.2, pieces_snoc D i h, ← wire]
    have ne : wireOf m ≠ (D.take (i + 1)).line j := by
      intro z
      apply e
      rw [hk, z]
      exact idxOf_line _ j (count ▸ hj)
    simp [ne]

theorem lined_skip (c : Config) (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = false) (lines : List RLine)
    (hl : Lined c (D.take i) lines) : Lined c (D.take (i + 1)) lines := by
  have snoc : (D.take (i + 1)).lines = (D.take i).lines := by rw [lines_snoc D i h, r]; simp
  have line : ∀ k, (D.take (i + 1)).line k = (D.take i).line k := by
    intro k; simp only [Exchange.line, snoc]
  refine ⟨by rw [snoc]; exact hl.count, fun k hk => ?_⟩
  have ne : connectionOf D.stages[i] ≠ (D.take i).line k := by
    intro e
    have mem : (D.take i).line k ∈ (D.take i).lines := by
      have := hl.count ▸ hk
      rw [line_get _ _ this]; exact List.getElem_mem _
    rw [← e] at mem
    simp only [Exchange.lines, connections, List.mem_eraseDups, List.mem_map, List.mem_filter] at mem
    obtain ⟨s, ⟨-, rs⟩, es⟩ := mem
    simp only [connectionOf, Connection.mk.injEq] at es
    rw [es.2.1, es.2.2] at rs
    exact absurd (rs.symm.trans r) (by simp)
  rw [line, pieces_snoc D i h, ite_eq_right ne, List.append_nil]
  exact hl.line k hk

end RendezvousProof
