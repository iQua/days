import Proof.Rendezvous.Lowering
import Proof.Words

/-! Facts about the definitions of `Lowering.lean`: the chunks of a connection as a list, and how
connections, messages and places grow with the messages of the collective. -/

namespace RendezvousSpec

open CollectiveSpec (Stage)

namespace Exchange

variable (D : Exchange)

/-- The messages of a connection as `cuts` reads them. -/
def pieces (l : Connection) : List (Nat × Nat) := (D.members l).map fun s => (s.2, s.1.bytes)

end Exchange

/-- The chunks of messages `(place, bytes)`: the message and the bytes of each. -/
def cuts (c : Config) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.flatMap fun m => (chunks c m.2).map (m.1, ·)


theorem chunks_length (c : Config) (b : Nat) : (chunks c b).length = chunkCount c b := by
  simp [chunks]

theorem first_cons (c : Config) (b : Nat) (l : List Nat) (m : Nat) :
    first c (b :: l) (m + 1) = chunkCount c b + first c l m := by simp [first]

theorem first_zero (c : Config) (l : List Nat) : first c l 0 = 0 := by simp [first]

theorem total_cons (c : Config) (b : Nat) (l : List Nat) :
    total c (b :: l) = chunkCount c b + total c l := by simp [total, first_cons]

theorem total_append (c : Config) (l r : List Nat) : total c (l ++ r) = total c l + total c r := by
  simp only [total, first, List.take_length, List.map_append, List.sum_append]

theorem first_append (c : Config) (l r : List Nat) (m : Nat) (h : m ≤ l.length) :
    first c (l ++ r) m = first c l m := by
  simp [first, List.take_append_of_le_length h]

theorem first_le_total (c : Config) (l : List Nat) (m : Nat) : first c l m ≤ total c l := by
  simp only [first, total, List.take_length]
  exact List.Sublist.sum_le_sum ((List.take_sublist m l).map _) (by simp)

theorem cuts_length (c : Config) (l : List (Nat × Nat)) :
    (cuts c l).length = total c (l.map (·.2)) := by
  induction l with
  | nil => simp [cuts, total, first]
  | cons a l ih =>
    simp only [cuts, List.flatMap_cons, List.length_append, List.length_map, chunks_length,
      List.map_cons, total_cons] at ih ⊢
    rw [ih]

theorem messageOf_low (c : Config) (b : Nat) (l : List Nat) (i : Nat) (h : i < chunkCount c b) :
    messageOf c (b :: l) i = 0 := by
  simp only [messageOf, List.length_cons, List.range_succ_eq_map, List.find?_cons]
  simp [first_cons, first_zero, h]

theorem messageOf_high (c : Config) (b : Nat) (l : List Nat) (i : Nat)
    (h : chunkCount c b ≤ i) (hi : i < total c (b :: l)) :
    messageOf c (b :: l) i = messageOf c l (i - chunkCount c b) + 1 := by
  rw [total_cons] at hi
  have ne : l.length ≠ 0 := by
    intro z
    have : l = [] := List.length_eq_zero_iff.1 z
    subst this
    simp [total, first] at hi
    omega
  simp only [messageOf, List.length_cons, List.range_succ_eq_map, List.find?_cons]
  have low : ¬ i < first c (b :: l) (0 + 1) := by simp [first_cons, first_zero]; omega
  simp only [low, decide_false, List.find?_map]
  have same : ((fun m => decide (i < first c (b :: l) (m + 1))) ∘ Nat.succ) =
      fun m => decide (i - chunkCount c b < first c l (m + 1)) := by
    funext m
    simp only [Function.comp, Nat.succ_eq_add_one, first_cons]
    exact decide_eq_decide.2 (by omega)
  rw [same]
  have found : ((List.range l.length).find? fun m =>
      decide (i - chunkCount c b < first c l (m + 1))).isSome := by
    rw [List.find?_isSome]
    refine ⟨l.length - 1, by simp; omega, ?_⟩
    have e : l.length - 1 + 1 = l.length := by omega
    simp only [decide_eq_true_eq, e]
    simp only [total] at hi
    omega
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 found
  simp [hx]

/-- Chunk `i` of a connection is `messageOf` and `sizeOf` of the specification. -/
theorem cuts_get (c : Config) : ∀ (l : List (Nat × Nat)) (i : Nat),
    i < total c (l.map (·.2)) → (cuts c l)[i]? =
      some ((l.map (·.1)).getD (messageOf c (l.map (·.2)) i) 0, sizeOf c (l.map (·.2)) i)
  | [], i, h => by simp [total, first] at h
  | a :: l, i, h => by
    have split : cuts c (a :: l) = (chunks c a.2).map (a.1, ·) ++ cuts c l := by simp [cuts]
    rw [split]
    by_cases low : i < chunkCount c a.2
    · rw [List.getElem?_append_left (by simpa [chunks_length] using low)]
      simp only [List.map_cons, sizeOf, messageOf_low c a.2 _ i low, first_zero]
      simp [chunks, List.getElem?_range low]
    · have ge : chunkCount c a.2 ≤ i := by omega
      rw [List.getElem?_append_right (by simpa [chunks_length] using ge)]
      have h' := h
      simp only [List.map_cons] at h ⊢
      rw [messageOf_high c a.2 _ i ge h]
      rw [total_cons] at h
      have ih := cuts_get c l (i - chunkCount c a.2) (by omega)
      simp only [List.length_map, chunks_length, ih, sizeOf, List.getD_cons_succ, first_cons,
        messageOf_high c a.2 _ i ge h']
      simp only [List.map_cons] at h'
      rw [Nat.sub_sub]

theorem cuts_append (c : Config) (l r : List (Nat × Nat)) :
    cuts c (l ++ r) = cuts c l ++ cuts c r := by simp [cuts]

/-! ## Growth with the messages -/

/-- The collective of the first `i` messages. -/
def Exchange.take (D : Exchange) (i : Nat) : Exchange := { D with stages := D.stages.take i }

theorem Exchange.take_all (D : Exchange) : D.take D.stages.length = D := by
  simp [Exchange.take]

theorem sizes_pieces (D : Exchange) (k : Nat) :
    D.sizes k = (D.pieces (D.line k)).map (·.2) := by
  have gen : ∀ (l : List Stage) (n : Nat) (q : Connection),
      (messages l q).map (·.bytes) =
        ((l.zipIdx n).filter fun s => decide (connectionOf s.1 = q)).map fun s => s.1.bytes := by
    intro l
    induction l with
    | nil => intro n q; simp [messages]
    | cons a l ih =>
      intro n q
      simp only [messages, List.zipIdx_cons, List.filter_cons] at ih ⊢
      split <;> simp [ih (n + 1) q]
  simp [Exchange.sizes, Exchange.pieces, Exchange.members, gen D.stages 0, Function.comp_def]

theorem global_pieces (D : Exchange) (k m : Nat) :
    D.global k m = ((D.pieces (D.line k)).map (·.1)).getD m 0 := by
  simp [Exchange.global, Exchange.pieces, Function.comp_def]

theorem members_snoc (l : List Stage) (s : Stage) (q : Connection) :
    ((l ++ [s]).zipIdx.filter fun x => decide (connectionOf x.1 = q)) =
      (l.zipIdx.filter fun x => decide (connectionOf x.1 = q)) ++
        if connectionOf s = q then [(s, l.length)] else [] := by
  rw [List.zipIdx_append, List.filter_append]
  congr 1
  simp only [List.zipIdx_singleton, List.filter_cons, List.filter_nil, decide_eq_true_eq, Nat.zero_add]

theorem take_snoc (D : Exchange) (i : Nat) (h : i < D.stages.length) :
    D.stages.take (i + 1) = D.stages.take i ++ [D.stages[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

theorem pieces_snoc (D : Exchange) (i : Nat) (h : i < D.stages.length) (q : Connection) :
    (D.take (i + 1)).pieces q = (D.take i).pieces q ++
      if connectionOf D.stages[i] = q then [(i, D.stages[i].bytes)] else [] := by
  simp only [Exchange.pieces, Exchange.members, Exchange.take, take_snoc D i h, members_snoc,
    List.map_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
  congr 1
  split <;> simp

theorem lines_snoc (D : Exchange) (i : Nat) (h : i < D.stages.length) :
    (D.take (i + 1)).lines =
      if D.crosses D.stages[i].pos.rank D.stages[i].target ∧
          connectionOf D.stages[i] ∉ (D.take i).lines
      then (D.take i).lines ++ [connectionOf D.stages[i]] else (D.take i).lines := by
  simp only [Exchange.lines, Exchange.take, connections, take_snoc D i h, List.filter_append,
    List.map_append, List.eraseDups_append, List.mem_eraseDups]
  have one : ∀ (l : List Connection) (q : Connection),
      ([q].removeAll l).eraseDups = if q ∈ l then [] else [q] := by
    intro l q
    by_cases m : q ∈ l <;> simp [List.removeAll, m, List.eraseDups_cons]
  by_cases r : D.crosses D.stages[i].pos.rank D.stages[i].target = true
  · simp only [r, List.filter_cons, List.filter_nil, ↓reduceIte, List.map_cons, List.map_nil, one,
      true_and]
    split <;> simp_all
  · simp [r, List.removeAll]

theorem lines_prefix (D : Exchange) (i : Nat) : (D.take i).lines <+: D.lines := by
  have e : D.stages = D.stages.take i ++ D.stages.drop i := (List.take_append_drop i _).symm
  simp only [Exchange.lines, Exchange.take, connections]
  conv => rhs; rw [e]
  rw [List.filter_append, List.map_append, List.eraseDups_append]
  exact List.prefix_append _ _

theorem nodup_eraseDups {α : Type} [DecidableEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, nodup_eraseDups n _ ?_⟩
    have := List.length_filter_le (fun b => !b == a) l
    simp only [List.length_cons] at h
    omega

theorem lines_nodup (D : Exchange) : D.lines.Nodup := nodup_eraseDups _ _ (Nat.le_refl _)

theorem line_mem (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = true) :
    connectionOf D.stages[i] ∈ D.lines := by
  simp only [Exchange.lines, connections, List.mem_eraseDups, List.mem_map, List.mem_filter]
  exact ⟨_, ⟨List.getElem_mem h, r⟩, rfl⟩

theorem line_of_mem (D : Exchange) (q : Connection) (h : q ∈ D.lines) :
    D.line (D.lines.idxOf q) = q := by
  have lt := List.idxOf_lt_length_iff.2 h
  simp [Exchange.line, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

theorem pieces_prefix (D : Exchange) (i : Nat) (q : Connection) :
    ∃ r, D.pieces q = (D.take i).pieces q ++ r := by
  have e : D.stages = D.stages.take i ++ D.stages.drop i := (List.take_append_drop i _).symm
  refine ⟨(((D.stages.drop i).zipIdx (0 + (D.stages.take i).length)).filter
      fun s => decide (connectionOf s.1 = q)).map fun s => (s.2, s.1.bytes), ?_⟩
  simp only [Exchange.pieces, Exchange.members, Exchange.take]
  conv => lhs; rw [e]
  rw [List.zipIdx_append, List.filter_append, List.map_append]

theorem pieces_length (D : Exchange) (i : Nat) (q : Connection) :
    ((D.take i).pieces q).length = (messages (D.stages.take i) q).length := by
  have gen : ∀ (l : List Stage) (n : Nat), (messages l q).length =
      ((l.zipIdx n).filter fun s => decide (connectionOf s.1 = q)).length := by
    intro l
    induction l with
    | nil => intro n; simp [messages]
    | cons a l ih =>
      intro n
      simp only [messages, List.zipIdx_cons, List.filter_cons] at ih ⊢
      split <;> simp [ih (n + 1)]
  simp [Exchange.pieces, Exchange.members, Exchange.take, gen _ 0]

theorem place_some (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = true) :
    D.place i = some (D.lines.idxOf (connectionOf D.stages[i]),
      ((D.take i).pieces (connectionOf D.stages[i])).length) := by
  simp [Exchange.place, List.getElem?_eq_getElem h, r, pieces_length]

theorem place_none (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = false) : D.place i = none := by
  simp [Exchange.place, List.getElem?_eq_getElem h, r]

/-- The chunks of a connection up to those of message `i`. -/
theorem place_end (c : Config) (D : Exchange) (i : Nat) (h : i < D.stages.length)
    (r : D.crosses D.stages[i].pos.rank D.stages[i].target = true) :
    first c (D.sizes (D.lines.idxOf (connectionOf D.stages[i])))
        (((D.take i).pieces (connectionOf D.stages[i])).length + 1) =
      (cuts c ((D.take (i + 1)).pieces (connectionOf D.stages[i]))).length := by
  rw [sizes_pieces, line_of_mem D _ (line_mem D i h r), cuts_length]
  obtain ⟨t, ht⟩ := pieces_prefix D (i + 1) (connectionOf D.stages[i])
  have len : ((D.take (i + 1)).pieces (connectionOf D.stages[i])).length =
      ((D.take i).pieces (connectionOf D.stages[i])).length + 1 := by
    rw [pieces_snoc D i h]; simp
  rw [ht, List.map_append, ← len, first_append _ _ _ _ (by simp)]
  conv => lhs; rw [← List.length_map (f := (·.2))]
  rfl

/-! ## The number of stages -/

theorem sum_single (g : Nat) (q : Connection) : ∀ (L : List Connection), L.Nodup → q ∈ L →
    (L.map fun k => if q = k then g else 0).sum = g
  | [], _, h => by simp at h
  | a :: L, nd, h => by
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.1 h with e | h
    · subst e
      have zero : (L.map fun k => if q = k then g else 0) = L.map fun _ => 0 :=
        List.map_congr_left fun k hk => ite_eq_right fun (e : q = k) => nd.1 (e ▸ hk)
      simp [zero]
    · have ne : q ≠ a := fun e => nd.1 (e ▸ h)
      simp [ne, sum_single g q L nd.2 h]

theorem sum_lines (c : Config) (L : List Connection) (nd : L.Nodup) : ∀ (S : List Stage),
    (∀ s ∈ S, connectionOf s ∈ L) →
    (L.map fun q => total c ((messages S q).map (·.bytes))).sum =
      (S.map fun s => chunkCount c s.bytes).sum
  | [], _ => by simp [messages, total, first]
  | s :: S, h => by
    have step : ∀ q, total c ((messages (s :: S) q).map (·.bytes)) =
        (if connectionOf s = q then chunkCount c s.bytes else 0) +
          total c ((messages S q).map (·.bytes)) := by
      intro q
      simp only [messages, List.filter_cons, decide_eq_true_eq]
      split <;> simp [total_cons]
    simp only [step, List.sum_map_add, List.map_cons, List.sum_cons]
    rw [sum_single _ _ L nd (h s (by simp)),
      sum_lines c L nd S fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem range_line (D : Exchange) :
    (List.range D.lines.length).map D.line = D.lines := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [Exchange.line, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem messages_routed (D : Exchange) (q : Connection) (h : q ∈ D.lines) :
    messages (D.stages.filter fun s => D.crosses s.pos.rank s.target) q = messages D.stages q := by
  simp only [Exchange.lines, connections, List.mem_eraseDups, List.mem_map, List.mem_filter] at h
  obtain ⟨s, ⟨-, r⟩, e⟩ := h
  simp only [messages, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases same : connectionOf x = q
  · have ex : x.pos.rank = s.pos.rank ∧ x.target = s.target := by
      have := same.trans e.symm
      simp only [connectionOf, Connection.mk.injEq] at this
      exact this.2
    simp [same, ex, r]
  · simp [same]

/-- The chunks of all connections. -/
theorem sum_total (c : Config) (D : Exchange) :
    ((List.range D.lines.length).map fun k => total c (D.sizes k)).sum =
      ((D.stages.filter fun s => D.crosses s.pos.rank s.target).map
        fun s => chunkCount c s.bytes).sum := by
  rw [← sum_lines c D.lines (lines_nodup D) _ (by
    intro s hs
    simp only [Exchange.lines, connections, List.mem_eraseDups]
    exact List.mem_map_of_mem hs)]
  conv => rhs; rw [← range_line D]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  have mem : D.line k ∈ D.lines := by rw [← range_line D]; exact List.mem_map_of_mem hk
  simp only [Function.comp, messages_routed D _ mem, Exchange.sizes]

theorem tasks_length (c : Config) (l : List Nat) :
    (tasks c l).length = (if c.consumeNs = 0 then 2 else 3) * total c l := by
  simp only [tasks]
  split <;> simp <;> omega

/-- There are as many stages as the specification counts. -/
theorem outs_length (c : Config) (D : Exchange) :
    (D.outs c).length = flowCount c D.crosses D.stages := by
  have filter_zip : ∀ (p : Stage → Bool) (l : List Stage) (n : Nat),
      ((l.zipIdx n).filter fun s => p s.1).length = (l.filter p).length := by
    intro p l
    induction l with
    | nil => intro n; simp
    | cons a l ih => intro n; simp only [List.zipIdx_cons, List.filter_cons]; split <;> simp [ih]
  simp only [Exchange.outs, Exchange.insides, flowCount, List.partition_eq_filter_filter,
    List.length_append, List.length_map, List.length_flatMap, tasks_length]
  rw [← sum_total c D, List.sum_map_mul_left]
  congr 1
  exact filter_zip (fun s => !D.crosses s.pos.rank s.target) D.stages 0

/-- A connection has fewer chunks than the collective has stages. -/
theorem total_le (c : Config) (D : Exchange) (k : Nat) (h : k < D.lines.length) :
    2 * total c (D.sizes k) ≤ flowCount c D.crosses D.stages := by
  have one : total c (D.sizes k) ≤
      ((List.range D.lines.length).map fun k => total c (D.sizes k)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.2 h))
  rw [sum_total] at one
  simp only [flowCount, List.partition_eq_filter_filter]
  split <;> omega

end RendezvousSpec
