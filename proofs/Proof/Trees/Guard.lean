import LeanGuard.Days.Collective.Tree
import Proof.Trees.Laws
import Proof.Trees.Observe
import Batteries.Tactic.OpenPrivate

/-!
Check the tree decisions in the LeanGuard replay against the schedule spec.
LeanGuard builds child lists by prepending in rank order. This reverses the raw
wait list. The flow order sorts the siblings by cyclic step before emitting them.
-/

namespace TreeGuard
open LeanGuard.Days.Collective TreeSpec
open private LeanGuard.Days.Collective.Tree.binaryParent LeanGuard.Days.Collective.Tree.nodeParent
  from LeanGuard.Days.Collective.Tree

variable {p : Profile} {t : Tree.Layout} {k r : Nat}

/-- The trace decoder reads the byte total as a u64. -/
theorem fits_iff (p : Profile) :
    (Tree.fits p.ranks p.channels p.total = true ∧ p.total ≤ maxU64) ↔ p.fits = true := by
  simp only [Tree.fits, Profile.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  unfold maxU32 maxU64
  omega

/-- The checker holds exactly two base trees, reused across channel pairs. -/
structure Agrees (p : Profile) (t : Tree.Layout) : Prop where
  channels : t.channels = p.channels
  bases : t.pair.size = 2
  ranks : ∀ k < 2, t.pair[k]!.size = p.ranks
  branch : ∀ k r, r < p.ranks →
    t.atRank k r = ⟨parent p k r, (children p k r).reverse⟩

private theorem binary (n r : Nat) :
    LeanGuard.Days.Collective.Tree.binaryParent n r = binaryParent n r := by
  induction n, r using binaryParent.induct <;>
    rw [LeanGuard.Days.Collective.Tree.binaryParent.eq_def, binaryParent.eq_def] <;> simp_all

private theorem node (n k j : Nat) (hk : k < 2) :
    LeanGuard.Days.Collective.Tree.nodeParent n k j = nodeParent n k j := by
  have small : k % 2 = k := Nat.mod_eq_of_lt hk
  simp only [LeanGuard.Days.Collective.Tree.nodeParent, nodeParent, complement, unlabel,
    binary, small, beq_iff_eq]
  split <;> first | rfl | split <;> rfl

/-- Induction over an actual zero-based array loop without an early exit. -/
private theorem pass {α : Type} (n : Nat) (init : α) (step : Nat → α → Id (ForInStep α))
    (P : Nat → α → Prop) (initial : P 0 init)
    (next : ∀ i < n, ∀ s, P i s → ∃ s', step i s = pure (.yield s') ∧ P (i+1) s') :
    P n (forIn [0:n] init step : Id α) := by
  have loop (m i : Nat) (s : α) (len : i + m = n) (hs : P i s) :
      P n (forIn (List.range' i m) s step : Id α) := by
    induction m generalizing i s with
    | zero => rw [Nat.add_zero] at len; subst i; exact hs
    | succ m ih =>
      obtain ⟨v, hv, h⟩ := next i (by omega) s hs
      rw [List.range'_succ, List.forIn_cons, hv]
      exact ih (i+1) v (by omega) h
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using loop n 0 init (by omega) initial

private def heads (starts : Array Bool) :=
  (Array.range starts.size).filter fun r => starts[r]!

private def older (starts : Array Bool) (r : Nat) :=
  (List.range r).filter fun i => starts[i]!

private theorem index_head {starts : Array Bool}
    (hs : (heads starts).toList = p.heads) (hr : r < starts.size) (yes : starts[r]! = true) :
    p.heads.idxOf r = (older starts r).length := by
  have h : (heads starts).toList = older starts starts.size := by simp [heads, older]
  rw [← hs, h]
  have split : older starts starts.size =
      older starts r ++ r :: (((List.range (starts.size - (r+1))).map (r+1 + ·)).filter
        fun i => starts[i]!) := by
    have eq := List.range_add (n := r+1) (m := starts.size - (r+1))
    rw [show r + 1 + (starts.size - (r+1)) = starts.size by omega] at eq
    simp [older, eq, List.range_succ, yes]
  rw [split, List.idxOf_append, ite_eq_right (by simp [older]), List.idxOf_cons_self, Nat.zero_add]

private abbrev State := Array Tree.Branch × Nat

private def link (starts : Array Bool) (k r : Nat) (s : State) : Id (ForInStep State) :=
  let h := heads starts
  if starts[r]! then
    pure (.yield (s.1.push ⟨h[LeanGuard.Days.Collective.Tree.nodeParent h.size k s.2]!, []⟩,
      s.2 + 1))
  else pure (.yield (s.1.push ⟨r - 1, []⟩, s.2))

private def attach (r : Nat) (bs : Array Tree.Branch) : Id (ForInStep (Array Tree.Branch)) :=
  let u := bs[r]!.parent
  if r != u then pure (.yield (bs.modify u fun b => { b with children := r :: b.children }))
  else pure (.yield bs)

private def base (starts : Array Bool) (k : Nat) : Array Tree.Branch :=
  let s := (forIn [0:starts.size] (#[],0) (link starts k) : Id State)
  (forIn [0:starts.size] s.1 attach : Id (Array Tree.Branch))

private theorem built (starts : Array Bool) (c : Nat) :
    Tree.build starts c = ⟨c, #[base starts 0, base starts 1]⟩ := by
  unfold Tree.build
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private def row (p : Profile) (k n i : Nat) : Tree.Branch :=
  ⟨parent p k i, ((List.range n).filter fun j => j != i && parent p k j == i).reverse⟩

private def Rows (p : Profile) (k n len : Nat) (bs : Array Tree.Branch) : Prop :=
  bs.size = len ∧ ∀ i < len, bs[i]! = row p k n i

private theorem extend {bs : Array Tree.Branch} (s : Rows p k 0 r bs) :
    Rows p k 0 (r+1) (bs.push ⟨parent p k r, []⟩) := by
  refine ⟨by simp [s.1], fun i hi => ?_⟩
  rw [getElem!_pos _ _ (by simpa [s.1] using hi), Array.getElem_push]
  split
  · next h =>
    rw [← getElem!_pos, s.2 i (s.1 ▸ h)]
  · next h =>
    have := s.1
    rw [show i = r by omega]
    rfl

private theorem linked {starts : Array Bool} (hs : (heads starts).toList = p.heads)
    (hk : k < 2) :
    Rows p k 0 starts.size
      (forIn [0:starts.size] (#[],0) (link starts k) : Id State).1 := by
  let P (i : Nat) (s : State) := Rows p k 0 i s.1 ∧ s.2 = (older starts i).length
  suffices P starts.size (forIn [0:starts.size] (#[],0) (link starts k) : Id State) from this.1
  refine pass _ _ _ P ⟨⟨rfl, by simp⟩, rfl⟩ ?_
  rintro i hi ⟨bs, j⟩ ⟨rows, hj⟩
  have mem : i ∈ p.heads ↔ starts[i]! = true := by simp [← hs, heads, hi]
  dsimp only at rows hj
  cases h : starts[i]! with
  | false =>
    have no : i ∉ p.heads := by simp [mem, h]
    have eq : parent p k i = i - 1 := by rw [parent, ite_eq_right no]
    refine ⟨(bs.push ⟨parent p k i, []⟩, j), by simp [link, h, eq], extend rows, ?_⟩
    simp [older, List.range_succ, h, hj]
  | true =>
    have yes := mem.mpr h
    have idx : j = p.heads.idxOf i := hj.trans (index_head hs hi h).symm
    have bound := nodeParent_lt k (List.idxOf_lt_length_of_mem yes)
    have eq : (heads starts)[LeanGuard.Days.Collective.Tree.nodeParent
        (heads starts).size k j]! = parent p k i := by
      rw [node _ _ _ hk, idx, Array.size_eq_length_toList, ← Array.getElem!_toList, hs,
          parent, ite_eq_left yes, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem bound]
      rfl
    refine ⟨(bs.push ⟨parent p k i, []⟩, j+1), by simp [link, h, eq], extend rows, ?_⟩
    simp [older, List.range_succ, h, hj]

private theorem attached {n : Nat} {bs : Array Tree.Branch} (h : Rows p k 0 n bs) :
    Rows p k n n (forIn [0:n] bs attach : Id (Array Tree.Branch)) := by
  refine pass _ _ _ (fun i a => Rows p k i n a) h ?_
  intro i hi a rows
  unfold attach
  rw [rows.2 i hi]
  dsimp only [row]
  split
  · next ne =>
    refine ⟨_, rfl, by simp [rows.1], fun j hj => ?_⟩
    rw [getElem!_pos _ _ (by simpa [rows.1] using hj), Array.getElem_modify,
        ← getElem!_pos, rows.2 j hj]
    have diff : i ≠ parent p k i := by simpa using ne
    by_cases eq : parent p k i = j
    · subst j; simp [row, List.range_succ, diff]
    · simp [row, List.range_succ, eq]
  · next eq =>
    have self : i = parent p k i := by simpa using eq
    refine ⟨a, rfl, rows.1, fun j hj => ?_⟩
    rw [rows.2 j hj]
    by_cases same : i = j <;> simp [row, List.range_succ, ← self, same]

/-- The checker builds by rank, then attaches children to their parents. The
result agrees on every channel, even when many stripes reuse the same base. -/
theorem build_refines (starts : Array Bool) (n : starts.size = p.ranks)
    (hs : (List.range starts.size).filter (fun i => starts[i]!) = p.heads) :
    Agrees p (Tree.build starts p.channels) := by
  have headEq : (heads starts).toList = p.heads := by simpa [heads] using hs
  have valid (ch : Nat) (chlt : ch < 2) :
      Rows p ch p.ranks p.ranks (base starts ch) := by
    rw [← n]
    exact attached (linked headEq chlt)
  rw [built]
  have slot (ch : Nat) (h : ch < 2) :
      (#[base starts 0, base starts 1])[ch]! = base starts ch := by
    have : ch = 0 ∨ ch = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  refine ⟨rfl, rfl, fun ch h => ?_, fun ch i hi => ?_⟩
  · dsimp only
    rw [slot ch h]
    exact (valid ch h).1
  · have h : ch % 2 < 2 := by omega
    simp only [Tree.Layout.atRank, slot _ h, (valid _ h).2 i hi, row, parent_mod, children]

/-! ## Recover the profile from the ordered server IDs -/

private def startOf (s : Array Nat) (r : Nat) : Bool :=
  r == 0 || s[r - 1]! != s[r]!

private abbrev Scan := Std.HashSet Nat × Array Bool

private def visit (s : Array Nat) (r : Nat) (st : Scan) : Option (ForInStep Scan) := do
  let b := startOf s r
  if b then
    guard (!st.1.contains s[r]!)
    return .yield (st.1.insert s[r]!, st.2.push b)
  else return .yield (st.1, st.2.push b)

private def serversAtHeads (s : Array Nat) (rs : List Nat) : List Nat :=
  (rs.filter (startOf s)).map fun i => s[i]!

private theorem scan (s : Array Nat) (rs : List Nat) (seen : Std.HashSet Nat) (bs : Array Bool) :
    (forIn rs (seen, bs) (visit s) : Option Scan).map Prod.snd =
      let ids := serversAtHeads s rs
      if ids.Nodup ∧ ∀ i ∈ ids, i ∉ seen then some (bs ++ (rs.map (startOf s)).toArray)
      else none := by
  induction rs generalizing seen bs with
  | nil => simp [serversAtHeads]
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases head : startOf s x with
    | false =>
      have skip : visit s x (seen,bs) = some (.yield (seen, bs.push false)) := by
        simp [visit, head]
      have ids : serversAtHeads s (x :: xs) = serversAtHeads s xs := by
        simp [serversAtHeads, head]
      rw [skip, ids]
      simpa [head] using ih seen (bs.push false)
    | true =>
      cases h : seen.contains s[x]! with
      | true =>
        have fail : visit s x (seen,bs) = none := by simp [visit, head, h, guard]
        rw [fail]
        simp [serversAtHeads, head, Std.HashSet.contains_iff_mem.mp h]
      | false =>
        have add : visit s x (seen,bs) = some (.yield (seen.insert s[x]!, bs.push true)) := by
          simp [visit, head, h, guard]
        rw [add]
        have fresh : s[x]! ∉ seen := fun a => by rw [Std.HashSet.contains_iff_mem.mpr a] at h; cases h
        have ids : serversAtHeads s (x :: xs) = s[x]! :: serversAtHeads s xs := by
          simp [serversAtHeads, head]
        rw [ids]
        have tail (l : List Nat) : (∀ i ∈ l, i ∉ seen.insert s[x]!) ↔
            s[x]! ∉ l ∧ ∀ i ∈ l, i ∉ seen := by
          simp only [Std.HashSet.mem_insert, beq_iff_eq]
          grind
        specialize ih (seen.insert s[x]!) (bs.push true)
        dsimp only at ih
        simp only [tail] at ih
        simpa [head, fresh, and_assoc, and_left_comm] using ih

private def marks (s : Array Nat) := ((List.range s.size).map (startOf s)).toArray

private theorem boundaries (s : Array Nat) :
    (List.range s.size).filter (startOf s) = headsOf s.toList := by
  simp only [headsOf, Array.length_toList]
  apply List.filter_congr
  intro i mem
  have hi := List.mem_range.mp mem
  have prev : i - 1 < s.size := by omega
  apply Bool.eq_iff_iff.mpr
  simp [startOf, getElem!_pos s i hi, getElem!_pos s (i-1) prev, getElem?_pos s i hi,
    getElem?_pos s (i-1) prev, ne_comm]

private theorem layout (s : Array Nat) (c : Nat) :
    Tree.ofServers s c = if contiguous s.toList then some (Tree.build (marks s) c) else none := by
  have ids : serversAtHeads s (List.range s.size) =
      (headsOf s.toList).map (fun i => s.toList.getD i 0) := by
    unfold serversAtHeads
    rw [boundaries]
    apply List.map_congr_left
    intro i _
    rw [← Array.getElem!_toList, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  have done (m : Option Scan) :
      (do let a ← m; pure (Tree.build a.2 c)) =
        (m.map Prod.snd).map (fun b => Tree.build b c) := by cases m <;> rfl
  unfold Tree.ofServers
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  change (do let a ← (forIn (List.range s.size) ((∅ : Std.HashSet Nat), #[]) (visit s) : Option Scan)
             pure (Tree.build a.2 c)) = _
  rw [done, scan, ids]
  simp [marks, contiguous, apply_ite]

/-- `ofServers` fails exactly for a repeated noncontiguous server. Otherwise the
two generated rank tables implement the spec on all channels. -/
theorem ofServers_refines (s : Array Nat) (c bytes : Nat) :
    let q : Profile := ⟨s.size, headsOf s.toList, c, bytes⟩
    (Tree.ofServers s c = none ↔ contiguous s.toList = false) ∧
    (contiguous s.toList = true → ∃ u, Tree.ofServers s c = some u ∧ Agrees q u) := by
  dsimp only
  rw [layout]
  cases h : contiguous s.toList with
  | false => simp
  | true =>
    refine ⟨by simp, fun _ => ⟨_, rfl, build_refines _ (by simp [marks]) ?_⟩⟩
    rw [← boundaries]
    simp only [marks, List.size_toArray, List.length_map, List.length_range]
    apply List.filter_congr
    intro i hi
    have lt := List.mem_range.mp hi
    rw [List.getElem!_toArray, getElem!_pos _ _ (by simpa using lt), List.getElem_map,
        List.getElem_range]

/-- Combine the decoded word bound, dimensions and order check. -/
theorem admission (s : Array Nat) (c bytes : Nat) :
    let q : Profile := ⟨s.size, headsOf s.toList, c, bytes⟩
    profile s.toList c bytes = some q ↔
      (Tree.fits s.size c bytes = true ∧ bytes ≤ maxU64) ∧
      ∃ u, Tree.ofServers s c = some u ∧ Agrees q u := by
  let q : Profile := ⟨s.size, headsOf s.toList, c, bytes⟩
  obtain ⟨bad, good⟩ := ofServers_refines s c bytes
  change profile s.toList c bytes = some q ↔
    (Tree.fits q.ranks q.channels q.total = true ∧ q.total ≤ maxU64) ∧ _
  rw [fits_iff]
  have guard : profile s.toList c bytes = some q ↔ contiguous s.toList = true ∧ q.fits = true := by
    simp [profile, q]
  rw [guard]
  constructor
  · rintro ⟨yes, fits⟩; exact ⟨fits, good yes⟩
  · rintro ⟨fits, u, hit, _⟩
    refine ⟨?_, fits⟩
    cases hy : contiguous s.toList with
    | false => rw [bad.mpr hy] at hit; contradiction
    | true => rfl

/-! ## Exact per-rank observations -/

/-- The phase and both endpoints of a logical message. -/
def wire (p : Profile) (e : Edge) : Tree.Edge :=
  ⟨if e.down then .broadcast else .reduce, e.channel, e.source p, e.target p⟩

theorem step (h : p.Valid) {e : Edge} (he : e ∈ edges p) :
    (wire p e).step p.ranks = e.step p ∧ 0 < (wire p e).step p.ranks ∧
    (wire p e).step p.ranks < p.ranks ∧
    ((wire p e).source + (wire p e).step p.ranks) % p.ranks = (wire p e).target :=
  ⟨rfl, step_bounds h he⟩

/-- A reduction, if present, comes first. Downward sends use descending child rank. -/
def outgoing (p : Profile) (k r : Nat) : List Edge :=
  let down := (children p k r).reverse.map (Edge.mk true k)
  if r = root p k then down else ⟨false, k, r⟩ :: down

theorem Agrees.sends (a : Agrees p t) (h : p.Valid) (k : Nat) (hr : r < p.ranks) :
    t.sends k r = (outgoing p k r).map (wire p) := by
  have down : (children p k r).reverse.map (fun i => Tree.Edge.mk .broadcast k r i) =
      ((children p k r).reverse.map (Edge.mk true k)).map (wire p) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hp := (mem_children.mp (List.mem_reverse.mp hi)).2.2
    simp [wire, Edge.source, Edge.target, hp]
  simp only [Tree.Layout.sends, a.branch k r hr, beq_iff_eq, parent_eq_self h, outgoing]
  split <;> simp only [List.map_cons, down] <;> rfl

theorem mem_outgoing (h : p.Valid) (hk : k < p.channels) (hr : r < p.ranks) (e : Edge) :
    e ∈ outgoing p k r ↔ e ∈ sent p r ∧ e.channel = k := by
  have self : parent p k r = r ↔ r = root p k := parent_eq_self h
  cases e with
  | mk d m i =>
    cases d <;> unfold outgoing <;> dsimp only <;> split <;>
      simp [sent, mem_edges, Edge.source, mem_children, ← parent_eq_self h] <;> grind

theorem Agrees.delivery (a : Agrees p t) (h : p.Valid) (k : Nat) (hr : r < p.ranks) :
    t.delivery k r = if r = root p k then none else some (wire p ⟨true,k,r⟩) := by
  simp only [Tree.Layout.delivery, a.branch k r hr, beq_iff_eq, parent_eq_self h]
  rfl

theorem Agrees.delivery_iff (a : Agrees p t) (h : p.Valid) (hk : k < p.channels)
    (hr : r < p.ranks) (x : Tree.Edge) :
    t.delivery k r = some x ↔ ∃ e ∈ received p r, e.channel = k ∧ wire p e = x := by
  rw [a.delivery h k hr]
  constructor
  · split
    · simp
    · next ne =>
      intro eq
      exact ⟨⟨true,k,r⟩, mem_received.mpr ⟨mem_edges.mpr ⟨hk,hr,ne⟩, rfl, rfl⟩,
        rfl, Option.some.inj eq⟩
  · rintro ⟨⟨d,c,i⟩, he, rfl, rfl⟩
    obtain ⟨he',rfl,rfl⟩ := mem_received.mp he
    rw [ite_eq_right (mem_edges.mp he').2.2]

/-- Exact entry flag and predecessor order, including a single parent on a relay. -/
theorem Agrees.waits (a : Agrees p t) (h : p.Valid) {e : Edge} (he : e ∈ edges p) :
    t.waits (wire p e) = (e.entry p, (e.waits p).reverse.map (wire p)) := by
  have relay : ((wire p e).phase == .broadcast && parent p e.channel (e.source p) != e.source p) =
      !e.entry p := by
    apply Bool.eq_iff_iff.mpr
    cases hd : e.down <;> simp [wire, Edge.entry, hd, ← parent_eq_self h]
  unfold Tree.Layout.waits
  simp only [show (wire p e).channel = e.channel from rfl,
    show (wire p e).source = e.source p from rfl, a.branch _ _ (endpoints h he).1, relay]
  cases entry : e.entry p with
  | false => simp [Edge.waits, entry, wire, Edge.source, Edge.target]
  | true =>
    simp only [Edge.waits, entry, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      Prod.mk.injEq, true_and, ← List.map_reverse, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hp := (mem_children.mp (List.mem_reverse.mp hi)).2.2
    simp [wire, Edge.source, Edge.target, hp]

/-! ## The mixed phase and cyclic-step ordering -/

private abbrev Bins := Array Tree.Edge × Array Tree.Edge

private def up (e : Tree.Edge) := e.phase == .reduce

private def append (xs : List Tree.Edge) (s : Bins) : Bins :=
  (s.1 ++ (xs.filter up).toArray, s.2 ++ (xs.filter fun x => !up x).toArray)

private theorem append_both (xs ys : List Tree.Edge) (s : Bins) :
    append (xs ++ ys) s = append ys (append xs s) := by
  apply Prod.ext <;> apply Array.toList_inj.mp <;> simp [append]

private def emit (e : Tree.Edge) (s : Bins) : Id (ForInStep Bins) :=
  if e.phase == .reduce then pure (.yield (s.1.push e, s.2))
  else pure (.yield (s.1, s.2.push e))

private theorem emitted (xs : List Tree.Edge) (s : Bins) :
    (forIn xs s emit : Id Bins) = append xs s := by
  induction xs generalizing s with
  | nil => simp [append]; rfl
  | cons e xs ih =>
    have eq : emit e s = pure (.yield (append [e] s)) := by
      unfold emit
      split <;> rename_i phase <;> simp [append, up, phase] <;> rfl
    rw [List.forIn_cons, eq]
    exact (ih (append [e] s)).trans (append_both [e] xs s).symm

private theorem nested (n : Nat) (items : Nat → List Tree.Edge) (s : Bins) :
    (forIn [0:n] s (fun i a => pure (.yield (append (items i) a))) : Id Bins) =
      append ((List.range n).flatMap items) s := by
  have pass (xs : List Nat) (a : Bins) :
      (forIn xs a (fun i b => pure (.yield (append (items i) b))) : Id Bins) =
        append (xs.flatMap items) a := by
    induction xs generalizing a with
    | nil => simp [append]; rfl
    | cons i xs ih =>
      rw [List.forIn_cons, List.flatMap_cons, append_both]
      exact ih _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size, ← List.range_eq_range'] using pass (List.range n) s

private def sorted (t : Tree.Layout) (n k i : Nat) : List Tree.Edge :=
  (t.sends k i).mergeSort fun a b => a.step n ≤ b.step n

private def rows (t : Tree.Layout) (n : Nat) : List Tree.Edge :=
  (List.range t.channels).flatMap fun k => (List.range n).flatMap (sorted t n k)

private theorem order_list (t : Tree.Layout) (n : Nat) :
    (t.order n).toList = (rows t n).filter up ++ (rows t n).filter (fun x => !up x) := by
  change (let s := (forIn [0:t.channels] ((#[],#[]) : Bins) (fun k a =>
      pure (.yield (forIn [0:n] a (fun i b =>
        pure (.yield (forIn (sorted t n k i) b emit : Id Bins))) : Id Bins))) : Id Bins)
    (s.1 ++ s.2).toList) = _
  simp only [emitted, nested]
  simp [append, rows]

private theorem sorted_iff (a : Agrees p t) (h : p.Valid) (hk : k < p.channels)
    (hr : r < p.ranks) (x : Tree.Edge) :
    x ∈ sorted t p.ranks k r ↔
      ∃ e ∈ edges p, e.source p = r ∧ e.channel = k ∧ wire p e = x := by
  simp only [sorted, List.mem_mergeSort, a.sends h k hr, List.mem_map, mem_outgoing h hk hr,
    sent, List.mem_filter, beq_iff_eq, and_assoc]

private theorem row_ids (a : Agrees p t) (h : p.Valid) (x : Tree.Edge) :
    x ∈ rows t p.ranks ↔ x ∈ (edges p).map (wire p) := by
  rw [rows, a.channels, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨ch, hc, hx⟩
    obtain ⟨i, hi, mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨e, he, _, _, eq⟩ :=
      (sorted_iff a h (List.mem_range.mp hc) (List.mem_range.mp hi) x).mp mem
    exact ⟨e, he, eq⟩
  · rintro ⟨e, he, rfl⟩
    have hc := (mem_edges.mp he).1
    have hi := (endpoints h he).1
    exact ⟨_, List.mem_range.mpr hc, List.mem_flatMap.mpr
      ⟨_, List.mem_range.mpr hi, (sorted_iff a h hc hi _).mpr ⟨e, he, rfl, rfl, rfl⟩⟩⟩

private theorem fixed {n : Nat} {x : Tree.Edge} (hx : x ∈ sorted t n k r) :
    x.channel = k ∧ x.source = r := by
  simp only [sorted, List.mem_mergeSort, Tree.Layout.sends] at hx
  split at hx <;> simp at hx <;> grind

private theorem distinct (a : Agrees p t) (k : Nat) (hr : r < p.ranks) :
    (sorted t p.ranks k r).Nodup := by
  refine List.Nodup.perm ?_ (List.mergeSort_perm ..).symm
  have nd : (children p k r).Nodup := List.nodup_range.filter _
  have down : ((children p k r).reverse.map (fun c => Tree.Edge.mk .broadcast k r c)).Nodup :=
    (nd.perm (List.reverse_perm _).symm).map _ (by simp)
  simp only [Tree.Layout.sends, a.branch k r hr]
  split
  · exact down
  · exact List.nodup_cons.mpr ⟨by simp, down⟩

private def Before (n : Nat) (x y : Tree.Edge) : Prop :=
  x ≠ y ∧ (x.channel < y.channel ∨ x.channel = y.channel ∧
    (x.source < y.source ∨ x.source = y.source ∧ x.step n ≤ y.step n))

private theorem row_order (a : Agrees p t) :
    (rows t p.ranks).Pairwise (Before p.ranks) := by
  refine List.pairwise_flatMap.mpr ⟨fun ch _ => ?_, List.Pairwise.imp ?_ List.pairwise_lt_range⟩
  · refine List.pairwise_flatMap.mpr ⟨fun i hi => ?_, List.Pairwise.imp ?_ List.pairwise_lt_range⟩
    · have sort := List.pairwise_mergeSort (le := fun x y : Tree.Edge =>
          decide (x.step p.ranks ≤ y.step p.ranks))
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
        (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _)
        (t.sends ch i)
      refine List.Pairwise.imp_of_mem ?_ ((distinct a ch (List.mem_range.mp hi)).and sort)
      intro x y hx hy pair
      exact ⟨pair.1, .inr ⟨(fixed hx).1.trans (fixed hy).1.symm,
        .inr ⟨(fixed hx).2.trans (fixed hy).2.symm, of_decide_eq_true pair.2⟩⟩⟩
    · intro i j lt x hx y hy
      have src : x.source < y.source := by rw [(fixed hx).2, (fixed hy).2]; exact lt
      exact ⟨fun e => by rw [e] at src; omega, .inr ⟨(fixed hx).1.trans (fixed hy).1.symm, .inl src⟩⟩
  · intro c d lt x hx y hy
    obtain ⟨_, _, src⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, dst⟩ := List.mem_flatMap.mp hy
    have ch : x.channel < y.channel := by rw [(fixed src).1, (fixed dst).1]; exact lt
    exact ⟨fun e => by rw [e] at ch; omega, .inl ch⟩

/-- Canonical order on stage keys within one group, with no ties. -/
def Earlier (n : Nat) (x y : Tree.Edge) : Prop :=
  (x.phase = .reduce ∧ y.phase = .broadcast) ∨ x.phase = y.phase ∧
    (x.channel < y.channel ∨ x.channel = y.channel ∧
      (x.source < y.source ∨ x.source = y.source ∧ x.step n < y.step n))

private theorem same_phase (a : Agrees p t) (h : p.Valid) {x y : Tree.Edge}
    (hx : x ∈ rows t p.ranks) (hy : y ∈ rows t p.ranks) (before : Before p.ranks x y)
    (same : up x = up y) : Earlier p.ranks x y := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((row_ids a h _).mp hx)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ((row_ids a h _).mp hy)
  have hd : e.down = f.down := by
    cases de : e.down <;> cases df : f.down <;> simp [up, wire, de, df] at same ⊢
  refine .inr ⟨by simp [wire, hd], ?_⟩
  obtain ⟨diff, channel | ⟨ch, src | ⟨rank, dist⟩⟩⟩ := before
  · exact .inl channel
  · exact .inr ⟨ch, .inl src⟩
  · refine .inr ⟨ch, .inr ⟨rank, Nat.lt_of_le_of_ne dist ?_⟩⟩
    exact fun eq => diff (congrArg (wire p) (position_injective h he hf hd ch rank eq))

private theorem wire_injective (p : Profile) (e f : Edge) (eq : wire p e = wire p f) : e = f := by
  obtain ⟨d,k,i⟩ := e
  obtain ⟨d',k',j⟩ := f
  cases d <;> cases d' <;> simp [wire, Edge.source, Edge.target] at eq ⊢ <;> grind

/-- Every spec edge occurs once. The emitted keys strictly increase, including
siblings whose ranks wrap around the source. -/
theorem Agrees.order (a : Agrees p t) (h : p.Valid) :
    (t.order p.ranks).toList.Perm ((edges p).map (wire p)) ∧
    (t.order p.ranks).toList.Pairwise (Earlier p.ranks) := by
  rw [order_list]
  have sorted := row_order a
  constructor
  · have raw : (rows t p.ranks).Nodup := sorted.imp fun b => b.1
    have logical : ((edges p).map (wire p)).Nodup :=
      (edges_nodup p).map _ (fun e f ne eq => ne (wire_injective p e f eq))
    exact (List.filter_append_perm up _).trans
      ((List.perm_ext_iff_of_nodup raw logical).mpr (row_ids a h))
  · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_filter]
      exact sorted.imp_of_mem fun hx hy lt yes yes' => same_phase a h hx hy lt (yes.trans yes'.symm)
    · rw [List.pairwise_filter]
      exact sorted.imp_of_mem fun hx hy lt no no' => same_phase a h hx hy lt (by simp_all)
    · intro x hx y hy
      obtain ⟨mem, no⟩ := List.mem_filter.mp hy
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ((row_ids a h _).mp mem)
      refine .inl ⟨by simpa [up] using (List.mem_filter.mp hx).2, ?_⟩
      cases de : e.down <;> simp [up, wire, de] at no ⊢

/-! ## Agreement with the indexed real-run observer -/

open private TreeWitness.order TreeWitness.ids TreeWitness.delivered from Proof.Trees.Observe

private def code (p : Profile) (x : Tree.Edge) :=
  ((((x.phase == .broadcast).toNat * p.channels + x.channel) * p.ranks +
    x.source) * p.ranks + x.step p.ranks)

private theorem code_wire (p : Profile) (e : Edge) : code p (wire p e) = TreeWitness.order p e := by
  cases hd : e.down <;> simp [code, wire, TreeWitness.order, hd,
    Tree.Edge.step, Edge.step, show (Phase.reduce == Phase.broadcast) = false by decide]

private theorem place_lt {u v n i j : Nat} (lt : u < v) (cap : i < n) :
    u * n + i < v * n + j := by
  have bound := Nat.mul_le_mul_right n lt
  rw [Nat.succ_mul] at bound
  omega

private theorem code_lt (h : p.Valid) {e : Edge} (he : e ∈ edges p) {y : Tree.Edge}
    (before : Earlier p.ranks (wire p e) y) : code p (wire p e) < code p y := by
  have hs := (step h he).2.2.1
  have hr : (wire p e).source < p.ranks := (endpoints h he).1
  have hk : (wire p e).channel < p.channels := (mem_edges.mp he).1
  unfold code
  rcases before with ⟨red, down⟩ | ⟨ph, cmp⟩
  · exact place_lt (place_lt (place_lt (by rw [red, down]; decide) hk) hr) hs
  · rw [ph]
    rcases cmp with ch | ⟨ch, src | ⟨src, st⟩⟩
    · exact place_lt (place_lt (by omega) hr) hs
    · rw [ch]; exact place_lt (by omega) hs
    · rw [ch, src]; omega

private theorem byKey {α : Type} (key : α → Nat) (xs : List α) :
    (xs.mergeSort (fun a b => decide (key a ≤ key b))).Pairwise (fun a b => key a ≤ key b) := by
  simpa using List.pairwise_mergeSort (le := fun a b : α => decide (key a ≤ key b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) xs

/-- Equal at every index to sorting all logical messages by the observer's
mixed-radix key. The checker only sorts short sibling lists. -/
theorem Agrees.observer_order (a : Agrees p t) (h : p.Valid) :
    (t.order p.ranks).toList = (TreeWitness.sorted p).map (wire p) := by
  obtain ⟨perm, earlier⟩ := a.order h
  have strict : (t.order p.ranks).toList.Pairwise (fun x y => code p x < code p y) := by
    refine earlier.imp_of_mem ?_
    intro x y hx _ before
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    exact code_lt h he before
  have sorted : ((TreeWitness.sorted p).map (wire p)).Pairwise (fun x y => code p x ≤ code p y) := by
    rw [List.pairwise_map]
    simpa only [code_wire, TreeWitness.sorted] using byKey (TreeWitness.order p) (edges p)
  have both := perm.trans ((List.mergeSort_perm (edges p)
    (fun e f => decide (TreeWitness.order p e ≤ TreeWitness.order p f))).symm.map (wire p))
  refine List.Perm.eq_of_pairwise ?_ (strict.imp fun lt => Nat.le_of_lt lt) sorted both
  intro x y hx hy le ge
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (both.mem_iff.mpr hy)
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact False.elim (Nat.not_lt_of_le ge (strict.rel_getElem_of_lt hi hj lt))
  · rfl
  · exact False.elim (Nat.not_lt_of_le le (strict.rel_getElem_of_lt hj hi gt))


private theorem index (p : Profile) (xs : List Edge) (e : Edge) :
    (xs.map (wire p)).idxOf (wire p e) = xs.idxOf e := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have same : wire p x = wire p e ↔ x = e :=
      ⟨wire_injective p x e, fun eq => congrArg (wire p) eq⟩
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, same, ih]

/-- The reversed child list gives exactly the observer's ascending FlowIds
after applying the order index and the group offset. -/
theorem Agrees.wait_ids (a : Agrees p t) (h : p.Valid) {e : Edge} (he : e ∈ edges p)
    (offset : Nat) :
    (((t.waits (wire p e)).2.map fun w => offset + (t.order p.ranks).toList.idxOf w).mergeSort) =
      TreeWitness.ids p offset (e.waits p) := by
  simp only [a.observer_order h, a.waits h he, List.map_map, Function.comp_def, index,
    List.map_reverse, TreeWitness.ids]
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (byKey id _) (byKey id _) ?_
  exact (List.mergeSort_perm ..).trans ((List.reverse_perm _).trans (List.mergeSort_perm ..).symm)

/-- The log's internal byte demand and the full witness's checked join,
including any entry bytes and the remainder on the final stripe. -/
theorem Agrees.join (a : Agrees p t) (h : p.Valid) {e : Edge} (he : e ∈ edges p)
    (prior : Nat) :
    let gate := t.waits (wire p e)
    let stripe := chunkBounds p.total t.channels (wire p e).channel
    let n := (if gate.1 then prior else 0) + gate.2.length * stripe.2
    stripe = e.stripe p ∧ stripe.2 * gate.2.length = TreeWitness.delivered p (e.waits p) ∧
      (if n ≤ maxU64 then some n else none) = e.join p prior := by
  have same : ((e.waits p).map fun f => (f.stripe p).2) =
      ((e.waits p).map fun _ => (e.stripe p).2) := by
    apply List.map_congr_left
    intro f hf
    have eq : f.channel = e.channel := by
      unfold Edge.waits at hf
      split at hf
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
      · rw [List.mem_singleton] at hf; rw [hf]
    simp [Edge.stripe, eq]
  have size : chunkBounds p.total p.channels (wire p e).channel = e.stripe p := rfl
  simp only [a.channels, size, a.waits h he, List.length_map, List.length_reverse, TreeWitness.delivered,
    same, List.map_const', List.sum_replicate_nat, Edge.join, maxU64]
  rw [Nat.mul_comm (e.stripe p).2]
  have limit (n : Nat) : n ≤ 2^64 - 1 ↔ n < 2^64 := by omega
  simp only [limit, and_self]

/-- Both divisions used to recover channels from the logged group size are exact. -/
theorem Agrees.channel_count (a : Agrees p t) (h : p.Valid) (n : 2 ≤ p.ranks) :
    let stages := (t.order p.ranks).size
    stages / (2 * (p.ranks - 1)) = p.channels ∧ stages / 2 / (p.ranks - 1) = p.channels := by
  have count : (t.order p.ranks).size = 2 * (p.ranks - 1) * p.channels := by
    simpa [edges_length h] using (a.order h).1.length_eq
  have eq := Nat.mul_div_cancel_left p.channels (n := 2 * (p.ranks - 1)) (by omega)
  simp only [count, Nat.div_div_eq_div_mul, eq, and_self]

/-! ## End-to-end layout checks -/

/-- Both decisions made from a declaration, with an exact schedule count,
content and order. The per-rank results above then apply with no table premise. -/
def Checked (servers : Array Nat) (p : Profile) : Prop :=
  Tree.fits servers.size p.channels p.total = true ∧ p.Valid ∧
  ∃ t, Tree.ofServers servers p.channels = some t ∧ Agrees p t ∧
    (t.order p.ranks).size = 2 * (p.ranks - 1) * p.channels ∧
    (t.order p.ranks).toList = (TreeWitness.sorted p).map (wire p) ∧
    (t.order p.ranks).toList.Pairwise (Earlier p.ranks)

theorem checked (s : Array Nat) (c bytes : Nat) (ok : profile s.toList c bytes = some p) :
    Checked s p := by
  have shape : p = ⟨s.size, headsOf s.toList, c, bytes⟩ := by
    unfold profile at ok
    dsimp only at ok
    split at ok
    · simpa using (Option.some.inj ok).symm
    · contradiction
  subst p
  have valid := profile_valid ok
  obtain ⟨⟨fits,_⟩, t, built, a⟩ := (admission s c bytes).mp ok
  obtain ⟨perm, order⟩ := a.order valid
  exact ⟨fits, valid, t, built, a, by simpa [edges_length valid] using perm.length_eq,
    a.observer_order valid, order⟩

/-- The declared orders in `tests/fixtures/tree_witness.toml`. -/
theorem odd : Checked #[0,1,2,3,4] ⟨5, [0,1,2,3,4], 2, 2001⟩ :=
  checked _ 2 2001 (by decide +kernel)

theorem even : Checked #[3,1,2,0] ⟨4, [0,1,2,3], 4, 4007⟩ :=
  checked _ 4 4007 (by decide +kernel)

end TreeGuard
