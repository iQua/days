import Proof.Trees.GuardReplay
import Proof.Shortest.GuardStep

/-!
# The group check of the double tree

`checkExchanges` hands each tree group of the log to `checkTreeGroup`. That check knows neither the
flow IDs nor the node boundaries. It takes the lowest broadcast ID as the middle of the group's
interval, takes the ranks reached by a channel-zero notify broadcast as the inner ranks of the local
chains, rebuilds both trees and compares every edge with the log.

`group_sound` states what acceptance means. There is a valid profile of the specification such that
the group's flow IDs are the positions of its sorted edges, every logged row is one of its edges, the
row waits for exactly the flows of `Edge.waits` within the group, and an edge without a row is a
reduction that waits for nothing.
-/

namespace TreeGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog TreeSpec
open private checkTreeGroup ExchangeExits ExchangeExits.roles ExchangeExits.counts
  from LeanGuard.Days.CollectiveEventLog
open private TreeWitness.ids from Proof.Trees.Observe
open private wire_injective from Proof.Trees.Guard

/-! ## Loops that end well -/

/-- `e` returns `t` only if `R`. -/
private def Tells {α : Type} (t : α) (R : Prop) (e : Except String α) : Prop := e = .ok t → R

private theorem asks {α : Type} {t : α} {R : Prop} {n : Nat} {b : Bool} {msg : String}
    {k : Unit → Except String α} (h : b = true → Tells t R (k ())) :
    Tells t R (LeanGuard.Shared.require n b msg >>= k) := by
  cases b
  · intro e; cases e
  · exact h rfl

private theorem then_ {α β : Type} {t : α} {R : Prop} {x : Except String β}
    {k : β → Except String α} (h : ∀ v, x = .ok v → Tells t R (k v)) : Tells t R (x >>= k) := by
  cases x with
  | error _ => intro e; cases e
  | ok v => exact h v rfl

private theorem loop {α σ : Type} {step : α → σ → Except String (ForInStep σ)}
    (I : List α → σ → Prop) (xs : List α)
    (next : ∀ done x rest s t, xs = done ++ x :: rest → I done s → step x s = .ok t →
      ∃ s', t = .yield s' ∧ I (done ++ [x]) s') {s out : σ} (init : I [] s)
    (h : forIn xs s step = .ok out) : I xs out := by
  have go : ∀ (rest done : List α) (s : σ), xs = done ++ rest → I done s →
      forIn rest s step = .ok out → I xs out := by
    intro rest
    induction rest with
    | nil => intro done s eq hs h; cases h; rwa [eq, List.append_nil]
    | cons x rest ih =>
      intro done s eq hs h
      rw [List.forIn_cons] at h
      cases hx : step x s with
      | error _ => rw [hx] at h; cases h
      | ok t =>
        obtain ⟨s', rfl, hs'⟩ := next done x rest s t eq hs hx
        rw [hx] at h
        exact ih (done ++ [x]) s' (by rw [eq, List.append_assoc]; rfl) hs' h
  exact go xs [] s rfl init h

/-! ## The scan of the rows -/

/-- The rank a row sends to. -/
def aim (n : Nat) (r : Row) : Nat := (r.rank + r.step) % n

def down (r : Row) : Bool := r.collectivePhase == some .broadcast

/-- A channel-zero broadcast over a local link. -/
def local0 (r : Row) : Bool := down r && (r.channel == 0 && r.stageKind == .notify)

/-- The hosts that the rows name for their two ranks. -/
def seats (n : Nat) (rs : List Row) : List (Nat × Nat) :=
  rs.flatMap fun r => [(r.rank, r.nodeId), (aim n r, r.targetNode)]

def OneToOne (xs : List (Nat × Nat)) : Prop := ∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 ↔ x.2 = y.2

private structure Seated (xs : List (Nat × Nat)) (hosts : Std.HashMap Nat Nat)
    (seen : Std.HashSet Nat) : Prop where
  host : ∀ a h, hosts.get? a = some h ↔ (a, h) ∈ xs
  seen : ∀ h, h ∈ seen ↔ ∃ a, (a, h) ∈ xs
  one : OneToOne xs

private structure Scanned (n : Nat) (rs : List Row)
    (s : Nat × Array Bool × Std.HashMap Nat Nat × Std.HashSet Nat × Option StageKind) : Prop where
  seated : Seated (seats n rs) s.2.2.1 s.2.2.2.1
  low : ∀ r ∈ rs, down r = true → s.1 ≤ r.flowId
  hit : s.1 = maxU64 + 1 ∨ ∃ r ∈ rs, down r = true ∧ s.1 = r.flowId
  size : s.2.1.size = n
  start : ∀ i < n, s.2.1[i]! = true ↔ ∀ r ∈ rs, local0 r = true → aim n r ≠ i
  chain : ∀ r ∈ rs, local0 r = true → aim n r = r.rank + 1
  carrier : ∀ r ∈ rs, r.stageKind ≠ .notify → s.2.2.2.2 = some r.stageKind

private theorem Seated.snoc {xs : List (Nat × Nat)} {hosts : Std.HashMap Nat Nat}
    {seen : Std.HashSet Nat} (h : Seated xs hosts seen) (a b : Nat)
    (t : ForInStep (Std.HashMap Nat Nat × Std.HashSet Nat)) (line : Nat) (m1 m2 : String)
    (ok : (match hosts.get? a with
      | some known => do
        LeanGuard.Shared.require line (known == b) m1
        pure (ForInStep.yield (hosts, seen))
      | _ => do
        LeanGuard.Shared.require line (!seen.contains b) m2
        pure (ForInStep.yield (hosts.insert a b, seen.insert b)) :
        Except String (ForInStep (Std.HashMap Nat Nat × Std.HashSet Nat))) = .ok t) :
    ∃ s', t = .yield s' ∧ Seated (xs ++ [(a, b)]) s'.1 s'.2 := by
  revert ok
  change Tells _ _ _
  cases hg : hosts.get? a with
  | some known =>
    refine asks fun eq => fun e => ?_
    cases e
    have : known = b := by simpa using eq
    subst this
    have mem := (h.host a known).mp hg
    refine ⟨_, rfl, fun x y => ?_, fun y => ?_, ?_⟩
    · rw [h.host, List.mem_append, List.mem_singleton]
      exact ⟨Or.inl, fun o => o.elim id fun e => e ▸ mem⟩
    · rw [h.seen]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x, List.mem_append_left _ hx⟩
      · rintro ⟨x, hx⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨x, hx⟩
        · have eq : y = known := congrArg Prod.snd (List.mem_singleton.mp hx)
          exact ⟨a, eq ▸ mem⟩
    · have sub : ∀ x ∈ xs ++ [(a, known)], x ∈ xs := fun x hx =>
        (List.mem_append.mp hx).elim id fun hx => List.mem_singleton.mp hx ▸ mem
      exact fun x hx y hy => h.one x (sub x hx) y (sub y hy)
  | none =>
    refine asks fun fresh => fun e => ?_
    cases e
    have new : ∀ x, (x, b) ∉ xs := by
      intro x hx
      have := (h.seen b).mpr ⟨x, hx⟩
      rw [← Std.HashSet.contains_iff_mem] at this
      simp [this] at fresh
    have rank : ∀ y, (a, y) ∉ xs := by
      intro y hy
      rw [(h.host a y).mpr hy] at hg; cases hg
    refine ⟨_, rfl, fun x y => ?_, fun y => ?_, ?_⟩
    · dsimp only
      rw [List.mem_append, List.mem_singleton, ← h.host, Std.HashMap.get?_eq_getElem?,
        Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      by_cases eq : a = x
      · subst eq
        rw [Std.HashMap.get?_eq_getElem?] at hg
        simp [hg, eq_comm]
      · simp [eq, Ne.symm eq]
    · dsimp only
      rw [Std.HashSet.mem_insert, h.seen, beq_iff_eq]
      constructor
      · rintro (rfl | ⟨x, hx⟩)
        · exact ⟨a, by simp⟩
        · exact ⟨x, List.mem_append_left _ hx⟩
      · rintro ⟨x, hx⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact Or.inr ⟨x, hx⟩
        · cases List.mem_singleton.mp hx; exact Or.inl rfl
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · exact h.one x hx y hy
      · cases List.mem_singleton.mp hy
        exact ⟨fun e => absurd hx (by rw [show x = (a, x.2) from Prod.ext e rfl]; exact rank _),
          fun e => absurd hx (by rw [show x = (x.1, b) from Prod.ext rfl e]; exact new _)⟩
      · cases List.mem_singleton.mp hx
        exact ⟨fun e => absurd hy (by rw [show y = (a, y.2) from Prod.ext e.symm rfl]; exact rank _),
          fun e => absurd hy (by rw [show y = (y.1, b) from Prod.ext rfl e.symm]; exact new _)⟩
      · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]; simp

private theorem cleared {xs : Array Bool} {i j : Nat} (hi : i < xs.size) :
    (xs.set! j false)[i]! = true ↔ xs[i]! = true ∧ j ≠ i := by
  rw [getElem!_pos _ i (by simpa using hi), getElem!_pos xs i hi]
  simp only [Array.set!_eq_setIfInBounds]
  by_cases e : j = i
  · subst e; simp
  · rw [Array.getElem_setIfInBounds_ne (by simpa using hi) e]; simp [e]

private theorem scan_step (n : Nat) (rs : List Row) (r : Row)
    (s : Nat × Array Bool × Std.HashMap Nat Nat × Std.HashSet Nat × Option StageKind)
    (h : Scanned n rs s) {fd : Nat} {hosts : Std.HashMap Nat Nat} {seen : Std.HashSet Nat}
    {starts : Array Bool} {tr : Option StageKind}
    (seated : Seated (seats n (rs ++ [r])) hosts seen)
    (hfd : fd = if down r then min s.1 r.flowId else s.1)
    (hst : starts = if local0 r then s.2.1.set! (aim n r) false else s.2.1)
    (chain : local0 r = true → aim n r = r.rank + 1)
    (kind : r.stageKind ≠ .notify → s.2.2.2.2.all (· == r.stageKind) = true ∧ tr = some r.stageKind)
    (same : r.stageKind = .notify → tr = s.2.2.2.2) :
    Scanned n (rs ++ [r]) (fd, starts, hosts, seen, tr) := by
  have each : ∀ {P : Row → Prop}, (∀ x ∈ rs ++ [r], P x) ↔ (∀ x ∈ rs, P x) ∧ P r := by
    intro P; simp [or_imp, forall_and]
  refine ⟨seated, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine each.mpr ⟨fun x hx d => ?_, fun d => ?_⟩
    · have := h.low x hx d
      dsimp only; rw [hfd]; split <;> omega
    · dsimp only; rw [hfd, ite_eq_left d]; omega
  · dsimp only
    rw [hfd]
    by_cases d : down r = true
    · rw [ite_eq_left d]
      rcases Nat.le_total s.1 r.flowId with le | le
      · rw [Nat.min_eq_left le]
        rcases h.hit with e | ⟨x, hx, hd, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨x, by simp [hx], hd, e⟩
      · rw [Nat.min_eq_right le]
        exact Or.inr ⟨r, by simp, d, rfl⟩
    · rw [ite_eq_right d]
      rcases h.hit with e | ⟨x, hx, hd, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨x, by simp [hx], hd, e⟩
  · dsimp only; rw [hst]; split <;> simp [h.size]
  · intro i hi
    rw [each, ← h.start i hi]
    dsimp only
    rw [hst]
    by_cases l : local0 r = true
    · rw [ite_eq_left l]
      rw [cleared (by rw [h.size]; exact hi)]
      exact and_congr_right fun _ => ⟨fun e _ => e, fun e => e l⟩
    · simp [l]
  · exact each.mpr ⟨h.chain, chain⟩
  · refine each.mpr ⟨fun x hx ne => ?_, fun ne => (kind ne).2⟩
    have old := h.carrier x hx ne
    dsimp only
    by_cases nt : r.stageKind = .notify
    · rw [same nt, old]
    · obtain ⟨all, now⟩ := kind nt
      rw [old] at all
      have eq : x.stageKind = r.stageKind := by simpa using all
      rw [now, eq]

/-! ## The scan loop -/

private abbrev Scan := Nat × Array Bool × Std.HashMap Nat Nat × Std.HashSet Nat × Option StageKind

private theorem empty_scan (n : Nat) :
    Scanned n [] (maxU64 + 1, Array.replicate n true, ∅, ∅, none) := by
  refine ⟨⟨fun a h => ?_, fun h => ?_, ?_⟩, ?_, Or.inl rfl, by simp, fun i hi => ?_, ?_, ?_⟩
  · simp [seats, Std.HashMap.get?_eq_getElem?]
  · simp [seats]
  · simp [OneToOne, seats]
  · simp
  · simp [hi]
  · simp
  · simp

/-- Every flow of the interval is a position of the rebuilt order. The checker's two passes walk the
order beside its positions. -/
private theorem next_index {i n : Nat} (h : i < n) (s : Std.Legacy.Range) (hs : s = [i:n]) :
    Std.Stream.next? s = some (i, [i + 1:n]) := by
  subst hs
  simp [Std.Stream.next?, h]

/-! ## What an accepted group means -/

/-- The ranks that no local link reaches from below. -/
private def headsIn (starts : Array Bool) (n : Nat) : List Nat := (List.range n).filter fun r => starts[r]!

private theorem rebuilt {n c total : Nat} {rs : List Row} {s : Scan} (hn : 0 < n) (hs : Scanned n rs s) :
    let p : Profile := ⟨n, headsIn s.2.1 n, c, total⟩
    p.Valid ∧ Agrees p (Tree.build s.2.1 c) := by
  intro p
  refine ⟨⟨List.pairwise_lt_range.filter _, ?_, ?_⟩, build_refines (p := p) s.2.1 hs.size ?_⟩
  · refine List.mem_filter.mpr ⟨List.mem_range.mpr hn, (hs.start 0 hn).mpr fun r hr l => ?_⟩
    rw [hs.chain r hr l]
    omega
  · exact fun r hr => List.mem_range.mp (List.mem_filter.mp hr).1
  · show _ = headsIn s.2.1 n
    rw [hs.size]
    rfl

/-- What the second pass works with. -/
private structure Frame where
  index : LookupIndex
  sample : Row
  base : Nat
  half : Nat
  tree : Tree.Layout
  /-- The carrier of an edge. -/
  kind : Tree.Edge → StageKind
  /-- The bytes of an edge's stripe. -/
  bytes : Tree.Edge → Nat
  /-- The flows that an edge waits for within the group. -/
  inner : Tree.Edge → List Nat
  /-- The hosts at which an edge's ACK and its delivery end the collective. -/
  role : Tree.Edge → Nat × Option Nat × Option Nat

private def Frame.own (F : Frame) (id : Nat) : Bool := decide (F.base ≤ id) && decide (id < F.base + 2 * F.half)

/-- A row's waits outside the group: ACKs, deliveries and their bytes. -/
private def Frame.outer (F : Frame) (e : Tree.Edge) (row : Row) : Recursive.Waits Nat :=
  (row.localPredecessors, row.inboundPredecessors.filter (not ∘ F.own),
    row.inboundPredecessorBytes - F.bytes e * (F.tree.waits e).2.length)

private def Frame.gate (F : Frame) (i : Nat) (e : Tree.Edge) : Recursive.Waits Nat :=
  match F.index.byFlow.get? (F.base + i) with
  | some row => F.outer e row
  | none => ([], [], 0)

private def Frame.Logged (F : Frame) (e : Tree.Edge) (row : Row) : Prop :=
  (sameGroup F.sample row = true ∧ row.stageKind = F.kind e ∧ row.collectivePhase = some e.phase ∧
    row.channel = e.channel ∧ row.rank = e.source ∧ row.step = e.step F.sample.groupSize) ∧
  (row.inboundPredecessors.filter F.own = F.inner e ∧
    (∀ id ∈ row.localPredecessors, F.own id = false) ∧
    F.bytes e * (F.tree.waits e).2.length ≤ row.inboundPredecessorBytes) ∧
  if (F.tree.waits e).1 then
    checkEntryPredecessors F.index.entryLookups { row with
      inboundPredecessors := (F.outer e row).2.1, inboundPredecessorBytes := (F.outer e row).2.2 } = .ok ()
  else F.outer e row = ([], [], 0)

private def Frame.Holds (F : Frame) (i : Nat) (e : Tree.Edge) : Prop :=
  (e.phase = .reduce → ∃ d, F.index.delivered.get? (F.base + i) = some d ∧
    d.causeKind = (F.kind e).carrier ∧ d.causeTotalBytes = F.bytes e ∧
    (F.kind e = .notify → d.causeCollectiveId = some F.sample.collectiveId)) ∧
  match F.index.byFlow.get? (F.base + i) with
  | some row => F.Logged e row
  | none => e.phase = .reduce ∧ (F.tree.waits e).2 = []

/-- The exit slots that an edge fills: its ACK at the source, and a delivered result. -/
private def Frame.slots (F : Frame) (e : Tree.Edge) : List (Nat × Nat) :=
  ((F.role e).2.1.toList ++ (F.role e).2.2.toList).map fun h => ((F.role e).1, h)

private structure Frame.Passed (F : Frame) (before : ExchangeExits) (order done : List Tree.Edge)
    (entries : Std.HashMap Nat (Recursive.Waits Nat)) (logged : Nat) (exits : ExchangeExits)
    (s : Std.Legacy.Range) : Prop where
  place : s = [done.length:order.length]
  each : ∀ i (hi : i < done.length), F.Holds i done[i]
  count : logged = ((List.range done.length).filter fun i =>
    (F.index.byFlow.get? (F.base + i)).isSome).length
  entry : ∀ i (hi : i < done.length), (F.tree.waits done[i]).1 = true →
    entries.get? done[i].source = some (F.gate i done[i])
  role : ∀ i (hi : i < done.length), (ExchangeExits.roles exits).get? (F.base + i) = some (F.role done[i])
  fresh : ∀ i < done.length, (ExchangeExits.roles before).get? (F.base + i) = none
  other : ∀ id, id < F.base ∨ F.base + done.length ≤ id →
    (ExchangeExits.roles exits).get? id = (ExchangeExits.roles before).get? id
  slot : ∀ key, (ExchangeExits.counts exits).getD key 0 =
    (ExchangeExits.counts before).getD key 0 + (done.flatMap F.slots).count key

private theorem counted (group : Nat) (hs : List Nat) (m : Std.HashMap (Nat × Nat) Nat) {out}
    (h : (forIn hs m fun host counts => pure (.yield (counts.insert (group, host)
      (counts.getD (group, host) 0 + 1))) : Except String (Std.HashMap (Nat × Nat) Nat)) = .ok out)
    (key : Nat × Nat) :
    out.getD key 0 = m.getD key 0 + (hs.map fun h => (group, h)).count key := by
  induction hs generalizing m with
  | nil => cases h; simp
  | cons x hs ih =>
    rw [List.forIn_cons] at h
    rw [ih _ h, Std.HashMap.getD_insert, List.map_cons, List.count_cons]
    by_cases e : (group, x) = key
    · subst e; simp; omega
    · simp [e]

private theorem Frame.Passed.snoc {F : Frame} {order done : List Tree.Edge} {e : Tree.Edge}
    {entries entries' : Std.HashMap Nat (Recursive.Waits Nat)} {logged logged' : Nat}
    {before exits exits' : ExchangeExits}
    {s : Std.Legacy.Range} (h : F.Passed before order done entries logged exits s) (ok : F.Holds done.length e)
    (hl : logged' = logged + if (F.index.byFlow.get? (F.base + done.length)).isSome then 1 else 0)
    (he : (F.tree.waits e).1 = true →
      entries.getD e.source (F.gate done.length e) = F.gate done.length e ∧
        entries' = entries.insert e.source (F.gate done.length e))
    (hne : ¬ (F.tree.waits e).1 = true → entries' = entries)
    (hf : (ExchangeExits.roles exits).contains (F.base + done.length) = false)
    (hr : ExchangeExits.roles exits' = (ExchangeExits.roles exits).insert (F.base + done.length) (F.role e))
    (hc : ∀ key, (ExchangeExits.counts exits').getD key 0 =
      (ExchangeExits.counts exits).getD key 0 + (F.slots e).count key) :
    F.Passed before order (done ++ [e]) entries' logged' exits' [done.length + 1:order.length] := by
  have at_ : ∀ {P : Nat → Tree.Edge → Prop}, (∀ i (hi : i < done.length), P i done[i]) → P done.length e →
      ∀ i (hi : i < (done ++ [e]).length), P i (done ++ [e])[i] := by
    intro P h1 h2 i hi
    by_cases lt : i < done.length
    · rw [List.getElem_append_left lt]; exact h1 i lt
    · have : i = done.length := by simp at hi; omega
      subst this
      simpa using h2
  refine ⟨by simp, at_ h.each ok, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, h.count, List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.length_append]
    by_cases b : (F.index.byFlow.get? (F.base + done.length)).isSome = true
    · rw [ite_eq_left b, List.filter_cons, ite_eq_left b]; rfl
    · rw [ite_eq_right b, List.filter_cons, ite_eq_right b]; rfl
  · refine at_ (P := fun i x => (F.tree.waits x).1 = true → entries'.get? x.source = some (F.gate i x)) ?_ ?_
    · intro i hi w
      have old := h.entry i hi w
      by_cases b : (F.tree.waits e).1 = true
      · obtain ⟨same, rfl⟩ := he b
        rw [Std.HashMap.get?_eq_getElem?] at old ⊢
        rw [Std.HashMap.getElem?_insert]
        by_cases eq : e.source = done[i].source
        · rw [ite_eq_left (by simpa using eq)]
          rw [Std.HashMap.getD_eq_getD_getElem?, eq, old, Option.getD_some] at same
          rw [same]
        · rw [ite_eq_right (by simpa using eq)]; exact old
      · rw [hne b]; exact old
    · intro w
      rw [(he w).2, Std.HashMap.get?_eq_getElem?]
      simp
  · refine at_ (P := fun i x => (ExchangeExits.roles exits').get? (F.base + i) = some (F.role x)) ?_ ?_
    · intro i hi
      have old := h.role i hi
      rw [Std.HashMap.get?_eq_getElem?] at old ⊢
      rw [hr, Std.HashMap.getElem?_insert, ite_eq_right (by simp; omega)]
      exact old
    · rw [hr, Std.HashMap.get?_eq_getElem?]; simp
  · intro i hi
    by_cases lt : i < done.length
    · exact h.fresh i lt
    · have : i = done.length := by simp at hi; omega
      subst this
      rw [← h.other _ (Or.inr (Nat.le_refl _)), Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.getElem?_eq_none (by rw [← Std.HashMap.contains_iff_mem, hf]; simp)
  · intro id hid
    rw [List.length_append, List.length_singleton] at hid
    rw [← h.other id (by omega), hr, Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_insert, ite_eq_right (by simp; omega)]
  · intro key
    rw [hc, h.slot, List.flatMap_append, List.count_append]
    simp [Nat.add_assoc]

/-! ## What an accepted group means -/

/-- The flow of edge `e` in a group whose interval starts at `base`. -/
def flow (p : Profile) (base : Nat) (e : Edge) : Nat := base + (TreeWitness.sorted p).idxOf e

/-- The group's own flow IDs. -/
def inside (p : Profile) (base id : Nat) : Bool :=
  decide (base ≤ id) && decide (id < base + (edges p).length)

/-- What a row waits for beyond the edges of its group: ACKs, deliveries and their bytes. -/
def beyond (p : Profile) (base : Nat) (e : Edge) (row : Row) : Recursive.Waits Nat :=
  (row.localPredecessors, row.inboundPredecessors.filter (not ∘ inside p base),
    row.inboundPredecessorBytes - (e.stripe p).2 * (e.waits p).length)

/-- The carrier of edge `e`: a local link's notification, or the group's transport. -/
def carried (p : Profile) (transport : StageKind) (e : Edge) : StageKind :=
  if e.child ∈ p.heads then transport else .notify

/-- The row is edge `e` of the group. Inside the group it waits for exactly the edges that the
specification names. A relay waits for nothing else. Any other send may also wait for the group's
entry, which `checkEntryPredecessors` judges. -/
structure RowOf (index : LookupIndex) (sample : Row) (p : Profile) (base : Nat) (transport : StageKind)
    (e : Edge) (row : Row) : Prop where
  group : sameGroup sample row = true
  carrier : row.stageKind = carried p transport e
  phase : row.collectivePhase = some (if e.down then .broadcast else .reduce)
  channel : row.channel = e.channel
  rank : row.rank = e.source p
  step : row.step = e.step p
  within : row.inboundPredecessors.filter (inside p base) = ((e.waits p).map (flow p base)).mergeSort
  acks : ∀ id ∈ row.localPredecessors, inside p base id = false
  bytes : (e.stripe p).2 * (e.waits p).length ≤ row.inboundPredecessorBytes
  entry : if e.entry p then
      checkEntryPredecessors index.entryLookups { row with
        inboundPredecessors := (beyond p base e row).2.1
        inboundPredecessorBytes := (beyond p base e row).2.2 } = .ok ()
    else beyond p base e row = ([], [], 0)

/-- The members are a run of the double tree `p`. Its flow IDs start at `base`, `host` places the
ranks, and `enter` gives each rank's entry waits. -/
structure Runs (index : LookupIndex) (sample : Row) (members : List Row) (p : Profile) (base : Nat)
    (host : Nat → Nat) (transport : StageKind) (enter : Nat → Recursive.Waits Nat) : Prop where
  shape : p = profileOf sample p.heads
  valid : p.Valid
  room : base + (edges p).length ≤ 2 ^ 64
  /-- The log decides the node boundaries: a rank is a node's first unless a channel-zero
  broadcast reaches it by a notification. -/
  heads : ∀ r < p.ranks, r ∈ p.heads ↔ ∀ x ∈ members, local0 x = true → aim p.ranks x ≠ r
  placed : ∀ x ∈ members, x.nodeId = host x.rank ∧ x.targetNode = host (aim p.ranks x)
  apart : ∀ a b, a < p.ranks → b < p.ranks → host a = host b → a = b
  /-- Every reduction is delivered, whether or not its release is logged. -/
  reduced : ∀ e ∈ edges p, e.down = false → ∃ d, index.delivered.get? (flow p base e) = some d ∧
    d.causeKind = (carried p transport e).carrier ∧ d.causeTotalBytes = (e.stripe p).2 ∧
    (carried p transport e = .notify → d.causeCollectiveId = some sample.collectiveId)
  logged : ∀ e ∈ edges p, ∀ row, index.byFlow.get? (flow p base e) = some row →
    RowOf index sample p base transport e row
  /-- An edge without a row is a leaf's reduction. -/
  silent : ∀ e ∈ edges p, index.byFlow.get? (flow p base e) = none → e.down = false ∧ e.waits p = []
  entered : ∀ e ∈ edges p, e.entry p = true → enter (e.source p) =
    match index.byFlow.get? (flow p base e) with
    | some row => beyond p base e row
    | none => ([], [], 0)
  complete : ∀ x ∈ members, ∃ e ∈ edges p, x.flowId = flow p base e

private def frame (index : LookupIndex) (sample : Row) (c : Nat) (s : Scan)
    (table : Std.HashMap Tree.Edge Nat) : Frame :=
  let tree := Tree.build s.2.1 c
  { index, sample, base := s.1 - (sample.groupSize - 1) * c, half := (sample.groupSize - 1) * c, tree
    kind := fun e => if s.2.1[if e.phase == .reduce then e.source else e.target]! = true then
      s.2.2.2.2.getD .tcp else .notify
    bytes := fun e => (chunkBounds sample.declaredTotalBytes c e.channel).2
    inner := fun e => ((tree.waits e).2.map fun w => table.getD w (maxU64 + 1)).mergeSort (· ≤ ·)
    role := fun e => (sample.collectiveId, some (s.2.2.1.getD e.source 0),
      if e.phase == .reduce then none else s.2.2.1.get? e.target) }

private theorem checkTreeGroup_steps (index : LookupIndex) (sample : Row) (members : List Row)
    (exits out : ExchangeExits) {c : Nat} (hShape : sample.groupStages = 2 * (sample.groupSize - 1) * c)
    (hFits : Tree.fits sample.groupSize c sample.declaredTotalBytes = true)
    (h : checkTreeGroup index sample members exits = .ok out) :
    ∃ (s : Scan) (table : Std.HashMap Tree.Edge Nat) (entries : Std.HashMap Nat (Recursive.Waits Nat))
        (range : Std.Legacy.Range),
      let p : Profile := ⟨sample.groupSize, headsIn s.2.1 sample.groupSize, c, sample.declaredTotalBytes⟩
      let order := (TreeWitness.sorted p).map (wire p)
      Scanned sample.groupSize members s ∧ s.2.2.1.size = sample.groupSize ∧
        (sample.groupSize - 1) * c ≤ s.1 ∧ s.1 + (sample.groupSize - 1) * c ≤ maxU64 + 1 ∧
        (∀ w ∈ order, table.getD w (maxU64 + 1) = s.1 - (sample.groupSize - 1) * c + order.idxOf w) ∧
        (frame index sample c s table).Passed exits order order entries members.length out range := by
  have hn : 2 ≤ sample.groupSize := by
    simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq] at hFits
    omega
  have hHalf : sample.groupStages / 2 = (sample.groupSize - 1) * c := by
    rw [hShape, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  revert h
  change Tells out _ _
  unfold checkTreeGroup
  iterate 3 step_value
  refine asks fun _ => ?_
  iterate 5 step_value
  refine then_ fun st hScan => ?_
  have scanned : Scanned sample.groupSize members st := by
    refine loop (Scanned sample.groupSize) members (fun done row rest s t eq hs => ?_) (empty_scan _) hScan
    obtain ⟨fd, starts, hosts, seen, tr⟩ := s
    change Tells t _ _
    dsimp -zeta only
    iterate 9 step_value
    refine then_ fun st hSeats => ?_
    have seated : Seated (seats sample.groupSize (done ++ [row])) st.1 st.2 := by
      have := loop (fun some st => Seated (seats sample.groupSize done ++ some) st.1 st.2) _
        (fun some x more s t _ hs ht => by
          obtain ⟨s', e, h'⟩ := hs.snoc x.1 x.2 t _ _ _ ht
          exact ⟨s', e, by rw [← List.append_assoc]; exact h'⟩)
        (by rw [List.append_nil]; exact hs.seated) hSeats
      simpa [seats, aim] using this
    obtain ⟨hosts', seen'⟩ := st
    dsimp -zeta only
    iterate 2 step_value
    step_let go hGo
    have finish : ∀ tr', (row.stageKind ≠ .notify → tr.all (· == row.stageKind) = true ∧
        tr' = some row.stageKind) → (row.stageKind = .notify → tr' = tr) →
        Tells t (∃ s', t = ForInStep.yield s' ∧ Scanned sample.groupSize (done ++ [row]) s') (go () tr') := by
      intro tr' k1 k2
      rw [hGo]
      dsimp -zeta only
      by_cases hd : down row = true
      · refine GuardStep.yes hd ?_
        step_value
        by_cases hl : (row.channel == 0 && row.stageKind == StageKind.notify) = true
        · refine GuardStep.yes hl ?_
          have l : local0 row = true := by unfold local0; rw [hd, hl]; rfl
          refine asks fun hc => fun e => ?_
          cases e
          exact ⟨_, rfl, scan_step _ _ _ _ hs seated (by rw [ite_eq_left hd]) (by rw [ite_eq_left l]; rfl)
            (fun _ => beq_iff_eq.mp hc) k1 k2⟩
        · refine GuardStep.no hl fun e => ?_
          have l : ¬ local0 row = true := by unfold local0; rw [hd]; simpa using hl
          cases e
          exact ⟨_, rfl, scan_step _ _ _ _ hs seated (by rw [ite_eq_left hd]) (by rw [ite_eq_right l])
            (fun l' => absurd l' l) k1 k2⟩
      · refine GuardStep.no hd fun e => ?_
        have l : ¬ local0 row = true := by unfold local0; simp [hd]
        cases e
        exact ⟨_, rfl, scan_step _ _ _ _ hs seated (by rw [ite_eq_right hd]) (by rw [ite_eq_right l])
          (fun l' => absurd l' l) k1 k2⟩
    clear hGo
    by_cases hk : row.stageKind = .notify
    · refine GuardStep.no (by simp [hk]) ?_
      exact finish tr (fun ne => absurd hk ne) fun _ => rfl
    · refine GuardStep.yes (by simpa using hk) ?_
      refine asks fun all => ?_
      exact finish _ (fun _ => ⟨all, rfl⟩) fun e => absurd e hk
  obtain ⟨fd, starts, hosts, seen, tr⟩ := st
  dsimp -zeta only
  repeat step_value
  refine asks fun hTop => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hTop
  obtain ⟨⟨hSize, hLow⟩, hRoom⟩ := hTop
  obtain ⟨valid, agrees⟩ := rebuilt (c := c) (total := sample.declaredTotalBytes) (by omega) scanned
  dsimp only at valid agrees
  have hC : sample.groupStages / 2 / (sample.groupSize - 1) = c := by
    rw [hHalf, Nat.mul_div_cancel_left _ (by omega)]
  rw [hC]
  generalize hp : (⟨sample.groupSize, headsIn starts sample.groupSize, c, sample.declaredTotalBytes⟩ : Profile) = p
    at valid agrees
  have hRanks : p.ranks = sample.groupSize := by rw [← hp]
  step_let base hBase
  step_let own hOwn
  step_let tree hTree
  rw [← hTree] at agrees
  step_let order hOrder
  have hOrd : order.toList = (TreeWitness.sorted p).map (wire p) := by
    rw [hOrder, ← hRanks]; exact agrees.observer_order valid
  have hNodup : order.toList.Nodup := by
    rw [hOrder, ← hRanks]
    exact (agrees.order valid).1.nodup_iff.mpr
      ((edges_nodup p).map _ fun e f ne eq => ne (wire_injective p e f eq))
  have hLen : order.toList.length = 2 * ((sample.groupSize - 1) * c) := by
    rw [hOrder, ← hRanks, (agrees.order valid).1.length_eq, List.length_map, edges_length valid,
      Nat.mul_assoc, show p.channels = c by rw [← hp]]
  iterate 2 step_value
  refine then_ fun st hIds => ?_
  rw [← Array.forIn_toList] at hIds
  have ids : ∀ w ∈ order.toList, st.1.getD w (maxU64 + 1) = base + order.toList.idxOf w := by
    have := loop (fun done (s : Std.HashMap Tree.Edge Nat × Std.Legacy.Range) =>
        s.2 = [done.length:order.size] ∧ ∀ w ∈ done, s.1.getD w (maxU64 + 1) = base + done.idxOf w)
      order.toList (fun done x rest s t eq hs ht => ?_) ⟨rfl, by simp⟩ hIds
    · exact this.2
    · obtain ⟨ids, range⟩ := s
      obtain ⟨hr, hi⟩ := hs
      dsimp only at hr hi ht
      have lt : done.length < order.size := by
        rw [← Array.length_toList, eq]; simp
      rw [next_index lt range hr] at ht
      cases ht
      refine ⟨_, rfl, by simp, fun w hw => ?_⟩
      have fresh : x ∉ done := by
        rw [eq] at hNodup
        exact fun hx => (List.nodup_append.mp hNodup).2.2 x hx x List.mem_cons_self rfl
      dsimp only
      rw [Std.HashMap.getD_insert]
      rcases List.mem_append.mp hw with hw | hw
      · have ne : x ≠ w := fun e => fresh (e ▸ hw)
        rw [ite_eq_right (by simpa using ne), hi w hw, List.idxOf_append, ite_eq_left hw]
      · cases List.mem_singleton.mp hw
        rw [ite_eq_left (by simp), List.idxOf_append, ite_eq_right fresh]
        simp
  obtain ⟨table, _⟩ := st
  dsimp only at ids
  dsimp -zeta only
  iterate 5 step_value
  refine then_ fun st hRun => ?_
  rw [← Array.forIn_toList] at hRun
  let F : Frame :=
    { index, sample, base, half := (sample.groupSize - 1) * c, tree
      kind := fun e => if starts[if e.phase == .reduce then e.source else e.target]! = true then
        tr.getD .tcp else .notify
      bytes := fun e => (chunkBounds sample.declaredTotalBytes c e.channel).2
      inner := fun e => ((tree.waits e).2.map fun w => table.getD w (maxU64 + 1)).mergeSort (· ≤ ·)
      role := fun e => (sample.collectiveId, some (hosts.getD e.source 0),
        if e.phase == .reduce then none else hosts.get? e.target) }
  have ownEq : own = F.own := by
    funext id
    rw [hOwn]
    have : fd + sample.groupStages / 2 = base + 2 * ((sample.groupSize - 1) * c) := by omega
    show (decide _ && decide _) = _
    rw [this]; rfl
  have passed : F.Passed exits order.toList order.toList st.1 st.2.1 st.2.2.1 st.2.2.2 := by
    refine loop (fun done s => F.Passed exits order.toList done s.1 s.2.1 s.2.2.1 s.2.2.2) order.toList
      (fun done e rest s t eq hs => ?_) ?_ hRun
    · obtain ⟨entries, logged, ex, range⟩ := s
      have hPlace := hs.place
      dsimp only at hPlace
      have lt : done.length < order.toList.length := by rw [eq]; simp
      change Tells t _ _
      dsimp -zeta only
      iterate 6 step_value
      rw [next_index lt range hPlace]
      dsimp -zeta only
      iterate 6 step_value
      step_let body hBody
      have atBody : (e.phase = .reduce → ∃ d, index.delivered.get? (base + done.length) = some d ∧
          d.causeKind = (F.kind e).carrier ∧ d.causeTotalBytes = F.bytes e ∧
          (F.kind e = .notify → d.causeCollectiveId = some sample.collectiveId)) →
          Tells t (∃ s', t = ForInStep.yield s' ∧
            F.Passed exits order.toList (done ++ [e]) s'.1 s'.2.1 s'.2.2.1 s'.2.2.2) (body ()) := by
        intro hDel
        rw [hBody]
        dsimp -zeta only
        step_value
        step_let keep hKeep
        have atKeep : ∀ logged' ex' g, (ExchangeExits.roles ex' = ExchangeExits.roles ex ∧
            ExchangeExits.counts ex' = ExchangeExits.counts ex) → F.Holds done.length e → g = F.gate done.length e →
            logged' = logged + (if (index.byFlow.get? (base + done.length)).isSome then 1 else 0) →
            Tells t (∃ s', t = ForInStep.yield s' ∧
              F.Passed exits order.toList (done ++ [e]) s'.1 s'.2.1 s'.2.2.1 s'.2.2.2) (keep () logged' ex' g) := by
          intro logged' ex' g ⟨hx, hx'⟩ ok hg hl
          rw [hKeep]
          dsimp -zeta only
          step_let store hStore
          have atStore : ∀ entries', ((tree.waits e).1 = true → entries.getD e.source g = g ∧
              entries' = entries.insert e.source g) → (¬ (tree.waits e).1 = true → entries' = entries) →
              Tells t (∃ s', t = ForInStep.yield s' ∧
                F.Passed exits order.toList (done ++ [e]) s'.1 s'.2.1 s'.2.2.1 s'.2.2.2) (store () entries') := by
            intro entries' he hne
            rw [hStore]
            dsimp -zeta only
            iterate 3 step_value
            refine asks fun hf => ?_
            step_value
            refine then_ fun counts hCounts => fun eq => ?_
            cases eq
            refine ⟨_, rfl, hs.snoc ok hl (by rw [← hg]; exact he) hne ?_ ?_ ?_⟩
            · rw [← hx]; simpa using hf
            · rw [← hx]
            · intro key
              have := counted _ _ _ hCounts key
              rw [hx'] at this
              refine this.trans (congrArg _ (congrArg _ ?_))
              rfl
          clear hStore
          by_cases w : (tree.waits e).1 = true
          · refine GuardStep.yes w ?_
            refine asks fun same => ?_
            step_value
            exact atStore _ (fun _ => ⟨by simpa using same, rfl⟩) fun no => absurd w no
          · refine GuardStep.no w ?_
            exact atStore _ (fun yes => absurd yes w) fun _ => rfl
        clear hKeep
        cases hRow : index.byFlow.get? (base + done.length) with
        | none =>
          refine asks fun leaf => ?_
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at leaf
          refine atKeep _ _ _ ⟨rfl, rfl⟩ ⟨hDel, ?_⟩ ?_ ?_
          · show match index.byFlow.get? (base + done.length) with | some _ => _ | none => _
            rw [hRow]; exact leaf
          · show _ = match index.byFlow.get? (base + done.length) with | some _ => _ | none => _
            rw [hRow]
          · rw [hRow]; rfl
        | some row =>
          dsimp -zeta only
          step_value
          refine asks fun hAt => ?_
          step_value
          rw [List.partition_eq_filter_filter]
          dsimp -zeta only
          step_value
          refine asks fun hWait => ?_
          iterate 2 step_value
          have atRow : F.outer e row = (row.localPredecessors, row.inboundPredecessors.filter (not ∘ own),
              row.inboundPredecessorBytes - F.bytes e * (tree.waits e).2.length) := by rw [ownEq]; rfl
          have gateEq : F.gate done.length e = F.outer e row := by
            show (match index.byFlow.get? (base + done.length) with | some _ => _ | none => _) = _
            rw [hRow]
          have place : sameGroup F.sample row = true ∧ row.stageKind = F.kind e ∧
              row.collectivePhase = some e.phase ∧ row.channel = e.channel ∧ row.rank = e.source ∧
              row.step = e.step F.sample.groupSize := by
            obtain ⟨hAt, h6⟩ := (Bool.and_eq_true _ _).mp hAt
            obtain ⟨hAt, h5⟩ := (Bool.and_eq_true _ _).mp hAt
            obtain ⟨hAt, h4⟩ := (Bool.and_eq_true _ _).mp hAt
            obtain ⟨hAt, h3⟩ := (Bool.and_eq_true _ _).mp hAt
            obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hAt
            exact ⟨h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4, beq_iff_eq.mp h5, beq_iff_eq.mp h6⟩
          have waits : row.inboundPredecessors.filter F.own = F.inner e ∧
              (∀ id ∈ row.localPredecessors, F.own id = false) ∧
              F.bytes e * (F.tree.waits e).2.length ≤ row.inboundPredecessorBytes := by
            rw [← ownEq]
            obtain ⟨hWait, h3⟩ := (Bool.and_eq_true _ _).mp hWait
            obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hWait
            exact ⟨beq_iff_eq.mp h1, fun id hid => by simpa using List.all_eq_true.mp h2 id hid,
              of_decide_eq_true h3⟩
          have holds : (if (F.tree.waits e).1 then
                checkEntryPredecessors F.index.entryLookups { row with
                  inboundPredecessors := (F.outer e row).2.1,
                  inboundPredecessorBytes := (F.outer e row).2.2 } = .ok ()
              else F.outer e row = ([], [], 0)) → F.Holds done.length e := by
            intro hEntry
            refine ⟨hDel, ?_⟩
            show match index.byFlow.get? (base + done.length) with | some _ => _ | none => _
            rw [hRow]
            exact ⟨place, waits, hEntry⟩
          have counted : logged + 1 = logged +
              (if (index.byFlow.get? (base + done.length)).isSome then 1 else 0) := by rw [hRow]; rfl
          by_cases w : (tree.waits e).1 = true
          · refine GuardStep.yes w ?_
            refine then_ fun _ hCheck => ?_
            refine then_ fun ex' hEx => ?_
            have kept : ExchangeExits.roles ex' = ExchangeExits.roles ex ∧
                ExchangeExits.counts ex' = ExchangeExits.counts ex := by
              refine loop (fun _ (x : ExchangeExits) => ExchangeExits.roles x = ExchangeExits.roles ex ∧
                ExchangeExits.counts x = ExchangeExits.counts ex) _ (fun _ prev _ x t _ hx ht => ?_)
                ⟨rfl, rfl⟩ hEx
              revert ht
              change Tells t _ _
              step_value
              split
              · intro ht; cases ht; exact ⟨_, rfl, hx⟩
              · intro ht; cases ht; exact ⟨_, rfl, hx⟩
            refine atKeep _ _ _ kept (holds ?_) (by rw [gateEq, atRow]) counted
            rw [ite_eq_left (show (F.tree.waits e).1 = true from w), atRow]
            exact hCheck
          · refine GuardStep.no w ?_
            refine asks fun hNone => ?_
            refine atKeep _ _ _ ⟨rfl, rfl⟩ (holds ?_) (by rw [gateEq, atRow]) counted
            rw [ite_eq_right (show ¬ (F.tree.waits e).1 = true from w), atRow]
            exact beq_iff_eq.mp hNone
      clear hBody
      by_cases up : (e.phase == .reduce) = true
      · refine GuardStep.yes up ?_
        refine then_ fun d hd => ?_
        refine asks fun ok => atBody fun _ => ⟨d, ?_, ?_⟩
        · unfold LeanGuard.Shared.requireSome at hd
          cases hg : index.delivered.get? (base + done.length) with
          | none => rw [hg] at hd; cases hd
          | some _ => rw [hg] at hd; cases hd; rfl
        · obtain ⟨ok, ok3⟩ := (Bool.and_eq_true _ _).mp ok
          obtain ⟨ok1, ok2⟩ := (Bool.and_eq_true _ _).mp ok
          exact ⟨beq_iff_eq.mp ok1, beq_iff_eq.mp ok2, fun k =>
            ((Bool.or_eq_true _ _).mp ok3).elim (fun no => absurd k (bne_iff_ne.mp no)) beq_iff_eq.mp⟩
      · refine GuardStep.no up (atBody fun r => absurd (by rw [r]; rfl) up)
    · exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨entries, logged, ex, range⟩ := st
  dsimp -zeta only
  repeat step_value
  refine asks fun hAllLogged => fun eq => ?_
  cases eq
  have hBase' : base = fd - (sample.groupSize - 1) * c := by rw [hBase, hHalf]
  refine ⟨(fd, starts, hosts, seen, tr), table, entries, range, ?_⟩
  dsimp only
  rw [hp, ← hOrd, ← hBase', ← beq_iff_eq.mp hAllLogged]
  refine ⟨scanned, hSize, by omega, by omega, ids, ?_⟩
  have : F = frame index sample c (fd, starts, hosts, seen, tr) table := by
    unfold frame
    dsimp only
    rw [← hBase', ← hTree]
  rw [← this]
  exact passed

/-- The group records who may wait for each edge: its ACK at the source, and a broadcast's delivery
at the target. It counts those exits at each host. -/
structure Exits (sample : Row) (p : Profile) (base : Nat) (host : Nat → Nat)
    (before after : ExchangeExits) : Prop where
  fresh : ∀ e ∈ edges p, (ExchangeExits.roles before).get? (flow p base e) = none
  role : ∀ e ∈ edges p, (ExchangeExits.roles after).get? (flow p base e) =
    some (sample.collectiveId, some (host (e.source p)), if e.down then some (host (e.target p)) else none)
  other : ∀ id, inside p base id = false →
    (ExchangeExits.roles after).get? id = (ExchangeExits.roles before).get? id
  count : ∀ r < p.ranks, (ExchangeExits.counts after).getD (sample.collectiveId, host r) 0 =
    (ExchangeExits.counts before).getD (sample.collectiveId, host r) 0 +
      ((sent p r).length + (received p r).length)
  apart : ∀ g h, g ≠ sample.collectiveId →
    (ExchangeExits.counts after).getD (g, h) 0 = (ExchangeExits.counts before).getD (g, h) 0

private theorem pigeon {n : Nat} {xs : List Nat} (nd : xs.Nodup) (lt : ∀ x ∈ xs, x < n)
    (len : xs.length = n) {r : Nat} (hr : r < n) : r ∈ xs := by
  refine Classical.byContradiction fun no => ?_
  have := (List.nodup_cons.mpr ⟨no, nd⟩).length_le_of_subset (l₂ := List.range n) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_range.mpr hr
    · exact List.mem_range.mpr (lt x hx))
  simp only [List.length_cons, List.length_range] at this
  omega

theorem group_sound (index : LookupIndex) (sample : Row) (members : List Row) (before after : ExchangeExits)
    (hStages : sample.groupStages = 2 * (sample.groupSize - 1) * (sample.groupStages / (2 * (sample.groupSize - 1))))
    (hFits : Tree.fits sample.groupSize (sample.groupStages / (2 * (sample.groupSize - 1)))
      sample.declaredTotalBytes = true)
    (hRank : ∀ x ∈ members, x.rank < sample.groupSize)
    (hAll : ∀ id x, index.byFlow.get? id = some x → sameGroup sample x = true → x ∈ members ∧ x.flowId = id)
    (h : checkTreeGroup index sample members before = .ok after) :
    ∃ p base host transport enter, Runs index sample members p base host transport enter ∧
      Exits sample p base host before after := by
  have hn : 2 ≤ sample.groupSize := by
    simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq] at hFits
    omega
  obtain ⟨s, table, entries, range, scan, size, low, room, ids, passed⟩ :=
    checkTreeGroup_steps index sample members before after hStages hFits h
  generalize hc : sample.groupStages / (2 * (sample.groupSize - 1)) = c at *
  obtain ⟨valid, agrees⟩ := rebuilt (c := c) (total := sample.declaredTotalBytes) (by omega) scan
  generalize hp : (⟨sample.groupSize, headsIn s.2.1 sample.groupSize, c, sample.declaredTotalBytes⟩ : Profile) = p
    at valid agrees ids passed
  have hRanks : p.ranks = sample.groupSize := by rw [← hp]
  have hTotal : p.total = sample.declaredTotalBytes := by rw [← hp]
  have hChannels : p.channels = c := by rw [← hp]
  have hEdges : (edges p).length = 2 * ((sample.groupSize - 1) * c) := by
    rw [edges_length valid, hRanks, hChannels, Nat.mul_assoc]
  generalize hb : s.1 - (sample.groupSize - 1) * c = base at ids
  generalize hF : frame index sample c s table = F at passed
  have fTree : F.tree = Tree.build s.2.1 c := by rw [← hF]; rfl
  have fBase : F.base = base := by rw [← hF, ← hb]; rfl
  have fIndex : F.index = index := by rw [← hF]; rfl
  have fSample : F.sample = sample := by rw [← hF]; rfl
  have fOwn : F.own = inside p base := by
    funext id
    show (decide (F.base ≤ id) && decide (id < F.base + 2 * F.half)) = _
    rw [fBase, show F.half = (sample.groupSize - 1) * c by rw [← hF]; rfl]
    unfold inside
    rw [hEdges]
  have perm : (TreeWitness.sorted p).Perm (edges p) := List.mergeSort_perm _ _
  -- Edge `e` sits at position `idxOf e` of the rebuilt order.
  have at_ : ∀ {P : Nat → Tree.Edge → Prop},
      (∀ i (hi : i < ((TreeWitness.sorted p).map (wire p)).length), P i ((TreeWitness.sorted p).map (wire p))[i]) →
      ∀ e ∈ edges p, P ((TreeWitness.sorted p).idxOf e) (wire p e) := by
    intro P hP e he
    have hi := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr he)
    have := hP _ (by rw [List.length_map]; exact hi)
    rwa [List.getElem_map, List.getElem_idxOf] at this
  have waiting : ∀ e ∈ edges p, F.tree.waits (wire p e) = (e.entry p, (e.waits p).reverse.map (wire p)) := by
    intro e he; rw [fTree]; exact agrees.waits valid he
  have waitLen : ∀ e ∈ edges p, (F.tree.waits (wire p e)).2.length = (e.waits p).length := by
    intro e he; rw [waiting e he]; simp
  have bytes : ∀ e, F.bytes (wire p e) = (e.stripe p).2 := by
    intro e
    rw [← hF]
    show (chunkBounds sample.declaredTotalBytes c e.channel).2 = _
    rw [← hTotal, ← hChannels]; rfl
  have inner : ∀ e ∈ edges p, F.inner (wire p e) = ((e.waits p).map (flow p base)).mergeSort := by
    intro e he
    have eq := agrees.wait_ids valid he base
    rw [agrees.observer_order valid] at eq
    refine Eq.trans ?_ eq
    have step : ∀ w ∈ ((Tree.build s.2.1 c).waits (wire p e)).2, table.getD w (maxU64 + 1) =
        base + ((TreeWitness.sorted p).map (wire p)).idxOf w := by
      intro w hw
      rw [agrees.waits valid he] at hw
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
      exact ids _ (List.mem_map_of_mem
        (perm.mem_iff.mpr (waits_decrease valid he (List.mem_reverse.mp hf)).1))
    rw [← hF]
    exact congrArg (fun l => List.mergeSort l) (List.map_congr_left step)
  have kind : ∀ e ∈ edges p, F.kind (wire p e) = carried p (s.2.2.2.2.getD .tcp) e := by
    intro e he
    have lt := (mem_edges.mp he).2.1
    have child : (if (wire p e).phase == .reduce then (wire p e).source else (wire p e).target) = e.child := by
      cases hd : e.down <;> simp [wire, hd, Edge.source, Edge.target]
    rw [← hF]
    show (if s.2.1[if (wire p e).phase == .reduce then (wire p e).source else (wire p e).target]! = true
      then _ else _) = _
    rw [child]
    unfold carried
    have : e.child ∈ p.heads ↔ s.2.1[e.child]! = true := by
      rw [← hp]
      show e.child ∈ (List.range _).filter _ ↔ _
      rw [List.mem_filter, List.mem_range, ← hRanks]
      exact and_iff_right lt
    simp only [this]
  have outer : ∀ e ∈ edges p, ∀ row, F.outer (wire p e) row = beyond p base e row := by
    intro e he row
    show (_, row.inboundPredecessors.filter (not ∘ F.own), _) = _
    rw [fOwn, bytes, waitLen e he]; rfl
  have gate : ∀ e ∈ edges p, F.gate ((TreeWitness.sorted p).idxOf e) (wire p e) =
      match index.byFlow.get? (flow p base e) with
      | some row => beyond p base e row
      | none => ([], [], 0) := by
    intro e he
    unfold Frame.gate
    rw [fIndex, fBase]
    show (match index.byFlow.get? (flow p base e) with | some row => _ | none => _) = _
    cases index.byFlow.get? (flow p base e) with
    | none => rfl
    | some row => exact outer e he row
  have holds := at_ passed.each
  -- The rows of the interval are the members.
  have seat : ∀ x ∈ members, s.2.2.1.get? x.rank = some x.nodeId ∧
      s.2.2.1.get? (aim sample.groupSize x) = some x.targetNode := by
    intro x hx
    constructor <;> refine (scan.seated.host _ _).mpr (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)
  have keyed : ∀ r < sample.groupSize, ∃ b, s.2.2.1.get? r = some b := by
    intro r hr
    have mem : r ∈ s.2.2.1.keys := by
      refine pigeon ?_ ?_ (by rw [Std.HashMap.length_keys]; exact size) hr
      · simpa [List.Nodup] using Std.HashMap.distinct_keys (m := s.2.2.1)
      · intro x hx
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
          (Std.HashMap.mem_iff_isSome_getElem?.mp (Std.HashMap.mem_keys.mp hx))
        rw [← Std.HashMap.get?_eq_getElem?] at hb
        obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp ((scan.seated.host x b).mp hb)
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact hRank y hy
        · cases List.mem_singleton.mp hm; exact Nat.mod_lt _ (by omega)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (Std.HashMap.mem_iff_isSome_getElem?.mp (Std.HashMap.mem_keys.mp mem))
    exact ⟨b, by rw [Std.HashMap.get?_eq_getElem?]; exact hb⟩
  have host : ∀ r b, s.2.2.1.get? r = some b → s.2.2.1.getD r 0 = b := by
    intro r b hb
    rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hb]; rfl
  have apart : ∀ a b, a < sample.groupSize → b < sample.groupSize → s.2.2.1.getD a 0 = s.2.2.1.getD b 0 → a = b := by
    intro a b ha hb eq
    obtain ⟨x, hx⟩ := keyed a ha
    obtain ⟨y, hy⟩ := keyed b hb
    rw [host _ _ hx, host _ _ hy] at eq
    exact (scan.seated.one _ ((scan.seated.host _ _).mp hx) _ ((scan.seated.host _ _).mp hy)).mpr eq
  have role : ∀ e ∈ edges p, F.role (wire p e) = (sample.collectiveId, some (s.2.2.1.getD (e.source p) 0),
      if e.down then some (s.2.2.1.getD (e.target p) 0) else none) := by
    intro e he
    rw [← hF]
    show (sample.collectiveId, _, if (wire p e).phase == .reduce then none else s.2.2.1.get? (e.target p)) = _
    refine congrArg _ (congrArg _ ?_)
    cases hd : e.down with
    | false => simp [wire, hd]
    | true =>
      obtain ⟨b, hb⟩ := keyed (e.target p) (by rw [← hRanks]; exact (endpoints valid he).2.1)
      rw [hb, host _ _ hb]
      simp [wire, hd]
  have slots : ∀ xs : List Edge, (∀ e ∈ xs, e ∈ edges p) → ∀ g r, r < p.ranks →
      ((xs.map (wire p)).flatMap F.slots).count (g, s.2.2.1.getD r 0) = if g = sample.collectiveId then
        (xs.filter fun e => e.source p == r).length + (xs.filter fun e => e.down && e.target p == r).length
      else 0 := by
    intro xs
    induction xs with
    | nil => intro _ g r _; simp
    | cons e xs ih =>
      intro hxs g r hr
      have he := hxs e List.mem_cons_self
      rw [List.map_cons, List.flatMap_cons, List.count_append,
        ih (fun f hf => hxs f (List.mem_cons_of_mem _ hf)) g r hr]
      have slotEq : F.slots (wire p e) = (sample.collectiveId, s.2.2.1.getD (e.source p) 0) ::
          if e.down then [(sample.collectiveId, s.2.2.1.getD (e.target p) 0)] else [] := by
        unfold Frame.slots
        rw [role e he]
        cases e.down <;> rfl
      have same : ∀ a, a < p.ranks → ((sample.collectiveId, s.2.2.1.getD a 0) == (g, s.2.2.1.getD r 0)) =
          (decide (g = sample.collectiveId) && a == r) := by
        intro a ha
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, apart a r (hRanks ▸ ha) (hRanks ▸ hr) h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1.symm, by rw [h2]⟩⟩
      obtain ⟨hs, ht, _⟩ := endpoints valid he
      rw [slotEq, List.count_cons, same _ hs, List.filter_cons, List.filter_cons]
      by_cases hg : g = sample.collectiveId
      · cases hd : e.down with
        | false => cases e.source p == r <;> simp [hg] <;> omega
        | true =>
          rw [ite_eq_left rfl, List.count_singleton, same _ ht]
          cases e.source p == r <;> cases e.target p == r <;> simp [hg] <;> omega
      · cases hd : e.down with
        | false => simp [hg]
        | true => rw [ite_eq_left rfl, List.count_singleton, same _ ht]; simp [hg]
  refine ⟨p, base, fun r => s.2.2.1.getD r 0, s.2.2.2.2.getD .tcp, fun r => entries.getD r ([], [], 0),
    ⟨?_, valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hp]; unfold profileOf; rw [hc]
  · rw [hEdges]; unfold maxU64 at room; omega
  · intro r hr
    rw [hRanks] at hr
    rw [hRanks, ← scan.start r hr, ← hp]
    show r ∈ (List.range _).filter _ ↔ _
    rw [List.mem_filter, List.mem_range]
    exact and_iff_right hr
  · intro x hx
    obtain ⟨h1, h2⟩ := seat x hx
    rw [hRanks]
    exact ⟨(host _ _ h1).symm, (host _ _ h2).symm⟩
  · rw [hRanks]; exact apart
  · intro e he hd
    obtain ⟨d, h1, h2, h3, h4⟩ := (holds e he).1 (by simp [wire, hd])
    rw [fIndex, fBase] at h1
    rw [kind e he] at h2 h4
    rw [bytes] at h3
    rw [fSample] at h4
    exact ⟨d, h1, h2, h3, h4⟩
  · intro e he row hRow
    have hE := (holds e he).2
    rw [fIndex, fBase] at hE
    change (match index.byFlow.get? (flow p base e) with | some row => _ | none => _) at hE
    rw [hRow] at hE
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨w1, w2, w3⟩, h7⟩ := hE
    rw [fSample] at h1 h6
    rw [outer e he, waiting e he, fIndex] at h7
    rw [fOwn, inner e he] at w1
    rw [fOwn] at w2
    rw [bytes, waitLen e he] at w3
    exact ⟨h1, h2.trans (kind e he), h3, h4, h5, by rw [h6, ← hRanks]; rfl, w1, w2, w3, h7⟩
  · intro e he hNone
    have hE := (holds e he).2
    rw [fIndex, fBase] at hE
    change (match index.byFlow.get? (flow p base e) with | some row => _ | none => _) at hE
    rw [hNone] at hE
    obtain ⟨h1, h2⟩ := hE
    rw [waiting e he] at h2
    refine ⟨?_, by simpa using h2⟩
    cases hd : e.down with
    | false => rfl
    | true => simp [wire, hd] at h1
  · intro e he hEntry
    have := at_ (P := fun i x => (F.tree.waits x).1 = true → entries.get? x.source = some (F.gate i x))
      passed.entry e he (by rw [waiting e he]; exact hEntry)
    rw [gate e he] at this
    rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
      show entries.get? (e.source p) = _ from this]
    rfl
  · intro x hx
    let xs := ((List.range ((TreeWitness.sorted p).map (wire p)).length).filter fun i =>
      (F.index.byFlow.get? (F.base + i)).isSome).map (F.base + ·)
    have xsLen : xs.length = (members.map (·.flowId)).length := by
      exact (List.length_map _).trans (passed.count.symm.trans (List.length_map _).symm)
    have xsNodup : xs.Nodup := (List.nodup_range.filter _).map _ (by intro a b ne; simpa using ne)
    have sub : ∀ id ∈ xs, id ∈ members.map (·.flowId) := by
      intro id hid
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hid
      obtain ⟨hi, hs⟩ := List.mem_filter.mp hi
      obtain ⟨row, hRow⟩ := Option.isSome_iff_exists.mp hs
      have hE := (passed.each i (List.mem_range.mp hi)).2
      rw [hRow] at hE
      have group : sameGroup F.sample row = true := hE.1.1
      rw [fSample] at group
      rw [fIndex] at hRow
      obtain ⟨mem, eq⟩ := hAll _ _ hRow group
      exact List.mem_map.mpr ⟨row, mem, eq⟩
    have found : x.flowId ∈ xs := by
      refine Classical.byContradiction fun no => ?_
      have := (List.nodup_cons.mpr ⟨no, xsNodup⟩).length_le_of_subset (l₂ := members.map (·.flowId)) (by
        intro id hid
        rcases List.mem_cons.mp hid with rfl | hid
        · exact List.mem_map_of_mem hx
        · exact sub id hid)
      rw [List.length_cons, xsLen] at this
      omega
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp found
    have lt : i < (TreeWitness.sorted p).length := by
      have := List.mem_range.mp (List.mem_filter.mp hi).1
      rwa [List.length_map] at this
    refine ⟨(TreeWitness.sorted p)[i], perm.mem_iff.mp (List.getElem_mem lt), ?_⟩
    unfold flow
    rw [(perm.nodup_iff.mpr (edges_nodup p)).idxOf_getElem i lt, ← eq, fBase]
  · intro e he
    have := passed.fresh ((TreeWitness.sorted p).idxOf e) (by
      rw [List.length_map]; exact List.idxOf_lt_length_of_mem (perm.mem_iff.mpr he))
    rwa [fBase] at this
  · intro e he
    have := at_ (P := fun i x => (ExchangeExits.roles after).get? (F.base + i) = some (F.role x))
      passed.role e he
    rw [fBase, role e he] at this
    exact this
  · intro id hid
    refine passed.other id ?_
    rw [fBase, List.length_map, perm.length_eq]
    unfold inside at hid
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hid
    omega
  · intro r hr
    rw [passed.slot, slots _ (fun e he => perm.mem_iff.mp he) _ r hr, ite_eq_left rfl,
      (perm.filter _).length_eq, (perm.filter _).length_eq]
    rfl
  · intro g h ne
    rw [passed.slot]
    refine (Nat.add_eq_left).mpr (List.count_eq_zero.mpr fun hIn => ne ?_)
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hIn
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hm
    rw [role e (perm.mem_iff.mp he)] at eq
    exact (congrArg Prod.fst eq).symm

end TreeGuard
