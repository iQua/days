import Proof.Trees.Guard
import LeanGuard.Days.CollectiveWitness
import Batteries.Tactic.OpenPrivate

/-!
The witness reader derives one stage per tree edge. `derive` states its result for any
declaration, carrier and predecessor lookup, including the first lookup that fails and the first
join that exceeds 64 bits.
-/

namespace TreeGuard

open LeanGuard.Days.Collective TreeSpec
open private GroupDecl StagePos DerivedStage treeStages treePos
  GroupDecl.hosts GroupDecl.id GroupDecl.totalBytes GroupDecl.startNs GroupDecl.mtu GroupDecl.line
  GroupDecl.tree StagePos.collective DerivedStage.mk from LeanGuard.Days.CollectiveWitness

variable {p : Profile} {t : Tree.Layout} {k r : Nat}

/-- A loop whose body appends the records that `out` returns. -/
theorem gather {α γ : Type} (xs : List α) (step : α → Array γ → Except String (ForInStep (Array γ)))
    (out : α → Except String (List γ))
    (agrees : ∀ x ∈ xs, ∀ a, step x a = (fun v => .yield (a ++ v.toArray)) <$> out x)
    (prior : Array γ) :
    forIn xs prior step = (fun ys => prior ++ ys.flatten.toArray) <$> xs.mapM out := by
  induction xs generalizing prior with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons, List.mapM_cons, agrees x (by simp)]
    have rest := fun a => ih (fun y hy => agrees y (List.mem_cons_of_mem x hy)) a
    cases hv : out x with
    | error _ => rfl
    | ok v =>
      change forIn xs (prior ++ v.toArray) step = _
      rw [rest]
      cases hm : xs.mapM out with
      | error _ => rfl
      | ok ys =>
        change Except.ok (ε := String) (prior ++ v.toArray ++ ys.flatten.toArray) =
          .ok (prior ++ (v :: ys).flatten.toArray)
        simp

theorem gather_range {γ : Type} (n : Nat) (step : Nat → Array γ → Except String (ForInStep (Array γ)))
    (out : Nat → Except String (List γ))
    (agrees : ∀ x < n, ∀ a, step x a = (fun v => .yield (a ++ v.toArray)) <$> out x)
    (prior : Array γ) :
    forIn [0:n] prior step = (fun ys => prior ++ ys.flatten.toArray) <$> (List.range n).mapM out := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  exact gather _ step out (fun x hx => agrees x (List.mem_range.mp hx)) prior

theorem mapM_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → Except String γ) :
    (xs.flatMap f).mapM g = List.flatten <$> xs.mapM fun x => (f x).mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.mapM_append, List.mapM_cons, ih]
    cases (f x).mapM g with
    | error _ => rfl
    | ok _ => cases xs.mapM fun x => (f x).mapM g <;> rfl

def position (g : GroupDecl) (p : Profile) (e : Edge) : StagePos :=
  StagePos.collective (GroupDecl.id g) (if e.down then .broadcast else .reduce) e.channel (e.source p)
    (e.step p)

/-- The stage of edge `e` when its source rank enters with the waits `entry`. -/
def expectedStage (p : Profile) (g : GroupDecl) (carrier : Nat → Nat → String)
    (entry : Recursive.Waits StagePos) (e : Edge) : Except String (List DerivedStage) := do
  let src := (GroupDecl.hosts g)[e.source p]!
  let dst := (GroupDecl.hosts g)[e.target p]!
  let w := if e.entry p then entry else ([], [], 0)
  LeanGuard.Shared.require (GroupDecl.line g) (e.join p entry.2.2).isSome "tree inbound join exceeds u64"
  return [DerivedStage.mk (position g p e) src dst (carrier src dst) (e.stripe p).1 (e.stripe p).2
    0 0 (GroupDecl.startNs g) p.total (GroupDecl.mtu g) w.1
    ((e.waits p).reverse.map (position g p) ++ w.2.1) ((e.join p entry.2.2).getD 0)]

/-- Rank `r` looks up its entry once, then sends on every channel. -/
def expectedRank (p : Profile) (g : GroupDecl) (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (r : Nat) :
    Except String (List DerivedStage) := do
  let entry ← lookup (GroupDecl.hosts g)[r]!
  let stages ← ((List.range p.channels).flatMap fun k => outgoing p k r).mapM
    (expectedStage p g carrier entry)
  return stages.flatten

theorem derive (a : Agrees p t) (h : p.Valid) (g : GroupDecl) (ht : GroupDecl.tree g = t)
    (hn : (GroupDecl.hosts g).size = p.ranks) (hb : GroupDecl.totalBytes g = p.total)
    (carrier : Nat → Nat → String) (lookup : Nat → Except String (Recursive.Waits StagePos))
    (prior : Array DerivedStage) :
    treeStages g carrier lookup prior = (fun more => prior ++ more.flatten.toArray) <$>
      (List.range p.ranks).mapM (expectedRank p g carrier lookup) := by
  subst ht
  simp only [treeStages, hn, hb, a.channels, bind_pure]
  refine gather_range _ _ _ (fun r hr before => ?_) prior
  unfold expectedRank
  cases lookup (GroupDecl.hosts g)[r]! with
  | error _ => rfl
  | ok entry =>
    change (forIn [0:p.channels] before _ >>= _) = (fun v => ForInStep.yield (before ++ v.toArray)) <$>
      ((((List.range p.channels).flatMap fun k => outgoing p k r).mapM
        (expectedStage p g carrier entry)) >>= fun s => pure s.flatten)
    rw [mapM_flatMap, gather_range p.channels _
      (fun k => List.flatten <$> (outgoing p k r).mapM (expectedStage p g carrier entry)) ?_ before]
    · have : ((List.range p.channels).mapM fun k =>
            List.flatten <$> (outgoing p k r).mapM (expectedStage p g carrier entry)) =
          (fun xs => xs.map List.flatten) <$> (List.range p.channels).mapM fun k =>
            (outgoing p k r).mapM (expectedStage p g carrier entry) := by
        induction List.range p.channels with
        | nil => rfl
        | cons k ks ih =>
          rw [List.mapM_cons, List.mapM_cons, ih]
          cases (outgoing p k r).mapM (expectedStage p g carrier entry) with
          | error _ => rfl
          | ok _ => cases ks.mapM fun k => (outgoing p k r).mapM (expectedStage p g carrier entry) <;> rfl
      rw [this]
      cases (List.range p.channels).mapM fun k =>
          (outgoing p k r).mapM (expectedStage p g carrier entry) with
      | error _ => rfl
      | ok xs =>
        change Except.ok (ε := String) (ForInStep.yield (before ++ (xs.map List.flatten).flatten.toArray)) =
          .ok (.yield (before ++ xs.flatten.flatten.toArray))
        rw [List.flatten_flatten]
    · intro k hk now
      rw [a.sends h k hr]
      rw [List.forIn_map, bind_pure_comp]
      rw [gather _ _ (expectedStage p g carrier entry) (fun e he before => ?_) now]
      · cases (outgoing p k r).mapM (expectedStage p g carrier entry) <;> rfl
      · obtain ⟨hs, hc⟩ := (mem_outgoing h hk hr e).mp he
        obtain ⟨hE, hr'⟩ := List.mem_filter.mp hs
        have hr' : e.source p = r := by simpa using hr'
        obtain ⟨hStripe, _, hJoin⟩ := a.join h hE entry.2.2
        rw [a.channels, show (wire p e).channel = k from hc] at hStripe
        have hPos : ∀ f, treePos g (wire p f) = position g p f := by
          intro f
          show StagePos.collective _ _ _ _ _ = _
          rw [hn]; rfl
        rw [a.channels, show (wire p e).channel = k from hc] at hJoin
        rw [a.waits h hE] at hJoin ⊢
        dsimp only at hJoin ⊢
        have hW : (if e.entry p = true then entry else ([], [], 0)).2.2 =
            if e.entry p = true then entry.2.2 else 0 := by split <;> rfl
        have hMap : (List.map (treePos g) (List.map (wire p) (e.waits p).reverse)) =
            (e.waits p).reverse.map (position g p) := by
          rw [List.map_map]; exact List.map_congr_left fun f _ => hPos f
        unfold expectedStage
        rw [hW, ← hJoin, hMap, hPos, hr', hStripe]
        by_cases fit : (if e.entry p = true then entry.2.2 else 0) +
            ((e.waits p).reverse.map (wire p)).length * (e.stripe p).2 ≤ maxU64
        · rw [hStripe] at *
          simp only [fit, decide_true, ite_true, Option.isSome_some, Option.getD_some]
          rfl
        · rw [hStripe] at *
          simp only [fit, decide_false, ite_false, Option.isSome_none]
          rfl

/-- The derived stages are exactly the edges, each once. -/
theorem sends_perm (h : p.Valid) :
    ((List.range p.ranks).flatMap fun r => (List.range p.channels).flatMap fun k => outgoing p k r).Perm
      (edges p) := by
  have chan {k r : Nat} {x : Edge} (hx : x ∈ outgoing p k r) : x.channel = k := by
    unfold outgoing at hx
    dsimp only at hx
    split at hx <;> simp at hx <;> grind
  have src {k r : Nat} {x : Edge} (hx : x ∈ outgoing p k r) : x.source p = r := by
    unfold outgoing at hx
    dsimp only at hx
    split at hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      simpa [Edge.source] using (mem_children.mp (List.mem_reverse.mp hc)).2.2
    · rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        simpa [Edge.source] using (mem_children.mp (List.mem_reverse.mp hc)).2.2
  refine (List.perm_ext_iff_of_nodup ?_ (edges_nodup p)).mpr fun e => ?_
  · refine List.pairwise_flatMap.mpr ⟨fun r hr => ?_, List.Pairwise.imp ?_ List.pairwise_lt_range⟩
    · refine List.pairwise_flatMap.mpr ⟨fun k _ => ?_, List.Pairwise.imp ?_ List.pairwise_lt_range⟩
      · have base : (children p k r).Nodup := List.nodup_range.filter _
        have nd : ((children p k r).reverse.map (Edge.mk true k)).Nodup :=
          (base.perm (List.reverse_perm _).symm).map _ (by simp)
        unfold outgoing
        dsimp only
        split
        · exact nd
        · exact List.nodup_cons.mpr ⟨by simp, nd⟩
      · intro i j lt x hx y hy eq
        subst eq
        have := chan hx; have := chan hy
        omega
    · intro i j lt x hx y hy eq
      subst eq
      obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨_, _, hy⟩ := List.mem_flatMap.mp hy
      have := src hx; have := src hy
      omega
  · simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨r, hr, k, hk, he⟩
      exact (List.mem_filter.mp ((mem_outgoing h hk hr e).mp he).1).1
    · intro he
      have hr := (endpoints h he).1
      have hk := (mem_edges.mp he).1
      exact ⟨_, hr, _, hk, (mem_outgoing h hk hr e).mpr
        ⟨List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩⟩

end TreeGuard
