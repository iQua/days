import Proof.Trees.Records
import Proof.Trees.Declaration

/-! From an admitted tree and its named predecessor plan to the compiler's
ordered transfers, refusal on the first oversized gate, and image records.
The current declaration may be anonymous, including a repeated set member. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof
open DependencySpec (Plan Group Follows treeProfile)

variable {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch}
  {stamp : Stamp} {S : U64} {P : Plan} {ord : String → U64} {depth : String → Nat}
  {q : Group} {ent : Entries} {e : Edge}

/-- Demand uses the declaration's predecessor bytes. A relay receives only
the result stripe. Both the entry sum and the internal additions fit exactly
when this one natural-number sum is below the word limit. -/
noncomputable def gateDemand (P : Plan) (depth : String → Nat) (q : Group)
    (p : Profile) (e : Edge) : Nat :=
  (if e.entry p then isum (entryModel P depth q q.hosts[e.source p]!).2 else 0) +
    (e.waits p).length * (e.stripe p).2

private theorem join_iff (p : Profile) (e : Edge) (n : Nat) :
    (e.join p n).isSome ↔
    (if e.entry p then n else 0) + (e.waits p).length * (e.stripe p).2 < 2^64 := by
  simp only [Edge.join]
  split <;> simp_all

theorem ready_iff_demand (hv : p.Valid) (hw : ExactEntries P depth ord q p ent)
    (he : e ∈ edges p) : Ready p ent e ↔ gateDemand P depth q p e < 2^64 := by
  unfold Ready gateDemand
  simp only [join_iff]
  cases gate : e.entry p with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have out := (hw (e.source p) (endpoints hv he).1).1
    constructor
    · rintro ⟨w, eq, small⟩
      rw [eq] at out
      rwa [← (TreeProof.out_ok out).2.2]
    · intro small
      obtain ⟨w, eq, rel⟩ := out.1 (by rw [U64.max_eq]; omega)
      exact ⟨w,eq,by rwa [rel.2.2]⟩

private theorem ready_of_wait {w : Waits} (h : WaitsFor stamp p ent () e (.Ok w)) :
    Ready p ent e := by
  unfold WaitsFor at h
  unfold Ready
  generalize (if e.entry p then ent (e.source p) else .Ok (.None, .None, 0#u64)) = v at h ⊢
  cases v with
  | Err => cases h
  | Ok old =>
    obtain ⟨a,b,t⟩ := old
    refine ⟨(a,b,t), rfl, ?_⟩
    simp only [Joined] at h
    cases hj : e.join p t.val with
    | none => rw [hj] at h; cases h
    | some => rfl

/-- All preceding edges fit, including any repeats of the same entry.
The next one fails. Later edges need not fit. -/
def FirstOverflow (demand : Edge → Nat) (es : List Edge) : Prop :=
  ∃ pre e post, es = pre ++ e :: post ∧
    (∀ g ∈ pre, demand g < 2^64) ∧ 2^64 ≤ demand e

theorem Lowered.first_overflow {es : List Edge} {xs : List Flow}
    (h : Lowered p key S stamp ent () es xs (.Err ())) (hv : p.Valid)
    (hw : ExactEntries P depth ord q p ent) (sub : es ⊆ edges p) :
    FirstOverflow (gateDemand P depth q p) es := by
  generalize hr : (core.result.Result.Err () : core.result.Result (List Flow) Unit) = r at h
  induction h with
  | done => cases hr
  | push wait _ _ ih =>
    obtain ⟨pre, bad, post, eq, small, large⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) hr
    refine ⟨_ :: pre, bad, post, by rw [eq]; rfl, ?_, large⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · exact (ready_iff_demand hv hw (sub (by simp))).mp (ready_of_wait wait)
    · exact small _ mem
  | refuse wait =>
    refine ⟨[], _, _, rfl, by simp, Nat.le_of_not_gt ?_⟩
    intro small
    exact ready_no_error ((ready_iff_demand hv hw (sub (by simp))).mpr small) wait

private theorem Lowered.all_ready {es : List Edge} {xs ys : List Flow}
    (h : Lowered p key S stamp ent () es xs (.Ok ys)) : ∀ g ∈ es, Ready p ent g := by
  generalize hr : (core.result.Result.Ok ys : core.result.Result (List Flow) Unit) = r at h
  induction h with
  | done => simp
  | push wait _ _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · exact ready_of_wait wait
    · exact ih hr g mem
  | refuse => cases hr

variable {layout : Layout} {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
  {R : scenario.compile.entries.AfterRanks} {known : SKey → Prop} {limit : Nat}

/-- The tree is also a collective in the common dependency model. In
particular, its completion law is supplied by the very same pair of trees. -/
theorem tree_coll_ok (h : Shape p key c bs) (hs : key.traffic.termination = .Bytes S)
    (ht : S.val = p.total) (hl : key.sources.length = p.ranks)
    (sq : p.ranks * p.ranks ≤ Usize.max) (hosts : ulist key.sources.val = q.hosts)
    (after : afterNamesOf key.after = q.after) (rings : layout.rings.val = [])
    (positions : layout.positions.val = []) :
    CollOk q (specOf key S.val (p.channels :: p.heads)) key layout S := by
  let C := specOf key S.val (p.channels :: p.heads)
  have hp : treeProfile C = p := by simp [treeProfile, C, specOf, h.ranks, ht]
  have ha : C.algorithm = .treeAllReduce := by simp [C, specOf, h.algorithm, algOf]
  have ch : channelsOf key = [] := by simp [channelsOf, h.shape]
  refine ⟨admitted_of_shape h hs hl sq, rfl, identity_agrees _ _ _ ch _ rings positions,
    hosts, after, ?_, ?_, fun _ => completion_spec (by rw [hp]; exact h) ha hs rfl, fun _ => ?_, ?_, ?_, ?_⟩
  all_goals intro alg; exact False.elim (by rw [ha] at alg; cases alg)

/-- The common record proof requires the empty predecessor list to be
represented by None. This concerns only storage, not the byte check. -/
def CompactRoots (GI : scenario.compile.entries.Groups G) (groups : G)
    (key : Key) (R : scenario.compile.entries.AfterRanks) : Prop :=
  ∀ r : U32, r.val < key.flow_count.val → ∀ w,
    (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
      (RootsOf groups key R) r = ok (.Ok w) → CompactEntry w

section
open scenario.compile Lean.Order

/- The common entry semantics only sees lists and erases the difference
between None and Many []. Follow the extracted code on successful returns
to prove the stronger representation invariant required by record. -/
private def OnReturn {α β : Type} (pre : Prop) (out : β → Prop) (pack : β → α)
    (m : Result α) : Prop :=
  pre → ∀ v, m = ok (pack v) → out v

section
unseal Result
private theorem admissible_return {α β : Type} (pre : Prop) (out : β → Prop) (pack : β → α) :
    admissible (OnReturn pre out pack) := by
  intro c hc ih h v eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc eq) h v rfl
end

private theorem admissible_call {α β γ : Type} (x : γ) (pre : Prop) (out : β → Prop)
    (pack : β → α) : admissible (fun f : γ → Result α => OnReturn pre out pack (f x)) :=
  admissible_apply (fun _ => OnReturn pre out pack) x (admissible_return pre out pack)

private abbrev Clean (ks : PKeys) := keysOf ks = [] → ks = .None

private theorem vec_ne {v w : alloc.vec.Vec SKey} {k : SKey}
    (h : alloc.vec.Vec.push v k = ok w) : w.val ≠ [] := by
  simp [push_inv _ _ _ h]

private theorem push_clean {l r : PKeys} {k : SKey} (h : entries.push l k = ok r) :
    Clean r := by
  cases l <;> unfold entries.push at h
  · cases Result.ok_injective h
    simp [Clean, keysOf]
  · obtain ⟨_,_,h⟩ := bind_eq_ok h
    obtain ⟨_,hm,h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fun he => False.elim (vec_ne hm he)
  · obtain ⟨_,hm,h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fun he => False.elim (vec_ne hm he)

private theorem insert_clean {l r : PKeys} {k : SKey} {d b : Bool}
    (hl : Clean l) (h : entries.insert l k d = ok (b,r)) : Clean r := by
  unfold entries.insert at h
  split at h
  · obtain ⟨found,_,h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hl
    · obtain ⟨_,hp,h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact push_clean hp
  · obtain ⟨_,hp,h⟩ := bind_eq_ok h
    cases Result.ok_injective h; exact push_clean hp

private theorem down_clean (stamp : Stamp) (children : Std.Array U32 3#usize)
    (ch r : U32) (d : Bool) :
    ∀ l i, OnReturn (Clean l) Clean id (trees.sent_down_loop l stamp children ch r d i) := by
  refine trees.sent_down_loop.fixpoint_induct stamp children ch r d
    (fun loop => ∀ l i, OnReturn (Clean l) Clean id (loop l i)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih l i hl w h
    dsimp only [id] at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_,_,h⟩ := bind_eq_ok h
        obtain ⟨⟨_,l'⟩, hi, h⟩ := bind_eq_ok h
        obtain ⟨i',_,h⟩ := bind_eq_ok h
        exact ih l' i' (insert_clean hl hi) w h
      · cases Result.ok_injective h; exact hl
    · cases Result.ok_injective h; exact hl

/- A completion may add a local key, an inbound key, both, or neither.
It suffices to preserve compactness for each of the two accumulators. -/
private abbrev Preserves (w : Waits) (run : Result (core.result.Result Waits Unit)) :=
  OnReturn (CompactEntry w) CompactEntry core.result.Result.Ok run

private theorem ring_clean (key : Key) (layout : Layout) (o : U64) (r : U32) (d : Bool) (w : Waits) :
    Preserves w (entries.ring_completion (key,layout) o r d w) := by
  obtain ⟨a,b,t⟩ := w
  intro before v h
  simp only [entries.ring_completion, lift, bind_ok] at h
  iterate 2 obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨ph,_,h⟩ := bind_eq_ok h
  obtain ⟨step,_,h⟩ := bind_eq_ok h
  refine entries.ring_completion_loop.fixpoint_induct o r d key.issue_order key.algorithm
    key.flow_count key.sources key.sinks key.priority key.traffic key.name key.after key.shape
    key.chunk key.rendezvous layout (UScalar.cast .U32 key.flow_count) ph step
    (fun loop => ∀ l i n j, Preserves (l,i,n) (loop l i n j)) ?_ ?_ a b t 0#usize before v h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih l i n j hw out hr
    simp only [lift, bind_ok] at hr
    obtain ⟨_,_,hr⟩ := bind_eq_ok hr
    split at hr
    · iterate 2 obtain ⟨_,_,hr⟩ := bind_eq_ok hr
      obtain ⟨⟨_,l'⟩, hl,hr⟩ := bind_eq_ok hr
      obtain ⟨_,_,hr⟩ := bind_eq_ok hr
      obtain ⟨⟨fresh,i'⟩, hi,hr⟩ := bind_eq_ok hr
      have both : Clean l' ∧ Clean i' := ⟨insert_clean hw.1 hl, insert_clean hw.2 hi⟩
      simp only [uncurry_apply_pair] at hr
      split at hr
      · obtain ⟨⟨_,_⟩,_,hr⟩ := bind_eq_ok hr
        obtain ⟨added,_,hr⟩ := bind_eq_ok hr
        cases added <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hr
        · obtain ⟨j',_,hr⟩ := bind_eq_ok hr
          exact ih l' i' _ j' both out hr
        · simp at hr
      · obtain ⟨j',_,hr⟩ := bind_eq_ok hr
        exact ih l' i' _ j' both out hr
    · cases core.result.Result.Ok.inj (Result.ok_injective hr)
      exact hw

private theorem recursive_clean (key : Key) (o : U64) (r : U32) (d : Bool) (w : Waits) :
    Preserves w (scenario.compile.recursive.completion key o r d w) := by
  obtain ⟨a,b,t⟩ := w
  intro hw out h
  simp only [scenario.compile.recursive.completion, lift, bind_ok] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_eq_ok h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_eq_ok h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨⟨_,l⟩,hl,h⟩ := bind_eq_ok h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨⟨_,i⟩,hi,h⟩ := bind_eq_ok h
  have both : Clean l ∧ Clean i := ⟨insert_clean hw.1 hl, insert_clean hw.2 hi⟩
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨v,_,h⟩ := bind_eq_ok h
    cases v <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    · cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact both
    · simp at h
  · cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact both

private theorem broadcast_clean (key : Key) (o : U64) (r : U32) (d : Bool) (w : Waits) :
    Preserves w (scenario.compile.broadcast.completion key o r d w) := by
  obtain ⟨a,b,t⟩ := w
  intro before v h
  simp only [scenario.compile.broadcast.completion, lift, bind_ok] at h
  obtain ⟨⟨root,lanes⟩,_,h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨count,_,h⟩ := bind_eq_ok h
  refine scenario.compile.broadcast.completion_loop.fixpoint_induct key.issue_order key.algorithm
    key.flow_count key.sources key.sinks key.priority key.traffic key.name key.after key.shape
    key.chunk key.rendezvous r d root lanes count o o (UScalar.cast .U32 key.flow_count)
    (fun loop => ∀ l i n k, Preserves (l,i,n) (loop l i n k)) ?_ ?_ a b t 0#u32 before v h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih l i n k hw out hr
    simp only [lift, bind_ok] at hr
    split at hr
    · obtain ⟨⟨_,_,_⟩,_,hr⟩ := bind_eq_ok hr
      simp only [uncurry_apply_pair] at hr
      obtain ⟨_,_,hr⟩ := bind_eq_ok hr
      obtain ⟨l',hl,hr⟩ := bind_eq_ok hr
      have cl : Clean l' := by
        split at hl
        · iterate 2 obtain ⟨_,_,hl⟩ := bind_eq_ok hl
          obtain ⟨⟨_,_⟩,hi,hl⟩ := bind_eq_ok hl
          cases Result.ok_injective hl
          exact insert_clean hw.1 hi
        · cases Result.ok_injective hl
          exact hw.1
      split at hr
      · obtain ⟨_,_,hr⟩ := bind_eq_ok hr
        obtain ⟨⟨_,i'⟩,hi,hr⟩ := bind_eq_ok hr
        have both : Clean l' ∧ Clean i' := ⟨cl,insert_clean hw.2 hi⟩
        simp only [uncurry_apply_pair] at hr
        split at hr
        · obtain ⟨_,_,hr⟩ := bind_eq_ok hr
          obtain ⟨⟨_,_⟩,_,hr⟩ := bind_eq_ok hr
          obtain ⟨added,_,hr⟩ := bind_eq_ok hr
          cases added <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hr
          · obtain ⟨k',_,hr⟩ := bind_eq_ok hr
            exact ih l' i' _ k' both out hr
          · simp at hr
        · obtain ⟨k',_,hr⟩ := bind_eq_ok hr
          exact ih l' i' _ k' both out hr
      · obtain ⟨k',_,hr⟩ := bind_eq_ok hr
        exact ih l' i _ k' ⟨cl,hw.2⟩ out hr
    · cases core.result.Result.Ok.inj (Result.ok_injective hr)
      exact hw

private theorem hierarchy_clean (key : Key) (o : U64) (r : U32) (d : Bool) (w : Waits) :
    Preserves w (scenario.compile.hierarchy.completion key o r d w) := by
  obtain ⟨a,b,t⟩ := w
  intro hw out h
  simp only [scenario.compile.hierarchy.completion, lift, bind_ok] at h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨⟨_,l⟩,hl,h⟩ := bind_eq_ok h
  obtain ⟨_,_,h⟩ := bind_eq_ok h
  obtain ⟨⟨_,i⟩,hi,h⟩ := bind_eq_ok h
  have both : Clean l ∧ Clean i := ⟨insert_clean hw.1 hl, insert_clean hw.2 hi⟩
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨v,_,h⟩ := bind_eq_ok h
    cases v <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    · cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact both
    · simp at h
  · cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact both

private theorem sent_clean (stamp : Stamp) (s : days_executor.nvls.Slot) (d : Bool) :
    ∀ l i, OnReturn (Clean l) Clean id (nvls.sent_loop stamp s d l i) := by
  refine nvls.sent_loop.fixpoint_induct stamp s d
    (fun loop => ∀ l i, OnReturn (Clean l) Clean id (loop l i)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih l i hl w h
    dsimp only [id] at h
    split at h
    · iterate 2 obtain ⟨_,_,h⟩ := bind_eq_ok h
      obtain ⟨⟨_,l'⟩,hi,h⟩ := bind_eq_ok h
      obtain ⟨i',_,h⟩ := bind_eq_ok h
      exact ih l' i' (insert_clean hl hi) w h
    · cases Result.ok_injective h; exact hl

private theorem nvls_clean (key : Key) (o : U64) (r : U32) (d : Bool) (w : Waits) :
    Preserves w (nvls.completion key o r d w) := by
  obtain ⟨a,b,t⟩ := w
  intro before v h
  simp only [nvls.completion,lift,bind_ok] at h
  obtain ⟨p,_,h⟩ := bind_eq_ok h
  refine nvls.completion_loop.fixpoint_induct r d p o o (UScalar.cast .U32 key.flow_count)
    (fun loop => ∀ l i n j, Preserves (l,i,n) (loop l i n j)) ?_ ?_ a b t 0#u32 before v h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih l i n j hw out hr
    simp only [lift,bind_ok] at hr
    split at hr
    · obtain ⟨s,_,hr⟩ := bind_eq_ok hr
      split at hr
      · obtain ⟨l',hl,hr⟩ := bind_eq_ok hr
        obtain ⟨j',_,hr⟩ := bind_eq_ok hr
        exact ih l' i n j' ⟨sent_clean _ s d l 1#u32 hw.1 _ hl,hw.2⟩ out hr
      · iterate 3 obtain ⟨_,_,hr⟩ := bind_eq_ok hr
        obtain ⟨⟨_,i'⟩,hi,hr⟩ := bind_eq_ok hr
        have both : Clean l ∧ Clean i' := ⟨hw.1,insert_clean hw.2 hi⟩
        simp only [uncurry_apply_pair] at hr
        split at hr
        · obtain ⟨added,_,hr⟩ := bind_eq_ok hr
          cases added <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hr
          · obtain ⟨j',_,hr⟩ := bind_eq_ok hr
            exact ih l i' _ j' both out hr
          · simp at hr
        · obtain ⟨j',_,hr⟩ := bind_eq_ok hr
          exact ih l i' n j' both out hr
    · cases core.result.Result.Ok.inj (Result.ok_injective hr)
      exact hw

private theorem tree_clean (key : Key) (o : U64) (r : U32) (d : Bool) (w : Waits) :
    Preserves w (trees.completion key o r d w) := by
  obtain ⟨a,b,t⟩ := w
  intro before v h
  simp only [trees.completion, lift, bind_ok] at h
  obtain ⟨⟨count,branches⟩,_,h⟩ := bind_eq_ok h
  let rankCount := UScalar.cast .U32 key.flow_count
  refine trees.completion_loop.fixpoint_induct key.issue_order key.algorithm key.flow_count
    key.sources key.sinks key.priority key.traffic key.name key.after key.shape key.chunk key.rendezvous r d
    count branches rankCount o o rankCount
    (fun loop => ∀ l i n j, Preserves (l,i,n) (loop l i n j)) ?_ ?_ a b t 0#u32 before v h
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih l i n j hw out hr
    simp only [lift, bind_ok] at hr
    split at hr
    · iterate 4 obtain ⟨_,_,hr⟩ := bind_eq_ok hr
      split at hr
      · obtain ⟨_,_,hr⟩ := bind_eq_ok hr
        obtain ⟨⟨_,l'⟩,hl,hr⟩ := bind_eq_ok hr
        obtain ⟨_,_,hr⟩ := bind_eq_ok hr
        obtain ⟨⟨fresh,i'⟩,hi,hr⟩ := bind_eq_ok hr
        have cleanL := insert_clean hw.1 hl
        have cleanI := insert_clean hw.2 hi
        simp only [uncurry_apply_pair] at hr
        split at hr
        · obtain ⟨_,_,hr⟩ := bind_eq_ok hr
          obtain ⟨⟨_,_⟩,_,hr⟩ := bind_eq_ok hr
          obtain ⟨added,_,hr⟩ := bind_eq_ok hr
          cases added <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hr
          · obtain ⟨l'',hd,hr⟩ := bind_eq_ok hr
            obtain ⟨j',_,hr⟩ := bind_eq_ok hr
            exact ih l'' i' _ j' ⟨down_clean _ _ _ _ _ _ _ cleanL _ hd,cleanI⟩ out hr
          · simp at hr
        · obtain ⟨l'',hd,hr⟩ := bind_eq_ok hr
          obtain ⟨j',_,hr⟩ := bind_eq_ok hr
          exact ih l'' i' _ j' ⟨down_clean _ _ _ _ _ _ _ cleanL _ hd,cleanI⟩ out hr
      · obtain ⟨l',hd,hr⟩ := bind_eq_ok hr
        obtain ⟨j',_,hr⟩ := bind_eq_ok hr
        exact ih l' i _ j' ⟨down_clean _ _ _ _ _ _ _ hw.1 _ hd,hw.2⟩ out hr
    · cases core.result.Result.Ok.inj (Result.ok_injective hr)
      exact hw

private abbrev sendOps := entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow
private abbrev recvOps := entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow

private theorem sends_clean (m : Slice U64) (n r : U32) :
    ∀ s any j, OnReturn (Clean s.keys) (fun x => Clean x.2.keys) id
      (all_to_all.sends_loop sendOps m n r s any j) := by
  refine all_to_all.sends_loop.fixpoint_induct sendOps m n r
    (fun loop => ∀ s any j, OnReturn (Clean s.keys) (fun x => Clean x.2.keys) id
      (loop s any j)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih s any j hs out hr
    simp only [lift, bind_ok, id] at hr
    split at hr
    · iterate 5 obtain ⟨_,_,hr⟩ := bind_eq_ok hr
      split at hr
      · obtain ⟨⟨_,_⟩,run,hr⟩ := bind_eq_ok hr
        simp only [entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow.send] at run
        obtain ⟨_,_,run⟩ := bind_eq_ok run
        obtain ⟨⟨_,_⟩,hi,run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr
        obtain ⟨j',_,hr⟩ := bind_eq_ok hr
        exact ih _ true j' (insert_clean hs hi) out hr
      · obtain ⟨j',_,hr⟩ := bind_eq_ok hr
        exact ih s any j' hs out hr
    · cases Result.ok_injective hr; exact hs

private theorem receipt_clean {s s' : entries.Receipts} {r t i : U32} {b : U64}
    {v : core.result.Result Unit Unit} (hs : Clean s.keys)
    (run : recvOps.send s r t i b = ok (v,s')) : Clean s'.keys := by
  simp only [entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow.send] at run
  obtain ⟨_,_,run⟩ := bind_eq_ok run
  obtain ⟨⟨_,_⟩, hi, run⟩ := bind_eq_ok run
  have clean := insert_clean hs hi
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := bind_eq_ok run
    obtain ⟨cf,_,run⟩ := bind_eq_ok run
    cases cf with
    | Continue => cases Result.ok_injective run; exact clean
    | Break =>
      obtain ⟨_,_,run⟩ := bind_eq_ok run
      cases Result.ok_injective run; exact clean
  · cases Result.ok_injective run; exact clean

private theorem receipts_clean (m : Slice U64) (n r : U32) :
    ∀ s j, OnReturn (Clean s.keys) (fun x => Clean x.2.keys) id
      (all_to_all.receipts_loop recvOps m n r s j) := by
  refine all_to_all.receipts_loop.fixpoint_induct recvOps m n r
    (fun loop => ∀ s j, OnReturn (Clean s.keys) (fun x => Clean x.2.keys) id
      (loop s j)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro loop ih s j hs out hr
    simp only [lift, bind_ok, id] at hr
    split at hr
    · iterate 6 obtain ⟨_,_,hr⟩ := bind_eq_ok hr
      split at hr
      · obtain ⟨⟨v,s'⟩,run,hr⟩ := bind_eq_ok hr
        have clean := receipt_clean (i := r) hs run
        simp only [uncurry_apply_pair] at hr
        obtain ⟨cf,_,hr⟩ := bind_eq_ok hr
        cases cf with
        | Continue =>
          obtain ⟨j',_,hr⟩ := bind_eq_ok hr
          exact ih s' j' clean out hr
        | Break =>
          obtain ⟨_,_,hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr; exact clean
      · obtain ⟨j',_,hr⟩ := bind_eq_ok hr
        exact ih s j' hs out hr
    · cases Result.ok_injective hr; exact hs

/- The follow loop has nine curried arguments. Its admissibility witness
uses an instance of CCPO for that function type. The mutual induction
also covers inherited waits from all-to-all ranks with no sends. -/
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1600000 in
private theorem follow_clean {G : Type} (GI : entries.Groups G) (groups : G) :
    ∀ args pos direct w, Preserves w (entries.follow GI groups args pos direct w) := by
  refine entries.follow.fixpoint_induct GI groups
    (fun comp => ∀ o r a w, Preserves w (comp o r a w))
    (fun walk => ∀ a b c w, Preserves w (walk a b c w))
    (fun loop => ∀ a b c d e f g w j, Preserves w (loop a b c d e f g w j))
    (fun one => ∀ a j b c w, Preserves w (one a j b c w)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 4
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact admissible_call _ _ _ _ | apply admissible_pi; intro)
  · intro walk ih o r a w hw out h
    obtain ⟨direct,dedup⟩ := a
    obtain ⟨l,i,n⟩ := w
    simp only [lift, bind_ok] at h
    obtain ⟨⟨k,L⟩,_,h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases ha : k.algorithm <;> rw [ha] at h
    case RingAllReduce | AllGather | ReduceScatter =>
      exact ring_clean k L o r dedup _ hw out h
    case RecursiveAllReduce | RecursiveReduceScatter | RecursiveAllGather =>
      exact recursive_clean k o r dedup _ hw out h
    case HierarchicalAllReduce => exact hierarchy_clean k o r dedup _ hw out h
    case NvlsAllReduce => exact nvls_clean k o r dedup _ hw out h
    case Broadcast => exact broadcast_clean k o r dedup _ hw out h
    case TreeAllReduce => exact tree_clean k o r dedup _ hw out h
    case SendRecv =>
      obtain ⟨_,_,h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨⟨_,_⟩,hi,h⟩ := bind_eq_ok h
        cases core.result.Result.Ok.inj (Result.ok_injective h)
        exact ⟨insert_clean hw.1 hi, hw.2⟩
      · obtain ⟨⟨_,_⟩,hi,h⟩ := bind_eq_ok h
        have clean := insert_clean hw.2 hi
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨_,_,h⟩ := bind_eq_ok h
          obtain ⟨v,_,h⟩ := bind_eq_ok h
          cases v <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at h
          · cases core.result.Result.Ok.inj (Result.ok_injective h)
            exact ⟨hw.1, clean⟩
          · simp at h
        · cases core.result.Result.Ok.inj (Result.ok_injective h)
          exact ⟨hw.1, clean⟩
    case AllToAll =>
      let m := alloc.vec.Vec.deref L.pair_bytes
      let size := UScalar.cast .U32 k.flow_count
      obtain ⟨⟨sv,s⟩,hs,h⟩ := bind_eq_ok h
      have localOk : Clean s.keys :=
        sends_clean m size r ⟨o,dedup,l⟩ false 1#u32 hw.1 (sv,s) hs
      cases sv <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
      · obtain ⟨⟨rv,a⟩,ha,h⟩ := bind_eq_ok h
        have inboundOk : Clean a.keys :=
          receipts_clean m size r ⟨o,dedup,i,n⟩ 1#u32 hw.2 (rv,a) ha
        cases rv <;> simp only [uncurry_apply_pair, bind_ok] at h
        · split at h
          · cases core.result.Result.Ok.inj (Result.ok_injective h)
            exact ⟨localOk,inboundOk⟩
          · iterate 2 obtain ⟨_,_,h⟩ := bind_eq_ok h
            exact ih _ _ _ (s.keys,a.keys,a.bytes) ⟨localOk,inboundOk⟩ out h
        · simp at h
      · simp at h
  · intro loop ih args pos direct w hw out h
    obtain ⟨_,_,_⟩ := args
    obtain ⟨_,_⟩ := pos
    obtain ⟨_,_⟩ := direct
    obtain ⟨_,_,h⟩ := bind_eq_ok h
    exact ih _ _ _ _ _ _ _ w _ hw out h
  · intro loop step ih one ranks skip rank host direct dedup names w j hw out h
    dsimp only at h
    split at h
    · obtain ⟨v,hv,h⟩ := bind_eq_ok h
      cases v <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
      · obtain ⟨_,_,h⟩ := bind_eq_ok h
        exact ih _ _ _ _ _ _ _ _ _ (one _ _ _ _ _ hw _ hv) out h
      · simp at h
    · cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact hw
  · intro comp ih args j pos direct w hw out h
    obtain ⟨_,_,_⟩ := args
    obtain ⟨_,_⟩ := pos
    obtain ⟨_,_⟩ := direct
    obtain ⟨l,i,n⟩ := w
    iterate 2 obtain ⟨_,_,h⟩ := bind_eq_ok h
    split at h
    · cases core.result.Result.Ok.inj (Result.ok_injective h)
      exact hw
    · obtain ⟨rank,_,h⟩ := bind_eq_ok h
      cases rank with
      | none =>
        cases core.result.Result.Ok.inj (Result.ok_injective h)
        exact hw
      | some r =>
        obtain ⟨g,_,h⟩ := bind_eq_ok h
        cases g with
        | Collective o => exact ih o r _ _ hw out h
        | Compute =>
          obtain ⟨⟨_,_⟩, hi,h⟩ := bind_eq_ok h
          cases core.result.Result.Ok.inj (Result.ok_injective h)
          exact ⟨insert_clean hw.1 hi,hw.2⟩

/-- Every successful compiler entry stores empty waits as None. This holds
independently of the shape and contents of the predecessor table. -/
theorem compact_roots {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (key : Key) (R : scenario.compile.entries.AfterRanks) :
    CompactRoots GI groups key R := by
  intro r _ w h
  simp only [scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow.entry,
    RootsOf, scenario.compile.entries.entry, lift, bind_ok] at h
  iterate 2 obtain ⟨_,_,h⟩ := bind_eq_ok h
  exact follow_clean GI groups _ _ _ (.None,.None,0#u64) (by simp [CompactEntry,keysOf]) w h

end

/-- The identity table needs only the tree's own keys and the keys explicitly
named by the host entries. The bound counts keys before deduplication. -/
def Covers (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp) (known : SKey → Prop) (limit : Nat) : Prop :=
  (∀ g ∈ edges p, known (stageKey stamp p g)) ∧
  ∀ r < p.ranks, let st := entryModel P depth q q.hosts[r]!
    st.1.length + st.2.length ≤ limit ∧
    ∀ k ∈ st.1.map (toR ord) ++ (st.2.map Prod.fst).map (toR ord), known k

private theorem bound_entries (h : Shape p key c bs)
    (callbacks : EntriesOk
      (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
      (RootsOf groups key R) p ent ())
    (hw : ExactEntries P depth ord q p ent)
    (coverage : Covers P depth ord q p stamp known limit) :
    ∀ r < p.ranks, ∀ w, ent r = .Ok w → BoundEntry known limit w := by
  intro r hr w eq
  have out := (hw r hr).1
  rw [eq] at out
  obtain ⟨l, i, _⟩ := TreeProof.out_ok out
  have rv : (u32 r).val = r := u32_val _ (by have := (bounds h.fits).2.2.2.2.2.2.1; omega)
  have run := callbacks.entry (u32 r) (by rwa [rv])
  rw [rv,eq] at run
  refine ⟨compact_roots GI groups key R _ (by rw [rv, h.ranks]; exact hr) w run, ?_, ?_⟩
  · simpa only [l, i, List.length_map] using (coverage.2 r hr).1
  · rw [l, i]; exact (coverage.2 r hr).2

section
open DependencySpec (treePosition)
open scenario.compile.identities (Unstored)

variable {T : Type} {II : scenario.compile.identities.Ids T} {ids : T} {idf : SKey → Nat}

/-- Only a many-key value checks the table offset and then the cardinality
of the sorted, distinct run. A singleton never appends to the table. -/
def Overfull (idf : SKey → Nat) (ks : PKeys) (j : JoinTable) (err : Unstored) : Prop :=
  ∃ v, ks = .Many v ∧ match err with
    | .Table => U32.max < j.val.length
    | .Join => j.val.length ≤ U32.max ∧
        ∃ run, FlowSpec.Ascending (v.val.map idf) run ∧ U32.max < run.length

private theorem max_cast : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
  rw [U32.max_eq, UScalar.cast_val_mod_pow_of_inBounds_eq]
  · simp [core.num.U32.MAX]; decide
  · cases System.Platform.numBits_eq <;> simp_all [core.num.U32.MAX] <;> decide

/-- Resolution refuses exactly the first overflowing conversion. No table
entries are appended on a refusal, even if the run contains just one ID. -/
theorem resolve_overfull_iff {ks : PKeys} {j out : JoinTable} {err : Unstored}
    (hi : IdsOk II ids known idf) (hk : ∀ k ∈ predKeys ks, known k) :
    scenario.compile.identities.resolve II ids ks j = ok (.Err err,out) ↔
      out = j ∧ Overfull idf ks j err := by
  unfold scenario.compile.identities.resolve
  cases ks with
  | None => simp [Overfull]
  | One k =>
    obtain ⟨_,hv,_⟩ := hi.id k (hk k (by simp [predKeys]))
    simp [hv,Overfull]
  | Many v =>
    obtain ⟨fl,hfl,hv⟩ := resolve_loop_spec II ids hi v hk 0#usize
      (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len v)) (by simp)
      (by simp [fvals, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    obtain ⟨run,hr,sorted⟩ := hi.ascending fl
    unfold fvals at hv
    rw [hv] at sorted
    simp only [hfl, hr, bind_ok, lift]
    constructor
    · intro h
      split at h
      · rename_i table
        cases Result.ok_injective h
        refine ⟨rfl, v, rfl, ?_⟩
        change U32.max < j.val.length
        rw [← max_cast]
        simpa using table
      · rename_i table
        split at h
        · rename_i count
          cases Result.ok_injective h
          refine ⟨rfl, v, rfl, ?_, run.val.map (·.val), sorted, ?_⟩
          · rw [← max_cast]; simpa using table
          · rw [← max_cast, List.length_map]; simpa using count
        · split at h <;> obtain ⟨_,_,h⟩ := bind_eq_ok h <;> cases Result.ok_injective h
    · rintro ⟨eq, keys, same, large⟩
      subst out
      cases same
      cases err with
      | Table =>
        have ht : alloc.vec.Vec.len j > UScalar.cast .Usize core.num.U32.MAX := by
          change U32.max < j.val.length at large
          rw [← max_cast] at large
          simpa using large
        simp only [ht, ite_true]
      | Join =>
        obtain ⟨le, xs, ⟨ord, eq⟩, xl⟩ := large
        have nd : xs.Nodup := ord.imp (fun h => Nat.ne_of_lt h)
        have sub : xs ⊆ run.val.map (·.val) := fun x hx => (sorted.2 x).mpr ((eq x).mp hx)
        have count := lt_of_lt_of_le xl (nd.length_le_of_subset sub)
        rw [← max_cast] at le count
        have ht : ¬ alloc.vec.Vec.len j > UScalar.cast .Usize core.num.U32.MAX := by
          simpa using le
        have hc : alloc.vec.Vec.len run > UScalar.cast .Usize core.num.U32.MAX := by
          simpa using count
        simp only [ht, ite_false, hc, ite_true]

/-- A failure leaves the rejected run unappended. An earlier local run, if
successfully stored before an inbound refusal, is retained. -/
def Rejected (II : scenario.compile.identities.Ids T) (ids : T) (idf : SKey → Nat)
    (p : Profile) (stamp : Stamp) (ent : Entries) (e : Edge) (f : Flow) (j : JoinTable) : Prop :=
  ∃ s w err out, f.collective = some s ∧ WaitsFor stamp p ent () e (.Ok w) ∧
    s.local = w.1 ∧ s.inbound = w.2.1 ∧
    scenario.compile.identities.record II ids s none j = ok (.Err err,out) ∧
    ((out = j ∧ Overfull idf w.1 j err) ∨
      (∃ loc, scenario.compile.identities.resolve II ids w.1 j = ok (.Ok loc,out) ∧
        FlowSpec.Stored ((keysOf w.1).map idf) (fvals j.val) (predOf loc) (fvals out.val) ∧
        Overfull idf w.2.1 out err))

private theorem pred_eq (ks : PKeys) : predKeys ks = keysOf ks := by cases ks <;> rfl

/-- All collective schedules use the same checked pair of reservations.
A rejected second run leaves exactly the successful local append. -/
theorem record_failure {s : scenario.compile.CollectiveStageInput} {err : Unstored}
    {out : JoinTable} (hi : IdsOk II ids known idf)
    (known' : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k)
    (many : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ [])
    (j : JoinTable) (space : j.val.length + (predKeys s.local).length +
      (predKeys s.inbound).length ≤ Usize.max)
    (run : scenario.compile.identities.record II ids s none j = ok (.Err err,out)) :
    (out = j ∧ Overfull idf s.local j err) ∨
      (∃ loc, scenario.compile.identities.resolve II ids s.local j = ok (.Ok loc,out) ∧
        FlowSpec.Stored ((keysOf s.local).map idf) (fvals j.val) (predOf loc) (fvals out.val) ∧
        Overfull idf s.inbound out err) := by
  have localKnown := fun k hk => known' k (List.mem_append_left _ hk)
  have inKnown := fun k hk => known' k (List.mem_append_right _ hk)
  obtain ⟨first,mid,h1,stored,_⟩ := resolve_spec II ids hi s.local localKnown
    (fun ks e => many ks (.inl e)) j (by omega)
  unfold scenario.compile.identities.record at run
  cases first with
  | Err u =>
    simp only [h1, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact .inl ((resolve_overfull_iff hi localKnown).mp h1)
  | Ok prev =>
    simp only [h1, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨second,last⟩,h2,run⟩ := bind_eq_ok run
    cases second with
    | Ok => simp only [uncurry_apply_pair, bind_ok] at run; cases Result.ok_injective run
    | Err u =>
      simp only [uncurry_apply_pair, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
      simp at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨rfl,bad⟩ := (resolve_overfull_iff hi inKnown).mp h2
      refine .inr ⟨prev,h1,?_,bad⟩
      rw [← pred_eq]
      exact stored prev rfl

set_option maxHeartbeats 800000 in
theorem record_outcome {f : Flow} {limit : Nat}
    (h : Setup p key c bs stamp S) (he : e ∈ edges p) (hf : Emitted p key S stamp ent e f)
    (hi : IdsOk II ids known idf)
    (internal : ∀ g ∈ edges p, known (stageKey stamp p g))
    (initial : ∀ r < p.ranks, ∀ w, ent r = .Ok w → BoundEntry known limit w)
    (j : JoinTable) (room : j.val.length + limit + 3 ≤ Usize.max) :
    Recorded II ids idf p stamp ent e f j ∨ Rejected II ids idf p stamp ent e f j := by
  obtain ⟨w, hw, hm⟩ := hf
  obtain ⟨⟨a,b⟩,len,known0⟩ := bound_waits h.valid he internal initial hw
  obtain ⟨pos,off,n,⟨ph,ch,r,st⟩,ho,hn,eq⟩ := hm .entry
  let s := f.collective.get (by rw [eq]; rfl)
  have hs : f.collective = some s := by subst f; rfl
  have loc : s.local = w.1 := by subst f; rfl
  have ins : s.inbound = w.2.1 := by subst f; rfl
  have known' : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k := by
    rw [loc, ins, pred_eq, pred_eq]; exact known0
  have many : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ [] := by
    rw [loc, ins]
    rintro ks (eq|eq) nil
    · have he := a (by rw [eq]; exact nil)
      rw [eq] at he; cases he
    · have he := b (by rw [eq]; exact nil)
      rw [eq] at he; cases he
  have space : j.val.length + (predKeys s.local).length + (predKeys s.inbound).length ≤
      Usize.max := by rw [loc, ins, pred_eq, pred_eq]; omega
  obtain ⟨res, out, run, post⟩ := record_spec II ids hi s none known' many j space
  cases res with
  | Ok data =>
    obtain ⟨ident,deps⟩ := data
    refine .inl ⟨s,w,ident,deps,out,hs,hw,run,?_⟩
    obtain ⟨-,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := post ident deps rfl
    rw [loc, ins, pred_eq, pred_eq] at h16
    unfold Stored
    rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
    subst f
    refine ⟨rfl,h.algorithm,ch,h.size,h.total,r,ph,st,h.chunk,?_,ho,hn,rfl,h14,h15,h16⟩
    simp [s, specOf, CollectiveSpec.Collective.pattern, h.algorithm, algOf, policyOf]
  | Err err =>
    refine .inr ⟨s,w,err,out,hs,hw,loc,ins,run,?_⟩
    rw [← loc, ← ins]
    exact record_failure hi known' many j space run

end

/-- The record call can take place after the canonical sort at any offset.
Space for the entry plus three tree receipts suffices for a successful record.
With only host memory guaranteed, the exact refusal point is preserved. -/
def Resolved (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp) (ent : Entries) (e : Edge) (f : Flow) : Prop :=
  ∀ {T : Type} {II : scenario.compile.identities.Ids T} {ids : T} {known : SKey → Prop}
    {idf : SKey → Nat} {limit : Nat}, IdsOk II ids known idf →
    Covers P depth ord q p stamp known limit →
    ∀ j : JoinTable,
      (j.val.length + limit + 3 ≤ U32.max → Recorded II ids idf p stamp ent e f j) ∧
      (j.val.length + limit + 3 ≤ Usize.max →
        Recorded II ids idf p stamp ent e f j ∨ Rejected II ids idf p stamp ent e f j)

private theorem record_all (h : Setup p key c bs stamp S)
    (callbacks : EntriesOk
      (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
      (RootsOf groups key R) p ent ())
    (hw : ExactEntries P depth ord q p ent)
    {es : List Edge} {fs : List Flow} (sub : es ⊆ edges p)
    (run : List.Forall₂ (Emitted p key S stamp ent) es fs) :
    List.Forall₂ (fun e f => Emitted p key S stamp ent e f ∧
      Resolved P depth ord q p stamp ent e f) es fs := by
  induction run with
  | nil => exact .nil
  | cons head _ ih =>
    refine .cons ⟨head, ?_⟩ (ih (fun _ he => sub (List.mem_cons_of_mem _ he)))
    intro T II ids known idf limit hi coverage j
    have initial := bound_entries h.toShape callbacks hw coverage
    exact ⟨record_refines h (sub (by simp)) head hi coverage.1 initial j,
      record_outcome h (sub (by simp)) head hi coverage.1 initial j⟩

/-- **An admitted declaration, including an anonymous one.** The rank table
and callbacks are obtained from the common compiler. The stage count is exact.
The call either refuses at the first entry or child-byte overflow, or appends
the ordered messages. In the latter case the record contract is quantified
over the eventual identity table and join offset. The parent plan need not
contain the current declaration. -/
theorem conformance (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hq : Follows P q) (hnd : q.hosts.Nodup)
    (hk : q.kind = .collective (specOf key S.val (p.channels :: p.heads)))
    (h : Shape p key c bs) (hs : key.traffic.termination = .Bytes S) (ht : S.val = p.total)
    (hc : key.chunk = .EqualRemainderLast) (hl : key.sources.length = p.ranks)
    (sq : p.ranks * p.ranks ≤ Usize.max) (hosts : ulist key.sources.val = q.hosts)
    (after : afterNamesOf key.after = q.after) (rings : layout.rings.val = [])
    (positions : layout.positions.val = []) (o d i : U64)
    (lookup : GI.collective groups o = ok (key, layout))
    (room : ∀ r < p.ranks, (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max)
    (before : Flows) (cap : before.val.length + (edges p).length ≤ Usize.max) :
    ∃ count R ent,
      scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 ∧
      scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
      EntriesOk (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
        (RootsOf groups key R) p ent () ∧ ExactEntries P depth ord q p ent ∧
      ((scenario.compile.identities.collective GI groups before key (o,d,i) = ok (.Err .Join) ∧
        FirstOverflow (gateDemand P depth q p) (edges p)) ∨
       ((∀ g ∈ edges p, gateDemand P depth q p g < 2^64) ∧
        ∃ out more, scenario.compile.identities.collective GI groups before key (o,d,i) =
            ok (.Ok out) ∧
          out.val = before.val ++ more ∧ out.val.length = before.val.length + count.val ∧
          List.Forall₂ (fun e f => Emitted p key S (stampOf key o d i) ent e f ∧
            Resolved P depth ord q p (stampOf key o d i) ent e f) (edges p) more)) := by
  have coll := tree_coll_ok h hs ht hl sq hosts after rings positions
  have setup' := setup h coll.admitted ht hc o d i
  obtain ⟨R, rank, _⟩ := after_ranks_spec GI groups (fun nm => ∃ g ∈ P, g.name = nm)
    (hostsOf P) hG.tables afterNamesOf hG.names key.after (by
      rw [after]
      intro nm mem
      obtain ⟨g, hg, _⟩ := hq.known nm mem
      exact ⟨g, find_mem hg⟩) (alloc.vec.Vec.deref key.sources)
  obtain ⟨count, ent, res, hc', length, fits, callbacks, hw, run, lower⟩ :=
    rooted hG hP (keyOk_inj hG.ordInj hP.unique) hq hnd hk coll lookup rank setup'
      (by simpa only [specOf, h.ranks] using room) before cap
  refine ⟨count, R, ent, hc', length, fits, rank, callbacks, hw, ?_⟩
  cases res with
  | Err err =>
    cases err
    exact .inl ⟨run, lower.first_overflow h.valid hw (List.Subset.refl _)⟩
  | Ok out =>
    have ready := lower.all_ready
    obtain ⟨more, eq, emitted⟩ := lower.success ready
    exact .inr ⟨fun g hg => (ready_iff_demand h.valid hw hg).mp (ready g hg), out, more,
      run, core.result.Result.Ok.inj eq, length.symm ▸ lower.length,
      record_all setup' callbacks hw (List.Subset.refl _) emitted⟩

end TreeProof
