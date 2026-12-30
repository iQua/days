import Proof.Trees.Position
import Proof.Collective.Follow

/-! A tree's contribution to an `after` walk at one rank. The local keys
are its upward send (if any) followed by the sends to its children, stripe
by stripe. Only a fresh inbound broadcast counts toward the byte join. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof DependencySpec

variable {p : Profile} {ordOf : String → U64} {P : Plan}

private def stamp (o : U64) (n : U32) : Stamp :=
  ⟨o, 0#u64, o, n⟩

private def downKey (p : Profile) (nm : String) (k x : Nat) : DKey :=
  .stage nm (treePosition p ⟨true, k, x⟩)

private theorem slot (a : Std.Array U32 3#usize) (i : Usize) (hi : i.val < 3)
    (x : Nat) (rest : List Nat) (h : (a.val.map (·.val)).drop i.val = x :: rest) :
    ∃ t, Array.index_usize a i = ok t ∧ t.val = x := by
  obtain ⟨t, ht, hv⟩ := success (Array.index_usize_spec a i (by simpa))
  have hh := congrArg List.head? h
  rw [List.head?_drop, List.getElem?_map, List.getElem?_eq_getElem (by simpa), ← hv] at hh
  exact ⟨t, ht, Option.some.inj hh⟩

/-- Scan precisely the occupied prefix. Padding and a full array give
the same result when there are no more children. -/
private theorem sent_down_loop_spec (hv : p.Valid) (hf : p.fits = true)
    (hinj : Inj ordOf (KeyOk P)) (nm : String) (n k r : U32)
    (hn : n.val = p.ranks) (hk : k.val < p.channels)
    (a : Std.Array U32 3#usize) (d : Bool) (pad : Nat) (xs : List Nat)
    (i : Usize) (hs : i.val + xs.length + pad = 3)
    (ha : (a.val.map (·.val)).drop i.val = xs ++ List.replicate pad (2^32-1))
    (hm : ∀ x ∈ xs, x ∈ children p k.val r.val)
    (hx : ∀ u ∈ xs.map (downKey p nm k.val), KeyOk P u)
    (L : List DKey) (pk : PKeys) (hp : keysOf pk = L.map (toR ordOf))
    (hL : ∀ u ∈ L, KeyOk P u)
    (room : (foldL d L (xs.map (downKey p nm k.val))).length + 1 < Usize.max) :
    ∃ pk', scenario.compile.trees.sent_down_loop pk (stamp (ordOf nm) n) a k r d i = ok pk' ∧
      keysOf pk' = (foldL d L (xs.map (downKey p nm k.val))).map (toR ordOf) := by
  induction xs generalizing i L pk with
  | nil =>
    refine ⟨pk, ?_, hp⟩
    rw [scenario.compile.trees.sent_down_loop.eq_def]
    by_cases hi : i < 3#usize
    · have lt : i.val < 3 := hi
      have nz : pad = (pad - 1) + 1 := by simp at hs; omega
      rw [List.nil_append, nz, List.replicate_succ] at ha
      obtain ⟨t, ht, tv⟩ := slot a i lt _ _ ha
      have stop : t = core.num.U32.MAX := UScalar.eq_of_val_eq (tv.trans max32.symm)
      simp [hi, ht, stop]
    · simp [hi]
  | cons x xs ih =>
    simp only [List.length_cons] at hs
    have hi : i < 3#usize := by scalar_tac
    rw [List.cons_append] at ha
    obtain ⟨t, ht, tv⟩ := slot a i hi _ _ ha
    have hc := hm x (by simp)
    obtain ⟨lt, _, par⟩ := mem_children.mp hc
    have ne : (t != core.num.U32.MAX) = true := by
      rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, tv, max32]
      have := (bounds hf).2.2.2.2.2.2.1
      omega
    have he := key_eq (stamp := stamp (ordOf nm) n) ordOf nm rfl rfl hn k r t
      ⟨true, k.val, x⟩ hv (mem_edges.mpr ⟨hk, lt, child_nonroot hv hc⟩) rfl par.symm tv
    change scenario.compile.trees.key _ _ _ _ true = ok (toR ordOf (downKey p nm k.val x)) at he
    have hx' := hx (downKey p nm k.val x) (by simp)
    have := (foldL_prefix d ((x :: xs).map (downKey p nm k.val)) L).length_le
    obtain ⟨f, pk', hins, _, hpk'⟩ := insert_toR hinj pk L hp hL _ hx' d (by omega)
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp at jv
    have tail : (a.val.map (·.val)).drop j.val = xs ++ List.replicate pad (2^32-1) := by
      rw [jv, ← List.drop_drop, ha, List.drop_succ_cons, List.drop_zero]
    obtain ⟨pk'', loop, out⟩ := ih j (by omega) tail
      (fun y h => hm y (by simp [h])) (fun u h => hx u (by simp [h]))
      _ pk' hpk' (fun u h => (mem_insL h).elim (hL u) (fun e => e.symm ▸ hx')) room
    refine ⟨pk'', ?_, out⟩
    rw [scenario.compile.trees.sent_down_loop.eq_def]
    simp only [hi, ht, ne, he, hins, hj, loop, bind_ok, uncurry_apply_pair, ↓reduceIte]

private def upKey (p : Profile) (nm : String) (k r : Nat) : DKey :=
  .stage nm (treePosition p ⟨false, k, r⟩)

private def receipt (p : Profile) (nm : String) (k r : Nat) : DKey × Nat :=
  (downKey p nm k r, (Edge.stripe ⟨true, k, r⟩ p).2)

private def up (p : Profile) (nm : String) (k r : Nat) : List DKey :=
  if parent p k r = r then [] else [upKey p nm k r]

private def inbound (p : Profile) (nm : String) (k r : Nat) : List (DKey × Nat) :=
  if parent p k r = r then [] else [receipt p nm k r]

private def down (p : Profile) (nm : String) (k r : Nat) : List DKey :=
  (children p k r).map (downKey p nm k)

private abbrev Run := Result (core.result.Result Waits Unit)

/-- One branch of the extracted completion loop, with its common
continuation named to use the same induction hypothesis on all paths. -/
private def visitParent (key : CollectiveProof.Key) (o : U64) (n c k r t : U32)
    (d : Bool) (w : Waits) (next : Waits → Run) : Run := do
  if t != r then
    let sk ← scenario.compile.trees.key (stamp o n) k r t false
    let (_, l) ← scenario.compile.entries.insert w.1 sk d
    let rk ← scenario.compile.trees.key (stamp o n) k t r true
    let (fresh, i) ← scenario.compile.entries.insert w.2.1 rk d
    if fresh then
      let total ← scenario.compile.stages.total_bytes key
      let c' ← lift (UScalar.cast .U64 c)
      let k' ← lift (UScalar.cast .U64 k)
      let (_, size) ← scenario.compile.stages.collective_chunk_bounds total c' k'
      let sum ← scenario.compile.entries.add w.2.2 size
      let cf ← core.result.Result.Insts.CoreOpsTry.branch sum
      match cf with
      | core.ops.control_flow.ControlFlow.Continue bytes => next (l, i, bytes)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Waits (core.convert.FromSame scenario.compile.entries.Overflow) residual
    else next (l, i, w.2.2)
  else next w

private theorem visitParent_spec {key : CollectiveProof.Key} {S : U64}
    (hv : p.Valid) (hinj : Inj ordOf (KeyOk P)) (nm : String) (n c k r t : U32)
    (hn : n.val = p.ranks) (hc : c.val = p.channels)
    (hk : k.val < p.channels) (hr : r.val < p.ranks) (hp : t.val = parent p k.val r.val)
    (hs : key.traffic.termination = .Bytes S) (ht : S.val = p.total)
    (d : Bool) (st : St) (w : Waits) (hrel : Rel ordOf st w) (hst : StOk P st)
    (hL : ∀ u ∈ up p nm k.val r.val, KeyOk P u)
    (hI : ∀ u ∈ (inbound p nm k.val r.val).map Prod.fst, KeyOk P u)
    (roomL : st.1.length + 1 < Usize.max) (roomI : st.2.length + 1 < Usize.max)
    (next : Waits → Run) (last : St)
    (hpref : foldI d st.2 (inbound p nm k.val r.val) <+: last.2)
    (step : ∀ w', Rel ordOf (foldL d st.1 (up p nm k.val r.val),
      foldI d st.2 (inbound p nm k.val r.val)) w' →
      ∃ res, next w' = ok res ∧ Out ordOf last res) :
    ∃ res, visitParent key (ordOf nm) n c k r t d w next = ok res ∧
      Out ordOf last res := by
  by_cases root : parent p k.val r.val = r.val
  · have eq : t = r := UScalar.eq_of_val_eq (hp.trans root)
    simp only [up, inbound, root, ↓reduceIte, foldL, foldI] at step
    simpa [visitParent, eq] using step w hrel
  have ne : (t != r) = true := by rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, hp]; exact root
  have nr := (parent_eq_self hv).not.mp root
  have send := key_eq (stamp := stamp (ordOf nm) n) ordOf nm rfl rfl hn k r t
    ⟨false, k.val, r.val⟩ hv (mem_edges.mpr ⟨hk, hr, nr⟩) rfl rfl hp
  have recv := key_eq (stamp := stamp (ordOf nm) n) ordOf nm rfl rfl hn k t r
    ⟨true, k.val, r.val⟩ hv (mem_edges.mpr ⟨hk, hr, nr⟩) rfl hp rfl
  let u := upKey p nm k.val r.val
  let m := receipt p nm k.val r.val
  change scenario.compile.trees.key _ _ _ _ false = ok (toR ordOf u) at send
  change scenario.compile.trees.key _ _ _ _ true = ok (toR ordOf m.1) at recv
  simp only [up, inbound, root, ↓reduceIte, foldL, foldI] at step hpref hL hI
  obtain ⟨_, l, il, _, kl⟩ := insert_toR hinj w.1 st.1 hrel.1 hst.1 u
    (hL _ List.mem_cons_self) d roomL
  obtain ⟨fresh, ib, ii, iffFresh, ki⟩ := insert_toR hinj w.2.1 (st.2.map Prod.fst)
    hrel.2.1 hst.2 m.1 (hI _ (List.mem_map_of_mem List.mem_cons_self)) d
    (by simpa using roomI)
  rw [← insI_keys] at ki
  simp only [visitParent, ne, ↓reduceIte, send, recv, il, ii, bind_ok, uncurry_apply_pair]
  by_cases entered : fresh = true
  · obtain ⟨off, size, chunk, pair⟩ := chunk_bounds_spec S (UScalar.cast .U64 c)
      (UScalar.cast .U64 k) (by rw [widen, hc]; omega) (by rw [widen, widen, hc]; exact hk)
    have size_eq : size.val = m.2 := by
      rw [widen, widen, hc, ht] at pair
      exact (Prod.mk.inj pair).2
    have sum : isum (insI d st.2 m) = w.2.2.val + size.val := by
      rw [insI_fresh _ _ _ (iffFresh.mp entered), hrel.2.2, size_eq]
      simp [isum]
    simp only [entered, ↓reduceIte, scenario.compile.stages.total_bytes, hs, lift, bind_ok,
      chunk, uncurry_apply_pair]
    obtain ⟨fits, over⟩ := add_spec w.2.2 size
    by_cases small : w.2.2.val + size.val ≤ U64.max
    · obtain ⟨bytes, add, bv⟩ := fits small
      simp only [add, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact step (l, ib, bytes) ⟨kl, ki, bv.trans sum.symm⟩
    · have exceeds : U64.max < isum last.2 :=
        lt_of_lt_of_le (by rw [sum]; omega) (isum_prefix hpref)
      simp only [over (by omega), core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨.Err (), by simp, fun h => False.elim ((not_le.mpr exceeds) h), fun _ => rfl⟩
  · have already : d = true ∧ m.1 ∈ st.2.map Prod.fst := by
      by_contra h; exact entered (iffFresh.mpr h)
    simp only [entered]
    exact step (l, ib, w.2.2) ⟨kl, ki, by
      change w.2.2.val = isum (insI d st.2 m)
      rw [insI_stale _ _ _ already, hrel.2.2]⟩

private def sends (p : Profile) (nm : String) (r : Nat) (ks : List Nat) : List DKey :=
  ks.flatMap fun k => up p nm k r ++ down p nm k r

private def receipts (p : Profile) (nm : String) (r : Nat) (ks : List Nat) :
    List (DKey × Nat) :=
  ks.flatMap fun k => inbound p nm k r

private theorem sends_step (nm : String) (r k a : Nat) :
    sends p nm r (List.range' k (a+1)) =
      (up p nm k r ++ down p nm k r) ++ sends p nm r (List.range' (k+1) a) := by
  rw [sends, List.range'_succ, List.flatMap_cons]; rfl

private theorem receipts_step (nm : String) (r k a : Nat) :
    receipts p nm r (List.range' k (a+1)) =
      inbound p nm k r ++ receipts p nm r (List.range' (k+1) a) := by
  rw [receipts, List.range'_succ, List.flatMap_cons]; rfl

private theorem foldL_append (d : Bool) (l a b : List DKey) :
    foldL d l (a ++ b) = foldL d (foldL d l a) b := by
  induction a generalizing l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, foldL, ih]

private theorem foldI_append (d : Bool) (l a b : List (DKey × Nat)) :
    foldI d l (a ++ b) = foldI d (foldI d l a) b := by
  induction a generalizing l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, foldI, ih]

private def loop (key : CollectiveProof.Key) (o : U64) (n c : U32)
    (bs : alloc.vec.Vec Branch) (r : U32) (d : Bool) (k : U32) (w : Waits) : Run :=
  scenario.compile.trees.completion_loop key.issue_order key.algorithm key.flow_count key.sources
    key.sinks key.priority key.traffic key.name key.after key.shape key.chunk key.rendezvous r d w.1 w.2.1 w.2.2 c
    (alloc.vec.Vec.deref bs) n o o n k

private theorem loop_spec {key : CollectiveProof.Key} {S : U64}
    {c : U32} {bs : alloc.vec.Vec Branch} (h : Shape p key c bs)
    (hs : key.traffic.termination = .Bytes S) (ht : S.val = p.total)
    (hinj : Inj ordOf (KeyOk P)) (nm : String) (n r : U32)
    (hn : n.val = p.ranks) (hr : r.val < p.ranks) (d : Bool)
    (a : Nat) (k : U32) (ha : k.val + a = p.channels)
    (own : StOk P (sends p nm r.val (List.range' k.val a), receipts p nm r.val (List.range' k.val a)))
    (st : St) (w : Waits) (hrel : Rel ordOf st w) (hst : StOk P st)
    (roomL : (foldL d st.1 (sends p nm r.val (List.range' k.val a))).length + 1 < Usize.max)
    (roomI : (foldI d st.2 (receipts p nm r.val (List.range' k.val a))).length + 1 < Usize.max) :
    ∃ res, loop key (ordOf nm) n c bs r d k w = ok res ∧
      Out ordOf (foldL d st.1 (sends p nm r.val (List.range' k.val a)),
        foldI d st.2 (receipts p nm r.val (List.range' k.val a))) res := by
  induction a generalizing k st w with
  | zero =>
    have endK : ¬ k < c := by
      have eq : k = c := UScalar.eq_of_val_eq (by rw [h.channels]; omega)
      rw [eq]; exact lt_irrefl _
    rw [loop, scenario.compile.trees.completion_loop.eq_def, ite_eq_right endK]
    exact ⟨_, rfl, out_ok hrel⟩
  | succ a ih =>
    have hk : k.val < p.channels := by omega
    have lt : k < c := by change k.val < c.val; rw [h.channels]; exact hk
    obtain ⟨m, base, ix, b, hm, hb, hi, get, pack⟩ := branch_at h n k r hn hr
    obtain ⟨j, inc, jv⟩ := success (UScalar.add_spec (x := k) (y := 1#u32) (by scalar_tac))
    simp at jv
    -- Every intermediate state is a prefix of the final lists, even with deduplication.
    have startL : st.1.length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldL_prefix _ _ _).length_le 1) roomL
    have startI : st.2.length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldI_prefix _ _ _).length_le 1) roomI
    rw [sends_step, receipts_step] at own ⊢
    rw [sends_step, foldL_append, foldL_append] at roomL
    rw [receipts_step, foldI_append] at roomI
    rw [foldL_append, foldL_append, foldI_append]
    have up_ok : ∀ u ∈ up p nm k.val r.val, KeyOk P u :=
      fun u hu => own.1 u (List.mem_append_left _ (List.mem_append_left _ hu))
    have down_ok : ∀ u ∈ down p nm k.val r.val, KeyOk P u :=
      fun u hu => own.1 u (List.mem_append_left _ (List.mem_append_right _ hu))
    have in_ok : ∀ u ∈ (inbound p nm k.val r.val).map Prod.fst, KeyOk P u := by
      intro u hu
      apply own.2 u
      rw [List.map_append]; exact List.mem_append_left _ hu
    have rest : StOk P (sends p nm r.val (List.range' j.val a),
        receipts p nm r.val (List.range' j.val a)) := by
      rw [jv]
      constructor
      · exact fun u hu => own.1 u (List.mem_append_right _ hu)
      · intro u hu
        apply own.2 u
        rw [List.map_append]; exact List.mem_append_right _ hu
    let next (w' : Waits) : Run := do
      let l ← scenario.compile.trees.sent_down w'.1 (stamp (ordOf nm) n) b.children k r d
      let j' ← k + 1#u32
      loop key (ordOf nm) n c bs r d j' (l, w'.2)
    have step : loop key (ordOf nm) n c bs r d k w =
        visitParent key (ordOf nm) n c k r b.parent d w next := by
      rw [loop, scenario.compile.trees.completion_loop.eq_def]
      simp only [visitParent, lt, ↓reduceIte, hm, hb, hi, lift, get, bind_ok]
      rfl
    rw [step]
    refine visitParent_spec h.valid hinj nm n c k r b.parent hn h.channels hk hr pack.1 hs ht d
      st w hrel hst up_ok in_ok startL startI next _ (foldI_prefix _ _ _) ?_
    intro w' rel'
    have ldc := children_length_le h.valid k.val r.val
    have childRoom : (foldL d (foldL d st.1 (up p nm k.val r.val))
        (down p nm k.val r.val)).length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldL_prefix _ _ _).length_le 1) roomL
    have local_ok := foldL_ok d _ _ hst.1 up_ok
    obtain ⟨l, scan, keys⟩ := sent_down_loop_spec h.valid h.fits hinj nm n k r hn hk b.children d
      (3 - (children p k.val r.val).length) (children p k.val r.val)
      0#usize (by simp; omega) (by simpa using pack.2) (fun _ hm => hm)
      down_ok (foldL d st.1 (up p nm k.val r.val)) w'.1 rel'.1 local_ok childRoom
    simp only [next, scenario.compile.trees.sent_down, scan, inc, bind_ok]
    rw [← jv] at roomL roomI ⊢
    exact ih j (by omega) rest
      (foldL d (foldL d st.1 (up p nm k.val r.val)) (down p nm k.val r.val),
        foldI d st.2 (inbound p nm k.val r.val)) (l, w'.2) ⟨keys, rel'.2⟩
      ⟨foldL_ok d _ _ local_ok down_ok, foldI_ok d _ _ hst.2 in_ok⟩ roomL roomI

private theorem sent_eq (nm : String) (C : CollectiveSpec.Collective) (r : Nat) (hr : r < C.n) :
    treeSentAt nm C r = sends (treeProfile C) nm r (List.range' 0 (treeProfile C).channels) := by
  simp only [treeSentAt, hr, ↓reduceIte, List.range_eq_range', sends]
  congr 1
  funext k
  unfold treeSentOn up down
  split <;> simp [upKey, downKey, Function.comp_def]

private theorem received_eq (nm : String) (C : CollectiveSpec.Collective) (r : Nat)
    (hr : r < C.n) :
    treeReceivedAt nm C r =
      receipts (treeProfile C) nm r (List.range' 0 (treeProfile C).channels) := by
  simp only [treeReceivedAt, hr, ↓reduceIte, List.range_eq_range', receipts]
  congr 1
  funext k
  unfold treeReceivedOn inbound
  split <;> rfl

/-- Every stripe's ordered sends and final receipt agree with the dependency
model, including pre-existing keys, repeated waits and checked byte addition. -/
theorem completion_spec {q : Group} {C : CollectiveSpec.Collective} {key : CollectiveProof.Key}
    {c : U32} {bs : alloc.vec.Vec Branch} {S : U64}
    (h : Shape (treeProfile C) key c bs) (ha : C.algorithm = .treeAllReduce)
    (hs : key.traffic.termination = .Bytes S) (ht : S.val = C.total) :
    TreeCompletion q C key := by
  obtain ⟨_, _, _, _, _, _, small, hc⟩ := bounds h.fits
  refine ⟨hc, fun k _ _ hr => parent_lt h.valid k hr, ?_⟩
  intro ordOf P hinj rank hr own d st w hrel hst roomL roomI
  have cast : (UScalar.cast .U32 key.flow_count).val = (treeProfile C).ranks := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h.ranks]; scalar_tac), h.ranks]
  rw [sent_eq _ _ _ hr] at roomL ⊢
  rw [received_eq _ _ _ hr] at roomI ⊢
  simp only [OwnOk, sentAt, receivedAt, ha, sent_eq _ _ _ hr, received_eq _ _ _ hr] at own
  have result := loop_spec h hs ht hinj q.name (UScalar.cast .U32 key.flow_count)
    rank cast hr d (treeProfile C).channels 0#u32 (by simp) own st w hrel hst roomL roomI
  rcases w with ⟨l, i, b⟩
  simp only [scenario.compile.trees.completion, h.plan, bind_ok, uncurry_apply_pair, lift]
  exact result

end TreeProof
