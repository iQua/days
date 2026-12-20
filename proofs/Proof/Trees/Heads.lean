import Proof.Trees.Pair

/-!
# Head discovery from ordered hosts

The extracted scan reads each host from its source slice, looks up its
server, and consults the recorded set only at the start of a server run.
The two examples of the placement interface cover single-host nodes and
a table of servers with a membership set.
-/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustTrees TreeSpec

variable {S : Type} {inst : trees.Nodes S} {hosts : Slice U64} {initial : S}
  {lookup : U64 → Option U64} {p : Profile} {channels total : Nat} {ranks : U32}

/-- Every host in the ordered slice resolves to a server. -/
def Mapped (hosts : Slice U64) (lookup : U64 → Option U64) : Prop :=
  ∀ host ∈ hosts.val, lookup host ≠ none

/-- Server labels in rank order. A missing label is rejected before its
value can be used as a label in a successful scan. -/
def serverOrder (hosts : Slice U64) (lookup : U64 → Option U64) : List Nat :=
  hosts.val.map fun host => ((lookup host).map (·.val)).getD 0

/-- Contract of the two placement methods. A recorded label must have
come from an earlier host. This permits a stateless implementation when
all hosts and all their server labels are distinct. -/
structure NodeState (inst : trees.Nodes S) (hosts : Slice U64) (initial : S)
    (lookup : U64 → Option U64) (records : S → List Nat → Prop) : Prop where
  start : records initial []
  server : ∀ state seen, records state seen → ∀ host, inst.server state host = ok (lookup host)
  first : ∀ state seen, records state seen → ∀ (i : Nat) (server : U64),
    (serverOrder hosts lookup)[i]? = some server.val →
    seen ⊆ (serverOrder hosts lookup).take i →
    ∃ next, inst.first state server = ok (decide (server.val ∉ seen), next) ∧
      (server.val ∉ seen → records next (seen ++ [server.val]))

def NodesContract (inst : trees.Nodes S) (hosts : Slice U64) (initial : S)
    (lookup : U64 → Option U64) : Prop :=
  ∃ records, NodeState inst hosts initial lookup records

def trackingNodes (lookup : U64 → Option U64) : trees.Nodes (List Nat) where
  server _ host := ok (lookup host)
  first seen server :=
    ok (decide (server.val ∉ seen), if server.val ∈ seen then seen else server.val :: seen)

theorem tracking_contract (hosts : Slice U64) (lookup : U64 → Option U64) :
    NodesContract (trackingNodes lookup) hosts [] lookup := by
  refine ⟨fun state seen => ∀ i, i ∈ state ↔ i ∈ seen, fun _ => Iff.rfl,
    fun _ _ _ _ => rfl, ?_⟩
  intro state seen h i server _ _
  dsimp only [trackingNodes]
  simp only [h server.val]
  refine ⟨_, rfl, ?_⟩
  intro hn j
  simp [hn, h j, or_comm]

def singletonNodes : trees.Nodes Unit where
  server _ host := ok (some host)
  first _ _ := ok (true, ())

theorem singleton_contract (hosts : Slice U64) (h : (hosts.val.map (·.val)).Nodup) :
    NodesContract singletonNodes hosts () some := by
  refine ⟨fun _ _ => True, trivial, fun _ _ _ _ => rfl, ?_⟩
  intro state seen _ i server hi hs
  have hu : (serverOrder hosts some).Nodup := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
  have hn : server.val ∉ seen := by
    intro hm
    obtain ⟨j, hj, hj'⟩ := List.mem_take_iff_getElem.mp (hs hm)
    have := hu.getElem_inj_iff.mp (hj'.trans he.symm)
    omega
  exact ⟨(), by simp [singletonNodes, hn], fun _ => trivial⟩

/-! ## Prefixes of the mathematical run list -/

private def isStart (servers : List Nat) (i : Nat) : Bool :=
  i == 0 || servers[i]? != servers[i - 1]?

private def headsTo (servers : List Nat) (n : Nat) : List Nat :=
  (List.range n).filter (isStart servers)

private def visits (servers : List Nat) (n : Nat) : List Nat :=
  (headsTo servers n).map fun r => servers.getD r 0

variable {servers : List Nat} {i : Nat} {server : U64} {previous : Option U64}

private theorem heads_step (servers : List Nat) (i : Nat) :
    headsTo servers (i+1) =
      headsTo servers i ++ (if isStart servers i then [i] else []) := by
  simp [headsTo, List.range_succ, List.filter_cons]

private theorem visits_step (hi : servers[i]? = some server.val) :
    visits servers (i+1) =
      visits servers i ++ (if isStart servers i then [server.val] else []) := by
  simp only [visits, heads_step, List.map_append]
  split <;> simp [List.getD_eq_getElem?_getD, hi]

private theorem visits_subset (hi : i ≤ servers.length) :
    visits servers i ⊆ servers.take i := by
  intro n hn
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  refine List.mem_take_iff_getElem.mpr ⟨j, by omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem visits_distinct (hc : contiguous servers = true) (hi : i ≤ servers.length) :
    (visits servers i).Nodup := by
  have hall : (visits servers servers.length).Nodup := of_decide_eq_true hc
  have hs : (visits servers i).Sublist (visits servers servers.length) :=
    ((List.range_sublist.mpr hi).filter _).map _
  exact hs.nodup hall

private theorem start_iff (hv : previous.map (·.val) = if i = 0 then none else servers[i-1]?)
    (hi : servers[i]? = some server.val) :
    isStart servers i = (previous != some server) := by
  by_cases h : i = 0
  · simp [h] at hv
    simp [isStart, h, hv]
  · rw [ite_eq_right h] at hv
    apply Bool.eq_iff_iff.mpr
    unfold isStart
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, bne_iff_ne, hi, ← hv]
    cases previous <;> simp only [h, false_or, Option.map_none, Option.map_some,
      ne_eq, Option.some.injEq, UScalar.eq_equiv] <;> simp [eq_comm]

private theorem order_length : (serverOrder hosts lookup).length = hosts.val.length := by
  simp [serverOrder]

private theorem order_at (hi : i < hosts.val.length) (hs : lookup hosts.val[i] = some server) :
    (serverOrder hosts lookup)[i]? = some server.val := by
  simp [serverOrder, List.getElem?_eq_getElem hi, hs]

private theorem read_host (hosts : Slice U64) (i : Usize) (hi : i.val < hosts.val.length) :
    Slice.index_usize hosts i = ok hosts.val[i.val] := by
  obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec hosts i hi)
  rw [hx, xv]

private theorem compare_previous (previous : Option U64) (server : U64) :
    (match previous with
    | none => ok true
    | some prev => ok (prev != server)) = ok (previous != some server) := by
  cases previous <;> rfl

/-! ## The scan invariant -/

private abbrev Starts := alloc.vec.Vec U32

private structure Scan (hosts : Slice U64) (lookup : U64 → Option U64)
    (records : S → List Nat → Prop) (state : S) (starts : Starts)
    (previous : Option U64) (i : Nat) : Prop where
  bound : i ≤ hosts.val.length
  known : ∀ j (hj : j < hosts.val.length), j < i → lookup hosts.val[j] ≠ none
  last : previous.map (·.val) = if i = 0 then none else (serverOrder hosts lookup)[i-1]?
  ranks : starts.val.map (·.val) = headsTo (serverOrder hosts lookup) i
  recorded : records state (visits (serverOrder hosts lookup) i)
  distinct : (visits (serverOrder hosts lookup) i).Nodup

variable {records : S → List Nat → Prop} {state next : S} {starts out : Starts}

private theorem Scan.init (hc : NodeState inst hosts initial lookup records) (capacity : Usize) :
    Scan hosts lookup records initial (alloc.vec.Vec.with_capacity U32 capacity) none 0 :=
  ⟨Nat.zero_le _, fun _ _ h => by omega, rfl, rfl, hc.start, List.nodup_nil⟩

private theorem Scan.advance (t : Scan hosts lookup records state starts previous i)
    (hi : i < hosts.val.length) (hs : lookup hosts.val[i] = some server)
    (hr : out.val.map (·.val) = headsTo (serverOrder hosts lookup) (i+1))
    (hrec : records next (visits (serverOrder hosts lookup) (i+1)))
    (hd : (visits (serverOrder hosts lookup) (i+1)).Nodup) :
    Scan hosts lookup records next out (some server) (i+1) := by
  refine ⟨hi, ?_, ?_, hr, hrec, hd⟩
  · intro j hj hj'
    by_cases he : j = i
    · subst j
      rw [hs]
      exact Option.some_ne_none _
    · exact t.known j hj (by omega)
  · simp [order_at hi hs]

private theorem Scan.same (t : Scan hosts lookup records state starts previous i)
    (hi : i < hosts.val.length) (hs : lookup hosts.val[i] = some server)
    (he : previous = some server) :
    Scan hosts lookup records state starts previous (i+1) := by
  have ho := order_at hi hs
  have hn : isStart (serverOrder hosts lookup) i = false := by
    rw [start_iff t.last ho, he, bne_self_eq_false]
  have hvis : visits (serverOrder hosts lookup) (i+1) = visits (serverOrder hosts lookup) i := by
    rw [visits_step ho, hn]; simp
  rw [he]
  apply t.advance hi hs
  · rw [heads_step, hn]; simpa using t.ranks
  · rw [hvis]; exact t.recorded
  · rw [hvis]; exact t.distinct

private theorem Scan.change (t : Scan hosts lookup records state starts previous i)
    (hi : i < hosts.val.length) (hs : lookup hosts.val[i] = some server)
    (he : previous ≠ some server) (hn : server.val ∉ visits (serverOrder hosts lookup) i)
    (hr : records next (visits (serverOrder hosts lookup) i ++ [server.val]))
    (hw : out.val.map (·.val) = starts.val.map (·.val) ++ [i]) :
    Scan hosts lookup records next out (some server) (i+1) := by
  have ho := order_at hi hs
  have hy : isStart (serverOrder hosts lookup) i = true := by
    rw [start_iff t.last ho, bne_iff_ne]; exact he
  have hvis := visits_step ho
  rw [ite_eq_left hy] at hvis
  apply t.advance hi hs
  · rw [heads_step, ite_eq_left hy, hw, t.ranks]
  · rw [hvis]; exact hr
  · rw [hvis, List.nodup_append_comm, List.singleton_append, List.nodup_cons]
    exact ⟨hn, t.distinct⟩

private theorem Scan.push (t : Scan hosts lookup records state starts previous i)
    (hi : i < hosts.val.length) (hcap : hosts.val.length < 2^32)
    (rank : Usize) (hr : rank.val = i) :
    ∃ out, alloc.vec.Vec.push starts (UScalar.cast .U32 rank) = ok out ∧
      out.val.map (·.val) = starts.val.map (·.val) ++ [i] := by
  have hl : starts.val.length ≤ i := by
    have hx := congrArg List.length t.ranks
    rw [List.length_map] at hx
    rw [hx, headsTo]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have hm : hosts.val.length ≤ Usize.max := hosts.property
  have hv : (UScalar.cast .U32 rank).val = i := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; exact hr
    change rank.val < 2^32
    omega
  obtain ⟨out, hx, ov⟩ := success (alloc.vec.Vec.push_spec starts (UScalar.cast .U32 rank) (by omega))
  exact ⟨out, hx, by simp [ov, hv]⟩

/-- Hosts must fit the extracted rank type, be mapped and appear in a
single run per server. -/
def HeadsAdmissible (hosts : Slice U64) (lookup : U64 → Option U64) : Prop :=
  hosts.val.length < 2^32 ∧ Mapped hosts lookup ∧ contiguous (serverOrder hosts lookup) = true

private theorem Scan.repeated (t : Scan hosts lookup records state starts previous i)
    (hi : i < hosts.val.length) (hs : lookup hosts.val[i] = some server)
    (he : previous ≠ some server) (hn : server.val ∈ visits (serverOrder hosts lookup) i) :
    ¬ HeadsAdmissible hosts lookup := by
  intro ha
  have ho := order_at hi hs
  have hy : isStart (serverOrder hosts lookup) i = true := by
    rw [start_iff t.last ho, bne_iff_ne]; exact he
  have hd := visits_distinct ha.2.2
    (show i+1 ≤ (serverOrder hosts lookup).length by rw [order_length]; exact hi)
  rw [visits_step ho, ite_eq_left hy, List.nodup_append_comm, List.singleton_append,
    List.nodup_cons] at hd
  exact hd.1 hn

private def HeadsResult (hosts : Slice U64) (lookup : U64 → Option U64)
    (result : Result (Option Starts × S)) : Prop :=
  (¬ HeadsAdmissible hosts lookup → ∃ final, result = ok (none, final)) ∧
    (HeadsAdmissible hosts lookup → ∃ heads final, result = ok (some heads, final) ∧
      heads.val.map (·.val) = headsOf (serverOrder hosts lookup))

private theorem fail_heads (hn : ¬ HeadsAdmissible hosts lookup) (state : S) :
    HeadsResult hosts lookup (ok (none, state)) :=
  ⟨fun _ => ⟨state, rfl⟩, fun ha => False.elim (hn ha)⟩

private theorem Scan.finish (t : Scan hosts lookup records state starts previous i)
    (hcap : hosts.val.length < 2^32) (he : i = hosts.val.length) :
    HeadsResult hosts lookup (ok (some starts, state)) := by
  have hs : i = (serverOrder hosts lookup).length := he.trans order_length.symm
  have hall : Mapped hosts lookup := by
    intro host hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact t.known j hj (by omega)
  have hd := t.distinct
  rw [hs] at hd
  have ha : HeadsAdmissible hosts lookup := ⟨hcap, hall, decide_eq_true hd⟩
  exact ⟨fun hn => False.elim (hn ha), fun _ => ⟨starts, state, rfl, by rw [t.ranks, hs]; rfl⟩⟩

/-- Running the extracted body either finds an unmapped host or a
repeated run, or extends the scan by exactly one host. -/
private theorem scan_heads (hc : NodeState inst hosts initial lookup records)
    (hcap : hosts.val.length < 2^32) (state : S) (starts : Starts)
    (previous : Option U64) (rank : Usize)
    (t : Scan hosts lookup records state starts previous rank.val) :
    HeadsResult hosts lookup (trees.heads_loop inst hosts state starts previous rank) := by
  have hl : (Slice.len hosts).val = hosts.val.length := by simp [Slice.len]
  rw [trees.heads_loop.eq_def]
  by_cases hlt : rank < Slice.len hosts
  · have hi : rank.val < hosts.val.length := by rw [← hl]; exact hlt
    simp only [ite_eq_left hlt, read_host hosts rank hi, bind_ok, hc.server state _ t.recorded]
    cases hs : lookup hosts.val[rank.val] with
    | none =>
      exact fail_heads (fun ha => ha.2.1 _ (List.getElem_mem hi) hs) state
    | some server =>
      have hm : hosts.val.length ≤ Usize.max := hosts.property
      obtain ⟨rank', hr, rv⟩ := success (Usize.add_spec (x := rank) (y := 1#usize) (by simp; omega))
      change rank'.val = rank.val + 1 at rv
      simp only [bind_ok, hr]
      conv =>
        arg 3
        arg 1
        apply compare_previous previous server
      rw [bind_ok]
      by_cases he : previous = some server
      · rw [ite_eq_right (show ¬ (previous != some server) = true by simp [he])]
        exact scan_heads hc hcap state starts previous rank' (rv.symm ▸ t.same hi hs he)
      · have ho := order_at hi hs
        have hb : rank.val ≤ (serverOrder hosts lookup).length := by rw [order_length]; omega
        obtain ⟨next, hn, nr⟩ := hc.first state _ t.recorded _ _ ho (visits_subset hb)
        simp only [ite_eq_left (bne_iff_ne.mpr he), hn, bind_ok]
        by_cases hv : server.val ∈ visits (serverOrder hosts lookup) rank.val
        · have hx := t.repeated hi hs he hv
          simp [hv]
          exact fail_heads hx next
        · obtain ⟨out, hw, ov⟩ := t.push hi hcap rank rfl
          have t' := t.change hi hs he hv (nr hv) ov
          simp [hv, lift, hw]
          exact scan_heads hc hcap next out (some server) rank' (rv.symm ▸ t')
  · rw [ite_eq_right hlt]
    have hu : ¬ rank.val < (Slice.len hosts).val := hlt
    have := t.bound
    exact t.finish hcap (by omega)
termination_by hosts.val.length - rank.val
decreasing_by all_goals omega

/-! ## Exact admission and composition with the parent/child builder -/

/-- The extracted function succeeds exactly on the admissible host lists.
There is no assumption about the order of the server identifiers. -/
theorem heads_checked (hc : NodesContract inst hosts initial lookup) :
    (¬ HeadsAdmissible hosts lookup → ∃ final, trees.heads inst hosts initial = ok (none, final)) ∧
    (HeadsAdmissible hosts lookup → ∃ heads final,
      trees.heads inst hosts initial = ok (some heads, final) ∧
      heads.val.map (·.val) = headsOf (serverOrder hosts lookup)) := by
  change HeadsResult hosts lookup (trees.heads inst hosts initial)
  obtain ⟨records, h⟩ := hc
  have hl : (Slice.len hosts).val = hosts.val.length := by simp [Slice.len]
  have hm : (UScalar.cast .Usize core.num.U32.MAX).val = 2^32 - 1 := by
    rw [U32.cast_Usize_val_eq]
    rfl
  simp only [trees.heads, lift, bind_ok]
  by_cases hbig : Slice.len hosts > UScalar.cast .Usize core.num.U32.MAX
  · rw [ite_eq_left hbig]
    change (UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len hosts).val at hbig
    exact fail_heads (fun ha => by have := ha.1; omega) initial
  · rw [ite_eq_right hbig]
    change ¬ (UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len hosts).val at hbig
    exact scan_heads h (by omega) _ _ none 0#usize (Scan.init h _)

theorem heads_refuse_unknown (hc : NodesContract inst hosts initial lookup)
    {host : U64} (hh : host ∈ hosts.val) (hn : lookup host = none) :
    ∃ final, trees.heads inst hosts initial = ok (none, final) :=
  (heads_checked hc).1 fun ha => ha.2.1 _ hh hn

theorem heads_refuse_split (hc : NodesContract inst hosts initial lookup)
    (hn : contiguous (serverOrder hosts lookup) = false) :
    ∃ final, trees.heads inst hosts initial = ok (none, final) :=
  (heads_checked hc).1 fun ha => Bool.noConfusion (hn.symm.trans ha.2.2)

/-- The very slice produced by the scan supplies both pair-builder passes.
The profile supplies channel and message bounds independently of placement. -/
theorem heads_pair_refines (hc : NodesContract inst hosts initial lookup)
    (hk : Mapped hosts lookup) (hp : profile (serverOrder hosts lookup) channels total = some p)
    (hr : ranks.val = p.ranks) :
    ∃ heads final pair, trees.heads inst hosts initial = ok (some heads, final) ∧
      heads.val.map (·.val) = p.heads ∧ trees.pair ranks heads.slice = ok (some pair) ∧
      PairOk p pair := by
  have hv := profile_valid hp
  unfold profile at hp
  dsimp only at hp
  split at hp
  · next ha =>
      cases hp
      simp only [Bool.and_eq_true] at ha
      obtain ⟨ht, hf⟩ := ha
      have hb : hosts.val.length < 2^32 := by
        have hx := hf
        simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq, order_length] at hx
        omega
      obtain ⟨heads, final, hs, hh⟩ := (heads_checked hc).2 ⟨hb, hk, ht⟩
      obtain ⟨pair, hp, hpair⟩ := pair_refines hv hf hr (heads := heads.slice) hh
      exact ⟨heads, final, pair, hs, hh, hp, hpair⟩
  · contradiction

/-- Non-rail placement uses the host's own identifier as its server.
No membership set is needed because source validation excludes duplicates. -/
theorem singleton_pair_refines (h : (hosts.val.map (·.val)).Nodup)
    (hp : profile (hosts.val.map (·.val)) channels total = some p) (hr : ranks.val = p.ranks) :
    ∃ heads final pair, trees.heads singletonNodes hosts () = ok (some heads, final) ∧
      heads.val.map (·.val) = p.heads ∧ trees.pair ranks heads.slice = ok (some pair) ∧
      PairOk p pair :=
  heads_pair_refines (singleton_contract hosts h) (fun _ _ => Option.some_ne_none _) hp hr

end TreeProof
