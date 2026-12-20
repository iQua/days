import Proof.Collective.Entries

/-! The rank tables (`entries::ranks`, `entries::rank_at`): a dependent's rank `r` at host
`hosts[r]` finds, in each listed group, the rank of that host there, or none when the group does
not run there. Identical host lists map rank to rank; otherwise a sorted `(host, rank)` table is
searched. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

/-- The groups boundary as the rank tables use it: each known name's hosts `H`, and a sort and a
search that answer for the tables `sorted` returns. -/
structure TablesOk {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (known : String → Prop) (H : String → List Nat) : Prop where
  hosts : ∀ nm, known nm → ∃ sl : Slice U64, GI.hosts groups nm = ok sl ∧ ulist sl.val = H nm ∧
    sl.val.length < 2 ^ 32
  sorted : ∀ t : alloc.vec.Vec (U64 × U32), ∃ t', GI.sorted groups t = ok t' ∧ t'.val.Perm t.val ∧
    ∀ h : U64, ∃ o, GI.search groups (alloc.vec.Vec.deref t') h = ok o ∧
      (o = none ↔ ∀ p ∈ t'.val, p.1 ≠ h) ∧
      ∀ pos : Usize, o = some pos → ∃ hp : pos.val < t'.val.length, (t'.val[pos.val]'hp).1 = h

theorem all_same_loop_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (known : String → Prop) (H : String → List Nat) (hT : TablesOk GI groups known H)
    (names : Slice String) (hk : ∀ nm ∈ names.val, known nm) (hosts : Slice U64) :
    ∀ (index : Usize), index.val ≤ names.val.length →
      ∃ b, scenario.compile.entries.all_same_loop GI groups names hosts index = ok b ∧
        (b = true ↔ ∀ nm ∈ names.val.drop index.val, H nm = ulist hosts.val) := by
  intro index hle
  rw [scenario.compile.entries.all_same_loop.eq_def]
  by_cases hl : index < Slice.len names
  · simp only [hl, ite_true]
    have hl' : index.val < names.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec names index (by simpa [Slice.length]))
    have xk : known x := hk x (by rw [xv]; exact List.getElem_mem _)
    obtain ⟨sl, hsl, slv, -⟩ := hT.hosts x xk
    simp only [hx, bind_ok, hsl, same_hosts_spec]
    have drop : names.val.drop index.val = x :: names.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']; simp [xv]
    rw [drop]
    by_cases e : ulist sl.val = ulist hosts.val
    · simp only [e, decide_true, ite_true]
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := names.property; scalar_tac))
      simp only [hi2, bind_ok]
      obtain ⟨b, hb, bv⟩ := all_same_loop_spec GI groups known H hT names hk hosts i2
        (by simp at i2v; omega)
      refine ⟨b, hb, ?_⟩
      rw [bv]
      have : i2.val = index.val + 1 := by simp at i2v; omega
      rw [this]; simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨by rw [← slv, e], h⟩, fun h => h.2⟩
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨x, List.mem_cons_self, fun h => e (by rw [slv, h])⟩
  · have : ¬ index.val < names.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    have e1 : names.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨true, rfl, by simp [e1]⟩
termination_by index => names.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

/-- The `(host, rank)` pairs of a host list. -/
def hostPairs (theirs : List U64) : List (U64 × U32) :=
  (List.range theirs.length).map fun i => (theirs[i]!, u32 i)

theorem table_loop_spec (theirs : Slice U64) (hlen : theirs.val.length < 2 ^ 32) :
    ∀ (table : alloc.vec.Vec (U64 × U32)) (rank : U32), rank.val ≤ theirs.val.length →
      table.val = (hostPairs theirs.val).take rank.val →
      ∃ t, scenario.compile.entries.table_loop theirs table rank = ok t ∧ t.val = hostPairs theirs.val := by
  intro table rank hle hv
  rw [scenario.compile.entries.table_loop.eq_def]
  have cast : (UScalar.cast .Usize rank).val = rank.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac
  simp only [lift, bind_ok]
  by_cases hl : UScalar.cast .Usize rank < Slice.len theirs
  · simp only [hl, ite_true]
    have hl' : rank.val < theirs.val.length := by
      have := hl; simp [Slice.len] at this; exact this
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec theirs (UScalar.cast .Usize rank) (by
      simp [Slice.length]; exact hl'))
    obtain ⟨t1, ht1, t1v⟩ := success (alloc.vec.Vec.push_spec table (x, rank) (by
      rw [hv]; simp [hostPairs]; scalar_tac))
    obtain ⟨r1, hr1, r1v⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by scalar_tac))
    simp only [hx, bind_ok, ht1, hr1]
    have r1v' : r1.val = rank.val + 1 := by simp at r1v; omega
    apply table_loop_spec theirs hlen t1 r1 (by omega)
    rw [t1v, hv, r1v', List.take_add_one]
    simp only [hostPairs, List.length_range]
    rw [List.getElem?_map, List.getElem?_range hl']
    simp only [Option.toList_some, Option.map_some, List.append_cancel_left_eq, List.cons.injEq,
      and_true]
    have xv' : x = theirs.val[rank.val]'hl' := by rw [xv]; simp [cast]
    rw [xv', u32_of_val]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl']
  · simp only [hl, ite_false]
    have e : rank.val = theirs.val.length := by
      have := hl; simp [Slice.len] at this; omega
    refine ⟨table, rfl, ?_⟩
    rw [hv, e]; simp [hostPairs]
termination_by table rank => theirs.val.length - rank.val
decreasing_by all_goals (simp at r1v; omega)

theorem mem_hostPairs (theirs : List U64) (hlen : theirs.length < 2 ^ 32) (p : U64 × U32) :
    p ∈ hostPairs theirs ↔ ∃ i, i < theirs.length ∧ p = (theirs[i]!, u32 i) := by
  simp only [hostPairs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- A rank table for the group named `nm`: every entry is a host of it with its rank, every rank
has an entry, and `search` answers on it. -/
structure TableIs {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (theirs : List Nat) (t : alloc.vec.Vec (U64 × U32)) : Prop where
  sound : ∀ p ∈ t.val, p.2.val < theirs.length ∧ theirs[p.2.val]! = p.1.val
  complete : ∀ i < theirs.length, ∃ p ∈ t.val, p.2.val = i
  search : ∀ h : U64, ∃ o, GI.search groups (alloc.vec.Vec.deref t) h = ok o ∧
    (o = none ↔ ∀ p ∈ t.val, p.1 ≠ h) ∧
    ∀ pos : Usize, o = some pos → ∃ hp : pos.val < t.val.length, (t.val[pos.val]'hp).1 = h

theorem table_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (known : String → Prop) (H : String → List Nat) (hT : TablesOk GI groups known H)
    (theirs : Slice U64) (hlen : theirs.val.length < 2 ^ 32) :
    ∃ t, scenario.compile.entries.table GI groups theirs = ok t ∧
      TableIs GI groups (ulist theirs.val) t := by
  unfold scenario.compile.entries.table
  obtain ⟨t1, ht1, t1v⟩ := table_loop_spec theirs hlen
    (alloc.vec.Vec.with_capacity (U64 × U32) (Slice.len theirs)) 0#u32 (by simp)
    (by simp [alloc.vec.Vec.with_capacity])
  obtain ⟨t', hs, hp, hsearch⟩ := hT.sorted t1
  simp only [ht1, bind_ok, hs]
  refine ⟨t', rfl, ⟨?_, ?_, hsearch⟩⟩
  · intro p hp'
    have := (mem_hostPairs theirs.val hlen p).mp (by rw [← t1v]; exact hp.mem_iff.mp hp')
    obtain ⟨i, hi, rfl⟩ := this
    simp only [u32_val i (by omega), ulist, List.length_map]
    refine ⟨hi, ?_⟩
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · intro i hi
    simp only [ulist, List.length_map] at hi
    have hm : (theirs.val[i]!, u32 i) ∈ t1.val := by
      rw [t1v]; exact (mem_hostPairs theirs.val hlen _).mpr ⟨i, hi, rfl⟩
    exact ⟨_, hp.mem_iff.mpr hm, u32_val i (by omega)⟩

/-- The table the rank tables keep for a listed group: none when it runs on the dependent's
hosts in order, otherwise its sorted table. -/
def EntryIs {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (H : String → List Nat) (hosts : List Nat) (nm : String)
    (o : Option (alloc.vec.Vec (U64 × U32))) : Prop :=
  (H nm = hosts ∧ o = none) ∨ (H nm ≠ hosts ∧ ∃ t, o = some t ∧ TableIs GI groups (H nm) t)

/-- The rank tables of a dependent on `hosts` that lists `names`. -/
def RanksIs {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (H : String → List Nat) (names : List String) (hosts : List Nat)
    (R : scenario.compile.entries.AfterRanks) : Prop :=
  match R.tables with
  | none => ∀ nm ∈ names, H nm = hosts
  | some tabs => tabs.val.length = names.length ∧
      ∀ i (hi : i < names.length), EntryIs GI groups H hosts names[i] (tabs.val[i]!)

theorem ranks_loop_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (known : String → Prop) (H : String → List Nat) (hT : TablesOk GI groups known H)
    (hosts : Slice U64) (names : Slice String) (hk : ∀ nm ∈ names.val, known nm) :
    ∀ (tables : alloc.vec.Vec (Option (alloc.vec.Vec (U64 × U32)))) (index : Usize),
      index.val ≤ names.val.length → tables.val.length = index.val →
      (∀ i (hi : i < index.val), EntryIs GI groups H (ulist hosts.val) (names.val[i]!)
        (tables.val[i]!)) →
      ∃ tabs, scenario.compile.entries.ranks_loop GI groups hosts names tables index = ok tabs ∧
        tabs.val.length = names.val.length ∧
        ∀ i (hi : i < names.val.length), EntryIs GI groups H (ulist hosts.val) names.val[i]
          (tabs.val[i]!) := by
  intro tables index hle hlen hent
  rw [scenario.compile.entries.ranks_loop.eq_def]
  by_cases hl : index < Slice.len names
  · simp only [hl, ite_true]
    have hl' : index.val < names.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec names index (by simpa [Slice.length]))
    have xk : known x := hk x (by rw [xv]; exact List.getElem_mem _)
    obtain ⟨sl, hsl, slv, sllen⟩ := hT.hosts x xk
    simp only [hx, bind_ok, hsl, same_hosts_spec]
    have room : tables.val.length < Usize.max := by have := names.property; scalar_tac
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := names.property; scalar_tac))
    have i2v' : i2.val = index.val + 1 := by simp at i2v; omega
    have ext : ∀ (o : Option (alloc.vec.Vec (U64 × U32))) (t1 : alloc.vec.Vec _),
        t1.val = tables.val ++ [o] → EntryIs GI groups H (ulist hosts.val) x o →
        ∃ tabs, scenario.compile.entries.ranks_loop GI groups hosts names t1 i2 = ok tabs ∧
          tabs.val.length = names.val.length ∧
          ∀ i (hi : i < names.val.length), EntryIs GI groups H (ulist hosts.val) names.val[i]
            (tabs.val[i]!) := by
      intro o t1 ht1 he
      apply ranks_loop_spec GI groups known H hT hosts names hk t1 i2 (by omega)
        (by rw [ht1]; simp [hlen, i2v'])
      intro i hi
      by_cases e : i = index.val
      · subst e
        have : t1.val[index.val]! = o := by
          rw [ht1]; simp [List.getElem!_eq_getElem?_getD, hlen]
        rw [this]
        have : names.val[index.val]! = x := by
          rw [xv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl']
        rw [this]; exact he
      · have hi' : i < index.val := by omega
        have : t1.val[i]! = tables.val[i]! := by
          rw [ht1]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : i <
            tables.val.length)]
        rw [this]; exact hent i hi'
    by_cases e : ulist sl.val = ulist hosts.val
    · simp only [e, decide_true, ite_true]
      obtain ⟨t1, ht1, t1v⟩ := success (alloc.vec.Vec.push_spec tables none room)
      simp only [ht1, bind_ok, hi2]
      exact ext none t1 t1v (Or.inl ⟨by rw [← slv, e], rfl⟩)
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨t, ht, tv⟩ := table_spec GI groups known H hT sl sllen
      obtain ⟨t1, ht1, t1v⟩ := success (alloc.vec.Vec.push_spec tables (some t) room)
      simp only [ht, bind_ok, ht1, hi2]
      exact ext (some t) t1 t1v (Or.inr ⟨fun h => e (by rw [slv, h]), t, rfl, by rw [← slv]; exact tv⟩)
  · simp only [hl, ite_false]
    have e : index.val = names.val.length := by
      have : ¬ index.val < names.val.length := by simpa [Slice.len] using hl
      omega
    refine ⟨tables, rfl, by omega, fun i hi => ?_⟩
    have := hent i (by omega)
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
termination_by tables index => names.val.length - index.val
decreasing_by all_goals (simp at i2v; omega)

theorem after_ranks_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (known : String → Prop) (H : String → List Nat) (hT : TablesOk GI groups known H)
    (afterNames : Option scenario.compile.AfterGroups → List String)
    (hnames : ∀ a, ∃ sl : Slice String, GI.names groups a = ok sl ∧ sl.val = afterNames a)
    (a : Option scenario.compile.AfterGroups) (hk : ∀ nm ∈ afterNames a, known nm)
    (hosts : Slice U64) :
    ∃ R, scenario.compile.entries.ranks GI groups a hosts = ok R ∧
      RanksIs GI groups H (afterNames a) (ulist hosts.val) R := by
  unfold scenario.compile.entries.ranks
  obtain ⟨sl, hsl, slv⟩ := hnames a
  obtain ⟨b, hb, bv⟩ := all_same_loop_spec GI groups known H hT sl (by rw [slv]; exact hk) hosts
    0#usize (by simp)
  simp only [hsl, bind_ok, scenario.compile.entries.all_same, hb]
  by_cases hbt : b = true
  · simp only [hbt, ite_true]
    refine ⟨_, rfl, ?_⟩
    simp only [RanksIs]
    rw [← slv]; simpa using bv.mp hbt
  · simp only [hbt, Bool.false_eq_true, ite_false]
    obtain ⟨tabs, ht, tl, te⟩ := ranks_loop_spec GI groups known H hT hosts sl
      (by rw [slv]; exact hk)
      (alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec (U64 × U32))) (Slice.len sl)) 0#usize
      (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (fun i hi => by simp at hi)
    rw [ht]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [RanksIs]
    rw [← slv]
    exact ⟨tl, te⟩

open Classical in
/-- The rank of host `h` in a host list, if it is there. -/
noncomputable def rankIn (hosts : List Nat) (h : Nat) : Option Nat :=
  if h ∈ hosts then some (hosts.idxOf h) else none

theorem rankIn_self (hosts : List Nat) (hnd : hosts.Nodup) (r : Nat) (hr : r < hosts.length) :
    rankIn hosts hosts[r] = some r := by
  unfold rankIn; rw [if_pos (List.getElem_mem hr), List.Nodup.idxOf_getElem hnd r hr]

/-- **A dependent's rank lookup.** For rank `rank` at `host = hosts[rank]`, the tables give the
rank of `host` in the `index`-th listed group, or none when that group does not run there. -/
theorem rank_at_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (H : String → List Nat) (names : List String) (hostsN : List Nat)
    (R : scenario.compile.entries.AfterRanks) (hR : RanksIs GI groups H names hostsN R)
    (index : Usize) (hi : index.val < names.length) (rank : U32) (host : U64)
    (hr : rank.val < hostsN.length) (hh : hostsN[rank.val] = host.val) (hnd : hostsN.Nodup)
    (hndq : (H names[index.val]).Nodup) :
    ∃ o, scenario.compile.entries.rank_at GI groups R index rank host = ok o ∧
      o.map (·.val) = rankIn (H names[index.val]) host.val := by
  unfold scenario.compile.entries.rank_at
  unfold RanksIs at hR
  have same : H names[index.val] = hostsN → ok (some rank) = (ok (some rank) : Result (Option U32))
      ∧ (some rank).map (·.val) = rankIn (H names[index.val]) host.val := by
    intro e; refine ⟨rfl, ?_⟩; rw [e, ← hh, rankIn_self hostsN hnd _ hr]; rfl
  cases ht : R.tables with
  | none =>
    simp only [ht] at hR
    exact ⟨_, rfl, (same (hR _ (List.getElem_mem hi))).2⟩
  | some tabs =>
    simp only [ht] at hR
    obtain ⟨tl, te⟩ := hR
    have hti : index.val < tabs.val.length := by rw [tl]; exact hi
    obtain ⟨o, ho, ov⟩ := success (alloc.vec.Vec.index_usize_spec tabs index hti)
    simp only [alloc.vec.Vec.index_slice_index, ho, bind_ok]
    have eo : o = tabs.val[index.val]! := by
      rw [ov]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hti]
    rcases te index.val hi with ⟨e, hn⟩ | ⟨e, t, hs, tis⟩
    · rw [eo, hn]; exact ⟨_, rfl, (same e).2⟩
    · rw [eo, hs]
      simp only
      obtain ⟨so, hso, sn, ssome⟩ := tis.search host
      rw [hso]; simp only [bind_ok]
      cases so with
      | none =>
        refine ⟨none, rfl, ?_⟩
        have hall := sn.mp rfl
        unfold rankIn
        rw [if_neg]
        · rfl
        · intro hm
          obtain ⟨i, hi', hiv⟩ := List.getElem_of_mem hm
          obtain ⟨p, hp, pv⟩ := tis.complete i hi'
          have := (tis.sound p hp).2
          rw [pv] at this
          apply hall p hp
          apply UScalar.eq_of_val_eq
          rw [← this, ← hiv]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      | some pos =>
        obtain ⟨hp, hpv⟩ := ssome pos rfl
        obtain ⟨⟨a, b⟩, hab, abv⟩ := success (alloc.vec.Vec.index_usize_spec t pos hp)
        simp only [alloc.vec.Vec.index_slice_index, hab, bind_ok, uncurry_apply_pair]
        refine ⟨some b, rfl, ?_⟩
        have mem : (a, b) ∈ t.val := by rw [abv]; exact List.getElem_mem hp
        have ha : a = host := by rw [← hpv, ← abv]
        obtain ⟨blt, bv⟩ := tis.sound (a, b) mem
        simp only at blt bv
        have hget : (H names[index.val])[b.val] = host.val := by
          rw [← ha, ← bv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem blt]
        unfold rankIn
        rw [if_pos (by rw [← hget]; exact List.getElem_mem blt), ← hget,
          List.Nodup.idxOf_getElem hndq _ blt]
        rfl

end CollectiveProof
