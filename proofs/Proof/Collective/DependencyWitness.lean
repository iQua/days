import Proof.Collective.DependencyTable

/-! CI lowers `tests/fixtures/dependency_witness.toml` and compares all 12 groups and 39
entries to this capture. The table below meets the entire groups contract. The captured
local and inbound keys (including their bytes) are the specification's waits at each host.
The same table also instantiates the extracted entry theorem. -/

namespace DependencyWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof DependencySpec CollectiveSpec

/-- A captured stage key: a compute group's rank, or a collective stage's phase (reduce-scatter,
all-gather, all-to-all, send/recv from 0), channel, rank and step. -/
structure KeyRow where
  group : String
  compute : Bool
  phase : Nat
  channel : Nat
  rank : Nat
  step : Nat
  deriving Repr, DecidableEq

/-- A captured inbound stage and its bytes. -/
structure InRow where
  key : KeyRow
  bytes : Nat
  deriving Repr, DecidableEq

/-- One captured entry: the stage's group and host, its local and inbound predecessors and the
inbound bytes it waits for. -/
structure Entry where
  group : String
  host : Nat
  locals : List KeyRow
  inbound : List InRow
  bytes : Nat
  deriving Repr, DecidableEq

structure Capture where
  groups : List GroupRow
  entries : List Entry
  deriving Repr, DecidableEq

def phaseOf : Nat → Phase
  | 0 => .reduceScatter
  | 1 => .allGather
  | 2 => .allToAll
  | _ => .sendRecv

def planOf (c : Capture) : Plan := c.groups.map groupOf

def keyOf (k : KeyRow) : DependencySpec.Key :=
  if k.compute then .compute k.group k.rank
  else .stage k.group ⟨phaseOf k.phase, k.channel, k.rank, k.step⟩

def inOf (m : InRow) : DependencySpec.Key × Nat := (keyOf m.key, m.bytes)

/-! ## The `after` rules, decided -/

def knownB (P : Plan) (g : Group) : Bool :=
  g.after.all fun nm => match find P nm with
    | some q => (match q.ranks with | some n => decide (2 ≤ n) | none => true)
    | none => false

def meetsB (P : Plan) (g : Group) : Bool :=
  g.after.all fun nm => match find P nm with
    | some q => g.starts.any fun h => decide (h ∈ q.hosts)
    | none => true

def coversB (P : Plan) (g : Group) : Bool :=
  g.after.isEmpty || g.starts.all fun h => g.after.any fun nm => match find P nm with
    | some q => decide (h ∈ q.hosts)
    | none => false

def gatedB (P : Plan) (g : Group) : Bool :=
  g.isCompute || g.after.isEmpty || g.after.any fun nm => match find P nm with
    | some q => q.isCompute
    | none => false

def followsB (P : Plan) (g : Group) : Bool :=
  decide g.after.Nodup && knownB P g && meetsB P g && coversB P g && gatedB P g

theorem follows_of {P : Plan} {g : Group} (h : followsB P g = true) : Follows P g := by
  simp only [followsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hnd, hk⟩, hm⟩, hc⟩, hg⟩ := h
  refine ⟨hnd, ?_, ?_, ?_, ?_⟩
  · intro nm hnm
    have := List.all_eq_true.mp hk nm hnm
    cases hf : find P nm with
    | none => simp [hf] at this
    | some q =>
      refine ⟨q, rfl, fun n hn => ?_⟩
      simp only [hf, hn] at this; simpa using this
  · intro nm hnm q hq
    have := List.all_eq_true.mp hm nm hnm
    simp only [hq, List.any_eq_true, decide_eq_true_eq] at this
    exact this
  · intro hne h hh
    simp only [coversB, Bool.or_eq_true, List.isEmpty_iff] at hc
    rcases hc with hc | hc
    · exact absurd hc hne
    · have := List.all_eq_true.mp hc h hh
      obtain ⟨nm, hnm, hx⟩ := List.any_eq_true.mp this
      cases hf : find P nm with
      | none => simp [hf] at hx
      | some q => simp only [hf, decide_eq_true_eq] at hx; exact ⟨nm, hnm, q, hf, hx⟩
  · intro hcomp hne
    simp only [gatedB, Bool.or_eq_true, List.isEmpty_iff, hcomp, Bool.false_eq_true,
      false_or] at hg
    rcases hg with hg | hg
    · exact absurd hg hne
    · obtain ⟨nm, hnm, hx⟩ := List.any_eq_true.mp hg
      cases hf : find P nm with
      | none => simp [hf] at hx
      | some q => simp only [hf] at hx; exact ⟨nm, hnm, q, hf, hx⟩

/-- A depth for an acyclic plan: one more than the deepest group a group lists. -/
def depthOf (P : Plan) : Nat → String → Nat
  | 0, _ => 0
  | f + 1, nm => match find P nm with
    | some q => (q.after.map (depthOf P f)).foldr max 0 + 1
    | none => 0

def depth (c : Capture) : String → Nat := depthOf (planOf c) (planOf c).length

/-! ## The captured entries against the walk model -/

/-- A captured entry is the walk model's waits at its group and host, up to order: its local
keys, its inbound keys with their bytes, and the inbound byte total. -/
def EntryMatches (P : Plan) (depth : String → Nat) (e : Entry) : Prop :=
  match find P e.group with
  | some g =>
    e.host ∈ g.hosts ∧
    (e.locals.map keyOf).Perm (entryModel P depth g e.host).1 ∧
    (e.inbound.map inOf).Perm (entryModel P depth g e.host).2 ∧
    (e.locals.map keyOf).Nodup ∧ ((e.inbound.map inOf).map Prod.fst).Nodup ∧
    e.bytes = isum (e.inbound.map inOf)
  | none => False

noncomputable instance (P : Plan) (depth : String → Nat) (e : Entry) :
    Decidable (EntryMatches P depth e) := by
  unfold EntryMatches; split <;> infer_instance

/-- The finite checks on the plan and the captured entries against the model. -/
def Matches (c : Capture) : Prop :=
  (∀ g ∈ planOf c, followsB (planOf c) g = true) ∧ ((planOf c).map (·.name)).Nodup ∧
    (∀ g ∈ planOf c, ∀ x ∈ g.after, depth c x < depth c g.name) ∧
    (∀ g ∈ planOf c, g.hosts.Nodup ∧ g.hosts.length ≤ 2 ^ 31) ∧
    ∀ e ∈ c.entries, EntryMatches (planOf c) (depth c) e

/-- The plan facts the walk uses, from the finite checks. -/
theorem planOk_of {c : Capture} (h : Matches c) : PlanOk (planOf c) (depth c) := by
  obtain ⟨hf, hu, hd, hs, -⟩ := h
  exact ⟨hu, fun g hg => (follows_of (hf g hg)).known, fun q hq => (hs q hq).1,
    fun q hq => (hs q hq).2, hd⟩

/-- **The captured plan is admissible.** -/
theorem admissible_of {c : Capture} (h : Matches c) : Admissible (planOf c) :=
  ⟨h.2.1, fun g hg => follows_of (h.1 g hg), ⟨depth c, h.2.2.1⟩⟩

/-! ## The captured fixture -/

def captured : Capture where
  groups := [
    { label := "ar", hosts := [0, 1, 2, 3], after := ["fwd"], compute := false,
      algorithm := 2, total := 8000, chunk := 0,
      channels := [], pairs := [] },
    { label := "dp", hosts := [0, 2, 1, 3], after := ["ep0", "ep1"], compute := false,
      algorithm := 0, total := 4001, chunk := 0,
      channels := [], pairs := [] },
    { label := "d1", hosts := [0, 1, 2, 3], after := ["ar", "g"], compute := false,
      algorithm := 3, total := 1400, chunk := 2,
      channels := [], pairs := [0, 0, 700, 0, 0, 0, 0, 0, 0, 0, 0, 700, 700, 700, 0, 0] },
    { label := "d2", hosts := [0, 1, 2, 3], after := ["ar", "g"], compute := false,
      algorithm := 3, total := 1400, chunk := 2,
      channels := [], pairs := [0, 700, 700, 0, 700, 0, 0, 700, 0, 0, 0, 1400, 0, 700, 0, 0] },
    { label := "p2p", hosts := [4, 5], after := ["pre"], compute := false,
      algorithm := 4, total := 3000, chunk := 0,
      channels := [], pairs := [] },
    { label := "ep0", hosts := [0, 1], after := [], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] },
    { label := "ep1", hosts := [3, 2], after := [], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] },
    { label := "expert", hosts := [0, 1, 2, 3], after := ["d1", "d2", "ar"], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] },
    { label := "fwd", hosts := [0, 1, 2, 3], after := [], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] },
    { label := "g", hosts := [0, 1, 2, 3], after := [], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] },
    { label := "post", hosts := [5, 1, 3], after := ["p2p", "dp"], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] },
    { label := "pre", hosts := [4], after := [], compute := true,
      algorithm := 0, total := 0, chunk := 0,
      channels := [], pairs := [] }]
  entries := [
    { group := "ar", host := 0, locals := [⟨"fwd", true, 0, 0, 0, 0⟩],
      inbound := [], bytes := 0 },
    { group := "ar", host := 1, locals := [⟨"fwd", true, 0, 0, 1, 0⟩],
      inbound := [], bytes := 0 },
    { group := "ar", host := 2, locals := [⟨"fwd", true, 0, 0, 2, 0⟩],
      inbound := [], bytes := 0 },
    { group := "ar", host := 3, locals := [⟨"fwd", true, 0, 0, 3, 0⟩],
      inbound := [], bytes := 0 },
    { group := "dp", host := 0, locals := [⟨"ep0", true, 0, 0, 0, 0⟩],
      inbound := [], bytes := 0 },
    { group := "dp", host := 2, locals := [⟨"ep1", true, 0, 0, 1, 0⟩],
      inbound := [], bytes := 0 },
    { group := "dp", host := 1, locals := [⟨"ep0", true, 0, 0, 1, 0⟩],
      inbound := [], bytes := 0 },
    { group := "dp", host := 3, locals := [⟨"ep1", true, 0, 0, 0, 0⟩],
      inbound := [], bytes := 0 },
    { group := "d1", host := 0, locals := [⟨"ar", false, 1, 0, 0, 3⟩, ⟨"g", true, 0, 0, 0, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 3, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d1", host := 2, locals := [⟨"ar", false, 1, 0, 2, 3⟩, ⟨"g", true, 0, 0, 2, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 1, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d1", host := 3, locals := [⟨"ar", false, 1, 0, 3, 3⟩, ⟨"g", true, 0, 0, 3, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 2, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d1", host := 3, locals := [⟨"ar", false, 1, 0, 3, 3⟩, ⟨"g", true, 0, 0, 3, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 2, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d2", host := 0, locals := [⟨"ar", false, 1, 0, 0, 3⟩, ⟨"g", true, 0, 0, 0, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 3, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d2", host := 0, locals := [⟨"ar", false, 1, 0, 0, 3⟩, ⟨"g", true, 0, 0, 0, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 3, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d2", host := 1, locals := [⟨"ar", false, 1, 0, 1, 3⟩, ⟨"g", true, 0, 0, 1, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 0, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d2", host := 1, locals := [⟨"ar", false, 1, 0, 1, 3⟩, ⟨"g", true, 0, 0, 1, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 0, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d2", host := 2, locals := [⟨"ar", false, 1, 0, 2, 3⟩, ⟨"g", true, 0, 0, 2, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 1, 3⟩, 2000⟩], bytes := 2000 },
    { group := "d2", host := 3, locals := [⟨"ar", false, 1, 0, 3, 3⟩, ⟨"g", true, 0, 0, 3, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 2, 3⟩, 2000⟩], bytes := 2000 },
    { group := "p2p", host := 4, locals := [⟨"pre", true, 0, 0, 0, 0⟩],
      inbound := [], bytes := 0 },
    { group := "ep0", host := 0, locals := [],
      inbound := [], bytes := 0 },
    { group := "ep0", host := 1, locals := [],
      inbound := [], bytes := 0 },
    { group := "ep1", host := 3, locals := [],
      inbound := [], bytes := 0 },
    { group := "ep1", host := 2, locals := [],
      inbound := [], bytes := 0 },
    { group := "expert", host := 0, locals := [⟨"ar", false, 1, 0, 0, 3⟩, ⟨"d1", false, 2, 0, 0, 2⟩, ⟨"d2", false, 2, 0, 0, 1⟩, ⟨"d2", false, 2, 0, 0, 2⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 3, 3⟩, 2000⟩, ⟨⟨"d1", false, 2, 0, 3, 1⟩, 700⟩, ⟨⟨"d2", false, 2, 0, 1, 3⟩, 700⟩], bytes := 3400 },
    { group := "expert", host := 1, locals := [⟨"ar", false, 1, 0, 1, 3⟩, ⟨"d2", false, 2, 0, 1, 2⟩, ⟨"d2", false, 2, 0, 1, 3⟩, ⟨"g", true, 0, 0, 1, 0⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 0, 3⟩, 2000⟩, ⟨⟨"d1", false, 2, 0, 3, 2⟩, 700⟩, ⟨⟨"d2", false, 2, 0, 0, 1⟩, 700⟩, ⟨⟨"d2", false, 2, 0, 3, 2⟩, 700⟩], bytes := 4100 },
    { group := "expert", host := 2, locals := [⟨"ar", false, 1, 0, 2, 3⟩, ⟨"d1", false, 2, 0, 2, 1⟩, ⟨"d2", false, 2, 0, 2, 1⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 1, 3⟩, 2000⟩, ⟨⟨"d1", false, 2, 0, 0, 2⟩, 700⟩, ⟨⟨"d2", false, 2, 0, 0, 2⟩, 700⟩], bytes := 3400 },
    { group := "expert", host := 3, locals := [⟨"ar", false, 1, 0, 3, 3⟩, ⟨"d1", false, 2, 0, 3, 1⟩, ⟨"d1", false, 2, 0, 3, 2⟩, ⟨"d2", false, 2, 0, 3, 2⟩],
      inbound := [⟨⟨"ar", false, 1, 0, 2, 3⟩, 2000⟩, ⟨⟨"d1", false, 2, 0, 2, 1⟩, 700⟩, ⟨⟨"d2", false, 2, 0, 1, 2⟩, 700⟩, ⟨⟨"d2", false, 2, 0, 2, 1⟩, 1400⟩], bytes := 4800 },
    { group := "fwd", host := 0, locals := [],
      inbound := [], bytes := 0 },
    { group := "fwd", host := 1, locals := [],
      inbound := [], bytes := 0 },
    { group := "fwd", host := 2, locals := [],
      inbound := [], bytes := 0 },
    { group := "fwd", host := 3, locals := [],
      inbound := [], bytes := 0 },
    { group := "g", host := 0, locals := [],
      inbound := [], bytes := 0 },
    { group := "g", host := 1, locals := [],
      inbound := [], bytes := 0 },
    { group := "g", host := 2, locals := [],
      inbound := [], bytes := 0 },
    { group := "g", host := 3, locals := [],
      inbound := [], bytes := 0 },
    { group := "post", host := 5, locals := [],
      inbound := [⟨⟨"p2p", false, 3, 0, 0, 1⟩, 3000⟩], bytes := 3000 },
    { group := "post", host := 1, locals := [⟨"dp", false, 1, 0, 2, 3⟩],
      inbound := [⟨⟨"dp", false, 1, 0, 1, 3⟩, 1001⟩], bytes := 1001 },
    { group := "post", host := 3, locals := [⟨"dp", false, 1, 0, 3, 3⟩],
      inbound := [⟨⟨"dp", false, 1, 0, 2, 3⟩, 1000⟩], bytes := 1000 },
    { group := "pre", host := 4, locals := [],
      inbound := [], bytes := 0 }]

set_option maxRecDepth 100000 in
theorem capture_ok : Matches captured := by
  unfold Matches; decide +kernel

/-! ## The concrete group table -/

/-- Both seeded shapes pass the Seeded specification's admission and generate exactly
the captured pair bytes. This also checks the two fixture matrix IDs against their data. -/
def SeededMatrices (rows : List GroupRow) : Prop :=
  (rows.filter (·.chunk == 2)).map (·.label) = ["d1", "d2"] ∧
    ∀ r ∈ rows, r.chunk = 2 → ∃ p,
      scenario.compile.CollectiveKey.seeded (collectiveKey r) = ok (some p) ∧
      SeededSpec.admission (paramsOf p) r.hosts.length r.total = none ∧
      SeededSpec.bytes (2 ^ 64 - 1) (paramsOf p) r.hosts.length = some r.pairs

set_option maxRecDepth 100000 in
theorem seeded_matrices : SeededMatrices captured.groups := by
  refine ⟨rfl, fun r hr hc => ?_⟩
  have hm : r ∈ captured.groups.filter (·.chunk == 2) :=
    List.mem_filter.mpr ⟨hr, by simp [hc]⟩
  simp [captured] at hm
  rcases hm with rfl | rfl
  · exact ⟨matrix 1, rfl, by decide, by decide +kernel⟩
  · exact ⟨matrix 2, rfl, by decide, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- **The dependency fixture has a group table.** All lookups use the actual ordering and
host IDs of the capture, including the two nonuniform all-to-all layouts. -/
theorem groups_ok : GroupsOk table captured.groups (planOf captured) (ordinal captured.groups) := by
  have hu := (planOk_of capture_ok).unique
  refine ⟨?_, ?_, tables_ok _ hu (by decide +kernel), ?_, ?_, ?_⟩
  · intro a
    refine ⟨names a, rfl, ?_⟩
    cases a with
    | none => rfl
    | some a => cases a <;> rfl
  · intro sl nm
    exact ⟨_, rfl, decide_eq_true_eq.to_iff⟩
  · intro q hq
    have hf := find_self hu hq
    unfold planOf at hf
    simp only [table, hf]
  · decide +kernel
  · intro q hq C hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simp only [groupOf] at hk
    split at hk
    · contradiction
    · next hc =>
      cases hk
      have hm : r ∈ captured.groups.filter (fun t => !t.compute) :=
        List.mem_filter.mpr ⟨hr, by simp [hc]⟩
      simp [captured] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, _, _, rfl, coll_ok_of _ rfl (by unfold admits orders; decide +kernel)
          (by decide) (by decide) rfl rfl rfl rfl⟩

/-! ## The certificate consumed by the live check -/

def CapturedWaits (c : Capture) (e : Entry) : Prop :=
  ∃ g, find (planOf c) e.group = some g ∧
    Waits (planOf c) g e.host (e.locals.map keyOf) (e.inbound.map inOf) e.bytes

/-- **Every entry has exactly the specified local keys, inbound keys and bytes.** -/
theorem waits_of (e : Entry) (he : e ∈ captured.entries) : CapturedWaits captured e := by
  have hm := capture_ok.2.2.2.2 e he
  unfold EntryMatches at hm
  split at hm
  · next g hf =>
    obtain ⟨-, hl, hi, hnd, hind, hb⟩ := hm
    have hfollows := (admissible_of capture_ok).follows g (find_mem hf).1
    have W := (model_waits groups_ok (planOk_of capture_ok) g hfollows.once e.host).waits g rfl
    refine ⟨g, hf, ⟨hnd, fun k => ?_, hind, fun m => ?_, hb⟩⟩
    · rw [hl.mem_iff]; exact W.local_mem k
    · rw [hi.mem_iff]; exact W.inbound_mem m
  · exact hm.elim

theorem locals_of (e : Entry) (he : e ∈ captured.entries) :
    ∃ g, find (planOf captured) e.group = some g ∧ (e.locals.map keyOf).Nodup ∧
      ∀ k, k ∈ e.locals.map keyOf ↔ Local (planOf captured) g e.host k := by
  obtain ⟨g, hg, hw⟩ := waits_of e he
  exact ⟨g, hg, hw.local_nodup, hw.local_mem⟩

def CompilerEntries (c : Capture) : Prop :=
  ∃ d, PlanOk (planOf c) d ∧
    ∀ g ∈ planOf c, EntriesFor table c.groups (planOf c) (ordinal c.groups) d g

/-- **The extracted entry theorem instantiated with this table.** -/
theorem entry_applies : CompilerEntries captured := by
  have hp := planOk_of capture_ok
  have ha := admissible_of capture_ok
  obtain ⟨d, hd, ent⟩ := entry_admissible groups_ok ha hp.nodup hp.small
  exact ⟨d, hd, fun g hg => ent g (ha.follows g hg) (hp.nodup g hg)⟩

open CollectiveWitness (w64 vec usize_ge)

/-- On the captured input, the shipped rank builder succeeds and the shipped entry returns
the captured predecessor keys (up to join ordering) and the exact inbound byte total. -/
def CompiledEntry (c : Capture) (e : Entry) : Prop :=
  ∃ (g : Group) (rank : U32) (host : U64) (R : scenario.compile.entries.AfterRanks)
      (w : CollectiveProof.Waits),
    find (planOf c) e.group = some g ∧ rank.val < g.hosts.length ∧
    g.hosts[rank.val]! = host.val ∧ host.val = e.host ∧
    scenario.compile.entries.ranks table c.groups (afterOf g.after)
      (alloc.vec.Vec.deref (vec (g.hosts.map w64))) = ok R ∧
    scenario.compile.entries.entry table c.groups (afterOf g.after) R (rank, host) = ok (.Ok w) ∧
    (keysOf w.1).Perm ((e.locals.map keyOf).map (toR (ordinal c.groups))) ∧
    (keysOf w.2.1).Perm (((e.inbound.map inOf).map Prod.fst).map (toR (ordinal c.groups))) ∧
    w.2.2.val = e.bytes

set_option maxRecDepth 100000 in
/-- Discharge the entry theorem's rank, encoding, capacity and byte bounds for every row.
Its depth need not be the one used to decide the capture. The spec determines both lists. -/
theorem compiled_entry (e : Entry) (he : e ∈ captured.entries) : CompiledEntry captured e := by
  obtain ⟨d, hd, entries⟩ := entry_applies
  obtain ⟨g, hf, hw⟩ := waits_of e he
  have hg := (find_mem hf).1
  have follows := (admissible_of capture_ok).follows g hg
  have model := (model_waits groups_ok hd g follows.once e.host).waits g rfl
  have hl := (List.perm_ext_iff_of_nodup model.local_nodup hw.local_nodup).mpr
    (fun k => (model.local_mem k).trans (hw.local_mem k).symm)
  have hi := (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ model.inbound_nodup)
    (List.Nodup.of_map _ hw.inbound_nodup)).mpr
    (fun m => (model.inbound_mem m).trans (hw.inbound_mem m).symm)
  have hb : isum (entryModel (planOf captured) d g e.host).2 = e.bytes :=
    (hi.map Prod.snd).sum_eq.trans hw.bytes_sum.symm
  have bounds : ∀ x ∈ captured.entries, x.host < 2 ^ 64 ∧ x.locals.length ≤ 4 ∧
      x.inbound.length ≤ 4 ∧ x.bytes ≤ 4800 := by decide +kernel
  obtain ⟨hostBound, localBound, inboundBound, byteBound⟩ := bounds e he
  have enc : ∀ q ∈ planOf captured, afterNamesOf (afterOf q.after) = q.after ∧
      ulist (alloc.vec.Vec.deref (vec (q.hosts.map w64))).val = q.hosts := by decide +kernel
  obtain ⟨ha, hh⟩ := enc g hg
  obtain ⟨R, hR, ranks⟩ := after_ranks_spec table captured.groups
    (fun nm => ∃ q ∈ planOf captured, q.name = nm) (hostsOf (planOf captured)) groups_ok.tables
    afterNamesOf groups_ok.names (afterOf g.after) (by
      rw [ha]; intro nm hm
      obtain ⟨q, hq, -⟩ := follows.known nm hm
      exact ⟨q, find_mem hq⟩) (alloc.vec.Vec.deref (vec (g.hosts.map w64)))
  rw [ha, hh] at ranks
  have hm := capture_ok.2.2.2.2 e he
  simp only [EntryMatches, hf] at hm
  obtain ⟨i, hidx, hhost⟩ := List.mem_iff_getElem.mp hm.1
  have i32 := u32_val i (by have := hd.small g hg; omega)
  have h64 : (w64 e.host).val = e.host := by
    simp only [w64, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt hostBound]
  have hr : (u32 i).val < g.hosts.length := by rw [i32]; exact hidx
  have hv : g.hosts[(u32 i).val]! = (w64 e.host).val := by
    simp [i32, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hhost, h64]
  have ll := hl.length_eq
  have il := hi.length_eq
  simp only [List.length_map] at ll il
  have hu := usize_ge
  obtain ⟨res, hres, hout, -⟩ := entries g hg _ ha R ranks (u32 i) (w64 e.host) hr hv
    (by rw [h64, ll]; omega) (by rw [h64, il]; omega)
  rw [h64] at hout
  obtain ⟨w, hwres, wl, wi, wb⟩ := hout.1 (by rw [hb, U64.max_eq]; omega)
  refine ⟨g, u32 i, w64 e.host, R, w, hf, hr, hv, h64, hR, by rw [hres, hwres], ?_, ?_,
    wb.trans hb⟩
  · rw [wl]; exact hl.map _
  · rw [wi]; exact (hi.map Prod.fst).map _

structure Realized (c : Capture) : Prop where
  checked : Matches c
  seeded : SeededMatrices c.groups
  groups : GroupsOk table c.groups (planOf c) (ordinal c.groups)
  waits : ∀ e ∈ c.entries, CapturedWaits c e
  compiler : CompilerEntries c
  outputs : ∀ e ∈ c.entries, CompiledEntry c e

/-- **The capture is realized**, including the inbound waits and the entry boundary. -/
theorem applies : Realized captured :=
  ⟨capture_ok, seeded_matrices, groups_ok, waits_of, entry_applies, compiled_entry⟩

end DependencyWitness
