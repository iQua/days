import Proof.Collective.Entry

/-! CI lowers `tests/fixtures/dependency_witness.toml` and compares its plan and the entry waits
of every collective root and compute stage with this instance. The captured plan is admissible
(`DependencySpec.Admissible`) with distinct hosts per group within the limits, so
`entry_admissible`'s plan premises hold for it; every captured entry is the walk model's waits at
its group and host (up to order), so its local waits are the specification's `Local` stages, its
inbound stages and bytes are the model's, and for any group table meeting the boundary contract
`GroupsOk` the entries are the specification's `Waits`. -/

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

/-- One captured stage group: name, hosts in rank order, `after` names, and for a collective its
algorithm (AllGather, ReduceScatter, all-reduce, all-to-all, send/recv from 0), size, chunk
policy (EqualRemainderLast, UniformFloor, seeded from 0), channel rings and pair sizes. -/
structure GroupRow where
  label : String
  hosts : List Nat
  after : List String
  compute : Bool
  algorithm : Nat
  total : Nat
  chunk : Nat
  channels : List (List Nat)
  pairs : List Nat
  deriving Repr, DecidableEq

structure Capture where
  groups : List GroupRow
  entries : List Entry
  deriving Repr, DecidableEq

def algorithmOf : Nat → Algorithm
  | 0 => .allGather
  | 1 => .reduceScatter
  | 2 => .allReduce
  | 3 => .allToAll
  | _ => .sendRecv

def phaseOf : Nat → Phase
  | 0 => .reduceScatter
  | 1 => .allGather
  | 2 => .allToAll
  | _ => .sendRecv

def chunkOf : Nat → Chunk
  | 0 => .equalRemainderLast
  | 1 => .uniformFloor
  | _ => .seeded

/-- The specification group a captured row is. -/
def groupOf (g : GroupRow) : Group :=
  ⟨g.label, g.hosts, g.after, if g.compute then .compute else
    .collective ⟨algorithmOf g.algorithm, g.hosts.length, g.total, chunkOf g.chunk, g.channels,
      g.pairs⟩⟩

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
    (e.locals.map keyOf).Perm (mFollow P (depth g.name + 1) [] g.after false g e.host ([], [])).1 ∧
    (e.inbound.map inOf).Perm (mFollow P (depth g.name + 1) [] g.after false g e.host ([], [])).2 ∧
    (e.locals.map keyOf).Nodup ∧ ((e.inbound.map inOf).map Prod.fst).Nodup ∧
    e.bytes = isum (e.inbound.map inOf)
  | none => False

noncomputable instance (P : Plan) (depth : String → Nat) (e : Entry) :
    Decidable (EntryMatches P depth e) := by
  unfold EntryMatches; split <;> infer_instance

/-- Everything the dependency theorems say about the capture: the plan is admissible with
distinct hosts per group within the limits and the explicit depth, and every captured entry is
the model's. -/
def Realized (c : Capture) : Prop :=
  (∀ g ∈ planOf c, followsB (planOf c) g = true) ∧ ((planOf c).map (·.name)).Nodup ∧
    (∀ g ∈ planOf c, ∀ x ∈ g.after, depth c x < depth c g.name) ∧
    (∀ g ∈ planOf c, g.hosts.Nodup ∧ g.hosts.length ≤ 2 ^ 31) ∧
    ∀ e ∈ c.entries, EntryMatches (planOf c) (depth c) e

/-- The plan facts the walk uses, from a realized capture. -/
theorem planOk_of {c : Capture} (h : Realized c) : PlanOk (planOf c) (depth c) := by
  obtain ⟨hf, hu, hd, hs, -⟩ := h
  refine ⟨hu, fun g hg nm hm => ?_, fun g hg nm hm q hq n hn => ?_, fun q hq => (hs q hq).1,
    fun q hq => (hs q hq).2, hd⟩
  · obtain ⟨q, hq, -⟩ := (follows_of (hf g hg)).known nm hm
    exact ⟨q, hq⟩
  · obtain ⟨q', hq', h2⟩ := (follows_of (hf g hg)).known nm hm
    rw [hq] at hq'; cases hq'
    exact h2 n hn

/-- **The captured plan is admissible.** -/
theorem admissible_of {c : Capture} (h : Realized c) : Admissible (planOf c) :=
  ⟨h.2.1, fun g hg => follows_of (h.1 g hg), ⟨depth c, h.2.2.1⟩⟩

/-- **The captured local waits are the specification's.** Each captured entry's local keys are
distinct and are exactly the `Local` stages its group waits for at its host. -/
theorem locals_of {c : Capture} (h : Realized c) (e : Entry) (he : e ∈ c.entries) :
    ∃ g, find (planOf c) e.group = some g ∧ (e.locals.map keyOf).Nodup ∧
      ∀ k, k ∈ e.locals.map keyOf ↔ Local (planOf c) g e.host k := by
  have hm := h.2.2.2.2 e he
  unfold EntryMatches at hm
  split at hm
  · next g hf =>
    obtain ⟨-, hl, -, hnd, -, -⟩ := hm
    obtain ⟨hgP, -⟩ := find_mem hf
    refine ⟨g, hf, hnd, fun k => ?_⟩
    rw [hl.mem_iff, mem_mFollow_local (planOf c) (depth c) (planOk_of h) _ g hgP (by omega),
      local_iff]
    simp
  · exact hm.elim

/-- **Against the boundary.** For any group table that meets the boundary contract `GroupsOk`
for the captured plan, every captured entry is the specification's `Waits` at its group and
host (`model_waits`). -/
theorem waits_of {c : Capture} (h : Realized c) {G : Type}
    {GI : scenario.compile.entries.Groups G} {groups : G} {ordOf : String → U64}
    (hG : GroupsOk GI groups (planOf c) ordOf) (e : Entry) (he : e ∈ c.entries) :
    ∃ g, find (planOf c) e.group = some g ∧
      Waits (planOf c) g e.host (e.locals.map keyOf) (e.inbound.map inOf) e.bytes := by
  have hm := h.2.2.2.2 e he
  unfold EntryMatches at hm
  split at hm
  · next g hf =>
    obtain ⟨-, hl, hi, hnd, hind, hb⟩ := hm
    obtain ⟨hgP, -⟩ := find_mem hf
    have W := model_waits hG (planOk_of h) g hgP ((admissible_of h).follows g hgP).once
      (depth c g.name + 1) (by omega) e.host
    refine ⟨g, hf, ⟨hnd, fun k => ?_, hind, fun m => ?_, hb⟩⟩
    · rw [hl.mem_iff]; exact W.local_mem k
    · rw [hi.mem_iff]; exact W.inbound_mem m
  · exact hm.elim

/-- **`entry_admissible` applies to the captured plan.** Its plan premises (admissible, distinct
hosts per group, at most `2^31` hosts) hold, so for any group table meeting `GroupsOk` the
shipped entry walk computes the specification's waits for every group and host of the plan. -/
theorem entry_applies {c : Capture} (h : Realized c) {G : Type}
    {GI : scenario.compile.entries.Groups G} {groups : G} {ordOf : String → U64}
    (hG : GroupsOk GI groups (planOf c) ordOf) :
    ∃ depth : String → Nat, ∀ g ∈ planOf c, ∀ (a : Option scenario.compile.AfterGroups),
      afterNamesOf a = g.after →
      ∀ (R : scenario.compile.entries.AfterRanks), RanksIs GI groups (hostsOf (planOf c)) g.after g.hosts R →
      ∀ (rank : U32) (host : U64), rank.val < g.hosts.length → g.hosts[rank.val]! = host.val →
      (mFollow (planOf c) (depth g.name + 1) [] g.after false g host.val ([], [])).1.length + 2 ^ 33
        < Usize.max →
      (mFollow (planOf c) (depth g.name + 1) [] g.after false g host.val ([], [])).2.length + 2 ^ 33
        < Usize.max →
      ∃ res, scenario.compile.entries.entry GI groups a R (rank, host) = ok res ∧
        Out ordOf (mFollow (planOf c) (depth g.name + 1) [] g.after false g host.val ([], [])) res ∧
        DependencySpec.Waits (planOf c) g host.val
          (mFollow (planOf c) (depth g.name + 1) [] g.after false g host.val ([], [])).1
          (mFollow (planOf c) (depth g.name + 1) [] g.after false g host.val ([], [])).2
          (isum (mFollow (planOf c) (depth g.name + 1) [] g.after false g host.val ([], [])).2) :=
  entry_admissible hG (admissible_of h) (fun q hq => (h.2.2.2.1 q hq).1)
    (fun q hq => (h.2.2.2.1 q hq).2)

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
/-- **The capture is realized.** -/
theorem applies : Realized captured := by
  unfold Realized; decide +kernel

end DependencyWitness
