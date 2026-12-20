import Proof.Collective.Count

/-! One collective's lowering as `expand_collective` composes it: the layout `of` builds, the
count that reserves the table, and the expansion, for every key admission accepts. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

/-- What admission establishes for a collective key (`collective_key`, `shape_collective` and the
participant checks of `canonical_flows`), with the documented limits of `2^31` ranks and channels
and `n²` pair entries within `usize`. -/
structure Admitted (semantic : Key) (S : U64) : Prop where
  bytes : semantic.traffic.termination = .Bytes S
  small : semantic.flow_count.val ≤ 2 ^ 31
  sources : semantic.sources.length = semantic.flow_count.val
  orders : ∀ ring ∈ channelsOf semantic, orders semantic.flow_count.val ring
  rings : channelsOf semantic ≠ [] → (algOf semantic.algorithm).phases ≠ []
  narrow : (channelsOf semantic).length ≤ 2 ^ 31
  -- Tree admission bounds a stripe count instead of dividing the total by rank count.
  message : (algOf semantic.algorithm).standard = true →
    1 < semantic.flow_count.val → 0 < message (specOf semantic S.val [])
  pair : semantic.algorithm = .SendRecv → semantic.flow_count.val = 2
  square : semantic.flow_count.val * semantic.flow_count.val ≤ Usize.max

/-- A key whose spec collective satisfies the spec's admission rules, within the limits, is
admitted. -/
theorem admitted_of_admits (k : Key) (S : U64) (p : List Nat)
    (hS : k.traffic.termination = .Bytes S) (h : admits (specOf k S.val p))
    (hsmall : k.flow_count.val ≤ 2 ^ 31) (hsrc : k.sources.length = k.flow_count.val)
    (hnarrow : (channelsOf k).length ≤ 2 ^ 31)
    (hsq : k.flow_count.val * k.flow_count.val ≤ Usize.max) : Admitted k S where
  bytes := hS
  small := hsmall
  sources := hsrc
  orders := fun ring hr => (h.2.2.2.1 (List.ne_nil_of_mem hr)).2 ring hr
  rings := fun hc => by
    have := (h.2.2.2.1 hc).1
    simp only [specOf, Algorithm.ring, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    exact this
  narrow := hnarrow
  message := fun _ hn => by have := h.2.2.2.2.2.2.2.2.2 hn; exact this
  pair := fun ha => h.2.2.1 (by simp [specOf, ha, algOf])
  square := hsq

theorem message_pairs (semantic : Key) (S : U64) (p q : List Nat) :
    message (specOf semantic S.val p) = message (specOf semantic S.val q) := rfl

theorem ready_of {semantic : Key} {S : U64} (h : Admitted semantic S)
    (hstd : (algOf semantic.algorithm).standard = true) (layout : Layout)
    (stamp : Stamp) (hstamp : stamp.group_size.val = semantic.flow_count.val) (pairs : List Nat)
    (hA : Agrees layout (specOf semantic S.val pairs)) : Ready semantic layout stamp S pairs where
  standard := hstd
  bytes := h.bytes
  size := hstamp
  small := h.small
  narrow := by
    simp only [Collective.c, Collective.rings, specOf]
    have hn := h.narrow
    by_cases hc : channelsOf semantic = [] <;> simp [hc] <;> omega
  sources := h.sources
  agrees := hA
  message := fun hn => by rw [message_pairs semantic S pairs []]; exact h.message hstd hn

/-- **A ring's lowering.** For every admitted ring key, `of` returns a layout that agrees with the
spec, the count is the spec's stage count, and `expand` appends exactly the spec's stages. -/
theorem ring_lowers {E T0 T1 : Type} (MatricesInst : scenario.compile.stages.Matrices T0)
    (matrices : T0) (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result Waits E)
    (semantic : Key) (S : U64) (h : Admitted semantic S)
    (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hring : (algOf semantic.algorithm).phases ≠ []) (stamp : Stamp)
    (hstamp : stamp.group_size.val = semantic.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (stages (specOf semantic S.val [])).length ≤ Usize.max) :
    ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Ok layout) ∧
      ((stages (specOf semantic S.val [])).length ≤ U64.max →
        ∃ c, scenario.compile.stages.collective_stage_count semantic layout = ok c ∧
          c.val = (stages (specOf semantic S.val [])).length) ∧
      ∃ res, scenario.compile.stages.expand EntriesInst flows (semantic, layout, stamp) entries =
        ok res ∧ Expands semantic S [] stamp ent flows.val (vals res) := by
  obtain ⟨layout, hof, hA⟩ := of_ring MatricesInst matrices semantic S [] h.bytes hring h.small
    h.orders
  have hstd := Algorithm.standard_of_ring hring
  have hR := ready_of h hstd layout stamp hstamp [] hA
  have notA : semantic.algorithm ≠ .AllToAll := by
    intro ha; apply hring; simp [ha, algOf, Algorithm.phases]
  have notS : semantic.algorithm ≠ .SendRecv := by
    intro ha; apply hring; simp [ha, algOf, Algorithm.phases]
  refine ⟨layout, hof, fun hfit => count_refines semantic layout S [] hstd h.bytes hA h.small
    (fun ha => absurd ha notA) hfit, ?_⟩
  · exact expand_refines EntriesInst entries hE hR (fun ha => absurd ha notA)
      (fun ha => absurd ha notS) flows hcap

/-- **A uniform all-to-all's lowering.** -/
theorem uniform_lowers {E T0 T1 : Type} (MatricesInst : scenario.compile.stages.Matrices T0)
    (matrices : T0) (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result Waits E)
    (semantic : Key) (S : U64) (h : Admitted semantic S)
    (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val)) (ha : semantic.algorithm = .AllToAll)
    (hseed : scenario.compile.CollectiveKey.seeded semantic = ok none)
    (hch : channelsOf semantic = []) (hn0 : 0 < semantic.flow_count.val) (stamp : Stamp)
    (hstamp : stamp.group_size.val = semantic.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (stages (specOf semantic S.val
      (uniformPairs S.val semantic.flow_count.val))).length ≤ Usize.max) :
    ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Ok layout) ∧
      ((stages (specOf semantic S.val (uniformPairs S.val semantic.flow_count.val))).length ≤
          U64.max →
        ∃ c, scenario.compile.stages.collective_stage_count semantic layout = ok c ∧
          c.val = (stages (specOf semantic S.val (uniformPairs S.val semantic.flow_count.val))).length) ∧
      ∃ res, scenario.compile.stages.expand EntriesInst flows (semantic, layout, stamp) entries =
        ok res ∧ Expands semantic S (uniformPairs S.val semantic.flow_count.val) stamp ent flows.val
          (vals res) := by
  obtain ⟨layout, hof, hA, hP, hlen⟩ := of_uniform MatricesInst matrices semantic S h.bytes ha
    h.small hn0 hch h.square hseed
  have hstd : (algOf semantic.algorithm).standard = true := by rw [ha]; rfl
  have hR := ready_of h hstd layout stamp hstamp _ hA
  refine ⟨layout, hof, fun hfit => count_refines semantic layout S _ hstd h.bytes hA h.small
    (fun _ => ⟨hP, hlen⟩) hfit, ?_⟩
  exact expand_refines EntriesInst entries hE hR (fun _ => ⟨hP, hlen⟩)
    (fun hs => by rw [ha] at hs; cases hs) flows hcap

/-- **A seeded all-to-all's lowering**, given the matrix the boundary returns: the seeded refusal
for no matrix, otherwise the stages of its nonempty pairs. -/
theorem seeded_lowers {E T0 T1 : Type} (MatricesInst : scenario.compile.stages.Matrices T0)
    (matrices : T0) (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result Waits E)
    (semantic : Key) (S : U64) (h : Admitted semantic S)
    (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val)) (ha : semantic.algorithm = .AllToAll)
    (hch : channelsOf semantic = []) (sd : days_executor.seeded_matrix.SeededAllToAll)
    (hseed : scenario.compile.CollectiveKey.seeded semantic = ok (some sd))
    (o : Option (alloc.vec.Vec U64))
    (hmat : MatricesInst.bytes matrices sd semantic.flow_count = ok o) :
    (o = none → scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Err .Seeded)) ∧
    ∀ v, o = some v → v.length = semantic.flow_count.val * semantic.flow_count.val →
      ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
          ok (.Ok layout) ∧ layout.pair_bytes = v ∧
        ((stages (specOf semantic S.val (v.val.map (·.val)))).length ≤ U64.max →
          ∃ c, scenario.compile.stages.collective_stage_count semantic layout = ok c ∧
            c.val = (stages (specOf semantic S.val (v.val.map (·.val)))).length) ∧
        ∀ (stamp : Stamp), stamp.group_size.val = semantic.flow_count.val →
        ∀ (flows : alloc.vec.Vec Flow),
          flows.val.length + (stages (specOf semantic S.val (v.val.map (·.val)))).length ≤
            Usize.max →
          ∃ res, scenario.compile.stages.expand EntriesInst flows (semantic, layout, stamp) entries =
            ok res ∧ Expands semantic S (v.val.map (·.val)) stamp ent flows.val (vals res) := by
  refine ⟨(of_seeded MatricesInst matrices semantic S [] h.bytes ha h.small hch sd hseed o hmat).1,
    fun v hv hlen => ?_⟩
  obtain ⟨layout, hof, hpb, hA⟩ := (of_seeded MatricesInst matrices semantic S (v.val.map (·.val))
    h.bytes ha h.small hch sd hseed o hmat).2 v hv
  have hP : layout.pair_bytes.val.map (·.val) = v.val.map (·.val) ∧
      layout.pair_bytes.length = semantic.flow_count.val * semantic.flow_count.val := by
    rw [hpb]; exact ⟨rfl, hlen⟩
  have hstd : (algOf semantic.algorithm).standard = true := by rw [ha]; rfl
  refine ⟨layout, hof, hpb, fun hfit => count_refines semantic layout S _ hstd h.bytes hA h.small
    (fun _ => hP) hfit, fun stamp hstamp flows hcap => ?_⟩
  exact expand_refines EntriesInst entries hE (ready_of h hstd layout stamp hstamp _ hA) (fun _ => hP)
    (fun hs => by rw [ha] at hs; cases hs) flows hcap

/-- **A send/recv's lowering.** -/
theorem send_recv_lowers {E T0 T1 : Type} (MatricesInst : scenario.compile.stages.Matrices T0)
    (matrices : T0) (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result Waits E)
    (semantic : Key) (S : U64) (h : Admitted semantic S)
    (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val)) (ha : semantic.algorithm = .SendRecv)
    (hch : channelsOf semantic = []) (stamp : Stamp)
    (hstamp : stamp.group_size.val = semantic.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (stages (specOf semantic S.val [])).length ≤ Usize.max) :
    scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Ok scenario.compile.stages.CollectiveLayout.IDENTITY) ∧
      ((stages (specOf semantic S.val [])).length ≤ U64.max →
        ∃ c, scenario.compile.stages.collective_stage_count semantic
          scenario.compile.stages.CollectiveLayout.IDENTITY = ok c ∧
          c.val = (stages (specOf semantic S.val [])).length) ∧
      ∃ res, scenario.compile.stages.expand EntriesInst flows
          (semantic, scenario.compile.stages.CollectiveLayout.IDENTITY, stamp) entries =
        ok res ∧ Expands semantic S [] stamp ent flows.val (vals res) := by
  obtain ⟨hof, hA⟩ := of_send_recv MatricesInst matrices semantic S [] h.bytes ha h.small hch
  have notA : semantic.algorithm ≠ .AllToAll := by rw [ha]; intro h; cases h
  have hstd : (algOf semantic.algorithm).standard = true := by rw [ha]; rfl
  refine ⟨hof, fun hfit => count_refines semantic _ S [] hstd h.bytes hA h.small
    (fun h' => absurd h' notA) hfit, ?_⟩
  exact expand_refines EntriesInst entries hE (ready_of h hstd _ stamp hstamp [] hA)
    (fun h' => absurd h' notA) h.pair flows hcap

end CollectiveProof
