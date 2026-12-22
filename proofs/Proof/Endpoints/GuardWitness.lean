import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.EcmpEventLog
import Proof.Endpoints.Guard
import Proof.Endpoints.FlowWitness

/-! Real CI trace witnesses for the Endpoints (N5, N6) LeanGuard bridge:
1. Random distinct-source shuffle (`N5` + `N6`): the live `fattree_k4_tcp_cubic_f16_smoke.toml`
   run (`seed = 2404`, 16 hosts on 8 switches, 16 `set_member` flows, also checked by
   `tests/endpoint_witness.rs` and `EndpointWitness.captured`).
2. Structural `SwitchOffsetHalf` (`N6`): the committed CI fixture
   `lean/fixtures/days/protocols/ecmp_fattree_tcp_loss_k4_compiled_executor_accept.manifest.csv`
   (`seed = 51001`, 16 hosts on 8 switches, 16 `switch_offset_half` `set_member` flows).

Both witnesses exercise the bidirectional bridge (`sample_distinct_iff`, `structural_iff`,
`checkFlowSets_iff`, `checkFlowSets_implies_assembly`) purely inside the Lean kernel. -/

namespace EndpointGuardWitness

open LeanGuard.Days.MechanismEventLog.EcmpLog EndpointGuard EndpointSpec GridSpec FlowSpec
open private Xoshiro256 Xoshiro256.seedFromU64 sampleCanonicalFlowPairs
  structuralFlowPairs checkFlowSets from LeanGuard.Days.EcmpEventLog

private def mkHosts (hosts switches : List Nat) : List HostDecl :=
  (hosts.zip switches).mapIdx fun i (h, sw) =>
    { hostId := h, hostLp := h, switchId := sw, line := i + 2 }

/-! ## Shared k=4 FatTree 16-host / 8-switch attachment layout -/

def k4Hosts : List HostDecl :=
  mkHosts EndpointWitness.hosts EndpointWitness.switches

theorem k4Hosts_nodup : (k4Hosts.map (·.hostId)).Nodup := by
  decide

theorem k4Hosts_allHosts : (allHostsOf k4Hosts).toList = EndpointWitness.hosts := by
  have hp := allHostsOf_perm k4Hosts
  have hlt := allHostsOf_sorted k4Hosts k4Hosts_nodup
  have hp' : (allHostsOf k4Hosts).toList.Perm EndpointWitness.hosts :=
    hp.trans (by decide)
  have hlt' : EndpointWitness.hosts.Pairwise (· < ·) := by decide
  exact hp'.eq_of_pairwise (fun _ _ _ _ h1 h2 => by omega) hlt hlt'

theorem k4Hosts_distinct : (gridOf k4Hosts).any (·.size > 1) = true := by
  have hmem : 0 ∈ (switchIdsOf k4Hosts).toList :=
    (switchIdsOf_mem k4Hosts 0).mpr ⟨{ hostId := 0, hostLp := 0, switchId := 0, line := 2 },
      by simp [k4Hosts, mkHosts, EndpointWitness.hosts, EndpointWitness.switches], rfl⟩
  obtain ⟨idx, hidx, hsw⟩ := List.getElem_of_mem hmem
  have hidx' : idx < (gridOf k4Hosts).size := by simpa [gridOf] using hidx
  have hperm : ((gridOf k4Hosts)[idx]).toList.Perm
      ((k4Hosts.filter (fun h => h.switchId == 0)).map (·.hostId)) := by
    have h1 : ((gridOf k4Hosts)[idx]).toList.Perm
        ((bySwitchOf k4Hosts).getD (switchIdsOf k4Hosts)[idx] #[]).toList := by
      simpa [gridOf] using List.mergeSort_perm
        ((bySwitchOf k4Hosts).getD (switchIdsOf k4Hosts)[idx] #[]).toList (· ≤ ·)
    have hsw' : (switchIdsOf k4Hosts)[idx] = 0 := hsw
    rw [hsw'] at h1
    exact h1.trans (by rw [bySwitchOf_getD])
  have hsz : (gridOf k4Hosts)[idx].size = 2 := by
    rw [Array.size_eq_length_toList, hperm.length_eq]
    decide
  rw [Array.any_eq_true]
  exact ⟨idx, hidx', by simp [hsz]⟩

private theorem isOk_false_of_ne_ok {α : Type} [Subsingleton α] {e : Except String α}
    (hne : ∀ a, e ≠ .ok a) : e.isOk = false := by
  cases e with
  | error _ => rfl
  | ok a => exact absurd rfl (hne a)

private theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      exact .cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))

private theorem forall₂_setMember_mapIdx (k : SetKey) (pairs : List (Nat × Nat))
    (lineBase : Nat) :
    List.Forall₂ RepresentsFlowDecl
      (pairs.mapIdx fun i (src, dst) =>
        { flowId := i, routed := true, srcHost := src, dstHost := dst
        , key := .setMember k.count k.priority k.pairing 0 i
        , traffic := some k.traffic, line := i + lineBase })
      (memberRows k 0 pairs) := by
  refine forall₂_of_getElem (by simp [memberRows]) fun i h1 h2 => ?_
  simp [memberRows, RepresentsFlowDecl]

/-! ## Witness 1: live `fattree_k4_tcp_cubic_f16_smoke.toml` (`seed = 2404`, random shuffle) -/

def cubicTraffic : TrafficInputs :=
  { initialDelayNs := 0
  , intervalNs := 0
  , packetSizeBytes := 1460
  , termination := .bytes 23360
  , kind := .tcpCubic }

def cubicKey : SetKey :=
  { count := 16, priority := 0, traffic := cubicTraffic, pairing := .random }

def cubicPairs : List (Nat × Nat) :=
  EndpointWitness.order.zip EndpointWitness.targets

def cubicFlows : List FlowDecl :=
  cubicPairs.mapIdx fun i (src, dst) =>
    { flowId := i
    , routed := true
    , srcHost := src
    , dstHost := dst
    , key := .setMember 16 0 .random 0 i
    , traffic := some cubicTraffic
    , line := i + 18 }

def cubicManifest : Manifest :=
  { policy := .shortestPath
  , seed := 2404
  , topology := .graph 20
  , hosts := k4Hosts
  , links := []
  , emptyRandomSets := 0
  , flows := cubicFlows }

theorem cubic_shuffle_matches :
    (guardShuffle (allHostsOf k4Hosts) (Xoshiro256.seedFromU64 2404)).1 = EndpointWitness.order := by
  have hall : allHostsOf k4Hosts = EndpointWitness.hosts.toArray :=
    Array.toList_inj.mp (by simpa using k4Hosts_allHosts)
  rw [hall]
  decide +kernel

theorem cubic_distinct_spec :
    Distinct EndpointWitness.hosts EndpointWitness.order 16 cubicPairs := by
  refine ⟨⟨by decide, ?_⟩, by decide, by decide, by decide, by decide⟩
  intro p hp
  have : ∀ q ∈ cubicPairs, q.1 ∈ EndpointWitness.hosts ∧ q.2 ∈ EndpointWitness.hosts ∧ q.1 ≠ q.2 := by
    decide
  exact this p hp

theorem cubic_sample_matches :
    ∃ rng', sampleCanonicalFlowPairs (allHostsOf k4Hosts) true
        (Xoshiro256.seedFromU64 2404) 16 = .ok (cubicPairs.toArray, rng') := by
  have hall : allHostsOf k4Hosts = EndpointWitness.hosts.toArray :=
    Array.toList_inj.mp (by simpa using k4Hosts_allHosts)
  rw [hall]
  refine ⟨(guardShuffle EndpointWitness.hosts.toArray (Xoshiro256.seedFromU64 2404)).2, ?_⟩
  have hnd : EndpointWitness.hosts.toArray.toList.Nodup := by decide
  rw [sample_distinct_iff EndpointWitness.hosts.toArray (Xoshiro256.seedFromU64 2404) 16 hnd (by decide)]
  refine ⟨by decide, EndpointWitness.order, ?_, by simpa using cubic_distinct_spec⟩
  change guardShuffle EndpointWitness.hosts.toArray (Xoshiro256.seedFromU64 2404) =
    (EndpointWitness.order, (guardShuffle EndpointWitness.hosts.toArray (Xoshiro256.seedFromU64 2404)).2)
  have h1 : (guardShuffle EndpointWitness.hosts.toArray (Xoshiro256.seedFromU64 2404)).1 =
      EndpointWitness.order := by decide +kernel
  exact Prod.ext h1 rfl

theorem cubic_guard_pass : checkFlowSets cubicManifest = .ok () := by
  rw [checkFlowSets_iff cubicManifest (by decide) k4Hosts_nodup]
  refine ⟨by decide, Or.inr ⟨by decide, Xoshiro256.seedFromU64 2404, [cubicKey],
    memberRows cubicKey 0 cubicPairs,
    (guardShuffle (allHostsOf k4Hosts) (Xoshiro256.seedFromU64 2404)).2,
    rfl, by decide, List.pairwise_singleton _ _, ?_, ?_⟩⟩
  · have hshuf : guardShuffleRel (Xoshiro256.seedFromU64 2404) (manifestPopulation cubicManifest).hosts
        (guardShuffle (allHostsOf k4Hosts) (Xoshiro256.seedFromU64 2404)).2 EndpointWitness.order := by
      change guardShuffle (allHostsOf k4Hosts) (Xoshiro256.seedFromU64 2404) =
        (EndpointWitness.order, (guardShuffle (allHostsOf k4Hosts) (Xoshiro256.seedFromU64 2404)).2)
      exact Prod.ext cubic_shuffle_matches rfl
    have hdist : Distinct (manifestPopulation cubicManifest).hosts EndpointWitness.order 16 cubicPairs := by
      change Distinct (allHostsOf k4Hosts).toList EndpointWitness.order 16 cubicPairs
      rw [k4Hosts_allHosts]
      exact cubic_distinct_spec
    have hep : FlowSpec.Endpoints guardCalls (manifestPopulation cubicManifest) cubicKey
        (Xoshiro256.seedFromU64 2404) cubicPairs
        (guardShuffle (allHostsOf k4Hosts) (Xoshiro256.seedFromU64 2404)).2 :=
      .shuffled rfl k4Hosts_distinct hshuf hdist
    simpa [numbered] using FlowSpec.Stream.next hep .empty
  · have hfilt : cubicManifest.flows.filter (fun f => sectionOf f == 1) = cubicFlows := rfl
    rw [hfilt]
    exact forall₂_setMember_mapIdx cubicKey cubicPairs 18

theorem cubic_replayed :
    (cubicManifest.flows.map sectionOf).Pairwise (· ≤ ·) ∧
    ∃ sets rows finish,
      FlowSpec.Assembly guardCalls (manifestPopulation cubicManifest) [] sets
        (Xoshiro256.seedFromU64 2404) rows finish ∧
      List.Forall₂ RepresentsFlowDecl (cubicManifest.flows.filter (fun f => sectionOf f == 1)) rows :=
  checkFlowSets_implies_assembly cubicManifest (by decide) k4Hosts_nodup cubic_guard_pass

theorem cubic_perturbed_rejected :
    let badFlow : FlowDecl :=
      { flowId := 0, routed := true, srcHost := 3, dstHost := 12
      , key := .setMember 16 0 .random 0 0, traffic := some cubicTraffic, line := 18 }
    let badManifest : Manifest := { cubicManifest with flows := badFlow :: cubicFlows.tail }
    (checkFlowSets badManifest).isOk = false := by
  intro badFlow badManifest
  refine isOk_false_of_ne_ok fun u hok => ?_
  cases u
  obtain ⟨_, hcases⟩ := (checkFlowSets_iff badManifest (by decide) k4Hosts_nodup).mp hok
  rcases hcases with ⟨hnil, _⟩ | ⟨_, rng1, ks, rows, finish, hrng, hpos, _, hst, hfor⟩
  · have : (badManifest.flows.filter (fun f => sectionOf f == 1)).length = 16 := rfl
    rw [hnil] at this; cases this
  · cases hrng
    cases ks with
    | nil =>
      cases hst
      have hlen := hfor.length_eq
      have h16 : (badManifest.flows.filter (fun f => sectionOf f == 1)).length = 16 := rfl
      rw [h16] at hlen; cases hlen
    | cons k ks' =>
      cases hst with
      | next hep _ =>
        rename_i ps rows' _
        have hkc_pos : 0 < k.count := hpos k (by simp)
        cases hps : ps with
        | nil =>
          have h0 : k.count = 0 := by
            cases hep with
            | shuffled _ _ _ hd => exact hd.count.symm.trans (by simp [hps])
            | independent _ _ _ hb => exact hb.count.symm.trans (by simp [hps])
            | structural _ hs => exact hs.count.symm.trans (by simp [hps])
          omega
        | cons p0 ps' =>
          have hfilt : badManifest.flows.filter (fun f => sectionOf f == 1) = badFlow :: cubicFlows.tail := rfl
          rw [hfilt, hps] at hfor
          simp only [memberRows, List.mapIdx_cons, List.cons_append] at hfor
          cases hfor with
          | cons hrep _ =>
            obtain ⟨hkey0, _, _, hdst0⟩ := hrep
            have hkp : k.pairing = .random := by
              simp [badFlow] at hkey0; exact hkey0.2.2.symm
            have hkc : k.count = 16 := by
              simp [badFlow] at hkey0; exact hkey0.1
            cases hep with
            | shuffled _ _ hshuf hd =>
              have hord := (congrArg Prod.fst hshuf).symm.trans cubic_shuffle_matches
              dsimp only at hord
              have hpat := hd.pattern
              rw [hord, hkc, hps] at hpat
              have hp0 : p0 = (3, 13) := by
                have hhead : (stride EndpointWitness.order 16).head? = some (3, 13) := by decide
                exact Option.some.inj ((congrArg List.head? hpat).trans hhead)
              rw [hp0] at hdst0
              simp [badFlow] at hdst0
            | independent _ hbad _ _ =>
              have htr := k4Hosts_distinct
              change (gridOf k4Hosts).any (·.size > 1) = false at hbad
              rw [htr] at hbad; cases hbad
            | structural hbad _ => exact hbad hkp

/-! ## Witness 2: CI fixture `ecmp_fattree_tcp_loss_k4_compiled_executor_accept.manifest.csv` -/

def structuralTraffic : TrafficInputs :=
  { initialDelayNs := 0
  , intervalNs := 0
  , packetSizeBytes := 1460
  , termination := .bytes 3500
  , kind := .tcpReno }

def structuralKey : SetKey :=
  { count := 16, priority := 0, traffic := structuralTraffic, pairing := .switchOffsetHalf }

def structuralPairs : List (Nat × Nat) :=
  [ (0, 4), (1, 5), (2, 6), (3, 7), (4, 0), (5, 1), (6, 2), (7, 3)
  , (8, 12), (9, 13), (10, 14), (11, 15), (12, 8), (13, 9), (14, 10), (15, 11) ]

def structuralFlows : List FlowDecl :=
  structuralPairs.mapIdx fun i (src, dst) =>
    { flowId := i
    , routed := true
    , srcHost := src
    , dstHost := dst
    , key := .setMember 16 0 .switchOffsetHalf 0 i
    , traffic := some structuralTraffic
    , line := i + 114 }

def structuralManifest : Manifest :=
  { policy := .fatTreeEcmp
  , seed := 51001
  , topology := .fatTree 4
  , hosts := k4Hosts
  , links := []
  , emptyRandomSets := 0
  , flows := structuralFlows }

def k4Layout : List Entry :=
  [ (0, 0), (0, 8), (1, 1), (1, 9), (2, 2), (2, 10), (3, 3), (3, 11)
  , (4, 4), (4, 12), (5, 5), (5, 13), (6, 6), (6, 14), (7, 7), (7, 15) ]

theorem structural_spec_holds :
    GridSpec.Structural (entriesOf k4Hosts) .switchOffsetHalf 16 structuralPairs := by
  refine ⟨⟨by decide, ?_⟩, by decide, by decide, ⟨EndpointWitness.hosts, by decide, by decide, by decide⟩,
    ⟨k4Layout, 8, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide, ?_⟩, by decide, ?_⟩⟩
  · intro p hp
    have : ∀ q ∈ structuralPairs,
        q.1 ∈ (entriesOf k4Hosts).map Prod.snd ∧ q.2 ∈ (entriesOf k4Hosts).map Prod.snd ∧ q.1 ≠ q.2 := by
      decide
    exact this p hp
  · intro i j hi hj
    have : ∀ a < 16, ∀ b < 16, (k4Layout[a]?.map Prod.fst = k4Layout[b]?.map Prod.fst ↔ a / 2 = b / 2) := by
      decide
    have h := this i hi j hj
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h
  · intro p hp
    have : ∀ q ∈ structuralPairs,
        ∃ i < 16, ∃ j < 16,
          (k4Layout.map Prod.snd)[i]? = some q.1 ∧
          (k4Layout.map Prod.snd)[j]? = some q.2 ∧
          j / 2 = (i / 2 + 8 / 2) % 8 ∧ j % 2 = i % 2 := by
      decide
    obtain ⟨i, _, j, _, hi, hj, hr, hc⟩ := this p hp
    exact ⟨i, j, hi, hj, hr, hc⟩

theorem structural_pairs_ok :
    structuralFlowPairs (allHostsOf k4Hosts) (gridOf k4Hosts)
      .switchOffsetHalf 16 = .ok structuralPairs.toArray :=
  (structural_iff k4Hosts (by decide) k4Hosts_nodup .switchOffsetHalf (by decide) 16
    structuralPairs.toArray).mpr (by simpa [FlowSpec.policy] using structural_spec_holds)

theorem structural_guard_pass : checkFlowSets structuralManifest = .ok () := by
  rw [checkFlowSets_iff structuralManifest (by decide) k4Hosts_nodup]
  refine ⟨by decide, Or.inr ⟨by decide, Xoshiro256.seedFromU64 51001, [structuralKey],
    memberRows structuralKey 0 structuralPairs, Xoshiro256.seedFromU64 51001,
    rfl, by decide, List.pairwise_singleton _ _, ?_, ?_⟩⟩
  · have hep : FlowSpec.Endpoints guardCalls (manifestPopulation structuralManifest) structuralKey
        (Xoshiro256.seedFromU64 51001) structuralPairs (Xoshiro256.seedFromU64 51001) :=
      .structural (by decide)
        (by simpa [manifestPopulation, FlowSpec.policy, structuralKey, structuralManifest] using structural_spec_holds)
    simpa [numbered] using FlowSpec.Stream.next hep .empty
  · have hfilt : structuralManifest.flows.filter (fun f => sectionOf f == 1) = structuralFlows := rfl
    rw [hfilt]
    exact forall₂_setMember_mapIdx structuralKey structuralPairs 114

theorem structural_replayed :
    (structuralManifest.flows.map sectionOf).Pairwise (· ≤ ·) ∧
    ∃ sets rows finish,
      FlowSpec.Assembly guardCalls (manifestPopulation structuralManifest) [] sets
        (Xoshiro256.seedFromU64 51001) rows finish ∧
      List.Forall₂ RepresentsFlowDecl
        (structuralManifest.flows.filter (fun f => sectionOf f == 1)) rows :=
  checkFlowSets_implies_assembly structuralManifest (by decide) k4Hosts_nodup
    structural_guard_pass

theorem structural_perturbed_rejected :
    let badFlow : FlowDecl :=
      { flowId := 0, routed := true, srcHost := 0, dstHost := 5
      , key := .setMember 16 0 .switchOffsetHalf 0 0, traffic := some structuralTraffic, line := 114 }
    let badManifest : Manifest := { structuralManifest with flows := badFlow :: structuralFlows.tail }
    (checkFlowSets badManifest).isOk = false := by
  intro badFlow badManifest
  refine isOk_false_of_ne_ok fun u hok => ?_
  cases u
  obtain ⟨_, hcases⟩ := (checkFlowSets_iff badManifest (by decide) k4Hosts_nodup).mp hok
  rcases hcases with ⟨hnil, _⟩ | ⟨_, rng1, ks, rows, finish, hrng, hpos, _, hst, hfor⟩
  · have : (badManifest.flows.filter (fun f => sectionOf f == 1)).length = 16 := rfl
    rw [hnil] at this; cases this
  · cases ks with
    | nil =>
      cases hst
      have hlen := hfor.length_eq
      have h16 : (badManifest.flows.filter (fun f => sectionOf f == 1)).length = 16 := rfl
      rw [h16] at hlen; cases hlen
    | cons k ks' =>
      cases hst with
      | next hep _ =>
        rename_i ps rows' _
        have hkc_pos : 0 < k.count := hpos k (by simp)
        cases hps : ps with
        | nil =>
          have h0 : k.count = 0 := by
            cases hep with
            | shuffled _ _ _ hd => exact hd.count.symm.trans (by simp [hps])
            | independent _ _ _ hb => exact hb.count.symm.trans (by simp [hps])
            | structural _ hs => exact hs.count.symm.trans (by simp [hps])
          omega
        | cons p0 ps' =>
          have hfilt : badManifest.flows.filter (fun f => sectionOf f == 1) = badFlow :: structuralFlows.tail := rfl
          rw [hfilt, hps] at hfor
          simp only [memberRows, List.mapIdx_cons, List.cons_append] at hfor
          cases hfor with
          | cons hrep _ =>
            obtain ⟨hkey0, _, _, hdst0⟩ := hrep
            have hkp : k.pairing = .switchOffsetHalf := by
              simp [badFlow] at hkey0; exact hkey0.2.2.symm
            have hkc : k.count = 16 := by
              simp [badFlow] at hkey0; exact hkey0.1
            cases hep with
            | shuffled hbad _ _ _ => rw [hkp] at hbad; cases hbad
            | independent hbad _ _ _ => rw [hkp] at hbad; cases hbad
            | structural _ hs =>
              have hok1 := (structural_iff k4Hosts (by decide) k4Hosts_nodup
                .switchOffsetHalf (by decide) 16 (p0 :: ps').toArray).mpr
                (by simpa [manifestPopulation, badManifest, structuralManifest, hkp, hkc, hps] using hs)
              have heq := Except.ok.inj (hok1.symm.trans structural_pairs_ok)
              have hlist := congrArg Array.toList heq
              have hp0 : p0 = (0, 4) := by
                have := congrArg List.head? hlist
                simpa [structuralPairs] using this
              rw [hp0] at hdst0
              simp [badFlow] at hdst0

end EndpointGuardWitness
