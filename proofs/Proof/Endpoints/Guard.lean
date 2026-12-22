import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import LeanGuard.Days.EcmpEventLog
import Proof.Endpoints.AssemblySpec
import Proof.Endpoints.GuardSample
import Proof.Endpoints.StructuralShape

/-! Bridge between LeanGuard's flow-set checker (`structuralFlowPairs`, `checkFlowSetRuns`,
`checkFlowSets` in `lean/LeanGuard/Days/EcmpEventLog.lean`) and the flow-set specifications
(`GridSpec` and `FlowSpec`).

Domain of agreement: manifests with unique host IDs fitting in `u32` (which `verifyFabric`
enforces). `checkFlowSets` checks canonical section order (`explicit ≤ set_member ≤ stage`),
replays `m.emptyRandomSets` empty random shuffles, and checks every nonempty flow set's
canonical `SetKey` order, duplicate numbering, member ordinals, metadata, and derived
random or structural endpoints. Remainder outside `checkFlowSets`: explicit flow ordering and
duplicate ordinals (only section placement is checked) and empty structural set refusals
(manifests omit empty structural declarations). -/

namespace EndpointGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog EndpointSpec GridSpec FlowSpec
open private Xoshiro256 Xoshiro256.seedFromU64 flowSetOrdKey sampleCanonicalFlowPairs
  structuralFlowPairs checkFlowSetRuns checkFlowSets from LeanGuard.Days.EcmpEventLog

/-! ## Injectivity of `SetKey.words` and lexicographical order on `List Nat` -/

private theorem list_nat_lt_irrefl (xs : List Nat) : ¬ (xs < xs) := by
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact Nat.lt_irrefl x hlt
    | cons htail => exact ih htail

private theorem list_nat_lt_iff_le_ne (xs ys : List Nat) :
    xs < ys ↔ xs ≤ ys ∧ xs ≠ ys := by
  change xs < ys ↔ ¬ (ys < xs) ∧ xs ≠ ys
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; exact absurd rfl h.2
    | cons y ys =>
      constructor
      · intro _; exact ⟨(fun h => by cases h), by simp⟩
      · intro _; exact List.Lex.nil
  | cons x xs ih =>
    cases ys with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; exact absurd List.Lex.nil h.1
    | cons y ys =>
      rcases Nat.lt_trichotomy x y with hlt | rfl | hgt
      · constructor
        · intro _
          refine ⟨fun h => ?_, fun heq => Nat.ne_of_lt hlt (List.cons.inj heq).1⟩
          cases h with
          | rel h1 => omega
          | cons _ => exact Nat.lt_irrefl x hlt
        · intro _; exact List.Lex.rel hlt
      · constructor
        · intro h
          cases h with
          | rel hlt => exact absurd hlt (Nat.lt_irrefl x)
          | cons htail =>
            have ⟨hle, hne⟩ := (ih ys).mp htail
            refine ⟨fun h => ?_, fun heq => hne (List.cons.inj heq).2⟩
            cases h with
            | rel hlt => exact Nat.lt_irrefl x hlt
            | cons ht => exact hle ht
        · rintro ⟨hle, hne⟩
          have hne' : xs ≠ ys := fun h => hne (congrArg (List.cons x) h)
          have hle' : ¬ (ys < xs) := fun h => hle (List.Lex.cons h)
          exact List.Lex.cons ((ih ys).mpr ⟨hle', hne'⟩)
      · constructor
        · intro h
          cases h with
          | rel hlt => omega
          | cons _ => omega
        · rintro ⟨hle, _⟩
          exact absurd (List.Lex.rel hgt) hle

private theorem list_nat_lt_trans {a b c : List Nat} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases h1
    | cons _ _ =>
      cases c with
      | nil => cases h2
      | cons _ _ => exact List.Lex.nil
  | cons x xs ih =>
    cases b with
    | nil => cases h1
    | cons y ys =>
      cases c with
      | nil => cases h2
      | cons z zs =>
        cases h1 with
        | rel hxy =>
          cases h2 with
          | rel hyz => exact List.Lex.rel (Nat.lt_trans hxy hyz)
          | cons _ => exact List.Lex.rel hxy
        | cons hxs =>
          cases h2 with
          | rel hyz => exact List.Lex.rel hyz
          | cons hys => exact List.Lex.cons (ih hxs hys)

private theorem list_nat_le_trans {a b c : List Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  by_cases hab : a = b
  · subst hab; exact h2
  · by_cases hbc : b = c
    · subst hbc; exact h1
    · exact ((list_nat_lt_iff_le_ne a c).mp
        (list_nat_lt_trans ((list_nat_lt_iff_le_ne a b).mpr ⟨h1, hab⟩)
          ((list_nat_lt_iff_le_ne b c).mpr ⟨h2, hbc⟩))).1

private theorem dcqcn_seedWords_inj {a b : DcqcnInputs} (h : a.seedWords = b.seedWords) :
    a = b := by
  cases a; cases b
  simp only [DcqcnInputs.seedWords, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem swift_seedWords_inj {a b : SwiftInputs} (h : a.seedWords = b.seedWords) :
    a = b := by
  cases a; cases b
  simp only [SwiftInputs.seedWords, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem hpcc_ordWords_inj {a b : HpccInputs} (h : a.ordWords = b.ordWords) : a = b := by
  cases a; cases b
  simp only [HpccInputs.ordWords, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem recovery_ordWords_inj {a b : RoceRecoveryInputs}
    (h : a.ordWords = b.ordWords) : a = b := by
  cases a <;> cases b <;> simp [RoceRecoveryInputs.ordWords] at h ⊢
  exact h

private def kindOrd : TrafficKindInputs → Nat × List Nat
  | .constant => (0, [])
  | .tcpReno => (1, [])
  | .tcpCubic => (2, [])
  | .tcpDctcp => (3, [])
  | .dcqcn d => (4, d.seedWords)
  | .roceDcqcn d rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    (5, d.seedWords ++ [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++ rec.ordWords)
  | .roceLineRate fb rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    (6, [fb, rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++ rec.ordWords)
  | .roceSwift s rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    (7, s.seedWords ++ [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++ rec.ordWords)
  | .roceHpcc h rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    (8, h.ordWords ++ [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++ rec.ordWords)

private theorem traffic_ordKey_inj {a b : TrafficInputs} (h : a.ordKey = b.ordKey) :
    a = b := by
  cases a with | mk d1 i1 p1 t1 k1 =>
  cases b with | mk d2 i2 p2 t2 k2 =>
  have hord : ∀ d i p t k, (TrafficInputs.mk d i p t k).ordKey =
      [d, i, p] ++ (match t with | .bytes n => [0, n] | .durationNs n => [1, n]) ++
        (kindOrd k).1 :: (kindOrd k).2 := by
    intro d i p t k
    cases t <;> cases k <;> simp [TrafficInputs.ordKey, kindOrd, List.append_assoc]
  rw [hord, hord] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, hrest⟩ := h
  have ht : t1 = t2 ∧ kindOrd k1 = kindOrd k2 := by
    cases t1 <;> cases t2 <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
    · exact ⟨congrArg _ hrest.2.1, Prod.ext hrest.2.2.1 hrest.2.2.2⟩
    · exact absurd hrest.1 (by decide)
    · exact absurd hrest.1 (by decide)
    · exact ⟨congrArg _ hrest.2.1, Prod.ext hrest.2.2.1 hrest.2.2.2⟩
  obtain ⟨rfl, hk⟩ := ht
  cases k1 <;> cases k2 <;> simp only [kindOrd, Prod.mk.injEq] at hk
  all_goals first
    | rfl
    | exact absurd hk.1 (by decide)
    | rw [dcqcn_seedWords_inj hk.2]
    | (have hlen1 : ∀ (d : DcqcnInputs), d.seedWords.length = 14 := fun _ => rfl
       have hlen_l : ∀ (d : DcqcnInputs) (a b c e f g h : Nat),
           (d.seedWords ++ [a, b, c, e, f, g, h]).length = 21 := fun d _ _ _ _ _ _ _ => by
         rw [List.length_append, hlen1]; rfl
       have hsp := List.append_inj hk.2 ((hlen_l _ _ _ _ _ _ _ _).trans (hlen_l _ _ _ _ _ _ _ _).symm)
       have hsp1 := List.append_inj hsp.1 ((hlen1 _).trans (hlen1 _).symm)
       have hd := dcqcn_seedWords_inj hsp1.1
       have htail := hsp1.2
       simp only [List.cons.injEq, and_true] at htail
       rcases htail with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       have hrec := recovery_ordWords_inj hsp.2
       rw [hd, hrec])
    | (have hsp := List.append_inj hk.2 rfl
       have hhead := hsp.1
       simp only [List.cons.injEq, and_true] at hhead
       rcases hhead with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       rw [recovery_ordWords_inj hsp.2])
    | (have hlen1 : ∀ (s : SwiftInputs), s.seedWords.length = 15 := fun _ => rfl
       have hlen_l : ∀ (s : SwiftInputs) (a b c e f g h : Nat),
           (s.seedWords ++ [a, b, c, e, f, g, h]).length = 22 := fun s _ _ _ _ _ _ _ => by
         rw [List.length_append, hlen1]; rfl
       have hsp := List.append_inj hk.2 ((hlen_l _ _ _ _ _ _ _ _).trans (hlen_l _ _ _ _ _ _ _ _).symm)
       have hsp1 := List.append_inj hsp.1 ((hlen1 _).trans (hlen1 _).symm)
       have hs := swift_seedWords_inj hsp1.1
       have htail := hsp1.2
       simp only [List.cons.injEq, and_true] at htail
       rcases htail with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       have hrec := recovery_ordWords_inj hsp.2
       rw [hs, hrec])
    | (have hsp := List.append_inj hk.2 rfl
       have hsp1 := List.append_inj hsp.1 rfl
       have htail := hsp1.2
       simp only [List.cons.injEq, and_true] at htail
       rcases htail with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
       rw [hpcc_ordWords_inj hsp1.1, recovery_ordWords_inj hsp.2])

theorem setKey_words_inj {a b : SetKey} (h : a.words = b.words) : a = b := by
  cases a with | mk c1 p1 t1 r1 =>
  cases b with | mk c2 p2 t2 r2 =>
  simp only [SetKey.words, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, htail⟩ := h
  have hlast : r1.ordTag = r2.ordTag := by
    have := congrArg List.getLast? htail
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    simpa using this
  have hr : r1 = r2 := by cases r1 <;> cases r2 <;> simp [Pairing.ordTag] at hlast ⊢
  subst hr
  have ht : t1.ordKey = t2.ordKey := List.append_cancel_right htail
  rw [traffic_ordKey_inj ht]

theorem setKey_words_lt_iff {a b : SetKey} :
    a.words < b.words ↔ a.words ≤ b.words ∧ a ≠ b := by
  rw [list_nat_lt_iff_le_ne]
  exact ⟨fun ⟨hle, hne⟩ => ⟨hle, fun h => hne (h ▸ rfl)⟩,
    fun ⟨hle, hne⟩ => ⟨hle, fun h => hne (setKey_words_inj h)⟩⟩

/-! ## Pure arithmetic properties of `GridSpec.Shift` -/

private theorem cyclic_moved {x d n : Nat} (pos : 0 < d) (small : d < n) : x ≠ (x + d) % n := by
  intro eq
  have lt : x < n := eq ▸ Nat.mod_lt _ (by omega)
  by_cases h : x + d < n
  · rw [Nat.mod_eq_of_lt h] at eq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq; omega

private theorem cyclic_unshift {x y d n : Nat} (hx : x < n) (hy : y < n) (hd : d ≤ n)
    (eq : (x + d) % n = (y + d) % n) : x = y := by
  have undo : ∀ z, z < n → ((z + d) % n + (n - d)) % n = z := by
    intro z lt
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hd, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  exact (undo x hx).symm.trans (by rw [eq, undo y hy])

private theorem shift_moves_pure {layout : List Entry} {s w i j : Nat} {pol : GridSpec.Policy}
    (rect : Rectangle layout s w) (hpol : pol ≠ .random)
    (hrule : (pol = .switchOffsetHalf → s % 2 = 0) ∧ (pol = .sameSwitchNext → 2 ≤ w))
    (sh : Shift pol s w i j) : i ≠ j := by
  intro eq
  subst j
  cases pol with
  | random => exact absurd rfl hpol
  | switchOffsetHalf =>
    have := rect.rows; have := hrule.1 rfl
    exact cyclic_moved (by omega : 0 < s / 2) (by omega : s / 2 < s) sh.1
  | sameSwitchNext =>
    exact cyclic_moved (by decide : 0 < 1) (hrule.2 rfl) sh.2

private theorem shift_injective_pure {layout : List Entry} {s w i j k : Nat}
    {pol : GridSpec.Policy} (rect : Rectangle layout s w) (hpol : pol ≠ .random)
    (hi : i < layout.length) (hk : k < layout.length)
    (h1 : Shift pol s w i j) (h2 : Shift pol s w k j) : i = k := by
  rw [rect.size] at hi hk
  have join : i / w = k / w → i % w = k % w → i = k := by
    intro r c; rw [← Nat.div_add_mod i w, r, c, Nat.div_add_mod]
  cases pol with
  | random => exact absurd rfl hpol
  | switchOffsetHalf =>
    exact join (cyclic_unshift ((Nat.div_lt_iff_lt_mul rect.cols).mpr hi)
      ((Nat.div_lt_iff_lt_mul rect.cols).mpr hk) (Nat.div_le_self s 2) (h1.1.symm.trans h2.1))
      (h1.2.symm.trans h2.2)
  | sameSwitchNext =>
    exact join (h1.1.symm.trans h2.1)
      (cyclic_unshift (Nat.mod_lt _ rect.cols) (Nat.mod_lt _ rect.cols) rect.cols
        (h1.2.symm.trans h2.2))

/-! ## Host attachment grid construction in `checkFlowSets` -/

/-- Attachment entries `(switchId, hostId)` extracted from manifest hosts. -/
def entriesOf (hosts : List HostDecl) : List Entry :=
  hosts.map fun h => (h.switchId, h.hostId)

/-- Sorted host IDs built by `checkFlowSets`. -/
def allHostsOf (hosts : List HostDecl) : Array Nat :=
  ((hosts.map (·.hostId)).mergeSort (· ≤ ·)).toArray

/-- Switch-to-host map built by `checkFlowSets`. -/
def bySwitchOf (hosts : List HostDecl) : Std.HashMap Nat (Array Nat) :=
  forIn (m := Id) hosts ({} : Std.HashMap Nat (Array Nat)) fun h bySwitch =>
    pure (ForInStep.yield (bySwitch.insert h.switchId ((bySwitch.getD h.switchId #[]).push h.hostId)))

/-- Ascending unique switch IDs built by `checkFlowSets`. -/
def switchIdsOf (hosts : List HostDecl) : Array Nat :=
  (((bySwitchOf hosts).toList.map (·.1)).mergeSort (· ≤ ·)).toArray

/-- Attachment grid `[switch rank][rack ordinal]` built by `checkFlowSets`. -/
def gridOf (hosts : List HostDecl) : Array (Array Nat) :=
  (switchIdsOf hosts).map fun sw =>
    (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).toArray

/-- Flattened row-major layout corresponding to `gridOf`. -/
def layoutOf (hosts : List HostDecl) : List Entry :=
  (switchIdsOf hosts).toList.flatMap fun sw =>
    (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h)

private theorem mergeSort_nat_le_perm (xs : List Nat) :
    (xs.mergeSort (· ≤ ·)).Perm xs :=
  List.mergeSort_perm xs (· ≤ ·)

private theorem mergeSort_nat_le_sorted (xs : List Nat) :
    (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  simpa using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) xs

private theorem pairwise_lt_of_le_nodup {xs : List Nat}
    (hle : xs.Pairwise (· ≤ ·)) (hnd : xs.Nodup) : xs.Pairwise (· < ·) :=
  (hle.and hnd).imp fun ⟨le, ne⟩ => Nat.lt_of_le_of_ne le ne

theorem allHostsOf_perm (hosts : List HostDecl) :
    (allHostsOf hosts).toList.Perm (hosts.map (·.hostId)) := by
  simpa [allHostsOf] using mergeSort_nat_le_perm (hosts.map (·.hostId))

theorem allHostsOf_sorted (hosts : List HostDecl) (hnd : (hosts.map (·.hostId)).Nodup) :
    (allHostsOf hosts).toList.Pairwise (· < ·) := by
  have hle : (allHostsOf hosts).toList.Pairwise (· ≤ ·) := by
    simpa [allHostsOf] using mergeSort_nat_le_sorted (hosts.map (·.hostId))
  exact pairwise_lt_of_le_nodup hle (hnd.perm (allHostsOf_perm hosts).symm)

private theorem bySwitchOf_loop (hosts : List HostDecl) (init : Std.HashMap Nat (Array Nat))
    (sw : Nat) :
    let m : Std.HashMap Nat (Array Nat) := forIn (m := Id) hosts init fun h bySwitch =>
      pure (ForInStep.yield (bySwitch.insert h.switchId ((bySwitch.getD h.switchId #[]).push h.hostId)))
    m.contains sw = (init.contains sw || hosts.any (fun h => h.switchId == sw)) ∧
    (m.getD sw #[]).toList =
      (init.getD sw #[]).toList ++ (hosts.filter (fun h => h.switchId == sw)).map (·.hostId) := by
  induction hosts generalizing init with
  | nil =>
    change init.contains sw = _ ∧ (init.getD sw #[]).toList = _
    simp
  | cons h hs ih =>
    have step := ih (init.insert h.switchId ((init.getD h.switchId #[]).push h.hostId))
    simp only [List.forIn_cons, pure, bind] at step ⊢
    obtain ⟨hc, hg⟩ := step
    constructor
    · rw [hc]
      by_cases heq : h.switchId = sw
      · simp [heq, Std.HashMap.contains_insert]
      · have hne : (h.switchId == sw) = false := beq_false_of_ne heq
        simp [hne, Std.HashMap.contains_insert]
    · rw [hg]
      by_cases heq : h.switchId = sw
      · subst heq
        simp
      · have hne : (h.switchId == sw) = false := beq_false_of_ne heq
        simp [hne, Std.HashMap.getD_insert]

theorem bySwitchOf_contains (hosts : List HostDecl) (sw : Nat) :
    (bySwitchOf hosts).contains sw = true ↔ ∃ h ∈ hosts, h.switchId = sw := by
  have h := (bySwitchOf_loop hosts {} sw).1
  change (bySwitchOf hosts).contains sw = _ at h
  rw [h]
  simp [List.any_eq_true, beq_iff_eq]

theorem bySwitchOf_getD (hosts : List HostDecl) (sw : Nat) :
    ((bySwitchOf hosts).getD sw #[]).toList =
      (hosts.filter (fun h => h.switchId == sw)).map (·.hostId) := by
  have h := (bySwitchOf_loop hosts {} sw).2
  change ((bySwitchOf hosts).getD sw #[]).toList = _ at h
  simpa using h

theorem switchIdsOf_mem (hosts : List HostDecl) (sw : Nat) :
    sw ∈ (switchIdsOf hosts).toList ↔ ∃ h ∈ hosts, h.switchId = sw := by
  have hperm : (switchIdsOf hosts).toList.Perm ((bySwitchOf hosts).toList.map (·.1)) := by
    simpa [switchIdsOf] using mergeSort_nat_le_perm ((bySwitchOf hosts).toList.map (·.1))
  rw [hperm.mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, hmem, rfl⟩
    have hget : (bySwitchOf hosts)[k]? = some v :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    have hmemM : k ∈ bySwitchOf hosts := by
      cases h : (bySwitchOf hosts).contains k with
      | true => exact Std.HashMap.contains_iff_mem.mp h
      | false =>
        have hnone := Std.HashMap.getElem?_eq_none (m := bySwitchOf hosts) (a := k)
          (fun hm => by rw [Std.HashMap.contains_iff_mem.mpr hm] at h; cases h)
        rw [hnone] at hget; cases hget
    exact (bySwitchOf_contains hosts k).mp (Std.HashMap.contains_iff_mem.mpr hmemM)
  · intro hex
    have hmemM := Std.HashMap.contains_iff_mem.mp ((bySwitchOf_contains hosts sw).mpr hex)
    cases hget : (bySwitchOf hosts)[sw]? with
    | none =>
      have his := Std.HashMap.mem_iff_isSome_getElem?.mp hmemM
      rw [hget] at his; cases his
    | some v =>
      exact ⟨(sw, v), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩

theorem switchIdsOf_sorted (hosts : List HostDecl) :
    (switchIdsOf hosts).toList.Pairwise (· < ·) := by
  have hperm : (switchIdsOf hosts).toList.Perm ((bySwitchOf hosts).toList.map (·.1)) := by
    simpa [switchIdsOf] using mergeSort_nat_le_perm ((bySwitchOf hosts).toList.map (·.1))
  have hle : (switchIdsOf hosts).toList.Pairwise (· ≤ ·) := by
    simpa [switchIdsOf] using mergeSort_nat_le_sorted ((bySwitchOf hosts).toList.map (·.1))
  have hnd : ((bySwitchOf hosts).toList.map (·.1)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (Std.HashMap.distinct_keys_toList (m := bySwitchOf hosts)).imp (by simp)
  exact pairwise_lt_of_le_nodup hle (hnd.perm hperm.symm)

theorem layoutOf_ranked (hosts : List HostDecl) (hnd : (hosts.map (·.hostId)).Nodup) :
    Ranked (entriesOf hosts) (layoutOf hosts) := by
  have hsw_lt := switchIdsOf_sorted hosts
  have hsw_nd : (switchIdsOf hosts).toList.Nodup := hsw_lt.imp Nat.ne_of_lt
  have hrow_nd : ∀ sw, (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).Nodup := by
    intro sw
    have hperm : (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).Perm
        ((hosts.filter (fun h => h.switchId == sw)).map (·.hostId)) :=
      (mergeSort_nat_le_perm _).trans (by rw [bySwitchOf_getD])
    exact (hnd.sublist (List.Sublist.map _ List.filter_sublist)).perm hperm.symm
  have hrow_lt : ∀ sw, (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).Pairwise (· < ·) :=
    fun sw => pairwise_lt_of_le_nodup (mergeSort_nat_le_sorted _) (hrow_nd sw)
  constructor
  · have hnd_e : (entriesOf hosts).Nodup := by
      rw [entriesOf]
      have : (hosts.map fun h => (h.switchId, h.hostId)).map Prod.snd = hosts.map (·.hostId) := by
        simp [List.map_map, Function.comp_def]
      exact List.Nodup.of_map Prod.snd (this ▸ hnd)
    have hnd_l : (layoutOf hosts).Nodup := by
      unfold layoutOf
      rw [List.nodup_flatMap]
      refine ⟨fun sw _ => (hrow_nd sw).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      refine hsw_nd.imp fun hne x hx hy => ?_
      rw [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, heq⟩ := hy
      exact hne (Prod.mk.inj heq).1.symm
    refine (List.perm_ext_iff_of_nodup hnd_l hnd_e).mpr ?_
    rintro ⟨sw, hid⟩
    simp only [layoutOf, entriesOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨sw', _, hid', hmem', rfl, rfl⟩
      have hp := (mergeSort_nat_le_perm ((bySwitchOf hosts).getD sw' #[]).toList).mem_iff.mp hmem'
      rw [bySwitchOf_getD, List.mem_map] at hp
      obtain ⟨h, hfh, rfl⟩ := hp
      obtain ⟨hh, hsw⟩ := List.mem_filter.mp hfh
      exact ⟨h, hh, by simpa using hsw, rfl⟩
    · rintro ⟨h, hh, rfl, rfl⟩
      refine ⟨h.switchId, (switchIdsOf_mem hosts h.switchId).mpr ⟨h, hh, rfl⟩, h.hostId, ?_, rfl, rfl⟩
      rw [(mergeSort_nat_le_perm _).mem_iff, bySwitchOf_getD, List.mem_map]
      exact ⟨h, List.mem_filter.mpr ⟨hh, by simp⟩, rfl⟩
  · unfold layoutOf
    rw [List.pairwise_flatMap]
    refine ⟨fun sw _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (hrow_lt sw).imp fun h => Or.inr ⟨rfl, h⟩
    · refine hsw_lt.imp fun hlt x hx y hy => ?_
      rw [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact Or.inl hlt

private theorem ranked_unique {entries l1 l2 : List Entry}
    (h1 : Ranked entries l1) (h2 : Ranked entries l2) : l1 = l2 := by
  have hp : l1.Perm l2 := h1.1.trans h2.1.symm
  refine hp.eq_of_pairwise (fun a b _ _ hab hba => ?_) h1.2 h2.2
  rcases hab with hlt | ⟨heq, hlt2⟩ <;> rcases hba with hgt | ⟨heq2, hgt2⟩ <;> omega

private theorem rect_unique {layout : List Entry} {s1 w1 s2 w2 : Nat}
    (r1 : Rectangle layout s1 w1) (r2 : Rectangle layout s2 w2) : s1 = s2 ∧ w1 = w2 := by
  have hw : w1 = w2 := by
    have hle : ∀ {s w s' w' : Nat}, Rectangle layout s w → Rectangle layout s' w' → w ≤ w' := by
      intro s w s' w' ra rb
      have hwlt : w - 1 < layout.length := by
        rw [ra.size]
        have := Nat.mul_le_mul_right w ra.rows
        have := ra.cols
        omega
      have h1 := (EndpointProof.row_zero ra hwlt).mpr (by have := ra.cols; omega)
      have h2 := (EndpointProof.row_zero rb hwlt).mp h1
      omega
    exact Nat.le_antisymm (hle r1 r2) (hle r2 r1)
  subst hw
  have hs : s1 * w1 = s2 * w1 := r1.size.symm.trans r2.size
  exact ⟨Nat.eq_of_mul_eq_mul_right r1.cols hs, rfl⟩

private theorem gridOf_row_nonempty (hosts : List HostDecl) {sw : Nat}
    (hsw : sw < (gridOf hosts).size) : 0 < (gridOf hosts)[sw].size := by
  have hsw' : sw < (switchIdsOf hosts).size := by simpa [gridOf] using hsw
  have hmem : (switchIdsOf hosts)[sw] ∈ (switchIdsOf hosts).toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hsw')
  obtain ⟨h, hh, heq⟩ := (switchIdsOf_mem hosts _).mp hmem
  have hrow1 : ((gridOf hosts)[sw]).toList.Perm
      ((bySwitchOf hosts).getD (switchIdsOf hosts)[sw] #[]).toList := by
    simpa [gridOf] using
      mergeSort_nat_le_perm ((bySwitchOf hosts).getD (switchIdsOf hosts)[sw] #[]).toList
  have hrow : ((gridOf hosts)[sw]).toList.Perm
      ((hosts.filter (fun x => x.switchId == (switchIdsOf hosts)[sw])).map (·.hostId)) :=
    hrow1.trans (by rw [bySwitchOf_getD])
  have hlen : (gridOf hosts)[sw].size =
      ((hosts.filter (fun x => x.switchId == (switchIdsOf hosts)[sw])).map (·.hostId)).length := by
    simpa using hrow.length_eq
  rw [hlen, List.length_map]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hh, by simp [heq]⟩)

private theorem flatMap_length_uniform {α β : Type} (xs : List α) (f : α → List β) (w : Nat)
    (hunif : ∀ x ∈ xs, (f x).length = w) : (xs.flatMap f).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hunif a (by simp), ih (fun b hb => hunif b (by simp [hb])), Nat.add_comm]

private theorem flatMap_getElem_uniform {α β : Type} (xs : List α) (f : α → List β) (w : Nat)
    (hw : 0 < w) (hunif : ∀ x ∈ xs, (f x).length = w)
    (i : Nat) (hi : i < xs.length * w) :
    (xs.flatMap f)[i]'(by rw [flatMap_length_uniform xs f w hunif]; exact hi) =
      (f (xs[i / w]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))))[i % w]'(by
        rw [hunif _ (List.getElem_mem _)]; exact Nat.mod_lt i hw) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha : (f a).length = w := hunif a (by simp)
    simp only [List.flatMap_cons]
    by_cases hlt : i < w
    · have hdiv : i / w = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % w = i := Nat.mod_eq_of_lt hlt
      rw [List.getElem_append_left (by omega)]
      simp only [hdiv, hmod, List.getElem_cons_zero]
    · have hge : w ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by omega)]
      have hsub : i - (f a).length = i - w := by rw [ha]
      have hi' : i - w < as.length * w := by simp only [List.length_cons, Nat.succ_mul] at hi; omega
      have hdiv : i / w = (i - w) / w + 1 := by
        have h1 : i = (i - w) + w := by omega
        have h2 := Nat.add_div_right (i - w) hw
        rwa [← h1] at h2
      have hmod : (i - w) % w = i % w := by
        have h1 : i = (i - w) + w := by omega
        have h2 := Nat.add_mod_right (i - w) w
        rw [← h1] at h2
        exact h2.symm
      simp only [hsub, hdiv, List.getElem_cons_succ]
      simpa [hmod] using ih (fun b hb => hunif b (by simp [hb])) (i - w) hi'

theorem gridOf_rect_iff (hosts : List HostDecl) (hne : hosts ≠ [])
    (hnd : (hosts.map (·.hostId)).Nodup) :
    (gridOf hosts).all (·.size == (gridOf hosts)[0]!.size) = true ↔
      ∃ s w, Rectangle (layoutOf hosts) s w := by
  have hsw_pos : 0 < (switchIdsOf hosts).size := by
    cases hosts with
    | nil => exact absurd rfl hne
    | cons h _ =>
      exact List.length_pos_of_mem ((switchIdsOf_mem _ _).mpr ⟨h, by simp, rfl⟩)
  have hg_pos : 0 < (gridOf hosts).size := by simpa [gridOf] using hsw_pos
  have h0_pos : 0 < (gridOf hosts)[0]!.size := by
    rw [getElem!_pos (gridOf hosts) 0 hg_pos]
    exact gridOf_row_nonempty hosts hg_pos
  let w0 := (gridOf hosts)[0]!.size
  let s0 := (gridOf hosts).size
  have hs0 : s0 = (switchIdsOf hosts).size := by simp [s0, gridOf]
  constructor
  · intro hall
    rw [Array.all_eq_true] at hall
    have hunif : ∀ sw ∈ (switchIdsOf hosts).toList,
        ((((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h)).length = w0 := by
      intro sw hmem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      have hidx' : idx < (gridOf hosts).size := by simpa [gridOf] using hidx
      have hsz := hall idx hidx'
      simp only [beq_iff_eq] at hsz
      simpa [gridOf, w0] using hsz
    have hlen := flatMap_length_uniform (switchIdsOf hosts).toList
      (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
      w0 hunif
    refine ⟨s0, w0, hg_pos, h0_pos, by simpa [layoutOf, hs0] using hlen, ?_⟩
    intro i j hi hj
    have hi' : i < (switchIdsOf hosts).toList.length * w0 := by simpa [layoutOf, hlen] using hi
    have hj' : j < (switchIdsOf hosts).toList.length * w0 := by simpa [layoutOf, hlen] using hj
    have hgi := flatMap_getElem_uniform (switchIdsOf hosts).toList
      (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
      w0 h0_pos hunif i hi'
    have hgj := flatMap_getElem_uniform (switchIdsOf hosts).toList
      (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
      w0 h0_pos hunif j hj'
    have h1 : (layoutOf hosts)[i].1 = (switchIdsOf hosts).toList[i / w0]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
      have := congrArg Prod.fst hgi
      simpa [layoutOf] using this
    have h2 : (layoutOf hosts)[j].1 = (switchIdsOf hosts).toList[j / w0]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
      have := congrArg Prod.fst hgj
      simpa [layoutOf] using this
    rw [h1, h2]
    have hnd_sw : (switchIdsOf hosts).toList.Nodup := (switchIdsOf_sorted hosts).imp Nat.ne_of_lt
    exact hnd_sw.getElem_inj
  · rintro ⟨s, w, hrect⟩
    have hcount : ∀ (sw : Nat), sw ∈ (switchIdsOf hosts).toList →
        (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).length =
          ((layoutOf hosts).filter (fun e => e.1 == sw)).length := by
      intro sw hsw
      have hnd_sw : (switchIdsOf hosts).toList.Nodup := (switchIdsOf_sorted hosts).imp Nat.ne_of_lt
      have hfilt : ∀ (xs : List Nat), xs.Nodup → sw ∈ xs →
          ((xs.flatMap fun k => (((bySwitchOf hosts).getD k #[]).toList.mergeSort (· ≤ ·)).map fun h => (k, h)).filter
            fun e => e.1 == sw) =
          (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h) := by
        intro xs hnd_xs hmem_xs
        induction xs with
        | nil => cases hmem_xs
        | cons x xs ih =>
          rw [List.flatMap_cons, List.filter_append]
          obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd_xs
          by_cases hx : x = sw
          · subst hx
            have hleft : ((((bySwitchOf hosts).getD x #[]).toList.mergeSort (· ≤ ·)).map fun h => (x, h)).filter
                (fun e => e.1 == x) =
                (((bySwitchOf hosts).getD x #[]).toList.mergeSort (· ≤ ·)).map fun h => (x, h) := by
              rw [List.filter_eq_self]; intro e he; rw [List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; simp
            have hright : ((xs.flatMap fun k => (((bySwitchOf hosts).getD k #[]).toList.mergeSort (· ≤ ·)).map fun h => (k, h)).filter
                fun e => e.1 == x) = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he
              rw [List.mem_flatMap] at he
              obtain ⟨k, hk, hme⟩ := he
              rw [List.mem_map] at hme
              obtain ⟨_, _, rfl⟩ := hme
              simp [show k ≠ x from fun h => hnotmem (h ▸ hk)]
            rw [hleft, hright, List.append_nil]
          · have hleft : ((((bySwitchOf hosts).getD x #[]).toList.mergeSort (· ≤ ·)).map fun h => (x, h)).filter
                (fun e => e.1 == sw) = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he; rw [List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; simp [hx]
            rw [hleft, List.nil_append]
            exact ih hnd_tl ((List.mem_cons.mp hmem_xs).resolve_left (Ne.symm hx))
      have := congrArg List.length (hfilt (switchIdsOf hosts).toList hnd_sw hsw)
      simpa [layoutOf] using this.symm
    have hrect_count : ∀ (sw : Nat), sw ∈ (switchIdsOf hosts).toList →
        ((layoutOf hosts).filter (fun e => e.1 == sw)).length = w := by
      intro sw hsw
      have hex : ∃ i, ∃ hi : i < (layoutOf hosts).length, (layoutOf hosts)[i].1 = sw := by
        have hpos : 0 < (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).length := by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsw
          have := gridOf_row_nonempty hosts (by simpa [gridOf] using hidx)
          simpa [gridOf] using this
        have hmem_l : ∃ h, (sw, h) ∈ layoutOf hosts := by
          cases hxs : ((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·) with
          | nil => simp [hxs] at hpos
          | cons a _ =>
            refine ⟨a, List.mem_flatMap.mpr ⟨sw, hsw, List.mem_map.mpr ⟨a, by simp [hxs], rfl⟩⟩⟩
        obtain ⟨h, hmem⟩ := hmem_l
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        exact ⟨i, hi, by rw [heq]⟩
      obtain ⟨i, hi, hswi⟩ := hex
      have hblock : ∀ j (hj : j < (layoutOf hosts).length),
          ((layoutOf hosts)[j].1 == sw) = decide (j / w = i / w) := by
        intro j hj
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, ← hswi]
        exact hrect.ranks j i hj hi
      have hsum : ((layoutOf hosts).filter (fun e => e.1 == sw)).length =
          ((List.range (layoutOf hosts).length).filter fun j => j / w == i / w).length := by
        have h1 : ∀ (l : List Entry) (p : Entry → Bool),
            (l.filter p).length = ((List.range l.length).filter fun j =>
              if h : j < l.length then p l[j] else false).length := by
          intro l p
          have hfin : l = (List.finRange l.length).map (fun j => l[j.val]) := by
            apply List.ext_getElem <;> simp
          have hfin2 : List.range l.length = (List.finRange l.length).map Fin.val := by
            apply List.ext_getElem <;> simp
          rw [hfin2, List.filter_map, List.length_map]
          have hfl : (l.filter p).length = (((List.finRange l.length).map (fun j => l[j.val])).filter p).length :=
            congrArg (fun x => (x.filter p).length) hfin
          rw [hfl, List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro j _
          simp [j.isLt]
        rw [h1]
        congr 1
        apply List.filter_congr
        intro j hj
        have hj' := List.mem_range.mp hj
        rw [dite_eq_left hj', hblock j hj']
        cases h : (j / w == i / w) <;> simp_all
      rw [hsum, hrect.size]
      have hr : i / w < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hrect.size]; exact hi)
      have hdiv_filt : ∀ (k : Nat),
          ((List.range (k * w)).filter fun j => j / w == i / w).length =
            if i / w < k then w else 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih,
            List.filter_map, List.length_map]
          have hpart : ((List.range w).filter fun x => (k * w + x) / w == i / w).length =
              if k = i / w then w else 0 := by
            have hq : ∀ x ∈ List.range w, (k * w + x) / w = k := by
              intro x hx
              have hx' := List.mem_range.mp hx
              rw [Nat.mul_comm, Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt hx', Nat.add_zero]
            by_cases hk : k = i / w
            · rw [ite_eq_left hk]
              have : ((List.range w).filter fun x => (k * w + x) / w == i / w) = List.range w := by
                rw [List.filter_eq_self]
                intro x hx; rw [hq x hx, hk]; simp
              rw [this, List.length_range]
            · rw [ite_eq_right hk]
              have : ((List.range w).filter fun x => (k * w + x) / w == i / w) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx; rw [hq x hx]; simp [hk]
              rw [this]; rfl
          simp only [Function.comp_def]
          rw [hpart]
          split <;> split <;> split <;> omega
      rw [hdiv_filt s, ite_eq_left hr]
    rw [Array.all_eq_true]
    intro idx hidx
    simp only [beq_iff_eq]
    have hidx' : idx < (switchIdsOf hosts).size := by simpa [gridOf] using hidx
    have h1 := (hcount (switchIdsOf hosts)[idx] (Array.mem_toList_iff.mpr (Array.getElem_mem hidx'))).trans
      (hrect_count (switchIdsOf hosts)[idx] (Array.mem_toList_iff.mpr (Array.getElem_mem hidx')))
    have h2 := (hcount (switchIdsOf hosts)[0] (Array.mem_toList_iff.mpr (Array.getElem_mem hsw_pos))).trans
      (hrect_count (switchIdsOf hosts)[0] (Array.mem_toList_iff.mpr (Array.getElem_mem hsw_pos)))
    rw [getElem!_pos (gridOf hosts) 0 hg_pos]
    simpa [gridOf] using h1.trans h2.symm

/-! ## Structural pairing bridge (`structuralFlowPairs` ↔ `GridSpec`) -/

private theorem range'_concat_aux (a n : Nat) :
    List.range' a (n + 1) = List.range' a n ++ [a + n] := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, ih (a + 1), List.range'_succ, List.cons_append]
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem forIn_id_append {α β : Type} (xs ys : List α) (init : β)
    (step : α → β → β) :
    forIn (m := Id) (xs ++ ys) init (fun x s => pure (ForInStep.yield (step x s))) =
    forIn (m := Id) ys (forIn (m := Id) xs init (fun x s => pure (ForInStep.yield (step x s))))
      (fun x s => pure (ForInStep.yield (step x s))) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.forIn_cons, List.forIn_cons]
    exact ih (step x init)

private theorem grid_pos_map (grid : Array (Array Nat)) (s w : Nat)
    (hnd : ∀ sw1 sw2 ord1 ord2, sw1 < s → sw2 < s → ord1 < w → ord2 < w →
      (grid[sw1]!)[ord1]! = (grid[sw2]!)[ord2]! → sw1 = sw2 ∧ ord1 = ord2) :
    let pos : Std.HashMap Nat (Nat × Nat) :=
      forIn (m := Id) [0:s] ({} : Std.HashMap Nat (Nat × Nat)) fun sw pos =>
        pure (ForInStep.yield (forIn (m := Id) [0:w] pos fun ord p =>
          pure (ForInStep.yield (p.insert ((grid[sw]!)[ord]!) (sw, ord)))))
    ∀ sw < s, ∀ ord < w, pos.get? ((grid[sw]!)[ord]!) = some (sw, ord) := by
  have inner : ∀ (sw : Nat) (init : Std.HashMap Nat (Nat × Nat)), sw < s →
      (∀ sw' < sw, ∀ ord' < w, init.get? ((grid[sw']!)[ord']!) = some (sw', ord')) →
      let m : Std.HashMap Nat (Nat × Nat) :=
        forIn (m := Id) [0:w] init fun ord pos =>
          pure (ForInStep.yield (pos.insert ((grid[sw]!)[ord]!) (sw, ord)))
      (∀ sw' < sw, ∀ ord' < w, m.get? ((grid[sw']!)[ord']!) = some (sw', ord')) ∧
      (∀ ord < w, m.get? ((grid[sw]!)[ord]!) = some (sw, ord)) := by
    intro sw init hsw hinit
    have hstep : ∀ (k : Nat), k ≤ w →
        let m : Std.HashMap Nat (Nat × Nat) :=
          forIn (m := Id) (List.range' 0 k) init fun ord pos =>
            pure (ForInStep.yield (pos.insert ((grid[sw]!)[ord]!) (sw, ord)))
        (∀ sw' < sw, ∀ ord' < w, m.get? ((grid[sw']!)[ord']!) = some (sw', ord')) ∧
        (∀ ord < k, m.get? ((grid[sw]!)[ord]!) = some (sw, ord)) := by
      intro k hk
      induction k with
      | zero => exact ⟨hinit, fun _ h => by omega⟩
      | succ k ih =>
        obtain ⟨hp, hcur⟩ := ih (by omega)
        have hcat : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
          simpa using range'_concat_aux 0 k
        dsimp only
        rw [hcat, forIn_id_append]
        simp only [List.forIn_cons, List.forIn_nil, pure, bind]
        constructor
        · intro sw' hsw' ord' hord'
          have hne : (grid[sw]!)[k]! ≠ (grid[sw']!)[ord']! := fun heq => by
            have := (hnd sw sw' k ord' hsw (by omega) (by omega) hord' heq).1
            omega
          rw [Std.HashMap.get?_insert, beq_false_of_ne hne]
          exact hp sw' hsw' ord' hord'
        · intro ord hord
          by_cases heq : ord = k
          · subst heq
            rw [Std.HashMap.get?_insert, beq_self_eq_true]
            rfl
          · have hne : (grid[sw]!)[k]! ≠ (grid[sw]!)[ord]! := fun h => by
              have := (hnd sw sw k ord hsw hsw (by omega) (by omega) h).2
              omega
            rw [Std.HashMap.get?_insert, beq_false_of_ne hne]
            exact hcur ord (by omega)
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa [Std.Legacy.Range.size] using hstep w (Nat.le_refl _)
  have outer : ∀ (k : Nat), k ≤ s →
      let m : Std.HashMap Nat (Nat × Nat) :=
        forIn (m := Id) (List.range' 0 k) ({} : Std.HashMap Nat (Nat × Nat)) fun sw pos =>
          pure (ForInStep.yield (forIn (m := Id) [0:w] pos fun ord p =>
            pure (ForInStep.yield (p.insert ((grid[sw]!)[ord]!) (sw, ord)))))
      ∀ sw < k, ∀ ord < w, m.get? ((grid[sw]!)[ord]!) = some (sw, ord) := by
    intro k hk
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      have hprev := ih (by omega)
      have hcat : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
        simpa using range'_concat_aux 0 k
      dsimp only
      rw [hcat, forIn_id_append]
      simp only [List.forIn_cons, List.forIn_nil, pure, bind]
      obtain ⟨h1, h2⟩ := inner k _ (by omega) hprev
      intro sw hsw ord hord
      by_cases heq : sw = k
      · subst heq; exact h2 ord hord
      · exact h1 sw (by omega) ord hord
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using outer s (Nat.le_refl _)

private theorem forIn_except_eq_id' {α β : Type} (xs : List α) (init : β)
    (step : α → β → ForInStep β) :
    (forIn xs init (fun x s => (pure (step x s) : Except String (ForInStep β)))) =
      .ok (forIn (m := Id) xs init (fun x s => pure (step x s))) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    cases h : step x init with
    | done b => rfl
    | yield b => exact ih b

private theorem forIn_except_step {β : Type} (n : Nat) (init : β)
    (step : Nat → β → Except String (ForInStep β)) (f : Nat → β)
    (base : f 0 = init)
    (ind : ∀ i < n, step i (f i) = .ok (.yield (f (i + 1)))) :
    forIn [0:n] init step = .ok (f n) := by
  have loop (m i : Nat) (len : i + m = n) :
      forIn (List.range' i m) (f i) step = .ok (f n) := by
    induction m generalizing i with
    | zero =>
      have : i = n := by omega
      subst i; rfl
    | succ m ih =>
      rw [List.range'_succ, List.forIn_cons, ind i (by omega)]
      exact ih (i + 1) (by omega)
  rw [Std.Legacy.Range.forIn_eq_forIn_range', ← base]
  simpa [Std.Legacy.Range.size] using loop n 0 (by omega)

private theorem structural_partner_unique {s w : Nat}
    {pol : GridSpec.Policy} (hpol : pol ≠ .random)
    {i j1 j2 : Nat} (hs1 : Shift pol s w i j1) (hs2 : Shift pol s w i j2) : j1 = j2 := by
  have hd : j1 / w = j2 / w := by
    cases pol with
    | random => exact absurd rfl hpol
    | switchOffsetHalf => exact hs1.1.trans hs2.1.symm
    | sameSwitchNext => exact hs1.1.trans hs2.1.symm
  have hm : j1 % w = j2 % w := by
    cases pol with
    | random => exact absurd rfl hpol
    | switchOffsetHalf => exact hs1.2.trans hs2.2.symm
    | sameSwitchNext => exact hs1.2.trans hs2.2.symm
  rw [← Nat.div_add_mod j1 w, hd, hm, Nat.div_add_mod]

private theorem require_ok_iff {line : Nat} {b : Bool} {msg : String} :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b <;> simp [LeanGuard.Shared.require, pure, Except.pure]

private theorem bind_ok_iff {α β : Type} {x : Except String α} {f : α → Except String β} {v : β} :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [bind, Except.bind]

private theorem bind_unit_ok_iff {β : Type} {x : Except String Unit} {f : Unit → Except String β} {v : β} :
    (x >>= f) = .ok v ↔ x = .ok () ∧ f () = .ok v := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok u => cases u; simp [bind, Except.bind]

/-- When a nonempty unique host grid is rectangular and `GridSpec.refusal = none`,
`structuralFlowPairs` succeeds with an array satisfying `GridSpec.Structural`. -/
private theorem structural_ok_of_rect (hosts : List HostDecl) (hne : hosts ≠ [])
    (hnd : (hosts.map (·.hostId)).Nodup) (pairing : Pairing) (hpol : pairing ≠ .random)
    (fc s w : Nat) (hrectB : (gridOf hosts).all (·.size == (gridOf hosts)[0]!.size) = true)
    (hrect : Rectangle (layoutOf hosts) s w)
    (href : GridSpec.refusal (policy pairing) fc s w = none) :
    ∃ ps, structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc = .ok ps ∧
      Structural (entriesOf hosts) (policy pairing) fc ps.toList := by
  have hrank := layoutOf_ranked hosts hnd
  have hall_perm := allHostsOf_perm hosts
  have hall_lt := allHostsOf_sorted hosts hnd
  have hsw_pos : 0 < (switchIdsOf hosts).size := by
    cases hosts with
    | nil => exact absurd rfl hne
    | cons h _ => exact List.length_pos_of_mem ((switchIdsOf_mem _ _).mpr ⟨h, by simp, rfl⟩)
  have hg_pos : 0 < (gridOf hosts).size := by simpa [gridOf] using hsw_pos
  have h0_pos : 0 < (gridOf hosts)[0]!.size := by
    rw [getElem!_pos (gridOf hosts) 0 hg_pos]
    exact gridOf_row_nonempty hosts hg_pos
  have hall := Array.all_eq_true.mp hrectB
  have hunif0 : ∀ sw ∈ (switchIdsOf hosts).toList,
      ((((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h)).length =
        (gridOf hosts)[0]!.size := by
    intro sw hmem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    have hidx' : idx < (gridOf hosts).size := by simpa [gridOf] using hidx
    simpa [gridOf, beq_iff_eq] using hall idx hidx'
  have hlen0 := flatMap_length_uniform (switchIdsOf hosts).toList
    (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
    (gridOf hosts)[0]!.size hunif0
  have hrect0 : Rectangle (layoutOf hosts) (gridOf hosts).size (gridOf hosts)[0]!.size := by
    refine ⟨hg_pos, h0_pos, by simpa [layoutOf, gridOf] using hlen0, fun i j hi hj => ?_⟩
    have hi' : i < (switchIdsOf hosts).toList.length * (gridOf hosts)[0]!.size := by
      simpa [layoutOf, hlen0] using hi
    have hj' : j < (switchIdsOf hosts).toList.length * (gridOf hosts)[0]!.size := by
      simpa [layoutOf, hlen0] using hj
    have hgi := flatMap_getElem_uniform (switchIdsOf hosts).toList
      (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
      (gridOf hosts)[0]!.size h0_pos hunif0 i hi'
    have hgj := flatMap_getElem_uniform (switchIdsOf hosts).toList
      (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
      (gridOf hosts)[0]!.size h0_pos hunif0 j hj'
    have h1 : (layoutOf hosts)[i].1 = (switchIdsOf hosts).toList[i / (gridOf hosts)[0]!.size]'(
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
      have := congrArg Prod.fst hgi; simpa [layoutOf] using this
    have h2 : (layoutOf hosts)[j].1 = (switchIdsOf hosts).toList[j / (gridOf hosts)[0]!.size]'(
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
      have := congrArg Prod.fst hgj; simpa [layoutOf] using this
    rw [h1, h2]
    have hnd_sw : (switchIdsOf hosts).toList.Nodup := (switchIdsOf_sorted hosts).imp Nat.ne_of_lt
    exact hnd_sw.getElem_inj
  obtain ⟨hs, hw⟩ := rect_unique hrect0 hrect
  have hrow_sz : ∀ sw < s, (gridOf hosts)[sw]!.size = w := fun sw hsw => by
    rw [getElem!_pos (gridOf hosts) sw (hs ▸ hsw)]
    simpa [beq_iff_eq, hw] using hall sw (hs ▸ hsw)
  have hall_sz : (allHostsOf hosts).size = s * w := by
    have h1 : (allHostsOf hosts).toList.length = (entriesOf hosts).length := by
      simpa [entriesOf] using hall_perm.length_eq
    simpa [hrect.size] using h1.trans hrank.1.length_eq.symm
  have hunif : ∀ sw ∈ (switchIdsOf hosts).toList,
      ((((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h)).length = w :=
    fun sw hmem => (hunif0 sw hmem).trans hw
  have hlayout_at : ∀ sw < s, ∀ ord < w,
      ((layoutOf hosts).map Prod.snd)[sw * w + ord]? = some ((gridOf hosts)[sw]!)[ord]! := by
    intro sw hsw ord hord
    have hidx : sw * w + ord < (layoutOf hosts).length := by
      rw [hrect.size]
      have := Nat.mul_le_mul_right w (show sw + 1 ≤ s by omega); rw [Nat.succ_mul] at this; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some]
    congr 1
    have hsw_l : sw * w + ord < (switchIdsOf hosts).toList.length * w := by
      have hlen_sw : (switchIdsOf hosts).toList.length = s := by simpa [gridOf] using hs
      rw [hlen_sw]; rwa [hrect.size] at hidx
    have hg := flatMap_getElem_uniform (switchIdsOf hosts).toList
      (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
      w hrect.cols hunif (sw * w + ord) hsw_l
    have hdiv : (sw * w + ord) / w = sw := by
      rw [Nat.mul_comm, Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt hord, Nat.add_zero]
    have hmod : (sw * w + ord) % w = ord := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hord]
    have hsw' : sw < (gridOf hosts).size := hs ▸ hsw
    have hord' : ord < (gridOf hosts)[sw].size := by
      have := hrow_sz sw hsw
      rw [getElem!_pos (gridOf hosts) sw hsw'] at this
      omega
    have hg2 := congrArg Prod.snd hg
    simp only [List.getElem_map] at hg2
    rw [getElem!_pos (gridOf hosts) sw hsw', getElem!_pos (gridOf hosts)[sw] ord hord']
    simpa [layoutOf, hdiv, hmod, gridOf] using hg2
  have hlayout_nd : ((layoutOf hosts).map Prod.snd).Nodup := by
    have hp : ((layoutOf hosts).map Prod.snd).Perm (hosts.map (·.hostId)) := by
      simpa [entriesOf, List.map_map, Function.comp_def] using hrank.1.map Prod.snd
    exact hnd.perm hp.symm
  have hgrid_inj : ∀ sw1 sw2 ord1 ord2, sw1 < s → sw2 < s → ord1 < w → ord2 < w →
      ((gridOf hosts)[sw1]!)[ord1]! = ((gridOf hosts)[sw2]!)[ord2]! → sw1 = sw2 ∧ ord1 = ord2 := by
    intro sw1 sw2 ord1 ord2 hs1 hs2 ho1 ho2 heq
    have h1 := hlayout_at sw1 hs1 ord1 ho1
    have h2 := hlayout_at sw2 hs2 ord2 ho2
    rw [heq] at h1
    have hi1 : sw1 * w + ord1 < ((layoutOf hosts).map Prod.snd).length := by
      rw [List.length_map, hrect.size]
      have := Nat.mul_le_mul_right w (show sw1 + 1 ≤ s by omega); rw [Nat.succ_mul] at this; omega
    have hi2 : sw2 * w + ord2 < ((layoutOf hosts).map Prod.snd).length := by
      rw [List.length_map, hrect.size]
      have := Nat.mul_le_mul_right w (show sw2 + 1 ≤ s by omega); rw [Nat.succ_mul] at this; omega
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at h2
    have hij : sw1 * w + ord1 = sw2 * w + ord2 := hlayout_nd.getElem_inj.mp (h1.trans h2.symm)
    have hdiv := congrArg (· / w) hij
    have hmod := congrArg (· % w) hij
    rw [Nat.mul_comm sw1, Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt ho1, Nat.add_zero,
        Nat.mul_comm sw2, Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt ho2, Nat.add_zero] at hdiv
    rw [Nat.mul_comm sw1, Nat.mul_add_mod, Nat.mod_eq_of_lt ho1,
        Nat.mul_comm sw2, Nat.mul_add_mod, Nat.mod_eq_of_lt ho2] at hmod
    exact ⟨hdiv, hmod⟩
  have hfc : fc ≤ s * w := by
    unfold GridSpec.refusal at href
    split at href
    · cases href
    · omega
  have hrule : (pairing = .switchOffsetHalf → s % 2 = 0) ∧
      (pairing = .sameSwitchNext → 2 ≤ w) := by
    cases pairing <;> simp [policy, GridSpec.refusal, show ¬ fc > s * w by omega] at href hpol ⊢
    · exact href
    · omega
  let posMap : Std.HashMap Nat (Nat × Nat) :=
    forIn (m := Id) [0:s] ({} : Std.HashMap Nat (Nat × Nat)) fun sw pos =>
      pure (ForInStep.yield (forIn (m := Id) [0:w] pos fun ord p =>
        pure (ForInStep.yield (p.insert (((gridOf hosts)[sw]!)[ord]!) (sw, ord)))))
  have hpos := grid_pos_map (gridOf hosts) s w hgrid_inj
  have hcoord : ∀ (mIdx : Nat), mIdx < fc →
      ∃ sw ord, sw < s ∧ ord < w ∧
        (allHostsOf hosts)[mIdx]! = ((gridOf hosts)[sw]!)[ord]! ∧
        posMap.get? (allHostsOf hosts)[mIdx]! = some (sw, ord) := by
    intro mIdx hm
    have hm' : mIdx < (allHostsOf hosts).size := by omega
    have hmem : (allHostsOf hosts)[mIdx]! ∈ (layoutOf hosts).map Prod.snd := by
      rw [getElem!_pos (allHostsOf hosts) mIdx hm']
      have h1 := hall_perm.mem_iff.mp (Array.mem_toList_iff.mpr (Array.getElem_mem hm'))
      have h2 : ((layoutOf hosts).map Prod.snd).Perm (hosts.map (·.hostId)) := by
        simpa [entriesOf, List.map_map, Function.comp_def] using hrank.1.map Prod.snd
      exact h2.mem_iff.mpr h1
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
    have hidx' : idx < s * w := by simpa [hrect.size] using hidx
    have hsw : idx / w < s := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hord : idx % w < w := Nat.mod_lt idx hrect.cols
    have hrec : idx / w * w + idx % w = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx w
    have hat := hlayout_at (idx / w) hsw (idx % w) hord
    rw [hrec, List.getElem?_eq_getElem hidx, Option.some.injEq] at hat
    have heq : (allHostsOf hosts)[mIdx]! = ((gridOf hosts)[idx / w]!)[idx % w]! := hval.symm.trans hat
    exact ⟨idx / w, idx % w, hsw, hord, heq, heq ▸ hpos (idx / w) hsw (idx % w) hord⟩
  let dstOf (src : Nat) : Nat :=
    match posMap.get? src with
    | some (sw, ord) =>
      match pairing with
      | .switchOffsetHalf => ((gridOf hosts)[(sw + s / 2) % s]!)[ord]!
      | .sameSwitchNext => ((gridOf hosts)[sw]!)[(ord + 1) % w]!
      | .random => src
    | none => src
  let derived : List Pair := (List.range fc).map fun mIdx =>
    ((allHostsOf hosts)[mIdx]!, dstOf (allHostsOf hosts)[mIdx]!)
  have hrun : structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc = .ok derived.toArray := by
    unfold structuralFlowPairs
    have hrectB' : (gridOf hosts).all (fun a => a.size == w) 0 s = true := by
      simpa [hw, hs] using hrectB
    simp only [hw, hs, hrectB', hfc, ↓reduceIte]
    have hc1 : (pairing == .switchOffsetHalf && s % 2 != 0) = false := by
      cases pairing with
      | random => exact absurd rfl hpol
      | switchOffsetHalf => simp [hrule.1 rfl]
      | sameSwitchNext => rfl
    have hc2 : (pairing == .sameSwitchNext && decide (w < 2)) = false := by
      cases pairing with
      | random => exact absurd rfl hpol
      | switchOffsetHalf => rfl
      | sameSwitchNext => simp [show ¬ w < 2 by have := hrule.2 rfl; omega]
    simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
    have hpos_eq :
        (forIn [:s] ({} : Std.HashMap Nat (Nat × Nat)) fun sw pos => do
          let rack := (gridOf hosts)[sw]!
          let pos ← forIn [:w] pos fun ord pos =>
            (pure (ForInStep.yield (pos.insert rack[ord]! (sw, ord))) : Except String _)
          pure (ForInStep.yield pos)) = Except.ok posMap := by
      have hfn : (fun sw (p : Std.HashMap Nat (Nat × Nat)) => (do
          let rack := (gridOf hosts)[sw]!
          let pos ← forIn [:w] p fun ord pos =>
            (pure (ForInStep.yield (pos.insert rack[ord]! (sw, ord))) : Except String _)
          pure (ForInStep.yield pos))) =
          (fun sw p => (pure (ForInStep.yield (forIn (m := Id) [0:w] p fun ord pos =>
            pure (ForInStep.yield (pos.insert (((gridOf hosts)[sw]!)[ord]!) (sw, ord))))) : Except String _)) := by
        funext sw p
        have hinner : (forIn [:w] p fun ord pos =>
            (pure (ForInStep.yield (pos.insert (((gridOf hosts)[sw]!)[ord]!) (sw, ord))) : Except String _)) =
          .ok (forIn (m := Id) [0:w] p fun ord pos =>
            pure (ForInStep.yield (pos.insert (((gridOf hosts)[sw]!)[ord]!) (sw, ord)))) := by
          rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
          exact forIn_except_eq_id' _ _ _
        dsimp only
        rw [hinner]; rfl
      rw [hfn, Std.Legacy.Range.forIn_eq_forIn_range']
      change _ = Except.ok (forIn (m := Id) [0:s] _ _)
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      exact forIn_except_eq_id' _ _ _
    refine bind_ok_iff.mpr ⟨posMap, hpos_eq, ?_⟩
    refine bind_ok_iff.mpr ⟨derived.toArray, ?_, rfl⟩
    exact forIn_except_step fc (#[] : Array (Nat × Nat)) _
      (fun k => ((List.range k).map fun mIdx => ((allHostsOf hosts)[mIdx]!, dstOf (allHostsOf hosts)[mIdx]!)).toArray)
      rfl
      (fun mIdx hm => by
        obtain ⟨sw, ord, _, _, _, hget⟩ := hcoord mIdx hm
        rw [hget]
        change Except.ok (ForInStep.yield _) = Except.ok (ForInStep.yield _)
        congr 2; apply Array.toList_inj.mp
        simp only [Array.toList_push, List.range_succ, List.map_append,
          List.map_singleton, dstOf, hget]
        cases pairing <;> rfl)
  have hshift_at : ∀ mIdx < fc,
      ∃ i j, ((layoutOf hosts).map Prod.snd)[i]? = some (allHostsOf hosts)[mIdx]! ∧
        ((layoutOf hosts).map Prod.snd)[j]? = some (dstOf (allHostsOf hosts)[mIdx]!) ∧
        Shift (policy pairing) s w i j := by
    intro mIdx hm
    obtain ⟨sw, ord, hsw, hord, hsrc, hget⟩ := hcoord mIdx hm
    have hi_div : (sw * w + ord) / w = sw := by
      rw [Nat.mul_comm, Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt hord, Nat.add_zero]
    have hi_mod : (sw * w + ord) % w = ord := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hord]
    cases pairing with
    | random => exact absurd rfl hpol
    | switchOffsetHalf =>
      let sw' := (sw + s / 2) % s
      have hsw' : sw' < s := Nat.mod_lt _ hrect.rows
      refine ⟨sw * w + ord, sw' * w + ord, ?_, ?_, ?_⟩
      · rw [hsrc]; exact hlayout_at sw hsw ord hord
      · simp only [dstOf, hget]; exact hlayout_at sw' hsw' ord hord
      · simp only [policy, Shift]
        rw [hi_div, hi_mod, Nat.mul_comm sw', Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt hord,
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hord]
        exact ⟨rfl, rfl⟩
    | sameSwitchNext =>
      let ord' := (ord + 1) % w
      have hord' : ord' < w := Nat.mod_lt _ hrect.cols
      refine ⟨sw * w + ord, sw * w + ord', ?_, ?_, ?_⟩
      · rw [hsrc]; exact hlayout_at sw hsw ord hord
      · simp only [dstOf, hget]; exact hlayout_at sw hsw ord' hord'
      · simp only [policy, Shift]
        rw [hi_div, hi_mod, Nat.mul_comm sw, Nat.mul_add_div hrect.cols, Nat.div_eq_of_lt hord',
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hord']
        exact ⟨rfl, rfl⟩
  have hfst : derived.map Prod.fst = (allHostsOf hosts).toList.take fc := by
    apply List.ext_getElem
    · simp [derived, hall_sz, hfc]
    · intro i hi1 hi2
      simp only [derived, List.getElem_map, List.getElem_range, List.getElem_take]
      have hi' : i < (allHostsOf hosts).size := by simp [derived] at hi1; omega
      rw [getElem!_pos (allHostsOf hosts) i hi']
      rfl
  have hpol' : policy pairing ≠ .random := by cases pairing <;> simp [policy] at hpol ⊢
  have hrule' : (policy pairing = .switchOffsetHalf → s % 2 = 0) ∧
      (policy pairing = .sameSwitchNext → 2 ≤ w) := by
    cases pairing <;> simp [policy] at hpol hrule ⊢
    · exact hrule
    · exact hrule
  have hentries_snd : (entriesOf hosts).map Prod.snd = hosts.map (·.hostId) := by
    simp [entriesOf, List.map_map, Function.comp_def]
  have hlayout_snd_perm : ((layoutOf hosts).map Prod.snd).Perm ((entriesOf hosts).map Prod.snd) :=
    hrank.1.map Prod.snd
  refine ⟨derived.toArray, hrun, ?_⟩
  rw [List.toList_toArray]
  refine ⟨⟨by simp [derived], ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨mIdx, hm, rfl⟩ := hp
    obtain ⟨i, j, hi, hj, hsh⟩ := hshift_at mIdx (List.mem_range.mp hm)
    have hmi := hlayout_snd_perm.mem_iff.mp (List.mem_of_getElem? hi)
    have hmj := hlayout_snd_perm.mem_iff.mp (List.mem_of_getElem? hj)
    have hne_ij := shift_moves_pure hrect hpol' hrule' hsh
    have hne_val : (allHostsOf hosts)[mIdx]! ≠ dstOf (allHostsOf hosts)[mIdx]! := by
      intro heq
      obtain ⟨_, hi_v⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨_, hj_v⟩ := List.getElem?_eq_some_iff.mp hj
      exact hne_ij (hlayout_nd.getElem_inj.mp (hi_v.trans (heq.trans hj_v.symm)))
    exact ⟨hmi, hmj, hne_val⟩
  · rw [hfst]
    exact (hall_lt.imp Nat.ne_of_lt).sublist (List.take_sublist _ _)
  · rw [List.nodup_iff_injective_getElem]
    intro a b heq
    have ha' : a.val < fc := by simpa [derived] using a.isLt
    have hb' : b.val < fc := by simpa [derived] using b.isLt
    simp only [derived, List.getElem_map, List.getElem_range] at heq
    obtain ⟨ia, ja, hia, hja, hsa⟩ := hshift_at a.val ha'
    obtain ⟨ib, jb, hib, hjb, hsb⟩ := hshift_at b.val hb'
    obtain ⟨_, hja_v⟩ := List.getElem?_eq_some_iff.mp hja
    obtain ⟨_, hjb_v⟩ := List.getElem?_eq_some_iff.mp hjb
    have hjeq : ja = jb := hlayout_nd.getElem_inj.mp (hja_v.trans (heq.trans hjb_v.symm))
    subst hjeq
    obtain ⟨hia_lt, hia_v⟩ := List.getElem?_eq_some_iff.mp hia
    obtain ⟨hib_lt, hib_v⟩ := List.getElem?_eq_some_iff.mp hib
    have hieq := shift_injective_pure hrect hpol' (by simpa using hia_lt) (by simpa using hib_lt) hsa hsb
    subst hieq
    have hsrc_eq : (allHostsOf hosts)[a.val]! = (allHostsOf hosts)[b.val]! := hia_v.symm.trans hib_v
    have ha_sz : a.val < (allHostsOf hosts).size := by omega
    have hb_sz : b.val < (allHostsOf hosts).size := by omega
    rw [getElem!_pos (allHostsOf hosts) a.val ha_sz, getElem!_pos (allHostsOf hosts) b.val hb_sz] at hsrc_eq
    have hnd_all : (allHostsOf hosts).toList.Nodup := hall_lt.imp Nat.ne_of_lt
    exact Fin.ext (hnd_all.getElem_inj.mp hsrc_eq)
  · exact ⟨(allHostsOf hosts).toList, hentries_snd ▸ hall_perm, hall_lt, hfst⟩
  · refine ⟨layoutOf hosts, s, w, hrank, hrect, href, fun p hp => ?_⟩
    rw [List.mem_map] at hp
    obtain ⟨mIdx, hm, rfl⟩ := hp
    exact hshift_at mIdx (List.mem_range.mp hm)

private theorem structural_unique {hosts : List HostDecl} (hnd : (hosts.map (·.hostId)).Nodup)
    {pairing : Pairing} (hpol : pairing ≠ .random) {fc : Nat} {ps1 ps2 : List Pair}
    (h1 : Structural (entriesOf hosts) (policy pairing) fc ps1)
    (h2 : Structural (entriesOf hosts) (policy pairing) fc ps2) : ps1 = ps2 := by
  have hrank := layoutOf_ranked hosts hnd
  have hall_perm := allHostsOf_perm hosts
  have hall_lt := allHostsOf_sorted hosts hnd
  have hlayout_nd : ((layoutOf hosts).map Prod.snd).Nodup :=
    hnd.perm (show ((layoutOf hosts).map Prod.snd).Perm (hosts.map (·.hostId)) by
      simpa [entriesOf, List.map_map, Function.comp_def] using hrank.1.map Prod.snd).symm
  obtain ⟨ids1, hp1, hlt1, ht1⟩ := h1.ordered
  obtain ⟨ids2, hp2, hlt2, ht2⟩ := h2.ordered
  have hids : ids1 = ids2 :=
    (hp1.trans hp2.symm).eq_of_pairwise (fun _ _ _ _ a b => by omega) hlt1 hlt2
  obtain ⟨l1, s1, w1, hr1, hre1, _, hpat1⟩ := h1.pattern
  obtain ⟨l2, s2, w2, hr2, hre2, _, hpat2⟩ := h2.pattern
  have hl1 : l1 = layoutOf hosts := ranked_unique hr1 hrank
  have hl2 : l2 = layoutOf hosts := ranked_unique hr2 hrank
  subst hl1 hl2
  obtain ⟨rfl, rfl⟩ := rect_unique hre1 hre2
  apply List.ext_getElem
  · exact h1.count.trans h2.count.symm
  · intro idx hi1 hi2
    have hfst : ps1[idx].1 = ps2[idx].1 := by
      have e1 := congrArg (fun xs => xs[idx]?) ht1
      have e2 := congrArg (fun xs => xs[idx]?) ht2
      rw [hids] at e1
      rw [List.getElem?_map, List.getElem?_eq_getElem hi1, Option.map_some] at e1
      rw [List.getElem?_map, List.getElem?_eq_getElem hi2, Option.map_some] at e2
      exact Option.some.inj (e1.trans e2.symm)
    obtain ⟨i1, j1, hi1', hj1', hs1⟩ := hpat1 _ (List.getElem_mem hi1)
    obtain ⟨i2, j2, hi2', hj2', hs2⟩ := hpat2 _ (List.getElem_mem hi2)
    obtain ⟨_, hv1⟩ := List.getElem?_eq_some_iff.mp hi1'
    obtain ⟨_, hv2⟩ := List.getElem?_eq_some_iff.mp hi2'
    have hieq : i1 = i2 := hlayout_nd.getElem_inj.mp (hv1.trans (hfst.trans hv2.symm))
    subst hieq
    have hjeq := structural_partner_unique (by cases pairing <;> simp [policy] at hpol ⊢) hs1 hs2
    subst hjeq
    obtain ⟨_, hjs1⟩ := List.getElem?_eq_some_iff.mp hj1'
    obtain ⟨_, hjs2⟩ := List.getElem?_eq_some_iff.mp hj2'
    exact Prod.ext hfst (hjs1.symm.trans hjs2)

/-- On nonempty unique host attachments, `structuralFlowPairs` accepts if and only if
`GridSpec.Structural` holds (for either structural pairing policy). -/
theorem structural_iff (hosts : List HostDecl) (hne : hosts ≠ [])
    (hnd : (hosts.map (·.hostId)).Nodup) (pairing : Pairing) (hpol : pairing ≠ .random)
    (fc : Nat) (pairs : Array (Nat × Nat)) :
    structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc = .ok pairs ↔
      Structural (entriesOf hosts) (policy pairing) fc pairs.toList := by
  have hrank := layoutOf_ranked hosts hnd
  by_cases hrectB : (gridOf hosts).all (·.size == (gridOf hosts)[0]!.size) = true
  · obtain ⟨s, w, hrect⟩ := (gridOf_rect_iff hosts hne hnd).mp hrectB
    by_cases href : GridSpec.refusal (policy pairing) fc s w = none
    · obtain ⟨ps, hrun, hst⟩ := structural_ok_of_rect hosts hne hnd pairing hpol fc s w hrectB hrect href
      rw [hrun]
      constructor
      · intro hok; injection hok with heq; exact heq ▸ hst
      · intro hst2
        have hlist := structural_unique hnd hpol hst hst2
        exact congrArg Except.ok (Array.toList_inj.mp hlist)
    · have hsw_pos : 0 < (switchIdsOf hosts).size := by
        cases hosts with
        | nil => exact absurd rfl hne
        | cons h _ => exact List.length_pos_of_mem ((switchIdsOf_mem _ _).mpr ⟨h, by simp, rfl⟩)
      have hg_pos : 0 < (gridOf hosts).size := by simpa [gridOf] using hsw_pos
      have h0_pos : 0 < (gridOf hosts)[0]!.size := by
        rw [getElem!_pos (gridOf hosts) 0 hg_pos]; exact gridOf_row_nonempty hosts hg_pos
      have hall := Array.all_eq_true.mp hrectB
      have hunif0 : ∀ sw ∈ (switchIdsOf hosts).toList,
          ((((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h)).length =
            (gridOf hosts)[0]!.size := fun sw hmem => by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
        simpa [gridOf, beq_iff_eq] using hall idx (by simpa [gridOf] using hidx)
      have hlen0 := flatMap_length_uniform (switchIdsOf hosts).toList
        (fun sw => (((bySwitchOf hosts).getD sw #[]).toList.mergeSort (· ≤ ·)).map fun h => (sw, h))
        (gridOf hosts)[0]!.size hunif0
      have hrect0 : Rectangle (layoutOf hosts) (gridOf hosts).size (gridOf hosts)[0]!.size := by
        refine ⟨hg_pos, h0_pos, by simpa [layoutOf, gridOf] using hlen0, fun i j hi hj => ?_⟩
        have hgi := flatMap_getElem_uniform (switchIdsOf hosts).toList _ (gridOf hosts)[0]!.size h0_pos hunif0 i (by simpa [layoutOf, hlen0] using hi)
        have hgj := flatMap_getElem_uniform (switchIdsOf hosts).toList _ (gridOf hosts)[0]!.size h0_pos hunif0 j (by simpa [layoutOf, hlen0] using hj)
        have h1 : (layoutOf hosts)[i].1 = (switchIdsOf hosts).toList[i / (gridOf hosts)[0]!.size]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa [layoutOf, hlen0] using hi)) := by
          have := congrArg Prod.fst hgi; simpa [layoutOf] using this
        have h2 : (layoutOf hosts)[j].1 = (switchIdsOf hosts).toList[j / (gridOf hosts)[0]!.size]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa [layoutOf, hlen0] using hj)) := by
          have := congrArg Prod.fst hgj; simpa [layoutOf] using this
        have hnd_sw : (switchIdsOf hosts).toList.Nodup := (switchIdsOf_sorted hosts).imp Nat.ne_of_lt
        rw [h1, h2]; exact hnd_sw.getElem_inj
      obtain ⟨hs, hw⟩ := rect_unique hrect0 hrect
      have herr : (structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc).isOk = false := by
        unfold structuralFlowPairs
        simp only [hw, hs, bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw]
        by_cases hfc : fc ≤ s * w
        · simp only [hfc, ↓reduceIte]
          cases pairing with
          | random => exact absurd rfl hpol
          | switchOffsetHalf =>
            have hodd : s % 2 ≠ 0 := by
              have h1 : s % 2 = 1 := by
                simp [policy, GridSpec.refusal, show ¬ fc > s * w by omega] at href; exact href
              omega
            have hcond : (Pairing.switchOffsetHalf == Pairing.switchOffsetHalf && s % 2 != 0) = true := by
              simp [bne, hodd]
            rw [ite_eq_left hcond]; split <;> rfl
          | sameSwitchNext =>
            have hlt2 : w < 2 := by
              simp [policy, GridSpec.refusal, show ¬ fc > s * w by omega] at href
              exact Nat.lt_of_not_le fun h => by simp [show ¬ w < 2 by omega] at href
            split
            · simp [hlt2, Except.isOk, Except.toBool]
            · rfl
        · rw [ite_eq_right hfc]; split <;> rfl
      constructor
      · intro hok; rw [hok] at herr; cases herr
      · intro hst
        obtain ⟨l', s', w', hr', hre', href', _⟩ := hst.pattern
        have hl := ranked_unique hr' hrank; subst hl
        obtain ⟨rfl, rfl⟩ := rect_unique hre' hrect
        exact absurd href' href
  · have herr : (structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc).isOk = false := by
      unfold structuralFlowPairs
      simp [hrectB, Except.isOk, Except.toBool, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw]
    constructor
    · intro hok; rw [hok] at herr; cases herr
    · intro hst
      obtain ⟨l', s', w', hr', hre', _, _⟩ := hst.pattern
      have hl := ranked_unique hr' hrank; subst hl
      exact absurd ((gridOf_rect_iff hosts hne hnd).mpr ⟨s', w', hre'⟩) hrectB

/-- Refusal domain: on nonempty unique host attachments, `structuralFlowPairs` rejects if and
only if `GridSpec.Refused` holds. -/
theorem structural_refused_iff (hosts : List HostDecl) (hne : hosts ≠ [])
    (hnd : (hosts.map (·.hostId)).Nodup) (pairing : Pairing) (hpol : pairing ≠ .random)
    (fc : Nat) :
    (structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc).isOk = false ↔
      ∃ why, Refused (entriesOf hosts) (policy pairing) fc why := by
  have hrank := layoutOf_ranked hosts hnd
  have hne_l : layoutOf hosts ≠ [] := by
    intro hem
    have h0 : hosts.length = 0 := by
      have := hrank.1.length_eq; simp [hem, entriesOf] at this; exact this.symm
    exact hne (List.length_eq_zero_iff.mp h0)
  by_cases hrectB : (gridOf hosts).all (·.size == (gridOf hosts)[0]!.size) = true
  · obtain ⟨s, w, hrect⟩ := (gridOf_rect_iff hosts hne hnd).mp hrectB
    constructor
    · intro hfail
      cases href : GridSpec.refusal (policy pairing) fc s w with
      | some why => exact ⟨why, Or.inr ⟨layoutOf hosts, hrank, hne_l, Or.inr ⟨s, w, hrect, href⟩⟩⟩
      | none =>
        obtain ⟨ps, hrun, _⟩ := structural_ok_of_rect hosts hne hnd pairing hpol fc s w hrectB hrect href
        rw [hrun] at hfail; cases hfail
    · rintro ⟨why, href⟩
      rcases href with ⟨hem, _⟩ | ⟨l', hr', _, hbad⟩
      · exact absurd (by simpa [entriesOf] using hem) hne
      · have hl := ranked_unique hr' hrank; subst hl
        rcases hbad with ⟨_, hno⟩ | ⟨s', w', hre', hsome⟩
        · exact absurd ⟨s, w, hrect⟩ hno
        · obtain ⟨rfl, rfl⟩ := rect_unique hre' hrect
          cases hres : structuralFlowPairs (allHostsOf hosts) (gridOf hosts) pairing fc with
          | error _ => rfl
          | ok ps =>
            have hst := (structural_iff hosts hne hnd pairing hpol fc ps).mp hres
            obtain ⟨l2, s2, w2, hr2, hre2, hnone, _⟩ := hst.pattern
            have hl2 := ranked_unique hr2 hrank; subst hl2
            obtain ⟨rfl, rfl⟩ := rect_unique hre2 hrect
            rw [hnone] at hsome; cases hsome
  · constructor
    · intro _
      exact ⟨.ragged, Or.inr ⟨layoutOf hosts, hrank, hne_l, Or.inl ⟨rfl, fun h =>
        hrectB ((gridOf_rect_iff hosts hne hnd).mpr h)⟩⟩⟩
    · intro _
      unfold structuralFlowPairs
      simp [hrectB, Except.isOk, Except.toBool, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw]

/-! ## Whole flow-set checker bridge (`checkFlowSets` ↔ `FlowSpec.Stream`) -/

/-- LeanGuard's concrete `FlowSpec.Calls` instance (`Xoshiro256` shuffle and Floyd pair draw). -/
def guardCalls : Calls Xoshiro256 := ⟨guardShuffleRel, guardDraw⟩

/-- The `FlowSpec.Population` that `checkFlowSets` derives from a manifest's hosts. -/
def manifestPopulation (m : Manifest) : Population :=
  ⟨entriesOf m.hosts, (allHostsOf m.hosts).toList, (gridOf m.hosts).any (·.size > 1)⟩

/-- Section tag checked by `checkFlowSets`: explicit (0) ≤ set_member (1) ≤ stage/non_routed (2). -/
def sectionOf (f : FlowDecl) : Nat :=
  match f.key with
  | .explicit .. => 0
  | .setMember .. => 1
  | .collectiveStage .. | .nonRouted => 2

/-- A `FlowDecl` in the manifest represents a `FlowSpec.Row.member` emitted by `Stream`. -/
def RepresentsFlowDecl (f : FlowDecl) : FlowSpec.Row → Prop
  | .explicit _ _ => False
  | .member k dup ord (src, dst) =>
    f.key = .setMember k.count k.priority k.pairing dup ord ∧
    f.traffic = some k.traffic ∧ f.srcHost = src ∧ f.dstHost = dst

/-- Replay `n` empty random sets from `rng` through `sampleCanonicalFlowPairs ... 0`. -/
def replayEmptyRandom (allHosts : Array Nat) (distinct : Bool) :
    Nat → Xoshiro256 → Except String Xoshiro256
  | 0, rng => .ok rng
  | k + 1, rng => do
    let (_, rng') ← sampleCanonicalFlowPairs allHosts distinct rng 0
    replayEmptyRandom allHosts distinct k rng'

private theorem emptyRandom_forIn_eq (allHosts : Array Nat) (distinct : Bool)
    (start k : Nat) (rng : Xoshiro256) :
    (forIn (List.range' start k) rng fun _ r => do
      let (_, r') ← sampleCanonicalFlowPairs allHosts distinct r 0
      pure (ForInStep.yield r')) = replayEmptyRandom allHosts distinct k rng := by
  induction k generalizing start rng with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons, replayEmptyRandom]
    cases hs : sampleCanonicalFlowPairs allHosts distinct rng 0 with
    | error e => rfl
    | ok res =>
      simp only [bind, Except.bind, pure, Except.pure]
      exact ih (start + 1) res.2

private theorem endpoints_iff (m : Manifest) (h2 : 2 ≤ m.hosts.length)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup)
    (k : SetKey) (rng : Xoshiro256)
    (pairs : Array (Nat × Nat)) (rng' : Xoshiro256) :
    (match k.pairing with
      | .random => sampleCanonicalFlowPairs (allHostsOf m.hosts)
          ((gridOf m.hosts).any (·.size > 1)) rng k.count
      | .switchOffsetHalf | .sameSwitchNext =>
        (do pure (← structuralFlowPairs (allHostsOf m.hosts) (gridOf m.hosts) k.pairing k.count, rng))) =
      .ok (pairs, rng') ↔
    FlowSpec.Endpoints guardCalls (manifestPopulation m) k rng pairs.toList rng' := by
  have hne : m.hosts ≠ [] := by intro h; rw [h] at h2; simp at h2
  have hsz : (allHostsOf m.hosts).size = m.hosts.length := by
    have h1 := (allHostsOf_perm m.hosts).length_eq
    rw [Array.size_eq_length_toList, h1, List.length_map]
  have hnd_all : (allHostsOf m.hosts).toList.Nodup :=
    (allHostsOf_sorted m.hosts hnd).imp Nat.ne_of_lt
  cases hp : k.pairing with
  | random =>
    cases hdist : (gridOf m.hosts).any (·.size > 1) with
    | true =>
      rw [sample_distinct_iff _ _ _ hnd_all (hsz ▸ hfit)]
      constructor
      · rintro ⟨_, order, hshuf, hd⟩
        exact .shuffled hp hdist hshuf hd
      · intro he
        cases he
        case shuffled ord _ _ hd hshuf =>
          have hc : k.count ≤ (allHostsOf m.hosts).size := by
            have h1 : k.count = (stride ord k.count).length := by
              rw [← hd.pattern, hd.count]
            have h2' : (stride ord k.count).length ≤ ord.length := by
              rw [stride, List.length_take, List.length_zip]
              exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
            have h3 : ord.length = (allHostsOf m.hosts).size := by
              simpa [manifestPopulation] using hd.shuffled.length_eq
            omega
          exact ⟨by simp [EndpointSpec.refusal, show ¬ (allHostsOf m.hosts).size < 2 by omega,
            show ¬ k.count > (allHostsOf m.hosts).size by omega], ord, hshuf, hd⟩
        case independent hbad _ _ =>
          simp only [manifestPopulation, hdist] at hbad; cases hbad
        case structural hbad _ => exact absurd hp hbad
    | false =>
      rw [sample_independent_iff _ _ _ hnd_all (hsz ▸ hfit)]
      constructor
      · rintro ⟨_, hs, hb⟩
        exact .independent hp hdist hs hb
      · intro he
        cases he with
        | shuffled _ hbad _ _ =>
          simp only [manifestPopulation, hdist] at hbad; cases hbad
        | independent _ _ hs hb =>
          exact ⟨by simp [EndpointSpec.refusal, show ¬ (allHostsOf m.hosts).size < 2 by omega], hs, hb⟩
        | structural hbad _ => exact absurd hp hbad
  | switchOffsetHalf =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨ps, hps, rfl, rfl⟩
      exact .structural (by simp [hp]) (by
        simpa [hp, manifestPopulation] using
          (structural_iff m.hosts hne hnd .switchOffsetHalf (by decide) k.count ps).mp hps)
    · intro he
      cases he with
      | shuffled hbad _ _ _ => rw [hp] at hbad; cases hbad
      | independent hbad _ _ _ => rw [hp] at hbad; cases hbad
      | structural _ hst =>
        refine ⟨pairs, (structural_iff m.hosts hne hnd .switchOffsetHalf
          (by decide) k.count pairs).mpr ?_, rfl, rfl⟩
        simpa [hp, manifestPopulation] using hst
  | sameSwitchNext =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨ps, hps, rfl, rfl⟩
      exact .structural (by simp [hp]) (by
        simpa [hp, manifestPopulation] using
          (structural_iff m.hosts hne hnd .sameSwitchNext (by decide) k.count ps).mp hps)
    · intro he
      cases he with
      | shuffled hbad _ _ _ => rw [hp] at hbad; cases hbad
      | independent hbad _ _ _ => rw [hp] at hbad; cases hbad
      | structural _ hst =>
        refine ⟨pairs, (structural_iff m.hosts hne hnd .sameSwitchNext
          (by decide) k.count pairs).mpr ?_, rfl, rfl⟩
        simpa [hp, manifestPopulation] using hst

/-! ### Run-by-run bridge for `checkFlowSetRuns` and `checkFlowSets` -/

private theorem forIn_yield_append {α : Type} (xs ys : List α) (g : α → Except String Unit) :
    (forIn (xs ++ ys) () (fun i _ => do g i; pure (ForInStep.yield ())) = .ok ()) ↔
      (forIn xs () (fun i _ => do g i; pure (ForInStep.yield ())) = .ok () ∧
       forIn ys () (fun i _ => do g i; pure (ForInStep.yield ())) = .ok ()) := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.cons_append, List.forIn_cons, List.forIn_cons]
    cases hgx : g x with
    | error e => simp [bind, Except.bind]
    | ok u => cases u; simpa [bind, Except.bind, pure, Except.pure] using ih

private theorem forall₂_getElem_iff {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys ↔
      xs.length = ys.length ∧ ∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.forall₂_cons, List.length_cons, Nat.succ.injEq, ih]
      constructor
      · rintro ⟨hxy, hlen, hall⟩
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hxy
        | succ i => exact hall i (by omega) (by omega)
      · rintro ⟨hlen, hall⟩
        exact ⟨hall 0 (by omega) (by omega), hlen, fun i h1 h2 => hall (i + 1) (by omega) (by omega)⟩

private theorem check_members_loop_iff (setFlows : Array FlowDecl) (idx fc dup : Nat)
    (k : SetKey) (pairs : Array (Nat × Nat))
    (hidx : idx + fc ≤ setFlows.size) (hpairs : pairs.size = fc) (hk : k.count = fc) :
    (forIn [0:fc] () fun mIdx _ => do
      let some fm := setFlows[idx + mIdx]? | throw "set_member index out of bounds"
      let .setMember fc' prio' pairing' dupOrd' memOrd' := fm.key
        | throw s!"manifest line {fm.line}: expected set_member"
      LeanGuard.Shared.require fm.line (fc' == fc && prio' == k.priority && pairing' == k.pairing &&
        dupOrd' == dup && memOrd' == mIdx && fm.traffic == some k.traffic)
        s!"manifest flow {fm.flowId}: set_member metadata mismatch at member {mIdx}"
      let (expSrc, expDst) := pairs[mIdx]!
      LeanGuard.Shared.require fm.line (fm.srcHost == expSrc && fm.dstHost == expDst)
        s!"manifest flow {fm.flowId}: set_member endpoints ({fm.srcHost} -> {fm.dstHost}) disagree with derived ({expSrc} -> {expDst})"
      pure (ForInStep.yield ())) = .ok () ↔
    List.Forall₂ RepresentsFlowDecl
      ((setFlows.toList.drop idx).take fc) (memberRows k dup pairs.toList) := by
  let g (mIdx : Nat) : Except String Unit := do
    let some fm := setFlows[idx + mIdx]? | throw "set_member index out of bounds"
    let .setMember fc' prio' pairing' dupOrd' memOrd' := fm.key
      | throw s!"manifest line {fm.line}: expected set_member"
    LeanGuard.Shared.require fm.line (fc' == fc && prio' == k.priority && pairing' == k.pairing &&
      dupOrd' == dup && memOrd' == mIdx && fm.traffic == some k.traffic)
      s!"manifest flow {fm.flowId}: set_member metadata mismatch at member {mIdx}"
    let (expSrc, expDst) := pairs[mIdx]!
    LeanGuard.Shared.require fm.line (fm.srcHost == expSrc && fm.dstHost == expDst)
      s!"manifest flow {fm.flowId}: set_member endpoints ({fm.srcHost} -> {fm.dstHost}) disagree with derived ({expSrc} -> {expDst})"
  have hg_iff : ∀ mIdx (hm : mIdx < fc),
      g mIdx = .ok () ↔
        RepresentsFlowDecl (setFlows[idx + mIdx]'(by omega))
          (.member k dup mIdx (pairs[mIdx]'(by omega))) := by
    intro mIdx hm
    let fm := setFlows[idx + mIdx]'(by omega)
    have hfm : setFlows[idx + mIdx]? = some fm :=
      Array.getElem?_eq_getElem (by omega)
    have hp : pairs[mIdx]! = pairs[mIdx]'(by omega) := getElem!_pos pairs mIdx (by omega)
    change (do
      let some fm := setFlows[idx + mIdx]? | throw "set_member index out of bounds"
      let .setMember fc' prio' pairing' dupOrd' memOrd' := fm.key
        | throw s!"manifest line {fm.line}: expected set_member"
      LeanGuard.Shared.require fm.line (fc' == fc && prio' == k.priority && pairing' == k.pairing &&
        dupOrd' == dup && memOrd' == mIdx && fm.traffic == some k.traffic)
        s!"manifest flow {fm.flowId}: set_member metadata mismatch at member {mIdx}"
      let (expSrc, expDst) := pairs[mIdx]!
      LeanGuard.Shared.require fm.line (fm.srcHost == expSrc && fm.dstHost == expDst)
        s!"manifest flow {fm.flowId}: set_member endpoints ({fm.srcHost} -> {fm.dstHost}) disagree with derived ({expSrc} -> {expDst})") =
      .ok () ↔ RepresentsFlowDecl fm (.member k dup mIdx (pairs[mIdx]'(by omega)))
    rw [hfm]
    dsimp only [RepresentsFlowDecl]
    cases hkey : fm.key with
    | setMember fc' prio' pairing' dupOrd' memOrd' =>
      dsimp only
      simp only [bind_unit_ok_iff, require_ok_iff, Bool.and_eq_true, beq_iff_eq, hp, hk]
      constructor
      · rintro ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, htr⟩, hsrc, hdst⟩
        exact ⟨rfl, htr, hsrc, hdst⟩
      · rintro ⟨heq, htr, hsrc, hdst⟩
        injection heq with h1 h2 h3 h4 h5
        exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, htr⟩, hsrc, hdst⟩
    | explicit _ _ => simp [throw, throwThe, MonadExceptOf.throw]
    | collectiveStage _ _ _ => simp [throw, throwThe, MonadExceptOf.throw]
    | nonRouted => simp [throw, throwThe, MonadExceptOf.throw]
  have hforIn : ∀ n (hn : n ≤ fc),
      (forIn (List.range' 0 n) () (fun mIdx _ => do g mIdx; pure (ForInStep.yield ())) = .ok ()) ↔
      ∀ mIdx (hm : mIdx < n), RepresentsFlowDecl (setFlows[idx + mIdx]'(by omega))
        (.member k dup mIdx (pairs[mIdx]'(by omega))) := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range'_zero, List.forIn_nil, pure, Except.pure, true_iff]
      intro _ h; omega
    | succ n ih =>
      have hcat : List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by
        simpa using range'_concat_aux 0 n
      rw [hcat, forIn_yield_append, ih (by omega)]
      have hlast : (forIn [n] () (fun mIdx _ => do g mIdx; pure (ForInStep.yield ())) = .ok ()) ↔
          RepresentsFlowDecl (setFlows[idx + n]'(by omega))
            (.member k dup n (pairs[n]'(by omega))) := by
        rw [List.forIn_cons, ← hg_iff n (by omega)]
        cases g n with
        | error e => simp [bind, Except.bind]
        | ok u => cases u; simp [bind, Except.bind, pure, Except.pure]
      rw [hlast]
      constructor
      · rintro ⟨hprev, hcur⟩ mIdx hm
        by_cases heq : mIdx = n
        · subst heq; exact hcur
        · exact hprev mIdx (by omega)
      · intro hall
        exact ⟨fun mIdx hm => hall mIdx (by omega), hall n (by omega)⟩
  have heq_forIn : (forIn [0:fc] () fun mIdx _ => (do g mIdx; pure (ForInStep.yield ()))) =
      forIn (List.range' 0 fc) () fun mIdx _ => (do g mIdx; pure (ForInStep.yield ())) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']; simp [Std.Legacy.Range.size]
  have hbody : (forIn [0:fc] () fun mIdx _ => do
      let some fm := setFlows[idx + mIdx]? | throw "set_member index out of bounds"
      let .setMember fc' prio' pairing' dupOrd' memOrd' := fm.key
        | throw s!"manifest line {fm.line}: expected set_member"
      LeanGuard.Shared.require fm.line (fc' == fc && prio' == k.priority && pairing' == k.pairing &&
        dupOrd' == dup && memOrd' == mIdx && fm.traffic == some k.traffic)
        s!"manifest flow {fm.flowId}: set_member metadata mismatch at member {mIdx}"
      let (expSrc, expDst) := pairs[mIdx]!
      LeanGuard.Shared.require fm.line (fm.srcHost == expSrc && fm.dstHost == expDst)
        s!"manifest flow {fm.flowId}: set_member endpoints ({fm.srcHost} -> {fm.dstHost}) disagree with derived ({expSrc} -> {expDst})"
      pure (ForInStep.yield ())) =
      forIn [0:fc] () fun mIdx _ => (do g mIdx; pure (ForInStep.yield ())) := by
    congr 1
    funext mIdx u
    dsimp only [g]
    cases setFlows[idx + mIdx]? with
    | none => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some fm =>
      dsimp only
      cases fm.key with
      | setMember _ _ _ _ _ =>
        dsimp only
        cases LeanGuard.Shared.require fm.line _ _ <;>
          simp [bind, Except.bind, pure, Except.pure]
      | explicit _ _ => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | collectiveStage _ _ _ => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | nonRouted => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  rw [hbody, heq_forIn, hforIn fc (Nat.le_refl _), forall₂_getElem_iff]
  have hl1 : ((setFlows.toList.drop idx).take fc).length = fc := by
    rw [List.length_take, List.length_drop, Array.length_toList]; omega
  have hl2 : (memberRows k dup pairs.toList).length = fc := by
    rw [memberRows, List.length_mapIdx, Array.length_toList, hpairs]
  constructor
  · intro hall
    refine ⟨hl1.trans hl2.symm, fun i hi1 hi2 => ?_⟩
    have hi : i < fc := hl1 ▸ hi1
    have h1 : ((setFlows.toList.drop idx).take fc)[i]'hi1 = setFlows[idx + i]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    have h2 : (memberRows k dup pairs.toList)[i]'hi2 = .member k dup i (pairs[i]'(by omega)) := by
      simp [memberRows]
    rw [h1, h2]
    exact hall i hi
  · rintro ⟨_, hall⟩ i hi
    have hi1 : i < ((setFlows.toList.drop idx).take fc).length := hl1.symm ▸ hi
    have hi2 : i < (memberRows k dup pairs.toList).length := hl2.symm ▸ hi
    have h := hall i hi1 hi2
    have h1 : ((setFlows.toList.drop idx).take fc)[i]'hi1 = setFlows[idx + i]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    have h2 : (memberRows k dup pairs.toList)[i]'hi2 = .member k dup i (pairs[i]'(by omega)) := by
      simp [memberRows]
    rwa [h1, h2] at h

private theorem numbered_perm {α : Type} [DecidableEq α] {h1 h2 : List α}
    (hp : h1.Perm h2) (ks : List α) : numbered h1 ks = numbered h2 ks := by
  induction ks generalizing h1 h2 with
  | nil => rfl
  | cons k ks ih =>
    simp only [numbered, hp.count_eq, ih (hp.cons k)]

/-- Invariant tying `checkFlowSetRuns`'s `(prevKey, prevDup)` cursor to a sorted history of
previously checked `SetKey`s. -/
private def PrevState (history : List SetKey) (prevKey : Option (List Nat)) (prevDup : Nat) : Prop :=
  history.Pairwise (fun a b => a.words ≤ b.words) ∧
  match history.getLast? with
  | none => prevKey = none
  | some last => prevKey = some last.words ∧ prevDup + 1 = history.count last

private theorem pairwise_append_of_le_last {xs ys : List SetKey}
    (hxs : xs.Pairwise (fun a b => a.words ≤ b.words))
    (hys : ys.Pairwise (fun a b => a.words ≤ b.words))
    (hlink : ∀ last, xs.getLast? = some last → ∀ y ∈ ys, last.words ≤ y.words) :
    (xs ++ ys).Pairwise (fun a b => a.words ≤ b.words) := by
  rw [List.pairwise_append]
  refine ⟨hxs, hys, fun a ha b hb => ?_⟩
  cases hne : xs with
  | nil => rw [hne] at ha; cases ha
  | cons x xs' =>
    have hne' : xs ≠ [] := by rw [hne]; exact List.cons_ne_nil _ _
    have hlast : xs.getLast? = some (xs.getLast hne') := List.getLast?_eq_some_getLast hne'
    have hale : a.words ≤ (xs.getLast hne').words := by
      have hsplit : xs = xs.dropLast ++ [xs.getLast hne'] := (List.dropLast_append_getLast hne').symm
      have hpw := hsplit ▸ hxs
      rw [List.pairwise_append] at hpw
      rw [hsplit, List.mem_append, List.mem_singleton] at ha
      rcases ha with had | rfl
      · exact hpw.2.2 a had _ (List.mem_singleton.mpr rfl)
      · exact list_nat_lt_irrefl _
    exact list_nat_le_trans hale (hlink _ hlast b hb)

private theorem count_zero_of_lt_last {xs : List SetKey} {last k : SetKey}
    (hxs : xs.Pairwise (fun a b => a.words ≤ b.words))
    (hlast : xs.getLast? = some last) (hlt : last.words < k.words) :
    xs.count k = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  have hne : xs ≠ [] := by intro h; rw [h] at hlast; cases hlast
  have heq : last = xs.getLast hne := Option.some.inj (hlast.symm.trans (List.getLast?_eq_some_getLast hne))
  subst heq
  have hsplit : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hpw := hsplit ▸ hxs
  rw [List.pairwise_append] at hpw
  rw [hsplit, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hd | rfl
  · exact list_nat_lt_irrefl _ (list_nat_lt_trans
      ((list_nat_lt_iff_le_ne _ _).mpr ⟨hpw.2.2 _ hd _ (by simp), fun heq => by
        rw [heq] at hlt; exact list_nat_lt_irrefl _ hlt⟩) hlt)
  · exact list_nat_lt_irrefl _ hlt

private theorem memberRows_length (k : SetKey) (dup : Nat) (pairs : List Pair) :
    (memberRows k dup pairs).length = pairs.length := by
  simp [memberRows]

private theorem ite_bind_ok_iff {α : Type} {c : Bool} {a b : Except String Unit}
    {f : Unit → Except String α} {v : α} :
    (if c = true then a >>= f else b >>= f) = .ok v ↔
      (if c = true then a else b) = .ok () ∧ f () = .ok v := by
  cases c <;> simp [bind_unit_ok_iff]

private theorem pairing_bind_ok_iff {α : Type} {p : Pairing}
    {r : Except String (Array (Nat × Nat) × Xoshiro256)}
    {s : Except String (Array (Nat × Nat))} {rng : Xoshiro256}
    {f : Array (Nat × Nat) × Xoshiro256 → Except String α} {v : α} :
    (match p with
      | .random => r >>= f
      | .switchOffsetHalf => s >>= fun ps => f (ps, rng)
      | .sameSwitchNext => s >>= fun ps => f (ps, rng)) = .ok v ↔
    ∃ pr, (match p with
      | .random => r
      | .switchOffsetHalf => s >>= fun ps => pure (ps, rng)
      | .sameSwitchNext => s >>= fun ps => pure (ps, rng)) = .ok pr ∧ f pr = .ok v := by
  cases p <;> simp [bind_ok_iff]

private theorem forall₂_append_join {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

private theorem forall₂_append_split {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h : List.Forall₂ R (a1 ++ a2) (b1 ++ b2)) (hlen : a1.length = b1.length) :
    List.Forall₂ R a1 b1 ∧ List.Forall₂ R a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => exact ⟨.nil, h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b1 with
    | nil => simp at hlen
    | cons y ys =>
      cases h with
      | cons hxy hrest =>
        obtain ⟨h1, h2⟩ := ih hrest (by simpa using hlen)
        exact ⟨.cons hxy h1, h2⟩

private theorem endpoints_pairs_length {m : Manifest} {k : SetKey} {rng rng' : Xoshiro256}
    {pairs : List Pair}
    (he : FlowSpec.Endpoints guardCalls (manifestPopulation m) k rng pairs rng') :
    pairs.length = k.count := by
  cases he with
  | shuffled _ _ _ hd => exact hd.count
  | independent _ _ _ hb => exact hb.count
  | structural _ hs => exact hs.count

/-- Run-by-run bidirectional bridge for `checkFlowSetRuns`. -/
theorem checkFlowSetRuns_iff (m : Manifest) (h2 : 2 ≤ m.hosts.length)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup)
    (setFlows : Array FlowDecl) (rng : Xoshiro256)
    (history : List SetKey) (prevKey : Option (List Nat)) (prevDup idx : Nat)
    (hprev : PrevState history prevKey prevDup) :
    checkFlowSetRuns (allHostsOf m.hosts) (gridOf m.hosts)
      ((gridOf m.hosts).any (·.size > 1)) setFlows rng prevKey prevDup idx = .ok () ↔
    ∃ ks rows finish,
      (∀ k ∈ ks, 0 < k.count) ∧
      (history ++ ks).Pairwise (fun a b => a.words ≤ b.words) ∧
      FlowSpec.Stream guardCalls (manifestPopulation m) (numbered history ks) rng rows finish ∧
      List.Forall₂ RepresentsFlowDecl (setFlows.toList.drop idx) rows := by
  have hgen : ∀ n idx rng history prevKey prevDup,
      setFlows.size - idx = n →
      PrevState history prevKey prevDup →
      (checkFlowSetRuns (allHostsOf m.hosts) (gridOf m.hosts)
        ((gridOf m.hosts).any (·.size > 1)) setFlows rng prevKey prevDup idx = .ok () ↔
      ∃ ks rows finish,
        (∀ k ∈ ks, 0 < k.count) ∧
        (history ++ ks).Pairwise (fun a b => a.words ≤ b.words) ∧
        FlowSpec.Stream guardCalls (manifestPopulation m) (numbered history ks) rng rows finish ∧
        List.Forall₂ RepresentsFlowDecl (setFlows.toList.drop idx) rows) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro idx rng history prevKey prevDup hdiff hps
      unfold checkFlowSetRuns
      split
      · rename_i hlt
        dsimp only
        let f0 := setFlows[idx]
        constructor
        · intro hok
          cases hkey0 : f0.key with
          | explicit _ _ => rw [hkey0] at hok; cases hok
          | collectiveStage _ _ _ => rw [hkey0] at hok; cases hok
          | nonRouted => rw [hkey0] at hok; cases hok
          | setMember fc prio pairing dupOrd memOrd =>
            rw [hkey0] at hok
            dsimp only at hok
            rw [bind_unit_ok_iff, require_ok_iff, Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨hfc_pos, rfl⟩, hok⟩ := hok
            cases htr0 : f0.traffic with
            | none => rw [htr0] at hok; cases hok
            | some t0 =>
              rw [htr0] at hok
              dsimp only at hok
              let k : SetKey := ⟨fc, prio, t0, pairing⟩
              have hkey_eq : flowSetOrdKey fc prio t0 pairing = k.words := rfl
              rw [hkey_eq] at hok
              obtain ⟨hord, hok⟩ := ite_bind_ok_iff.mp hok
              obtain ⟨hbound, hok⟩ := bind_unit_ok_iff.mp hok
              rw [require_ok_iff] at hbound
              obtain ⟨⟨pairs, rng'⟩, hep, hok⟩ := pairing_bind_ok_iff.mp hok
              obtain ⟨hmem, hrec⟩ := bind_unit_ok_iff.mp hok
              have hfc_lt : 0 < fc := of_decide_eq_true hfc_pos
              have hbound' : idx + fc ≤ setFlows.size := of_decide_eq_true hbound
              have hep_spec := (endpoints_iff m h2 hfit hnd k rng pairs rng').mp hep
              have hpairs_sz : pairs.size = fc := by
                rw [Array.size_eq_length_toList]
                exact endpoints_pairs_length hep_spec
              have hmem_spec := (check_members_loop_iff setFlows idx fc dupOrd k pairs hbound' hpairs_sz rfl).mp hmem
              have hdup_and_prev : dupOrd = history.count k ∧
                  PrevState (history ++ [k]) (some k.words) dupOrd := by
                by_cases hsame : (prevKey == some k.words) = true
                · rw [ite_eq_left hsame, require_ok_iff, beq_iff_eq] at hord
                  have hpk : prevKey = some k.words := beq_iff_eq.mp hsame
                  obtain ⟨hpw_h, hlast_h⟩ := hps
                  cases hgl : history.getLast? with
                  | none => rw [hgl] at hlast_h; rw [hlast_h] at hpk; cases hpk
                  | some last =>
                    rw [hgl] at hlast_h
                    obtain ⟨hpkeq, hcnt⟩ := hlast_h
                    have hlk : last = k := setKey_words_inj (Option.some.inj (hpkeq.symm.trans hpk))
                    rw [hlk] at hgl hcnt
                    have hdup : dupOrd = history.count k := by omega
                    refine ⟨hdup, ?_, ?_⟩
                    · exact pairwise_append_of_le_last hpw_h (List.pairwise_singleton _ _)
                        (fun l hl y hy => by
                          have : l = k := Option.some.inj (hl.symm.trans hgl)
                          rcases List.mem_singleton.mp hy with rfl
                          rw [this]; exact list_nat_lt_irrefl _)
                    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
                      refine ⟨rfl, ?_⟩
                      rw [List.count_append, List.count_singleton_self]; omega
                · rw [ite_eq_right hsame, require_ok_iff, Bool.and_eq_true, beq_iff_eq] at hord
                  obtain ⟨hall_lt, rfl⟩ := hord
                  obtain ⟨hpw_h, hlast_h⟩ := hps
                  cases hgl : history.getLast? with
                  | none =>
                    have hnil : history = [] := List.getLast?_eq_none_iff.mp hgl
                    subst hnil
                    exact ⟨rfl, List.pairwise_singleton _ _, by simp⟩
                  | some last =>
                    rw [hgl] at hlast_h
                    obtain ⟨hpkeq, _⟩ := hlast_h
                    rw [hpkeq] at hall_lt
                    have hlt_w : last.words < k.words := by
                      simpa [Option.all] using hall_lt
                    have hcnt0 : history.count k = 0 := count_zero_of_lt_last hpw_h hgl hlt_w
                    refine ⟨hcnt0.symm, ?_, ?_⟩
                    · exact pairwise_append_of_le_last hpw_h (List.pairwise_singleton _ _)
                        (fun l hl y hy => by
                          have : l = last := Option.some.inj (hl.symm.trans hgl)
                          rcases List.mem_singleton.mp hy with rfl
                          rw [this]; exact ((list_nat_lt_iff_le_ne _ _).mp hlt_w).1)
                    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
                      refine ⟨rfl, ?_⟩
                      rw [List.count_append, hcnt0, List.count_singleton_self]
              obtain ⟨hdup_eq, hps'⟩ := hdup_and_prev
              rw [dite_eq_left hfc_lt] at hrec
              have hrec_res := (ih (setFlows.size - (idx + fc)) (by omega) (idx + fc) rng'
                (history ++ [k]) (some k.words) dupOrd rfl hps').mp hrec
              obtain ⟨ks', rows', finish, hpos', hpw', hst', hfor'⟩ := hrec_res
              refine ⟨k :: ks', memberRows k dupOrd pairs.toList ++ rows', finish, ?_, ?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hmem'
                · exact hfc_lt
                · exact hpos' x hmem'
              · simpa [List.append_assoc] using hpw'
              · rw [numbered, ← hdup_eq]
                have hperm_h : (k :: history).Perm (history ++ [k]) := by
                  simpa using List.perm_append_comm (l₁ := [k]) (l₂ := history)
                rw [numbered_perm hperm_h ks']
                exact .next hep_spec hst'
              · have hdrop : setFlows.toList.drop idx =
                    (setFlows.toList.drop idx).take fc ++ setFlows.toList.drop (idx + fc) := by
                  have h := (List.take_append_drop fc (setFlows.toList.drop idx)).symm
                  rw [List.drop_drop] at h
                  exact h
                rw [hdrop]
                exact forall₂_append_join hmem_spec hfor'
        · rintro ⟨ks, rows, finish, hpos, hpw, hst, hfor⟩
          cases ks with
          | nil =>
            cases hst
            have hlen := hfor.length_eq
            rw [List.length_drop, Array.length_toList] at hlen
            simp at hlen
            omega
          | cons k ks' =>
            cases hst with
            | next hep_spec hst' =>
              rename_i rng' pairs rows'
              have hfc_pos : 0 < k.count := hpos k (by simp)
              have hpairs_len : pairs.length = k.count := endpoints_pairs_length hep_spec
              have hrows_len : (memberRows k (history.count k) pairs).length = k.count := by
                rw [memberRows_length, hpairs_len]
              have hdrop_len : (setFlows.toList.drop idx).length = k.count + rows'.length := by
                have := hfor.length_eq
                rwa [List.length_append, hrows_len] at this
              have hbound : idx + k.count ≤ setFlows.size := by
                rw [List.length_drop, Array.length_toList] at hdrop_len; omega
              have hdrop_split : setFlows.toList.drop idx =
                  (setFlows.toList.drop idx).take k.count ++ setFlows.toList.drop (idx + k.count) := by
                have h := (List.take_append_drop k.count (setFlows.toList.drop idx)).symm
                rw [List.drop_drop] at h
                exact h
              rw [hdrop_split] at hfor
              have htake_len : ((setFlows.toList.drop idx).take k.count).length =
                  (memberRows k (history.count k) pairs).length := by
                rw [List.length_take, List.length_drop, Array.length_toList, hrows_len]; omega
              obtain ⟨hfor_head, hfor_tail⟩ := forall₂_append_split hfor htake_len
              have hf0_rep : RepresentsFlowDecl f0 (.member k (history.count k) 0 (pairs[0]'(by omega))) := by
                have h := (forall₂_getElem_iff.mp hfor_head).2 0
                  (by rw [List.length_take, List.length_drop, Array.length_toList]; omega)
                  (by rw [hrows_len]; omega)
                have h1 : ((setFlows.toList.drop idx).take k.count)[0]'(by
                    rw [List.length_take, List.length_drop, Array.length_toList]; omega) = f0 := by
                  simp [List.getElem_take, List.getElem_drop, f0]
                have h2 : (memberRows k (history.count k) pairs)[0]'(by rw [hrows_len]; omega) =
                    .member k (history.count k) 0 (pairs[0]'(by omega)) := by
                  simp [memberRows]
                rwa [h1, h2] at h
              obtain ⟨hkey0, htr0, _, _⟩ := hf0_rep
              have hord_and_prev :
                  (if prevKey == some k.words then
                    LeanGuard.Shared.require f0.line (history.count k == prevDup + 1)
                      s!"manifest flow {f0.flowId}: duplicate flow_set ordinal mismatch"
                  else
                    LeanGuard.Shared.require f0.line (prevKey.all (· < k.words) && history.count k == 0)
                      s!"manifest flow {f0.flowId}: flow_sets out of canonical order") = .ok () ∧
                  PrevState (history ++ [k]) (some k.words) (history.count k) := by
                obtain ⟨hpw_h, hlast_h⟩ := hps
                have hpw_hk : (history ++ [k]).Pairwise (fun a b => a.words ≤ b.words) := by
                  rw [List.pairwise_append] at hpw ⊢
                  refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                  rcases List.mem_singleton.mp hb with rfl
                  exact hpw.2.2 a ha b (by simp)
                have hlast_next : (history ++ [k]).getLast? = some k := by
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
                cases hgl : history.getLast? with
                | none =>
                  have hnil : history = [] := List.getLast?_eq_none_iff.mp hgl
                  subst hnil
                  rw [hgl] at hlast_h
                  rw [hlast_h]
                  simp [require_ok_iff, PrevState]
                | some last =>
                  rw [hgl] at hlast_h
                  obtain ⟨hpkeq, hcnt_last⟩ := hlast_h
                  have hmem_last : last ∈ history := List.mem_of_getLast? hgl
                  have hle_last : last.words ≤ k.words := (List.pairwise_append.mp hpw).2.2 last hmem_last k (by simp)
                  by_cases hlk : last = k
                  · subst hlk
                    rw [hpkeq]
                    have hsame : (some last.words == some last.words) = true := by simp
                    rw [ite_eq_left hsame, require_ok_iff, beq_iff_eq]
                    refine ⟨by omega, hpw_hk, ?_⟩
                    rw [hlast_next]
                    refine ⟨rfl, ?_⟩
                    rw [List.count_append, List.count_singleton_self]
                  · have hne_w : last.words ≠ k.words := fun heq => hlk (setKey_words_inj heq)
                    have hlt_w : last.words < k.words := setKey_words_lt_iff.mpr ⟨hle_last, hlk⟩
                    have hcnt0 : history.count k = 0 := count_zero_of_lt_last hpw_h hgl hlt_w
                    rw [hpkeq]
                    have hdiff_pk : ¬ (some last.words == some k.words) = true := by
                      simp [hne_w]
                    rw [ite_eq_right hdiff_pk, require_ok_iff]
                    refine ⟨by simp [Option.all, hlt_w, hcnt0], hpw_hk, ?_⟩
                    rw [hlast_next]
                    refine ⟨rfl, ?_⟩
                    rw [List.count_append, hcnt0, List.count_singleton_self]
              obtain ⟨hord_ok, hps'⟩ := hord_and_prev
              have hep_ok := (endpoints_iff m h2 hfit hnd k rng pairs.toArray rng').mpr
                (by simpa using hep_spec)
              have hmem_ok := (check_members_loop_iff setFlows idx k.count (history.count k) k pairs.toArray
                hbound (by simpa using hpairs_len) rfl).mpr (by simpa using hfor_head)
              have hperm_h : (k :: history).Perm (history ++ [k]) := by
                simpa using List.perm_append_comm (l₁ := [k]) (l₂ := history)
              have hrec_ok := (ih (setFlows.size - (idx + k.count)) (by omega) (idx + k.count) rng'
                (history ++ [k]) (some k.words) (history.count k) rfl hps').mpr
                ⟨ks', rows', finish, fun x hx => hpos x (by simp [hx]),
                  by simpa [List.append_assoc] using hpw,
                  by rwa [← numbered_perm hperm_h ks'], hfor_tail⟩
              rw [hkey0]
              dsimp only
              rw [bind_unit_ok_iff]
              refine ⟨require_ok_iff.mpr (by simp [hfc_pos]), ?_⟩
              rw [htr0]
              dsimp only
              have hkey_eq : flowSetOrdKey k.count k.priority k.traffic k.pairing = k.words := rfl
              rw [hkey_eq]
              refine ite_bind_ok_iff.mpr ⟨hord_ok, ?_⟩
              refine bind_unit_ok_iff.mpr ⟨require_ok_iff.mpr (by simp [hbound]), ?_⟩
              refine pairing_bind_ok_iff.mpr ⟨(pairs.toArray, rng'), hep_ok, ?_⟩
              dsimp only
              refine bind_unit_ok_iff.mpr ⟨hmem_ok, ?_⟩
              rw [dite_eq_left hfc_pos]
              exact hrec_ok
      · rename_i hge
        have hdrop : setFlows.toList.drop idx = [] :=
          List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)
        rw [hdrop]
        constructor
        · intro _
          exact ⟨[], [], rng, (fun _ h => by cases h), by simpa using hps.1, .empty, .nil⟩
        · intro _; rfl
  exact hgen (setFlows.size - idx) idx rng history prevKey prevDup rfl hprev

private theorem section_loop_iff (flows : List FlowDecl) (sec : Nat) (acc : Array FlowDecl)
    (sec' : Nat) (res : Array FlowDecl) :
    (forIn flows (sec, acc) fun f (sec, setFlows) => do
      let s := sectionOf f
      LeanGuard.Shared.require f.line (s ≥ sec) s!"manifest flow {f.flowId} out of canonical key-kind order"
      let sec := s
      let setFlows := if s == 1 then setFlows.push f else setFlows
      pure (ForInStep.yield (sec, setFlows))) = .ok (sec', res) ↔
    (∀ f ∈ flows, sec ≤ sectionOf f) ∧
    (flows.map sectionOf).Pairwise (· ≤ ·) ∧
    res.toList = acc.toList ++ flows.filter (fun f => sectionOf f == 1) ∧
    sec' = (flows.map sectionOf).getLastD sec := by
  induction flows generalizing sec acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
      List.not_mem_nil, false_implies, implies_true, List.map_nil, List.Pairwise.nil,
      List.filter_nil, List.append_nil, List.getLastD_nil, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h2], h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, Array.toList_inj.mp h1.symm⟩⟩
  | cons f fs ih =>
    rw [List.forIn_cons]
    dsimp only
    simp only [bind_assoc, pure_bind]
    rw [bind_unit_ok_iff, require_ok_iff, decide_eq_true_eq, ge_iff_le, ih]
    have hfilt : (if sectionOf f == 1 then acc.push f else acc).toList ++
        fs.filter (fun g => sectionOf g == 1) =
        acc.toList ++ (f :: fs).filter (fun g => sectionOf g == 1) := by
      cases h1 : (sectionOf f == 1) <;> simp [h1, List.append_assoc]
    have hlast : (fs.map sectionOf).getLastD (sectionOf f) =
        ((f :: fs).map sectionOf).getLastD sec := by
      cases fs <;> simp [List.getLastD]
    rw [hfilt, hlast]
    constructor
    · rintro ⟨hle, hall, hpw, hres, hsec⟩
      refine ⟨fun g hg => ?_, ?_, hres, hsec⟩
      · rcases List.mem_cons.mp hg with rfl | hg'
        · exact hle
        · exact Nat.le_trans hle (hall g hg')
      · rw [List.map_cons, List.pairwise_cons]
        exact ⟨fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨g, hg, rfl⟩ := hx; exact hall g hg, hpw⟩
    · rintro ⟨hall, hpw, hres, hsec⟩
      rw [List.map_cons, List.pairwise_cons] at hpw
      exact ⟨hall f (by simp), fun g hg => hpw.1 (sectionOf g) (List.mem_map.mpr ⟨g, hg, rfl⟩),
        hpw.2, hres, hsec⟩

/-- Top-level bidirectional bridge for `checkFlowSets`: on any manifest with unique host IDs
fitting in `u32`, `checkFlowSets m = .ok ()` if and only if flow sections are ordered and
either there are no flow-set rows and no empty random sets, or at least two hosts are
configured, `m.emptyRandomSets` empty random shuffles advance the RNG to `rng1`, and the
`set_member` rows represent a canonical `FlowSpec.Stream` of positive-count sets from `rng1`. -/
theorem checkFlowSets_iff (m : Manifest)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup) :
    checkFlowSets m = .ok () ↔
      (m.flows.map sectionOf).Pairwise (· ≤ ·) ∧
      ((m.flows.filter (fun f => sectionOf f == 1) = [] ∧ m.emptyRandomSets = 0) ∨
        (2 ≤ m.hosts.length ∧
          ∃ rng1 ks rows finish,
            replayEmptyRandom (allHostsOf m.hosts) ((gridOf m.hosts).any (·.size > 1))
              m.emptyRandomSets (Xoshiro256.seedFromU64 m.seed) = .ok rng1 ∧
            (∀ k ∈ ks, 0 < k.count) ∧
            ks.Pairwise (fun a b => a.words ≤ b.words) ∧
            FlowSpec.Stream guardCalls (manifestPopulation m) (numbered [] ks) rng1 rows finish ∧
            List.Forall₂ RepresentsFlowDecl (m.flows.filter (fun f => sectionOf f == 1)) rows)) := by
  have hbySw :
      (forIn m.hosts ({} : Std.HashMap Nat (Array Nat)) fun h bySwitch =>
        (pure (ForInStep.yield (bySwitch.insert h.switchId
          ((bySwitch.getD h.switchId #[]).push h.hostId))) : Except String _)) =
      .ok (bySwitchOf m.hosts) := forIn_except_eq_id' _ _ _
  have hcheck_eq : checkFlowSets m = (do
    let (_, setFlows) ← forIn m.flows (0, (#[] : Array FlowDecl)) fun f (sec, setFlows) => do
      let s := sectionOf f
      LeanGuard.Shared.require f.line (s ≥ sec) s!"manifest flow {f.flowId} out of canonical key-kind order"
      let sec := s
      let setFlows := if s == 1 then setFlows.push f else setFlows
      pure (ForInStep.yield (sec, setFlows))
    if setFlows.isEmpty && m.emptyRandomSets == 0 then
      pure ()
    else if m.hosts.length < 2 then
      throw "flow sets require at least two configured host attachments"
    else
      let rng ← forIn [0:m.emptyRandomSets] (Xoshiro256.seedFromU64 m.seed) fun _ rng => do
        let (_, rng') ← sampleCanonicalFlowPairs (allHostsOf m.hosts)
          ((gridOf m.hosts).any (·.size > 1)) rng 0
        pure (ForInStep.yield rng')
      checkFlowSetRuns (allHostsOf m.hosts) (gridOf m.hosts)
        ((gridOf m.hosts).any (·.size > 1)) setFlows rng none 0 0) := by
    unfold checkFlowSets
    dsimp only
    congr 1
    · congr 1; funext f ⟨sec, setFlows⟩
      congr 1; funext _
      show (if (sectionOf f == 1) = true then pure (ForInStep.yield (sectionOf f, setFlows.push f))
        else pure (ForInStep.yield (sectionOf f, setFlows))) =
        pure (ForInStep.yield (sectionOf f, if (sectionOf f == 1) = true then setFlows.push f else setFlows))
      split <;> rfl
    · funext ⟨sec', setFlows⟩
      dsimp only
      split
      · rfl
      · split
        · rfl
        · change (forIn m.hosts ({} : Std.HashMap Nat (Array Nat)) fun h bySwitch =>
            (pure (ForInStep.yield (bySwitch.insert h.switchId
              ((bySwitch.getD h.switchId #[]).push h.hostId))) : Except String _)) >>= _ = _
          rw [hbySw]; rfl
  rw [hcheck_eq, bind_ok_iff]
  constructor
  · rintro ⟨⟨sec', setFlows⟩, hsec, hrest⟩
    obtain ⟨_, hpw_sec, hsf_list, _⟩ := (section_loop_iff m.flows 0 #[] sec' setFlows).mp hsec
    simp only [List.nil_append] at hsf_list
    dsimp only at hrest
    refine ⟨hpw_sec, ?_⟩
    by_cases hempty : (setFlows.isEmpty && m.emptyRandomSets == 0) = true
    · rw [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hempty
      left
      exact ⟨by rw [← hsf_list, hempty.1], hempty.2⟩
    · rw [ite_eq_right hempty] at hrest
      by_cases hlt2 : m.hosts.length < 2
      · rw [ite_eq_left hlt2] at hrest; cases hrest
      · rw [ite_eq_right hlt2] at hrest
        have h2 : 2 ≤ m.hosts.length := Nat.le_of_not_lt hlt2
        rw [bind_ok_iff] at hrest
        obtain ⟨rng1, hrng, hruns⟩ := hrest
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hrng
        simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hrng
        rw [emptyRandom_forIn_eq] at hrng
        have hprev0 : PrevState [] none 0 := ⟨.nil, rfl⟩
        obtain ⟨ks, rows, finish, hpos, hpw_ks, hst, hfor⟩ :=
          (checkFlowSetRuns_iff m h2 hfit hnd setFlows rng1 [] none 0 0 hprev0).mp hruns
        right
        refine ⟨h2, rng1, ks, rows, finish, hrng, hpos, by simpa using hpw_ks, hst, ?_⟩
        simpa [hsf_list] using hfor
  · rintro ⟨hpw_sec, hcases⟩
    let setFlows := (m.flows.filter (fun f => sectionOf f == 1)).toArray
    refine ⟨((m.flows.map sectionOf).getLastD 0, setFlows),
      (section_loop_iff m.flows 0 #[] _ setFlows).mpr ⟨fun _ _ => Nat.zero_le _, hpw_sec, by simp [setFlows], rfl⟩, ?_⟩
    dsimp only
    rcases hcases with ⟨hsf_nil, hempty0⟩ | ⟨h2, rng1, ks, rows, finish, hrng, hpos, hpw_ks, hst, hfor⟩
    · have hc : (setFlows.isEmpty && m.emptyRandomSets == 0) = true := by
        simp [setFlows, hsf_nil, hempty0]
      rw [ite_eq_left hc]; rfl
    · by_cases hc : (setFlows.isEmpty && m.emptyRandomSets == 0) = true
      · rw [ite_eq_left hc]; rfl
      · rw [ite_eq_right hc, ite_eq_right (show ¬ m.hosts.length < 2 by omega), bind_ok_iff]
        refine ⟨rng1, ?_, ?_⟩
        · rw [Std.Legacy.Range.forIn_eq_forIn_range']
          simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
          rw [emptyRandom_forIn_eq]
          exact hrng
        · have hprev0 : PrevState [] none 0 := ⟨.nil, rfl⟩
          exact (checkFlowSetRuns_iff m h2 hfit hnd setFlows rng1 [] none 0 0 hprev0).mpr
            ⟨ks, rows, finish, hpos, by simpa using hpw_ks, hst, by simpa [setFlows] using hfor⟩

/-! ## Direct corollaries connecting `FlowSpec.Assembly` and `checkFlowSets` -/

private def emptyRandomKey : SetKey :=
  ⟨0, 0, ⟨0, 0, 0, .bytes 0, .constant⟩, .random⟩

private theorem replayEmptyRandom_stream (m : Manifest) (h2 : 2 ≤ m.hosts.length)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup)
    (n : Nat) (history : List SetKey) (rng rng1 : Xoshiro256)
    (hrep : replayEmptyRandom (allHostsOf m.hosts) ((gridOf m.hosts).any (·.size > 1)) n rng = .ok rng1) :
    FlowSpec.Stream guardCalls (manifestPopulation m)
      (numbered history (List.replicate n emptyRandomKey)) rng [] rng1 := by
  induction n generalizing history rng with
  | zero =>
    simp only [replayEmptyRandom, Except.ok.injEq] at hrep
    subst hrep
    exact .empty
  | succ n ih =>
    simp only [replayEmptyRandom, bind_ok_iff] at hrep
    obtain ⟨⟨ps, rng'⟩, hs, hrest⟩ := hrep
    have hep := (endpoints_iff m h2 hfit hnd emptyRandomKey rng ps rng').mp hs
    have hps_nil : ps.toList = [] := List.eq_nil_of_length_eq_zero (endpoints_pairs_length hep)
    rw [hps_nil] at hep
    rw [List.replicate_succ, numbered]
    exact .next hep (ih (emptyRandomKey :: history) rng' hrest)

/-- Soundness to `FlowSpec.Assembly`: if `checkFlowSets m = .ok ()` on a manifest with unique
host IDs fitting in `u32`, then the manifest's `set_member` flows are the exact member rows
of a valid `FlowSpec.Assembly` starting from `Xoshiro256.seedFromU64 m.seed`. -/
theorem checkFlowSets_implies_assembly (m : Manifest)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup)
    (hok : checkFlowSets m = .ok ()) :
    (m.flows.map sectionOf).Pairwise (· ≤ ·) ∧
    ∃ sets rows finish,
      FlowSpec.Assembly guardCalls (manifestPopulation m) [] sets
        (Xoshiro256.seedFromU64 m.seed) rows finish ∧
      List.Forall₂ RepresentsFlowDecl (m.flows.filter (fun f => sectionOf f == 1)) rows := by
  obtain ⟨hpw_sec, hcases⟩ := (checkFlowSets_iff m hfit hnd).mp hok
  have hconf : Configured (manifestPopulation m) := by
    refine ⟨?_, allHostsOf_sorted m.hosts hnd⟩
    have hent : (entriesOf m.hosts).map Prod.snd = m.hosts.map (·.hostId) := by
      simp [entriesOf, List.map_map, Function.comp_def]
    simpa [manifestPopulation, hent] using allHostsOf_perm m.hosts
  refine ⟨hpw_sec, ?_⟩
  rcases hcases with ⟨hsf_nil, _⟩ | ⟨h2, rng1, ks, rows, finish, hrng, hpos, hpw_ks, hst, hfor⟩
  · refine ⟨[], [], Xoshiro256.seedFromU64 m.seed, ?_, by rw [hsf_nil]; exact .nil⟩
    exact ⟨hconf, (fun _ h => by cases h), (fun h => absurd rfl h),
      ⟨[], [], [], ⟨.refl _, .nil⟩, ⟨.refl _, .nil⟩, .empty, rfl⟩⟩
  · let empties := List.replicate m.emptyRandomSets emptyRandomKey
    let sets := empties ++ ks
    have hpw_sets : sets.Pairwise (fun a b => a.words ≤ b.words) := by
      rw [List.pairwise_append]
      refine ⟨?_, hpw_ks, fun a ha b hb => ?_⟩
      · rw [List.pairwise_replicate]
        exact Or.inr (list_nat_lt_irrefl _)
      · have ha' : a = emptyRandomKey := (List.mem_replicate.mp ha).2
        subst ha'
        have hb_pos : 0 < b.count := hpos b hb
        exact ((list_nat_lt_iff_le_ne _ _).mp (List.Lex.rel hb_pos)).1
    have hstream_all :
        FlowSpec.Stream guardCalls (manifestPopulation m) (numbered [] sets)
          (Xoshiro256.seedFromU64 m.seed) rows finish := by
      have hjoin : ∀ (es : List SetKey) (hist : List SetKey) (r0 r1 : Xoshiro256) (erows : List FlowSpec.Row),
          (∀ e ∈ es, e.count = 0) →
          erows = [] →
          FlowSpec.Stream guardCalls (manifestPopulation m) (numbered hist es) r0 erows r1 →
          FlowSpec.Stream guardCalls (manifestPopulation m) (numbered [] ks) r1 rows finish →
          (∀ x ∈ hist, x.count = 0) →
          FlowSpec.Stream guardCalls (manifestPopulation m) (numbered hist (es ++ ks)) r0 rows finish := by
        intro es
        induction es with
        | nil =>
          intro hist r0 r1 erows _ _ hst_e hst_k hhist0
          cases hst_e
          have hnum_eq : ∀ (h1 h2 : List SetKey) (ys : List SetKey),
              (∀ y ∈ ys, h1.count y = h2.count y) → numbered h1 ys = numbered h2 ys := by
            intro h1 h2 ys
            induction ys generalizing h1 h2 with
            | nil => intro _; rfl
            | cons y ys ih =>
              intro hcnt
              simp only [numbered, hcnt y (by simp)]
              congr 1
              exact ih (y :: h1) (y :: h2) (fun z hz => by
                simp only [List.count_cons]; rw [hcnt z (by simp [hz])])
          have heq : numbered hist ks = numbered [] ks := hnum_eq hist [] ks (fun y hy => by
            rw [List.count_nil, List.count_eq_zero]
            intro hm; have := hhist0 y hm; have := hpos y hy; omega)
          rw [List.nil_append, heq]
          exact hst_k
        | cons e es ih =>
          intro hist r0 r1 erows he0 herows hst_e hst_k hhist0
          have he_zero : e.count = 0 := he0 e (by simp)
          have hes_zero : ∀ x ∈ es, x.count = 0 := fun x hx => he0 x (by simp [hx])
          cases hst_e with
          | next hep hrest =>
            rename_i rmid ps rrows
            have hps0 : ps = [] := List.eq_nil_of_length_eq_zero
              ((endpoints_pairs_length hep).trans he_zero)
            subst hps0
            have hrr0 : rrows = [] := by
              simpa [memberRows] using herows
            simpa [List.cons_append, numbered, memberRows] using
              FlowSpec.Stream.next hep (ih (_ :: hist) rmid r1 rrows
                hes_zero hrr0 hrest hst_k
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact he_zero
                  · exact hhist0 x hx'))
      exact hjoin empties [] (Xoshiro256.seedFromU64 m.seed) rng1 []
        (fun e he => by rw [(List.mem_replicate.mp he).2]; rfl) rfl
        (replayEmptyRandom_stream m h2 hfit hnd m.emptyRandomSets [] _ _ hrng)
        hst (fun _ h => by cases h)
    have h2_pop : 2 ≤ (manifestPopulation m).hosts.length := by
      have hlen : (allHostsOf m.hosts).toList.length = m.hosts.length := by
        simpa using (allHostsOf_perm m.hosts).length_eq
      change 2 ≤ (allHostsOf m.hosts).toList.length
      omega
    refine ⟨sets, rows, finish, ?_, hfor⟩
    exact ⟨hconf, (fun _ h => by cases h), (fun _ => h2_pop),
      ⟨[], sets, rows, ⟨.refl _, .nil⟩, ⟨.refl _, hpw_sets⟩, hstream_all, rfl⟩⟩

private theorem stream_split_zero_prefix (m : Manifest) (h2 : 2 ≤ m.hosts.length)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup)
    (hist ks : List SetKey) (rng finish : Xoshiro256) (rows : List FlowSpec.Row)
    (hpw : ks.Pairwise (fun a b => a.words ≤ b.words))
    (hhist0 : ∀ x ∈ hist, x.count = 0)
    (hst : FlowSpec.Stream guardCalls (manifestPopulation m) (numbered hist ks) rng rows finish) :
    ∃ rng1,
      replayEmptyRandom (allHostsOf m.hosts) ((gridOf m.hosts).any (·.size > 1))
        (ks.filter (fun k => k.count == 0 && k.pairing == .random)).length rng = .ok rng1 ∧
      FlowSpec.Stream guardCalls (manifestPopulation m)
        (numbered [] (ks.filter (fun k => decide (0 < k.count)))) rng1 rows finish := by
  induction ks generalizing hist rng rows with
  | nil =>
    cases hst
    exact ⟨_, rfl, .empty⟩
  | cons k ks ih =>
    cases hst with
    | next hep hrest =>
      rename_i rmid ps rrows
      rw [List.pairwise_cons] at hpw
      by_cases hk0 : k.count = 0
      · have hps0 : ps = [] := List.eq_nil_of_length_eq_zero ((endpoints_pairs_length hep).trans hk0)
        subst hps0
        have hrows_eq : memberRows k (hist.count k) [] ++ rrows = rrows := rfl
        obtain ⟨rng1, hrep, hst_pos⟩ := ih (k :: hist) rmid rrows hpw.2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hk0; exact hhist0 x hx')
          hrest
        have hfilt_pos : (k :: ks).filter (fun x => decide (0 < x.count)) =
            ks.filter (fun x => decide (0 < x.count)) := by
          simp [hk0]
        rw [hfilt_pos, hrows_eq]
        cases hpair : k.pairing with
        | random =>
          have hfilt_emp : ((k :: ks).filter (fun x => x.count == 0 && x.pairing == .random)).length =
              (ks.filter (fun x => x.count == 0 && x.pairing == .random)).length + 1 := by
            simp [hk0, hpair]
          rw [hfilt_emp, replayEmptyRandom]
          have hstep := (endpoints_iff m h2 hfit hnd k rng #[] rmid).mpr (by simpa using hep)
          rw [hpair, hk0] at hstep
          exact ⟨rng1, by simp [bind, Except.bind, hstep, hrep], hst_pos⟩
        | switchOffsetHalf | sameSwitchNext =>
          have hfilt_emp : ((k :: ks).filter (fun x => x.count == 0 && x.pairing == .random)).length =
              (ks.filter (fun x => x.count == 0 && x.pairing == .random)).length := by
            simp [hk0, hpair]
          rw [hfilt_emp]
          have hsame_rng : rmid = rng := by cases hep with
            | shuffled hbad => rw [hpair] at hbad; cases hbad
            | independent hbad => rw [hpair] at hbad; cases hbad
            | structural => rfl
          subst hsame_rng
          exact ⟨rng1, hrep, hst_pos⟩
      · have hk_pos : 0 < k.count := Nat.pos_of_ne_zero hk0
        have hall_pos : ∀ y ∈ k :: ks, 0 < y.count := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hk_pos
          · have hle := hpw.1 y hy'
            cases Nat.eq_zero_or_pos y.count with
            | inl hy0 =>
              have hlt : y.words < k.words := List.Lex.rel (by omega : y.count < k.count)
              exact absurd hlt hle
            | inr hypos => exact hypos
        have hfilt_emp : ((k :: ks).filter (fun x => x.count == 0 && x.pairing == .random)).length = 0 := by
          have : (k :: ks).filter (fun x => x.count == 0 && x.pairing == .random) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hall_pos x hx; simp [show x.count ≠ 0 by omega]
          rw [this]; rfl
        have hfilt_pos : (k :: ks).filter (fun x => decide (0 < x.count)) = k :: ks := by
          rw [List.filter_eq_self]
          intro x hx; exact decide_eq_true (hall_pos x hx)
        rw [hfilt_emp, hfilt_pos]
        refine ⟨rng, rfl, ?_⟩
        have hnum_eq : ∀ (h1 h2 : List SetKey) (ys : List SetKey),
            (∀ y ∈ ys, h1.count y = h2.count y) → numbered h1 ys = numbered h2 ys := by
          intro h1 h2 ys
          induction ys generalizing h1 h2 with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hcnt
            simp only [numbered, hcnt y (by simp)]
            congr 1
            exact ihy (y :: h1) (y :: h2) (fun z hz => by
              simp only [List.count_cons]; rw [hcnt z (by simp [hz])])
        have heq : numbered hist (k :: ks) = numbered [] (k :: ks) := hnum_eq hist [] (k :: ks)
          (fun y hy => by
            rw [List.count_nil, List.count_eq_zero]
            intro hm; have := hhist0 y hm; have := hall_pos y hy; omega)
        rw [← heq]
        exact .next hep hrest

/-- Completeness from `FlowSpec.Assembly`: any manifest whose `set_member` rows represent the
member rows of a valid `FlowSpec.Assembly` (with `m.emptyRandomSets` equal to the number of
count-0 random sets in `sets`, and sections ordered) passes `checkFlowSets m = .ok ()`. -/
theorem assembly_passes_checkFlowSets (m : Manifest)
    (hfit : m.hosts.length < 2 ^ 32) (hnd : (m.hosts.map (·.hostId)).Nodup)
    (hsec : (m.flows.map sectionOf).Pairwise (· ≤ ·))
    (explicit : List ExplicitKey) (sets : List SetKey)
    (rows : List FlowSpec.Row) (finish : Xoshiro256)
    (hasm : FlowSpec.Assembly guardCalls (manifestPopulation m) explicit sets
      (Xoshiro256.seedFromU64 m.seed) rows finish)
    (hempty : m.emptyRandomSets =
      (sets.filter (fun k => k.count == 0 && k.pairing == .random)).length)
    (hrep : ∃ es members,
      rows = explicitRows es ++ members ∧
      List.Forall₂ RepresentsFlowDecl (m.flows.filter (fun f => sectionOf f == 1)) members) :
    checkFlowSets m = .ok () := by
  rw [checkFlowSets_iff m hfit hnd]
  refine ⟨hsec, ?_⟩
  obtain ⟨es, ks, members, _, hord_ks, hst, hrows⟩ := hasm.publication
  obtain ⟨es', members', hrows', hfor⟩ := hrep
  have hmem_eq : members = members' := by
    -- explicitRows es contains only `.explicit`, while `members` and `members'` contain only `.member`
    have hnot_exp : ∀ (l : List FlowSpec.Row), (∀ r ∈ l, ∀ e d, r ≠ .explicit e d) →
        ∀ a b, (∀ r ∈ a, ∃ e d, r = .explicit e d) → (∀ r ∈ b, ∃ e d, r = .explicit e d) →
        ∀ l', (∀ r ∈ l', ∀ e d, r ≠ .explicit e d) → a ++ l = b ++ l' → l = l' := by
      intro l hl a b ha hb l' hl' heq
      have hfa : (a ++ l).filter (fun r => match r with | .explicit .. => false | .member .. => true) = l := by
        rw [List.filter_append]
        have h1 : a.filter (fun r => match r with | .explicit .. => false | .member .. => true) = [] := by
          rw [List.filter_eq_nil_iff]; intro r hr; obtain ⟨e, d, rfl⟩ := ha r hr; simp
        have h2 : l.filter (fun r => match r with | .explicit .. => false | .member .. => true) = l := by
          rw [List.filter_eq_self]; intro row hrow; cases row with
          | explicit e d => exact absurd rfl (hl _ hrow e d)
          | member _ _ _ _ => rfl
        rw [h1, h2, List.nil_append]
      have hfb : (b ++ l').filter (fun r => match r with | .explicit .. => false | .member .. => true) = l' := by
        rw [List.filter_append]
        have h1 : b.filter (fun r => match r with | .explicit .. => false | .member .. => true) = [] := by
          rw [List.filter_eq_nil_iff]; intro r hr; obtain ⟨e, d, rfl⟩ := hb r hr; simp
        have h2 : l'.filter (fun r => match r with | .explicit .. => false | .member .. => true) = l' := by
          rw [List.filter_eq_self]; intro row hrow; cases row with
          | explicit e d => exact absurd rfl (hl' _ hrow e d)
          | member _ _ _ _ => rfl
        rw [h1, h2, List.nil_append]
      rw [← hfa, ← hfb, heq]
    have hst_mem : ∀ {xs r0 rs r1}, FlowSpec.Stream guardCalls (manifestPopulation m) xs r0 rs r1 →
        ∀ r ∈ rs, ∀ e d, r ≠ .explicit e d := by
      intro xs r0 rs r1 h
      induction h with
      | empty => intro _ h; cases h
      | next _ _ ih =>
        rename_i k d ps _ _
        intro r hr e d'
        rcases List.mem_append.mp hr with h1 | h2
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h1
          simp [memberRows] at heq; rw [← heq]; intro h; cases h
        · exact ih r h2 e d'
    have hfor_mem : ∀ r ∈ members', ∀ e d, r ≠ .explicit e d := by
      intro r hr e d heq; subst heq
      obtain ⟨hlen, hall⟩ := forall₂_getElem_iff.mp hfor
      obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
      have hbad := hall i (by omega) hi
      rw [hri] at hbad
      exact hbad
    have hexp_all : ∀ xs r, r ∈ explicitRows xs → ∃ e d, r = .explicit e d := by
      intro xs r hr
      rw [explicitRows, List.mem_map] at hr
      obtain ⟨⟨e, d⟩, _, rfl⟩ := hr
      exact ⟨e, d, rfl⟩
    exact hnot_exp members (hst_mem hst) (explicitRows es) (explicitRows es')
      (hexp_all es) (hexp_all es') members' hfor_mem (hrows.symm.trans hrows')
  subst hmem_eq
  by_cases hsets : sets = []
  · subst hsets
    have hks_nil : ks = [] := (List.Perm.nil_eq hord_ks.1.symm).symm
    subst hks_nil
    cases hst
    have hlen := hfor.length_eq
    simp only [List.length_nil] at hlen
    left
    exact ⟨List.length_eq_zero_iff.mp hlen, by simpa using hempty⟩
  · have h2_pop : 2 ≤ (manifestPopulation m).hosts.length := hasm.enough hsets
    have h2 : 2 ≤ m.hosts.length := by
      have hlen : (allHostsOf m.hosts).toList.length = m.hosts.length := by
        simpa using (allHostsOf_perm m.hosts).length_eq
      change 2 ≤ (allHostsOf m.hosts).toList.length at h2_pop
      omega
    have hempty_ks : m.emptyRandomSets =
        (ks.filter (fun k => k.count == 0 && k.pairing == .random)).length := by
      rw [hempty]
      exact (hord_ks.1.filter _).length_eq.symm
    obtain ⟨rng1, hrep_rng, hst_pos⟩ := stream_split_zero_prefix m h2 hfit hnd [] ks
      (Xoshiro256.seedFromU64 m.seed) finish members hord_ks.2 (fun _ h => by cases h) hst
    right
    refine ⟨h2, rng1, ks.filter (fun k => decide (0 < k.count)), members, finish,
      hempty_ks ▸ hrep_rng,
      fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2,
      hord_ks.2.sublist List.filter_sublist, hst_pos, hfor⟩

end EndpointGuard
