import Proof.Shortest.Guard
import Proof.Rail.Spec
import Proof.Shortest.GuardStep

/-!
# LeanGuard bridge for SimAI ECMP (C2)

Bridges `lean/LeanGuard/Days/EcmpEventLog.lean` (`rotl32`, `murmur3SimAi`, `simaiNodeIp`,
`simaiSport`, `simaiDport`, `railAswOf`, `simaiDataHash`, `simaiFeedbackHash`,
`verifyFabric`, `computeFlowRoutes`) to `RailSpec` (`rotl`, `ecmpHash`, `nodeIp`, `sport`,
`dport`, `Fabric.aswOf`, `Fabric.attachments`, `Fabric.cables`, `Fabric.nextHops`,
`Fabric.dataPath`, `Fabric.feedbackPath`, `Fabric.routes`).

Exact domain of agreement:
- Spectrum-X manifests satisfying `SpectrumXValid f` (`gpus, perServer, nicsPerAsw, psws > 0`,
  `gpus % perServer = 0`, `gpus ≤ segment ∨ gpus % segment = 0`, `asws = f.asws`),
  `f.gpus + f.servers + f.asws < 2^32` (32-bit SimAI node ID seed bound checked by
  `RailSpec.Config.accept`), `checkFlowSets m = .ok ()`, and contiguous `flowId = 0, 1, ...`.

Remainder (recorded without widening LeanGuard):
- `verifyFabric` does not re-check the `< 2^32` overflow bounds or positive link rates/delays/token
  checked by `RailSpec.Config.accept` (the manifest schema carries topology counts, not rates/delays).
- `computeFlowRoutes` also runs `checkFlowSets m` (bridged separately in `Proof.Endpoints.Guard`)
  and requires contiguous flow IDs, whereas `RailSpec.Fabric.routes` operates on a plain sequence
  of `Option (Nat × Nat)` routed pairs.
-/

namespace RailGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestGuard RailSpec

open private verifyFabric computeReverseDistances shortestNextSwitches
  pickCandidate materializeHops computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

/-! ## 1. Exact Murmur3, IP, port, and ASW arithmetic bridges -/

theorem rotl32_val (x r : UInt32) (hr0 : 0 < r.toNat) (hr32 : r.toNat < 32) :
    (rotl32 x r).toNat = RailSpec.rotl x.toNat r.toNat := by
  unfold rotl32 RailSpec.rotl RailSpec.word
  have hMod1 : r.toNat % 32 = r.toNat := Nat.mod_eq_of_lt hr32
  have hSub : (32 - r : UInt32).toNat = 32 - r.toNat := by
    have hLe : r ≤ (32 : UInt32) := Nat.le_of_lt hr32
    exact UInt32.toNat_sub_of_le (32 : UInt32) r hLe
  have hMod2 : (32 - r : UInt32).toNat % 32 = 32 - r.toNat := by
    rw [hSub]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, hMod1, hMod2]

private theorem murmur_step_val' (h k : UInt32) (hn kn : Nat) (hh : h.toNat = hn) (hk : k.toNat = kn) :
    (let k := k * 0xcc9e2d51
     let k := rotl32 k 15
     let k := k * 0x1b873593
     let h := h ^^^ k
     let h := rotl32 h 13
     h + (h <<< 2) + 0xe6546b64 : UInt32).toNat =
    RailSpec.block hn kn := by
  have mul1 : ∀ x : UInt32, ∀ n, x.toNat = n →
      (x * (0xcc9e2d51 : UInt32)).toNat = n * 0xcc9e2d51 % RailSpec.word := by
    intro x n hx; subst hx; have hc : (0xcc9e2d51 : UInt32).toNat = 0xcc9e2d51 := rfl
    rw [UInt32.toNat_mul, hc]; rfl
  have rot15 : ∀ x : UInt32, ∀ n, x.toNat = n → (rotl32 x 15).toNat = RailSpec.rotl n 15 := by
    intro x n hx; subst hx; exact rotl32_val x 15 (by decide) (by decide)
  have mul2 : ∀ x : UInt32, ∀ n, x.toNat = n →
      (x * (0x1b873593 : UInt32)).toNat = n * 0x1b873593 % RailSpec.word := by
    intro x n hx; subst hx; have hc : (0x1b873593 : UInt32).toNat = 0x1b873593 := rfl
    rw [UInt32.toNat_mul, hc]; rfl
  have xorV : ∀ x y : UInt32, ∀ xn yn, x.toNat = xn → y.toNat = yn → (x ^^^ y).toNat = xn ^^^ yn := by
    intro x y xn yn hx hy; subst hx; subst hy; exact UInt32.toNat_xor x y
  have rot13 : ∀ x : UInt32, ∀ n, x.toNat = n → (rotl32 x 13).toNat = RailSpec.rotl n 13 := by
    intro x n hx; subst hx; exact rotl32_val x 13 (by decide) (by decide)
  have fin : ∀ u : UInt32, ∀ n, u.toNat = n →
      (u + (u <<< (2 : UInt32)) + (0xe6546b64 : UInt32)).toNat =
        (n + ((n <<< 2) % RailSpec.word + 0xe6546b64) % RailSpec.word) % RailSpec.word := by
    intro u n hu; subst hu
    have h2 : (2 : UInt32).toNat % 32 = 2 := rfl
    have hC : (0xe6546b64 : UInt32).toNat = 0xe6546b64 := rfl
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_shiftLeft, h2, hC]
    change (((u.toNat + (u.toNat <<< 2) % RailSpec.word) % RailSpec.word) + 0xe6546b64) % RailSpec.word = _
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  exact fin _ _ (rot13 _ _ (xorV h _ hn _ hh (mul2 _ _ (rot15 _ _ (mul1 k kn hk)))))

private theorem fmix32_val' (h0 : UInt32) (n0 : Nat) (hh : h0.toNat = n0) :
    (let h := h0 ^^^ (h0 >>> 16)
     let h := h * 0x85ebca6b
     let h := h ^^^ (h >>> 13)
     let h := h * 0xc2b2ae35
     h ^^^ (h >>> 16)).toNat = RailSpec.fmix n0 := by
  have step16 : ∀ x : UInt32, ∀ n, x.toNat = n → (x ^^^ (x >>> 16)).toNat = n ^^^ (n >>> 16) := by
    intro x n hx; subst hx; have hc : (16 : UInt32).toNat % 32 = 16 := rfl
    rw [UInt32.toNat_xor, UInt32.toNat_shiftRight, hc]
  have step13 : ∀ x : UInt32, ∀ n, x.toNat = n → (x ^^^ (x >>> 13)).toNat = n ^^^ (n >>> 13) := by
    intro x n hx; subst hx; have hc : (13 : UInt32).toNat % 32 = 13 := rfl
    rw [UInt32.toNat_xor, UInt32.toNat_shiftRight, hc]
  have mul1 : ∀ x : UInt32, ∀ n, x.toNat = n →
      (x * (0x85ebca6b : UInt32)).toNat = n * 0x85ebca6b % RailSpec.word := by
    intro x n hx; subst hx; have hc : (0x85ebca6b : UInt32).toNat = 0x85ebca6b := rfl
    rw [UInt32.toNat_mul, hc]; rfl
  have mul2 : ∀ x : UInt32, ∀ n, x.toNat = n →
      (x * (0xc2b2ae35 : UInt32)).toNat = n * 0xc2b2ae35 % RailSpec.word := by
    intro x n hx; subst hx; have hc : (0xc2b2ae35 : UInt32).toNat = 0xc2b2ae35 := rfl
    rw [UInt32.toNat_mul, hc]; rfl
  exact step16 _ _ (mul2 _ _ (step13 _ _ (mul1 _ _ (step16 h0 n0 hh))))

private theorem murmur_body_val (step : UInt32 → UInt32 → UInt32)
    (hStep : ∀ h k, (step h k).toNat = RailSpec.block h.toNat k.toNat)
    (w0 w1 w2 seed : UInt32) :
    (let h := step (step (step seed w0) w1) w2
     let h := h ^^^ 12
     let h := h ^^^ (h >>> 16)
     let h := h * 0x85ebca6b
     let h := h ^^^ (h >>> 13)
     let h := h * 0xc2b2ae35
     h ^^^ (h >>> 16)).toNat =
    RailSpec.ecmpHash [w0.toNat, w1.toNat, w2.toNat] seed.toNat := by
  have hEcmp : RailSpec.ecmpHash [w0.toNat, w1.toNat, w2.toNat] seed.toNat =
      RailSpec.fmix (RailSpec.block (RailSpec.block (RailSpec.block seed.toNat w0.toNat) w1.toNat) w2.toNat ^^^ 12) := by
    unfold RailSpec.ecmpHash
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have hLen : 4 * [w0.toNat, w1.toNat, w2.toNat].length = 12 := rfl
    rw [hLen]
  rw [hEcmp]
  have xor12 : ∀ x : UInt32, ∀ n, x.toNat = n → (x ^^^ (12 : UInt32)).toNat = n ^^^ 12 := by
    intro x n hx; subst hx; have hc : (12 : UInt32).toNat = 12 := rfl
    rw [UInt32.toNat_xor, hc]
  have h3 : (step (step (step seed w0) w1) w2).toNat =
      RailSpec.block (RailSpec.block (RailSpec.block seed.toNat w0.toNat) w1.toNat) w2.toNat := by
    rw [hStep, hStep, hStep]
  exact fmix32_val' _ _ (xor12 _ _ h3)

theorem murmur3SimAi_val (w0 w1 w2 seed : UInt32) :
    (murmur3SimAi w0 w1 w2 seed).toNat =
      RailSpec.ecmpHash [w0.toNat, w1.toNat, w2.toNat] seed.toNat :=
  murmur_body_val _ (fun h k => murmur_step_val' h k h.toNat k.toNat rfl rfl) w0 w1 w2 seed

theorem simaiNodeIp_val (id : Nat) : (simaiNodeIp id).toNat = RailSpec.nodeIp id := by
  unfold simaiNodeIp RailSpec.nodeIp RailSpec.word
  rw [UInt32.toNat_ofNat']
  rw [Nat.add_mod, Nat.add_mod (0x0b000001 + _ % _), Nat.add_mod 0x0b000001 (_ % _),
    Nat.mod_mod, ← Nat.add_mod 0x0b000001, ← Nat.add_mod]

theorem simaiSport_eq (k : Nat) : simaiSport k = RailSpec.sport k := rfl

theorem simaiDport_eq : simaiDport = RailSpec.dport := rfl

private theorem succ_mod (i m : Nat) (hm : 0 < m) :
    (i + 1) % m = if i % m + 1 = m then 0 else i % m + 1 := by
  have e : i + 1 = (i % m + 1) + m * (i / m) := by have := Nat.div_add_mod i m; omega
  rw [e, Nat.add_mul_mod_self_left]
  have lt := Nat.mod_lt i hm
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem succ_div (i m : Nat) (hm : 0 < m) :
    (i + 1) / m = if i % m + 1 = m then i / m + 1 else i / m := by
  have e := Nat.div_add_mod (i + 1) m
  have e' := Nat.div_add_mod i m
  have s := succ_mod i m hm
  split
  · rename_i h
    simp only [h, ↓reduceIte] at s
    rw [s] at e
    have : m * ((i + 1) / m) = m * (i / m + 1) := by rw [Nat.mul_add]; omega
    exact Nat.eq_of_mul_eq_mul_left hm this
  · rename_i h
    simp only [h, ↓reduceIte] at s
    rw [s] at e
    have : m * ((i + 1) / m) = m * (i / m) := by omega
    exact Nat.eq_of_mul_eq_mul_left hm this

theorem counters_eq (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw) (i : Nat) :
    f.counters i = (i % f.perServer, i / f.segment, i % f.segment) := by
  have hs : 0 < f.segment := Nat.mul_pos hp hn
  induction i with
  | zero => simp [Fabric.counters]
  | succ i ih =>
    simp only [Fabric.counters, ih]
    rw [succ_mod i f.perServer hp, succ_div i f.segment hs, succ_mod i f.segment hs]
    simp only [Fabric.segment]
    by_cases h1 : i % f.perServer + 1 = f.perServer <;>
      by_cases h2 : i % (f.perServer * f.nicsPerAsw) + 1 = f.perServer * f.nicsPerAsw <;>
      simp [h1, h2]

theorem railAswOf_eq (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw) (gpu : Nat) :
    railAswOf f.perServer f.nicsPerAsw gpu = f.aswOf gpu := by
  simp only [railAswOf, Fabric.aswOf, counters_eq f hp hn, Fabric.segment]

theorem aswOf_lt (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw) (i : Nat)
    (hi : i < f.gpus) : f.aswOf i < f.asws := by
  have hs : 0 < f.segment := Nat.mul_pos hp hn
  rw [← railAswOf_eq f hp hn]
  unfold railAswOf
  have q : i / f.segment + 1 ≤ f.segments := by
    simp only [Fabric.segments]
    rw [Nat.le_div_iff_mul_le hs, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self i f.segment
    omega
  have r := Nat.mod_lt i hp
  simp only [Fabric.asws, Fabric.segment] at q ⊢
  have : (i / (f.perServer * f.nicsPerAsw) + 1) * f.perServer ≤ f.segments * f.perServer :=
    Nat.mul_le_mul_right _ q
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem port_pack_lt (a b : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    (a ||| (b <<< 16)) < 2 ^ 32 := by
  apply Nat.or_lt_two_pow
  · omega
  · rw [Nat.shiftLeft_eq]
    have : 2 ^ 32 = 2 ^ 16 * 2 ^ 16 := by decide
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right hb (by decide)

theorem simaiDataHash_val (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw)
    (hNodes : f.gpus + f.servers + f.asws < RailSpec.word)
    (src dst ord : Nat) (hSrc : src < f.gpus) :
    (simaiDataHash f.gpus f.perServer f.nicsPerAsw src dst ord).toNat =
      RailSpec.ecmpHash [RailSpec.nodeIp src, RailSpec.nodeIp dst,
        RailSpec.sport ord ||| (RailSpec.dport <<< 16)] (f.simaiId (f.aswOf src)) := by
  unfold simaiDataHash
  rw [murmur3SimAi_val, simaiNodeIp_val, simaiNodeIp_val, railAswOf_eq f hp hn,
    simaiSport_eq, simaiDport_eq]
  have hAswLt : f.aswOf src < f.asws := aswOf_lt f hp hn src hSrc
  have hSeedLt : f.gpus + f.servers + f.aswOf src < 2 ^ 32 := by
    unfold RailSpec.word at hNodes; omega
  have hW2Lt : (RailSpec.sport ord ||| (RailSpec.dport <<< 16)) < 2 ^ 32 :=
    port_pack_lt _ _ (Nat.mod_lt _ (by decide)) (by decide)
  have hSeed : (UInt32.ofNat (f.gpus + f.gpus / f.perServer + f.aswOf src)).toNat =
      f.simaiId (f.aswOf src) := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hSeedLt
  have hW2 : (UInt32.ofNat (RailSpec.sport ord ||| (RailSpec.dport <<< 16))).toNat =
      RailSpec.sport ord ||| (RailSpec.dport <<< 16) := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hW2Lt
  rw [hSeed, hW2]

theorem simaiFeedbackHash_val (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw)
    (hNodes : f.gpus + f.servers + f.asws < RailSpec.word)
    (src dst ord : Nat) (hDst : dst < f.gpus) :
    (simaiFeedbackHash f.gpus f.perServer f.nicsPerAsw src dst ord).toNat =
      RailSpec.ecmpHash [RailSpec.nodeIp dst, RailSpec.nodeIp src,
        RailSpec.dport ||| (RailSpec.sport ord <<< 16)] (f.simaiId (f.aswOf dst)) := by
  unfold simaiFeedbackHash
  rw [murmur3SimAi_val, simaiNodeIp_val, simaiNodeIp_val, railAswOf_eq f hp hn,
    simaiSport_eq, simaiDport_eq]
  have hAswLt : f.aswOf dst < f.asws := aswOf_lt f hp hn dst hDst
  have hSeedLt : f.gpus + f.servers + f.aswOf dst < 2 ^ 32 := by
    unfold RailSpec.word at hNodes; omega
  have hW2Lt : (RailSpec.dport ||| (RailSpec.sport ord <<< 16)) < 2 ^ 32 :=
    port_pack_lt _ _ (by decide) (Nat.mod_lt _ (by decide))
  have hSeed : (UInt32.ofNat (f.gpus + f.gpus / f.perServer + f.aswOf dst)).toNat =
      f.simaiId (f.aswOf dst) := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hSeedLt
  have hW2 : (UInt32.ofNat (RailSpec.dport ||| (RailSpec.sport ord <<< 16))).toNat =
      RailSpec.dport ||| (RailSpec.sport ord <<< 16) := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hW2Lt
  rw [hSeed, hW2]

/-! ## 2. Spectrum-X fabric model and `verifyFabric` bidirectional bridge -/

/-- Exact structural conditions checked by `verifyFabric` on a Spectrum-X topology. -/
structure SpectrumXValid (f : Fabric) : Prop where
  gpus_pos : 0 < f.gpus
  per_pos : 0 < f.perServer
  nics_pos : 0 < f.nicsPerAsw
  psws_pos : 0 < f.psws
  servers_div : f.gpus % f.perServer = 0
  no_ragged : f.gpus ≤ f.segment ∨ f.gpus % f.segment = 0

/-- Directed physical edges of a Spectrum-X fabric (`attachments` and `cables`, both directions). -/
def railEdge (f : Fabric) (u v : Endpoint) : Prop :=
  (∃ g < f.gpus, (u = .host g ∧ v = .switch (f.aswOf g)) ∨
    (u = .switch (f.aswOf g) ∧ v = .host g)) ∨
  (∃ a p, a < f.asws ∧ p < f.psws ∧
    ((u = .switch a ∧ v = .switch (f.asws + p)) ∨
     (u = .switch (f.asws + p) ∧ v = .switch a)))

/-- `railEdge` matches `RailSpec.Fabric.attachments` and `RailSpec.Fabric.cables`. -/
theorem railEdge_iff_spec (f : Fabric) (u v : Endpoint) :
    railEdge f u v ↔
      (∃ g s, (g, s) ∈ f.attachments ∧
        ((u = .host g ∧ v = .switch s) ∨ (u = .switch s ∧ v = .host g))) ∨
      (∃ a b, ((a, b) ∈ f.cables ∨ (b, a) ∈ f.cables) ∧ u = .switch a ∧ v = .switch b) := by
  simp only [railEdge, Fabric.attachments, Fabric.cables, List.mem_map, List.mem_range,
    List.mem_flatMap, Prod.mk.injEq]
  constructor
  · rintro (⟨g, hg, h⟩ | ⟨a, p, ha, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨g, f.aswOf g, ⟨g, hg, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨a, f.asws + p, Or.inl ⟨a, ha, p, hp, rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inr ⟨f.asws + p, a, Or.inr ⟨a, ha, p, hp, rfl, rfl⟩, rfl, rfl⟩
  · rintro (⟨g, s, ⟨g', hg', rfl, rfl⟩, h⟩ | ⟨a, b, ⟨a', ha', p, hp, rfl, rfl⟩ | ⟨a', ha', p, hp, rfl, rfl⟩, rfl, rfl⟩)
    · exact Or.inl ⟨g', hg', h⟩
    · exact Or.inr ⟨a', p, ha', hp, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨a', p, ha', hp, Or.inr ⟨rfl, rfl⟩⟩

theorem except_ok_bind {α β : Type} (a : α) (k : α → Except String β) :
    (Except.ok a >>= k) = k a := rfl

private theorem spectrumX_hostLoop_spec (hostAttach : Std.HashMap Nat Nat) (gps npa : Nat)
    (gs : List Nat) :
    (forIn gs PUnit.unit (fun g _ =>
      match hostAttach.get? g with
      | some sw =>
        if (sw != railAswOf gps npa g) = true then do
          throw s!"SpectrumX GPU {g} attached to switch {sw}, expected ASW {railAswOf gps npa g}"
          pure (.yield PUnit.unit)
        else pure (.yield PUnit.unit)
      | _ => do
        throw s!"SpectrumX manifest missing GPU host {g}"
        pure (.yield PUnit.unit)) : Except String PUnit) = .ok PUnit.unit ↔
    ∀ g ∈ gs, hostAttach.get? g = some (railAswOf gps npa g) := by
  induction gs with
  | nil => simp [List.forIn_nil, pure, Except.pure]
  | cons g gs ih =>
    rw [List.forIn_cons]
    cases hG : hostAttach.get? g with
    | none =>
      simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq, false_iff]
      intro hAll
      have := hAll g List.mem_cons_self
      rw [hG] at this; cases this
    | some sw =>
      by_cases hNe : (sw != railAswOf gps npa g) = true
      · simp only [hNe, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
          reduceCtorEq, false_iff]
        intro hAll
        have hEq := hAll g List.mem_cons_self
        rw [hG, Option.some.injEq] at hEq
        simp [hEq] at hNe
      · have hEq : sw = railAswOf gps npa g := by simpa using hNe
        subst hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte, pure_bind, ih]
        constructor
        · intro hTail x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hG
          · exact hTail x hx'
        · intro hAll x hx
          exact hAll x (List.mem_cons_of_mem g hx)

private theorem spectrumX_cableInner_spec (a asws : Nat) (ps : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) :
    (forIn ps init (fun p ee =>
      pure (.yield ((ee.insert (.switch a, .switch (asws + p))).insert (.switch (asws + p), .switch a)))) :
      Except String (Std.HashSet (Endpoint × Endpoint))) =
    .ok (ps.foldl (fun ee p =>
      (ee.insert (.switch a, .switch (asws + p))).insert (.switch (asws + p), .switch a)) init) :=
  list_forIn_except_eq_id ps init _

private theorem spectrumX_cableInner_mem (a asws : Nat) (ps : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) (uv : Endpoint × Endpoint) :
    uv ∈ ps.foldl (fun ee p =>
      (ee.insert (.switch a, .switch (asws + p))).insert (.switch (asws + p), .switch a)) init ↔
    uv ∈ init ∨ ∃ p ∈ ps, uv = (.switch a, .switch (asws + p)) ∨ uv = (.switch (asws + p), .switch a) := by
  induction ps generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq]
    constructor
    · rintro ((rfl | rfl | hI) | ⟨p', hp', hEq⟩)
      · exact Or.inr ⟨p, List.mem_cons_self, Or.inr rfl⟩
      · exact Or.inr ⟨p, List.mem_cons_self, Or.inl rfl⟩
      · exact Or.inl hI
      · exact Or.inr ⟨p', List.mem_cons_of_mem p hp', hEq⟩
    · rintro (hI | ⟨p', hp', hEq⟩)
      · exact Or.inl (Or.inr (Or.inr hI))
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · rcases hEq with rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨p', hp'', hEq⟩

private theorem spectrumX_cableOuter_spec (asws psws : Nat) (as_ : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) :
    ∃ out,
      (forIn as_ init (fun a ee => do
        let ee' ← forIn (List.range psws) ee (fun p s =>
          pure (.yield ((s.insert (.switch a, .switch (asws + p))).insert (.switch (asws + p), .switch a))))
        pure (.yield ee')) : Except String (Std.HashSet (Endpoint × Endpoint))) = .ok out ∧
      (∀ uv, uv ∈ out ↔ uv ∈ init ∨
        ∃ a ∈ as_, ∃ p < psws, uv = (.switch a, .switch (asws + p)) ∨ uv = (.switch (asws + p), .switch a)) := by
  induction as_ generalizing init with
  | nil => exact ⟨init, rfl, by simp⟩
  | cons a as_ ih =>
    rw [List.forIn_cons]
    rw [spectrumX_cableInner_spec]
    simp only [bind, Except.bind, except_pure]
    obtain ⟨out, hOut, hMem⟩ := ih _
    refine ⟨out, hOut, fun uv => ?_⟩
    rw [hMem uv, spectrumX_cableInner_mem]
    constructor
    · rintro ((hI | ⟨p, hp, hEq⟩) | ⟨a', ha', p, hp, hEq⟩)
      · exact Or.inl hI
      · exact Or.inr ⟨a, List.mem_cons_self, p, List.mem_range.mp hp, hEq⟩
      · exact Or.inr ⟨a', List.mem_cons_of_mem a ha', p, hp, hEq⟩
    · rintro (hI | ⟨a', ha', p, hp, hEq⟩)
      · exact Or.inl (Or.inl hI)
      · rcases List.mem_cons.mp ha' with rfl | ha''
        · exact Or.inl (Or.inr ⟨p, List.mem_range.mpr hp, hEq⟩)
        · exact Or.inr ⟨a', ha'', p, hp, hEq⟩

private theorem hosts_range_equiv {m : Manifest} {f : Fabric}
    (_hNdId : (m.hosts.map (·.hostId)).Nodup)
    (hLen : m.hosts.length = f.gpus)
    (hHa : ∀ hid sw, (∃ h ∈ m.hosts, h.hostId = hid ∧ h.switchId = sw) →
      ∀ h' ∈ m.hosts, h'.hostId = hid → h'.switchId = sw)
    (hCover : ∀ g < f.gpus, ∃ h ∈ m.hosts, h.hostId = g ∧ h.switchId = f.aswOf g) :
    ∀ h ∈ m.hosts, h.hostId < f.gpus ∧ h.switchId = f.aswOf h.hostId := by
  intro h hh
  have hLt : h.hostId < f.gpus := by
    by_contra hGe
    have hNotIn : h.hostId ∉ List.range f.gpus := by simp [List.mem_range]; omega
    have hSub : h.hostId :: List.range f.gpus ⊆ m.hosts.map (·.hostId) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_map.mpr ⟨h, hh, rfl⟩
      · obtain ⟨h', hh', hId, _⟩ := hCover x (List.mem_range.mp hx')
        exact List.mem_map.mpr ⟨h', hh', hId⟩
    have hNd : (h.hostId :: List.range f.gpus).Nodup :=
      List.nodup_cons.mpr ⟨hNotIn, List.nodup_range⟩
    have hLe := nodup_length_le_of_subset hNd hSub
    simp only [List.length_cons, List.length_range, List.length_map, hLen] at hLe
    omega
  obtain ⟨h', hh', hId', hSw'⟩ := hCover h.hostId hLt
  exact ⟨hLt, (hHa h.hostId (f.aswOf h.hostId) ⟨h', hh', hId', hSw'⟩ h hh rfl)⟩

/-- Soundness of `verifyFabric` for Spectrum-X manifests. -/
theorem verifyFabric_spectrumX_sound (m : Manifest) (gpus gps npa asws psws : Nat)
    (fabric : VerifiedFabric)
    (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws)
    (hOk : verifyFabric m = .ok fabric) :
    let f : Fabric := ⟨gpus, gps, npa, psws⟩
    SpectrumXValid f ∧ asws = f.asws ∧
    FabricModel m (railEdge f) fabric ∧
    (∀ g < f.gpus, fabric.hostAttach.get? g = some (f.aswOf g)) ∧
    (∀ hid sw, fabric.hostAttach.get? hid = some sw → hid < f.gpus ∧ sw = f.aswOf hid) := by
  unfold verifyFabric at hOk
  rw [bind_ok_iff] at hOk
  obtain ⟨⟨ha, hl, lo, ee0⟩, hHostLoop, hRest⟩ := hOk
  obtain ⟨hNdId, hNdLp, _, hHa, hHl, hLo, hEe0⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).1 (ha, hl, lo, ee0) hHostLoop
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, reduceCtorEq, false_or,
    Std.HashSet.not_mem_empty] at hHa hHl hLo hEe0
  rw [hPol, hTopo] at hRest
  dsimp only at hRest
  by_cases hPos : (decide (gpus = 0) || decide (gps = 0) || decide (npa = 0) || decide (psws = 0)) = true
  · simp [hPos, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest
  · simp only [hPos, Bool.false_eq_true, ↓reduceIte] at hRest
    have hGpusPos : 0 < gpus := by
      by_contra h; apply hPos; simp [show gpus = 0 by omega]
    have hGpsPos : 0 < gps := by
      by_contra h; apply hPos; simp [show gps = 0 by omega]
    have hNpaPos : 0 < npa := by
      by_contra h; apply hPos; simp [show npa = 0 by omega]
    have hPswsPos : 0 < psws := by
      by_contra h; apply hPos; simp [show psws = 0 by omega]
    by_cases hDiv : (gpus % gps != 0) = true
    · simp [hDiv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest
    · have hDivEq : gpus % gps = 0 := by simpa using hDiv
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hRest
      by_cases hRag : (decide (gpus > gps * npa) && (gpus % (gps * npa) != 0)) = true
      · simp [hRag, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest
      · have hNoRag : gpus ≤ gps * npa ∨ gpus % (gps * npa) = 0 := by
          by_cases hGt : gpus > gps * npa
          · right
            by_contra hNe
            apply hRag
            simp [hGt, hNe]
          · left; omega
        simp only [hRag, Bool.false_eq_true, ↓reduceIte] at hRest
        set f : Fabric := ⟨gpus, gps, npa, psws⟩
        by_cases hAsw : (asws != ((gpus + gps * npa - 1) / (gps * npa)) * gps) = true
        · simp [hAsw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest
        · have hAswEq : asws = f.asws := by
            have : asws = ((gpus + gps * npa - 1) / (gps * npa)) * gps := by simpa using hAsw
            exact this
          simp only [hAsw, Bool.false_eq_true, ↓reduceIte] at hRest
          by_cases hHLen : (m.hosts.length != gpus) = true
          · simp [hHLen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest
          · have hLenEq : m.hosts.length = gpus := by simpa using hHLen
            simp only [hHLen, Bool.false_eq_true, ↓reduceIte] at hRest
            rw [bind_ok_iff] at hRest
            obtain ⟨uUnit, hHostCheck, hRest2⟩ := hRest
            cases uUnit
            have hAttachAll : ∀ g < f.gpus, ha.get? g = some (f.aswOf g) := by
              intro g hg
              have := (spectrumX_hostLoop_spec ha gps npa (List.range gpus)).mp hHostCheck g
                (List.mem_range.mpr hg)
              rwa [railAswOf_eq f hGpsPos hNpaPos g] at this
            obtain ⟨ee, hCableLoop, hCableMem⟩ := spectrumX_cableOuter_spec asws psws (List.range asws) ee0
            rw [hCableLoop, except_ok_bind, bind_ok_iff] at hRest2
            obtain ⟨out, hLinkLoop, hRest3⟩ := hRest2
            by_cases hNe : (out.2.2.1.size != ee.size) = true
            · simp [hNe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest3
            · have hSz : out.2.2.1.size = ee.size := by simpa using hNe
              simp only [hNe, Bool.false_eq_true, ↓reduceIte, except_pure, Except.ok.injEq] at hRest3
              subst hRest3
              have hCover : ∀ g < f.gpus, ∃ h ∈ m.hosts, h.hostId = g ∧ h.switchId = f.aswOf g :=
                fun g hg => (hHa g (f.aswOf g)).mp (hAttachAll g hg)
              have hUniq : ∀ hid sw, (∃ h ∈ m.hosts, h.hostId = hid ∧ h.switchId = sw) →
                  ∀ h' ∈ m.hosts, h'.hostId = hid → h'.switchId = sw := by
                intro hid sw hEx h' hh' hId'
                have h1 := (hHa hid sw).mpr hEx
                have h2 := (hHa hid h'.switchId).mpr ⟨h', hh', hId', rfl⟩
                rw [h1, Option.some.injEq] at h2
                exact h2.symm
              have hHostsRange := hosts_range_equiv hNdId hLenEq hUniq hCover
              have hEdgeEquiv : ∀ uv, uv ∈ ee ↔ railEdge f uv.1 uv.2 := by
                intro ⟨u, v⟩
                rw [hCableMem (u, v), hEe0 (u, v)]
                simp only [railEdge, List.mem_range, Prod.mk.injEq, hAswEq]
                constructor
                · rintro (⟨h, hh, hEq | hEq⟩ | ⟨a, haLt, p, hpLt, hEq | hEq⟩)
                  · obtain ⟨hLt, hSwEq⟩ := hHostsRange h hh
                    exact Or.inl ⟨h.hostId, hLt, Or.inl (by simpa [hSwEq] using hEq)⟩
                  · obtain ⟨hLt, hSwEq⟩ := hHostsRange h hh
                    exact Or.inl ⟨h.hostId, hLt, Or.inr (by simpa [hSwEq] using hEq)⟩
                  · exact Or.inr ⟨a, p, haLt, hpLt, Or.inl hEq⟩
                  · exact Or.inr ⟨a, p, haLt, hpLt, Or.inr hEq⟩
                · rintro (⟨g, hg, hEq | hEq⟩ | ⟨a, p, haLt, hpLt, hEq | hEq⟩)
                  · obtain ⟨h, hh, rfl, hSwEq⟩ := hCover g hg
                    exact Or.inl ⟨h, hh, Or.inl (by simpa [hSwEq] using hEq)⟩
                  · obtain ⟨h, hh, rfl, hSwEq⟩ := hCover g hg
                    exact Or.inl ⟨h, hh, Or.inr (by simpa [hSwEq] using hEq)⟩
                  · exact Or.inr ⟨a, haLt, p, hpLt, Or.inl hEq⟩
                  · exact Or.inr ⟨a, haLt, p, hpLt, Or.inr hEq⟩
              have hModel := finish_verifyFabric hNdId hNdLp hHa hHl hLo hEdgeEquiv hLinkLoop hSz
              refine ⟨⟨hGpusPos, hGpsPos, hNpaPos, hPswsPos, hDivEq, hNoRag⟩, hAswEq, hModel,
                hAttachAll, fun hid sw hG => ?_⟩
              obtain ⟨h, hh, rfl, rfl⟩ := (hHa hid sw).mp hG
              exact hHostsRange h hh

/-- Completeness of `verifyFabric` for well-formed Spectrum-X manifests. -/
theorem verifyFabric_spectrumX_complete (m : Manifest) (gpus gps npa asws psws : Nat)
    (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws)
    (hValid : SpectrumXValid ⟨gpus, gps, npa, psws⟩)
    (hAswEq : asws = (⟨gpus, gps, npa, psws⟩ : Fabric).asws)
    (hNdHostId : (m.hosts.map (·.hostId)).Nodup)
    (hNdHostLp : (m.hosts.map (·.hostLp)).Nodup)
    (hHostLen : m.hosts.length = gpus)
    (hHostCover : ∀ g < gpus, ∃ h ∈ m.hosts, h.hostId = g ∧
      h.switchId = (⟨gpus, gps, npa, psws⟩ : Fabric).aswOf g)
    (hIdNd : (m.links.map (·.linkId)).Nodup)
    (hEpNd : (m.links.map fun l => (l.src, l.dst)).Nodup)
    (hSwLpNd : ((m.links.filter fun l => match l.src with | .switch _ => true | .host _ => false).map (·.sendingLp)).Nodup)
    (hSwLpDisj : ∀ l ∈ m.links, ∀ sw, l.src = .switch sw → ∀ h ∈ m.hosts, l.sendingLp ≠ h.hostLp)
    (hHostLink : ∀ l ∈ m.links, ∀ hid, l.src = .host hid → ∃ h ∈ m.hosts, h.hostId = hid ∧ h.hostLp = l.sendingLp)
    (hLinksSub : ∀ l ∈ m.links, railEdge ⟨gpus, gps, npa, psws⟩ l.src l.dst)
    (hLinksCov : ∀ u v, railEdge ⟨gpus, gps, npa, psws⟩ u v → ∃ l ∈ m.links, l.src = u ∧ l.dst = v) :
    ∃ fabric, verifyFabric m = .ok fabric ∧ FabricModel m (railEdge ⟨gpus, gps, npa, psws⟩) fabric := by
  set f : Fabric := ⟨gpus, gps, npa, psws⟩
  have hHostInit : ∀ h ∈ m.hosts,
      (!({} : Std.HashMap Nat Nat).contains h.hostId) = true ∧
      (!({} : Std.HashMap Nat Endpoint).contains h.hostLp) = true := by simp
  obtain ⟨⟨ha, hl, lo, ee0⟩, hHostLoop⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).2 hNdHostId hNdHostLp hHostInit
  obtain ⟨_, _, _, hHa, hHl, hLo, hEe0⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).1 (ha, hl, lo, ee0) hHostLoop
  have hEmpG : ∀ {α β : Type} [BEq α] [Hashable α] (k : α),
      ({} : Std.HashMap α β).get? k = none := fun k => by
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
  simp only [hEmpG, reduceCtorEq, false_or, Std.HashSet.not_mem_empty] at hHa hHl hLo hEe0
  have hHostCheck := (spectrumX_hostLoop_spec ha gps npa (List.range gpus)).mpr (by
    intro g hg
    rw [railAswOf_eq f hValid.per_pos hValid.nics_pos g]
    exact (hHa g (f.aswOf g)).mpr (hHostCover g (List.mem_range.mp hg)))
  obtain ⟨ee, hCableLoop, hCableMem⟩ := spectrumX_cableOuter_spec asws psws (List.range asws) ee0
  have hUniq : ∀ hid sw, (∃ h ∈ m.hosts, h.hostId = hid ∧ h.switchId = sw) →
      ∀ h' ∈ m.hosts, h'.hostId = hid → h'.switchId = sw := by
    intro hid sw hEx h' hh' hId'
    have h1 := (hHa hid sw).mpr hEx
    have h2 := (hHa hid h'.switchId).mpr ⟨h', hh', hId', rfl⟩
    rw [h1, Option.some.injEq] at h2
    exact h2.symm
  have hHostsRange := hosts_range_equiv (f := f) hNdHostId hHostLen hUniq hHostCover
  have hEdgeEquiv : ∀ uv, uv ∈ ee ↔ railEdge f uv.1 uv.2 := by
    intro ⟨u, v⟩
    rw [hCableMem (u, v), hEe0 (u, v)]
    simp only [railEdge, List.mem_range, Prod.mk.injEq, hAswEq]
    constructor
    · rintro (⟨h, hh, hEq | hEq⟩ | ⟨a, haLt, p, hpLt, hEq | hEq⟩)
      · obtain ⟨hLt, hSwEq⟩ := hHostsRange h hh
        exact Or.inl ⟨h.hostId, hLt, Or.inl (by simpa [hSwEq] using hEq)⟩
      · obtain ⟨hLt, hSwEq⟩ := hHostsRange h hh
        exact Or.inl ⟨h.hostId, hLt, Or.inr (by simpa [hSwEq] using hEq)⟩
      · exact Or.inr ⟨a, p, haLt, hpLt, Or.inl hEq⟩
      · exact Or.inr ⟨a, p, haLt, hpLt, Or.inr hEq⟩
    · rintro (⟨g, hg, hEq | hEq⟩ | ⟨a, p, haLt, hpLt, hEq | hEq⟩)
      · obtain ⟨h, hh, rfl, hSwEq⟩ := hHostCover g hg
        exact Or.inl ⟨h, hh, Or.inl (by simpa [hSwEq] using hEq)⟩
      · obtain ⟨h, hh, rfl, hSwEq⟩ := hHostCover g hg
        exact Or.inl ⟨h, hh, Or.inr (by simpa [hSwEq] using hEq)⟩
      · exact Or.inr ⟨a, haLt, p, hpLt, Or.inl hEq⟩
      · exact Or.inr ⟨a, haLt, p, hpLt, Or.inr hEq⟩
  obtain ⟨out, hLinkLoop, hOutSz⟩ := verifyLinkLoop_complete hl ee m.links (lo, {}, {}, {}, {}, {})
    hIdNd hEpNd hSwLpNd (by simp) (by simp)
    (fun l hlM => (hEdgeEquiv (l.src, l.dst)).mpr (hLinksSub l hlM))
    (fun l hlM hid hSrc => by
      obtain ⟨h, hh, rfl, hLp⟩ := hHostLink l hlM hid hSrc
      exact (hHl h.hostId l.sendingLp).mpr ⟨h, hh, rfl, hLp⟩)
    (fun l hlM sw hSrc => by
      simp only [Bool.not_eq_true']
      cases hC : lo.contains l.sendingLp with
      | false => rfl
      | true =>
        obtain ⟨ep, hEp⟩ := Option.isSome_iff_exists.mp (by rw [← hm_contains_iff_isSome lo]; exact hC)
        obtain ⟨h, hh, hLp, _⟩ := (hLo l.sendingLp ep).mp hEp
        exact absurd hLp.symm (hSwLpDisj l hlM sw hSrc h hh))
  have hSub1 : (m.links.map fun l => (l.src, l.dst)) ⊆ ee.toList := by
    intro uv huv
    obtain ⟨l, hlM, rfl⟩ := List.mem_map.mp huv
    exact Std.HashSet.mem_toList.mpr ((hEdgeEquiv _).mpr (hLinksSub l hlM))
  have hSub2 : ee.toList ⊆ (m.links.map fun l => (l.src, l.dst)) := by
    intro uv huv
    obtain ⟨l, hlM, hS, hD⟩ := hLinksCov uv.1 uv.2 ((hEdgeEquiv uv).mp (Std.HashSet.mem_toList.mp huv))
    exact List.mem_map.mpr ⟨l, hlM, by rcases uv with ⟨u, v⟩; simp [hS, hD]⟩
  have hEeNd : ee.toList.Nodup :=
    (Std.HashSet.distinct_toList (m := ee)).imp fun h hEq => by subst hEq; simp at h
  have hLe1 := nodup_length_le_of_subset hEpNd hSub1
  have hLe2 := nodup_length_le_of_subset hEeNd hSub2
  rw [List.length_map, Std.HashSet.length_toList] at hLe1 hLe2
  have hSzEq : out.2.2.1.size = ee.size := by
    rw [hOutSz, Std.HashMap.size_empty, Nat.zero_add]; omega
  have hPosF : (decide (gpus = 0) || decide (gps = 0) || decide (npa = 0) || decide (psws = 0)) = false := by
    have h1 : 0 < gpus := hValid.gpus_pos
    have h2 : 0 < gps := hValid.per_pos
    have h3 : 0 < npa := hValid.nics_pos
    have h4 : 0 < psws := hValid.psws_pos
    simp [show gpus ≠ 0 by omega, show gps ≠ 0 by omega, show npa ≠ 0 by omega, show psws ≠ 0 by omega]
  have hDivF : (gpus % gps != 0) = false := by simpa [f] using hValid.servers_div
  have hRagF : (decide (gpus > gps * npa) && (gpus % (gps * npa) != 0)) = false := by
    rcases hValid.no_ragged with hLe | hEq
    · have hLe' : gpus ≤ gps * npa := by simpa [f, Fabric.segment] using hLe
      have : ¬ gpus > gps * npa := by omega
      simp [this]
    · have hEq' : gpus % (gps * npa) = 0 := by simpa [f, Fabric.segment] using hEq
      simp [hEq']
  have hAswF : (asws != ((gpus + gps * npa - 1) / (gps * npa)) * gps) = false := by
    simpa [f, Fabric.asws, Fabric.segments, Fabric.segment] using hAswEq
  have hLenF : (m.hosts.length != gpus) = false := by simpa using hHostLen
  have hVer : verifyFabric m = .ok
      { hostAttach := ha, hostLp := hl, linkById := out.2.1, linkByEndpoints := out.2.2.1,
        lpOwner := out.1, switchLpEgress := out.2.2.2.1, fwdAdj := out.2.2.2.2.1,
        revAdj := out.2.2.2.2.2 } := by
    unfold verifyFabric
    rw [bind_ok_iff]
    refine ⟨(ha, hl, lo, ee0), hHostLoop, ?_⟩
    simp only [hPol, hTopo, hPosF, hDivF, hRagF, hAswF, hLenF, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok_iff]
    refine ⟨PUnit.unit, hHostCheck, ?_⟩
    rw [bind_ok_iff]
    refine ⟨ee, hCableLoop, ?_⟩
    rw [bind_ok_iff]
    refine ⟨out, hLinkLoop, ?_⟩
    simp only [hSzEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, except_pure]
  exact ⟨_, hVer, finish_verifyFabric hNdHostId hNdHostLp hHa hHl hLo hEdgeEquiv hLinkLoop hSzEq⟩

/-! ## 3. Exact closed-form reverse BFS distances and next-hop sets on Spectrum-X -/

private theorem railEdge_host_dst (f : Fabric) (dst : Nat) (hDst : dst < f.gpus) (u : Endpoint) :
    railEdge f u (.host dst) ↔ u = .switch (f.aswOf dst) := by
  constructor
  · rintro (⟨g, _, ⟨_, h2⟩ | ⟨rfl, h2⟩⟩ | ⟨_, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
    · cases h2
    · cases h2; rfl
    · cases h2
    · cases h2
  · rintro rfl
    exact Or.inl ⟨dst, hDst, Or.inr ⟨rfl, rfl⟩⟩

private theorem railEdge_switch_asw (f : Fabric) (_hp : 0 < f.perServer) (_hn : 0 < f.nicsPerAsw)
    (b : Nat) (hb : b < f.asws) (x : Nat) :
    railEdge f (.switch x) (.switch b) ↔ ∃ p < f.psws, x = f.asws + p := by
  constructor
  · rintro (⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨a, p, ha, hpp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · cases h1
    · cases h2
    · cases h2; omega
    · cases h1; exact ⟨p, hpp, rfl⟩
  · rintro ⟨p, hpp, rfl⟩
    exact Or.inr ⟨b, p, hb, hpp, Or.inr ⟨rfl, rfl⟩⟩

private theorem railEdge_switch_psw (f : Fabric) (p : Nat) (hpp : p < f.psws) (x : Nat) :
    railEdge f (.switch x) (.switch (f.asws + p)) ↔ x < f.asws := by
  constructor
  · rintro (⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨a, p', ha, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · cases h1
    · cases h2
    · cases h1; exact ha
    · cases h2; omega
  · intro hx
    exact Or.inr ⟨x, p, hx, hpp, Or.inl ⟨rfl, rfl⟩⟩

theorem rail_minDist_asw_dst (f : Fabric) (dst : Nat) (hDst : dst < f.gpus) :
    MinDist (railEdge f) (.switch (f.aswOf dst)) (.host dst) 1 := by
  refine ⟨.step ((railEdge_host_dst f dst hDst _).mpr rfl) .refl, ?_⟩
  intro k hk
  cases hk with
  | step _ _ => omega

theorem rail_minDist_psw (f : Fabric) (hV : SpectrumXValid f) (dst p : Nat)
    (hDst : dst < f.gpus) (hp : p < f.psws) :
    MinDist (railEdge f) (.switch (f.asws + p)) (.host dst) 2 := by
  have hbLt : f.aswOf dst < f.asws := aswOf_lt f hV.per_pos hV.nics_pos dst hDst
  refine ⟨.step ((railEdge_switch_asw f hV.per_pos hV.nics_pos _ hbLt _).mpr ⟨p, hp, rfl⟩)
      (.step ((railEdge_host_dst f dst hDst _).mpr rfl) .refl), ?_⟩
  intro k hk
  cases hk with
  | step hE hR =>
    cases hR with
    | refl =>
      have hEq := (railEdge_host_dst f dst hDst _).mp hE
      injection hEq with hEq'; omega
    | step _ _ => omega

theorem rail_minDist_other_asw (f : Fabric) (hV : SpectrumXValid f) (dst a : Nat)
    (hDst : dst < f.gpus) (ha : a < f.asws) (hNe : a ≠ f.aswOf dst) :
    MinDist (railEdge f) (.switch a) (.host dst) 3 := by
  have hbLt : f.aswOf dst < f.asws := aswOf_lt f hV.per_pos hV.nics_pos dst hDst
  refine ⟨.step ((railEdge_switch_psw f 0 hV.psws_pos a).mpr ha)
      (.step ((railEdge_switch_asw f hV.per_pos hV.nics_pos _ hbLt _).mpr ⟨0, hV.psws_pos, rfl⟩)
      (.step ((railEdge_host_dst f dst hDst _).mpr rfl) .refl)), ?_⟩
  intro k hk
  cases hk with
  | step hE1 hR1 =>
    cases hR1 with
    | refl =>
      have hEq := (railEdge_host_dst f dst hDst _).mp hE1
      cases hEq; exact absurd rfl hNe
    | step hE2 hR2 =>
      cases hR2 with
      | refl =>
        have hMid := (railEdge_host_dst f dst hDst _).mp hE2
        subst hMid
        obtain ⟨p, _, hEq⟩ := (railEdge_switch_asw f hV.per_pos hV.nics_pos _ hbLt a).mp hE1
        omega
      | step _ _ => omega

/-- Exact descending PSW next-hop set returned by `shortestNextSwitches` at any non-destination ASW. -/
theorem rail_next_psws {m : Manifest} {f : Fabric} {fabric : VerifiedFabric}
    (hV : SpectrumXValid f) (hModel : FabricModel m (railEdge f) fabric)
    (dst a : Nat) (hDst : dst < f.gpus) (ha : a < f.asws) (hNe : a ≠ f.aswOf dst) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host dst)) a true =
      .ok f.nextHops.toArray := by
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host dst)
  apply shortestNextSwitches_eq (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (rail_minDist_other_asw f hV dst a hDst ha hNe)
  · intro w
    simp only [Fabric.nextHops, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Or.inr ⟨a, p, ha, hp, Or.inl ⟨rfl, rfl⟩⟩, rail_minDist_psw f hV dst p hDst hp⟩
    · rintro ⟨hEdge, _⟩
      rcases hEdge with ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨a', p, _, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · cases h1
      · cases h2
      · cases h2; exact ⟨p, hp, rfl⟩
      · cases h1; omega
  · simp only [↓reduceIte, Fabric.nextHops]
    have hRev : (List.range f.psws).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    exact List.pairwise_map.mpr (hRev.imp fun h => by omega)
  · simp only [Fabric.nextHops, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff,
      List.range_eq_nil]
    have := hV.psws_pos; omega

/-- Exact unique destination-ASW next hop returned by `shortestNextSwitches` at any PSW. -/
theorem rail_next_dstAsw {m : Manifest} {f : Fabric} {fabric : VerifiedFabric}
    (hV : SpectrumXValid f) (hModel : FabricModel m (railEdge f) fabric)
    (dst p : Nat) (hDst : dst < f.gpus) (hp : p < f.psws) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host dst)) (f.asws + p) true =
      .ok #[f.aswOf dst] := by
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host dst)
  have hbLt : f.aswOf dst < f.asws := aswOf_lt f hV.per_pos hV.nics_pos dst hDst
  have hRes := shortestNextSwitches_eq (descending := true) (expected := [f.aswOf dst])
    (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (rail_minDist_psw f hV dst p hDst hp)
    (by
      intro w
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Or.inr ⟨f.aswOf dst, p, hbLt, hp, Or.inr ⟨rfl, rfl⟩⟩,
          rail_minDist_asw_dst f dst hDst⟩
      · rintro ⟨_, hMin1⟩
        obtain ⟨_, u, hu0, hE⟩ := minDist_succ_iff.mp hMin1
        have huEq : u = .host dst := minDist_zero_iff.mp hu0
        subst huEq
        have := (railEdge_host_dst f dst hDst _).mp hE
        cases this; rfl)
    (by simp)
    (List.cons_ne_nil _ _)
  exact hRes

/-! ## 4. Single-flow and end-to-end `computeFlowRoutes` ↔ `RailSpec.Fabric.routes` bridge -/

-- The proofs treat a hash as an opaque number. Unfolding one exhausts memory.
attribute [local irreducible] RailSpec.ecmpHash simaiDataHash simaiFeedbackHash

/-- The checker's PSW choice from a hash equal to the spec's is the spec's PSW. -/
theorem pick_psw {f : Fabric} (hP : 0 < f.psws) (s : Nat) (words : List Nat) (h : Nat)
    (label : String) (hh : h = ecmpHash words (f.simaiId s)) :
    ∃ p < f.psws, f.pick s words = f.asws + p ∧
      pickCandidate f.nextHops.toArray (h % f.nextHops.toArray.size) label = .ok (f.asws + p) := by
  subst hh
  unfold Fabric.pick
  generalize ecmpHash words (f.simaiId s) = e
  have hSz : f.nextHops.toArray.size = f.nextHops.length := List.size_toArray
  have hLt : e % f.nextHops.length < f.nextHops.length :=
    Nat.mod_lt _ (by simpa [Fabric.nextHops] using hP)
  have hMem := List.getElem_mem hLt
  generalize hx : f.nextHops[e % f.nextHops.length] = x at hMem
  obtain ⟨p, hp, rfl⟩ : ∃ p < f.psws, f.asws + p = x := by
    simpa only [Fabric.nextHops, List.mem_map, List.mem_reverse, List.mem_range] using hMem
  refine ⟨p, hp, ?_, ?_⟩
  · rw [getElem!_pos f.nextHops _ hLt, hx]
  · rw [pickCandidate_eq _ _ _ (by rw [hSz]; exact hLt), ← hx]
    simp

/-- Exact agreement for a single routed flow `(src, dst)` at ordinal `ord`: `computeFlowRoutes`'s
forward and reverse switch selection produces `f.dataPath src dst ord` and
`f.feedbackPath src dst ord`, and `materializeHops` succeeds on both with the exact
`RailSpec.links` endpoint pairs. -/
theorem rail_single_flow_agrees {m : Manifest} {f : Fabric} {fabric : VerifiedFabric}
    (hV : SpectrumXValid f)
    (hNodes : f.gpus + f.servers + f.asws < RailSpec.word)
    (hModel : FabricModel m (railEdge f) fabric)
    (src dst ord : Nat) (hSrc : src < f.gpus) (hDst : dst < f.gpus) :
    let fwdDist := computeReverseDistances fabric.revAdj (.host dst)
    let revDist := computeReverseDistances fabric.revAdj (.host src)
    let srcSw := f.aswOf src
    let dstSw := f.aswOf dst
    (do
      let some dSrc := fwdDist.get? (.switch srcSw)
        | throw "unreachable"
      if dSrc == 1 then pure [srcSw]
      else if dSrc == 3 then
        let pswCands ← shortestNextSwitches fabric fwdDist srcSw true
        let hash := (simaiDataHash f.gpus f.perServer f.nicsPerAsw src dst ord).toNat
        let pswSw ← pickCandidate pswCands (hash % pswCands.size) "SimAI data PSW"
        let dstCands ← shortestNextSwitches fabric fwdDist pswSw true
        unless dstCands == #[dstSw] do throw "mismatch"
        pure [srcSw, pswSw, dstSw]
      else throw "bad dist" : Except String (List Nat)) = .ok (f.dataPath src dst ord) ∧
    (do
      let some dDst := revDist.get? (.switch dstSw)
        | throw "unreachable"
      if dDst == 1 then pure [dstSw]
      else if dDst == 3 then
        let pswCands ← shortestNextSwitches fabric revDist dstSw true
        let hash := (simaiFeedbackHash f.gpus f.perServer f.nicsPerAsw src dst ord).toNat
        let pswSw ← pickCandidate pswCands (hash % pswCands.size) "SimAI feedback PSW"
        let srcCands ← shortestNextSwitches fabric revDist pswSw true
        unless srcCands == #[srcSw] do throw "mismatch"
        pure [dstSw, pswSw, srcSw]
      else throw "bad dist" : Except String (List Nat)) = .ok (f.feedbackPath src dst ord) ∧
    (∃ fwdHops fwdLinks dstLp,
      materializeHops fabric src dst (f.dataPath src dst ord) = .ok fwdHops ∧
      ((RailSpec.links src dst (f.dataPath src dst ord)).map
        fun p => (endpointOf p.1, endpointOf p.2)).mapM fabric.linkByEndpoints.get? = some fwdLinks ∧
      fabric.hostLp.get? dst = some dstLp ∧
      fwdHops.toList = expectedHopsOf fwdLinks dstLp) ∧
    (∃ revHops revLinks srcLp,
      materializeHops fabric dst src (f.feedbackPath src dst ord) = .ok revHops ∧
      ((RailSpec.links dst src (f.feedbackPath src dst ord)).map
        fun p => (endpointOf p.1, endpointOf p.2)).mapM fabric.linkByEndpoints.get? = some revLinks ∧
      fabric.hostLp.get? src = some srcLp ∧
      revHops.toList = expectedHopsOf revLinks srcLp) := by
  have hSrcAswLt : f.aswOf src < f.asws := aswOf_lt f hV.per_pos hV.nics_pos src hSrc
  have hDstAswLt : f.aswOf dst < f.asws := aswOf_lt f hV.per_pos hV.nics_pos dst hDst
  have hFwdDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host dst)
  have hRevDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host src)
  have hNextLen : f.nextHops.length = f.psws := by simp [Fabric.nextHops]
  have hFwd : (do
      let some dSrc := (computeReverseDistances fabric.revAdj (.host dst)).get? (.switch (f.aswOf src))
        | throw "unreachable"
      if dSrc == 1 then pure [f.aswOf src]
      else if dSrc == 3 then
        let pswCands ← shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host dst)) (f.aswOf src) true
        let hash := (simaiDataHash f.gpus f.perServer f.nicsPerAsw src dst ord).toNat
        let pswSw ← pickCandidate pswCands (hash % pswCands.size) "SimAI data PSW"
        let dstCands ← shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host dst)) pswSw true
        unless dstCands == #[f.aswOf dst] do throw "mismatch"
        pure [f.aswOf src, pswSw, f.aswOf dst]
      else throw "bad dist" : Except String (List Nat)) = .ok (f.dataPath src dst ord) := by
    unfold Fabric.dataPath
    by_cases hEq : f.aswOf src = f.aswOf dst
    · have hD1 : (computeReverseDistances fabric.revAdj (.host dst)).get? (.switch (f.aswOf src)) = some 1 := by
        rw [hEq]; exact (hFwdDist _ _).mpr (rail_minDist_asw_dst f dst hDst)
      rw [hD1]; simp [hEq, pure, Except.pure]
    · have hD3 : (computeReverseDistances fabric.revAdj (.host dst)).get? (.switch (f.aswOf src)) = some 3 :=
        (hFwdDist _ _).mpr (rail_minDist_other_asw f hV dst (f.aswOf src) hDst hSrcAswLt hEq)
      have hNext := rail_next_psws hV hModel dst (f.aswOf src) hDst hSrcAswLt hEq
      obtain ⟨p, hp, hP, hCand⟩ := pick_psw hV.psws_pos _ _ _ "SimAI data PSW"
        (simaiDataHash_val f hV.per_pos hV.nics_pos hNodes src dst ord hSrc)
      have hDstNext := rail_next_dstAsw hV hModel dst p hDst hp
      have h31 : (3 == 1) = false := rfl
      rw [hD3]
      simp only [h31, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [hNext, except_ok_bind, hCand, except_ok_bind, hDstNext, except_ok_bind]
      simp only [beq_self_eq_true, ↓reduceIte, hEq, hP]
      rfl
  have hRev : (do
      let some dDst := (computeReverseDistances fabric.revAdj (.host src)).get? (.switch (f.aswOf dst))
        | throw "unreachable"
      if dDst == 1 then pure [f.aswOf dst]
      else if dDst == 3 then
        let pswCands ← shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host src)) (f.aswOf dst) true
        let hash := (simaiFeedbackHash f.gpus f.perServer f.nicsPerAsw src dst ord).toNat
        let pswSw ← pickCandidate pswCands (hash % pswCands.size) "SimAI feedback PSW"
        let srcCands ← shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host src)) pswSw true
        unless srcCands == #[f.aswOf src] do throw "mismatch"
        pure [f.aswOf dst, pswSw, f.aswOf src]
      else throw "bad dist" : Except String (List Nat)) = .ok (f.feedbackPath src dst ord) := by
    unfold Fabric.feedbackPath
    by_cases hEq : f.aswOf src = f.aswOf dst
    · have hD1 : (computeReverseDistances fabric.revAdj (.host src)).get? (.switch (f.aswOf dst)) = some 1 := by
        rw [← hEq]; exact (hRevDist _ _).mpr (rail_minDist_asw_dst f src hSrc)
      rw [hD1]; simp [hEq, pure, Except.pure]
    · have hD3 : (computeReverseDistances fabric.revAdj (.host src)).get? (.switch (f.aswOf dst)) = some 3 :=
        (hRevDist _ _).mpr (rail_minDist_other_asw f hV src (f.aswOf dst) hSrc hDstAswLt (Ne.symm hEq))
      have hNext := rail_next_psws hV hModel src (f.aswOf dst) hSrc hDstAswLt (Ne.symm hEq)
      obtain ⟨p, hp, hP, hCand⟩ := pick_psw hV.psws_pos _ _ _ "SimAI feedback PSW"
        (simaiFeedbackHash_val f hV.per_pos hV.nics_pos hNodes src dst ord hDst)
      have hSrcNext := rail_next_dstAsw hV hModel src p hSrc hp
      have h31 : (3 == 1) = false := rfl
      rw [hD3]
      simp only [h31, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [hNext, except_ok_bind, hCand, except_ok_bind, hSrcNext, except_ok_bind]
      simp only [beq_self_eq_true, ↓reduceIte, hEq, hP]
      rfl
  -- Helper: materialize any switch path whose `RailSpec.links` all lie in `railEdge f`.
  have hMat : ∀ (a b : Nat) (path : List Nat),
      a < f.gpus → b < f.gpus → path ≠ [] →
      (∀ e ∈ RailSpec.links a b path, railEdge f (endpointOf e.1) (endpointOf e.2)) →
      ∃ hops ls bLp,
        materializeHops fabric a b path = .ok hops ∧
        ((RailSpec.links a b path).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some ls ∧
        fabric.hostLp.get? b = some bLp ∧
        hops.toList = expectedHopsOf ls bLp := by
    intro a b path _ hb hNe hEdges
    have hLift : ∀ (ps : List (Endpoint × Endpoint)),
        (∀ uv ∈ ps, ∃ l, fabric.linkByEndpoints.get? uv = some l) →
        ∃ ls, ps.mapM fabric.linkByEndpoints.get? = some ls := by
      intro ps
      induction ps with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons uv rest ih =>
        intro hAll
        obtain ⟨l, hl⟩ := hAll uv List.mem_cons_self
        obtain ⟨ls, hls⟩ := ih (fun x hx => hAll x (List.mem_cons_of_mem uv hx))
        exact ⟨l :: ls, by rw [List.mapM_cons, hl, hls]; rfl⟩
    have hAll : ∀ uv ∈ ((RailSpec.links a b path).map fun p => (endpointOf p.1, endpointOf p.2)),
        ∃ l, fabric.linkByEndpoints.get? uv = some l := by
      intro uv huv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp huv
      have hIn : (endpointOf e.1, endpointOf e.2) ∈ fabric.linkByEndpoints :=
        (hModel.linkByEndpoints_mem _).mpr (hEdges e he)
      exact Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hIn)
    obtain ⟨ls, hls⟩ := hLift _ hAll
    -- `b` is a GPU, hence `(H:b, S:aswOf b)` is in `railEdge f`, hence in `linkByEndpoints`, hence
    -- `b` has a `hostLp`.
    have hHostEdge : (Endpoint.host b, Endpoint.switch (f.aswOf b)) ∈ fabric.linkByEndpoints :=
      (hModel.linkByEndpoints_mem _).mpr (Or.inl ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨lB, hlB⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hHostEdge)
    have hBLp : fabric.hostLp.get? b = some lB.sendingLp :=
      (hModel.linkByEndpoints_spec _ _ hlB).2.2.2.2.2.1 b (hModel.linkByEndpoints_spec _ _ hlB).2.1
    refine ⟨(expectedHopsOf ls lB.sendingLp).toArray, ls, lB.sendingLp, ?_, hls, hBLp, by simp⟩
    apply (materializeHops_iff fabric a b path _).mpr
    rw [hopPairsOf_eq_links a b path hNe]
    exact ⟨ls, lB.sendingLp, hls, hBLp, by simp⟩
  have hPickPsw : ∀ s words, ∃ p < f.psws, f.pick s words = f.asws + p := by
    intro s words
    have hLt : ecmpHash words (f.simaiId s) % f.nextHops.length < f.nextHops.length :=
      Nat.mod_lt _ (by simp [hNextLen, hV.psws_pos])
    have hMem : f.pick s words ∈ f.nextHops := by
      unfold Fabric.pick
      rw [getElem!_pos f.nextHops _ hLt]
      exact List.getElem_mem hLt
    simp only [Fabric.nextHops, List.mem_map, List.mem_reverse, List.mem_range] at hMem
    obtain ⟨p, hp, hEq⟩ := hMem
    exact ⟨p, hp, hEq.symm⟩
  have hLinks1 : ∀ a b s, RailSpec.links a b [s] =
      [(.host a, .switch s), (.switch s, .host b)] := fun _ _ _ => rfl
  have hLinks3 : ∀ a b s1 s2 s3, RailSpec.links a b [s1, s2, s3] =
      [(.host a, .switch s1), (.switch s1, .switch s2),
       (.switch s2, .switch s3), (.switch s3, .host b)] := fun _ _ _ _ _ => rfl
  have hDataLinks : ∀ e ∈ RailSpec.links src dst (f.dataPath src dst ord),
      railEdge f (endpointOf e.1) (endpointOf e.2) := by
    intro e he
    unfold Fabric.dataPath at he
    by_cases hEq : f.aswOf src = f.aswOf dst
    · simp only [hEq, ↓reduceIte, hLinks1, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨src, hSrc, Or.inl ⟨rfl, by simp [endpointOf, hEq]⟩⟩
      · exact Or.inl ⟨dst, hDst, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [hEq, ↓reduceIte] at he
      obtain ⟨p, hp, hP⟩ := hPickPsw (f.aswOf src) [nodeIp src, nodeIp dst, sport ord ||| (dport <<< 16)]
      rw [hP, hLinks3] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨src, hSrc, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨f.aswOf src, p, hSrcAswLt, hp, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨f.aswOf dst, p, hDstAswLt, hp, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨dst, hDst, Or.inr ⟨rfl, rfl⟩⟩
  have hFbLinks : ∀ e ∈ RailSpec.links dst src (f.feedbackPath src dst ord),
      railEdge f (endpointOf e.1) (endpointOf e.2) := by
    intro e he
    unfold Fabric.feedbackPath at he
    by_cases hEq : f.aswOf src = f.aswOf dst
    · simp only [hEq, ↓reduceIte, hLinks1, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨dst, hDst, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨src, hSrc, Or.inr ⟨by simp [endpointOf, hEq], rfl⟩⟩
    · simp only [hEq, ↓reduceIte] at he
      obtain ⟨p, hp, hP⟩ := hPickPsw (f.aswOf dst) [nodeIp dst, nodeIp src, dport ||| (sport ord <<< 16)]
      rw [hP, hLinks3] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨dst, hDst, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨f.aswOf dst, p, hDstAswLt, hp, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨f.aswOf src, p, hSrcAswLt, hp, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨src, hSrc, Or.inr ⟨rfl, rfl⟩⟩
  have hDataNe : f.dataPath src dst ord ≠ [] := by
    unfold Fabric.dataPath; by_cases h : f.aswOf src = f.aswOf dst <;> simp [h]
  have hFbNe : f.feedbackPath src dst ord ≠ [] := by
    unfold Fabric.feedbackPath; by_cases h : f.aswOf src = f.aswOf dst <;> simp [h]
  exact ⟨hFwd, hRev, hMat src dst _ hSrc hDst hDataNe hDataLinks,
    hMat dst src _ hDst hSrc hFbNe hFbLinks⟩

/-- One direction of a flow, from GPU `a` to GPU `b`: either both sit on one ASW, or every PSW is
a candidate and the hash picks the spec's. -/
theorem leg {m : Manifest} {f : Fabric} {fabric : VerifiedFabric} (hV : SpectrumXValid f)
    (hModel : FabricModel m (railEdge f) fabric) {a b : Nat} (ha : a < f.gpus) (hb : b < f.gpus)
    (words : List Nat) (h : Nat) (label : String)
    (hh : h = ecmpHash words (f.simaiId (f.aswOf a))) :
    let dist := computeReverseDistances fabric.revAdj (.host b)
    ∃ d, dist.get? (.switch (f.aswOf a)) = some d ∧
    ((d = 1 ∧ f.aswOf a = f.aswOf b) ∨
    (d = 3 ∧ f.aswOf a ≠ f.aswOf b ∧
      shortestNextSwitches fabric dist (f.aswOf a) true = .ok f.nextHops.toArray ∧
      ∃ p < f.psws, f.pick (f.aswOf a) words = f.asws + p ∧
        pickCandidate f.nextHops.toArray (h % f.nextHops.toArray.size) label = .ok (f.asws + p) ∧
        shortestNextSwitches fabric dist (f.asws + p) true = .ok #[f.aswOf b])) := by
  have haS := aswOf_lt f hV.per_pos hV.nics_pos a ha
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host b)
  by_cases hEq : f.aswOf a = f.aswOf b
  · exact ⟨1, by rw [hEq]; exact (hDist _ _).mpr (rail_minDist_asw_dst f b hb), Or.inl ⟨rfl, hEq⟩⟩
  · obtain ⟨p, hp, hPick, hCand⟩ := pick_psw hV.psws_pos (f.aswOf a) words h label hh
    exact ⟨3, (hDist _ _).mpr (rail_minDist_other_asw f hV b _ hb haS hEq), Or.inr ⟨rfl, hEq,
      rail_next_psws hV hModel b _ hb haS hEq, p, hp, hPick, hCand,
      rail_next_dstAsw hV hModel b p hb hp⟩⟩

/-- Translate manifest flow declarations into `RailSpec.Fabric.routes` input requests. -/
def railFlowRequests (flows : List FlowDecl) : List (Option (Nat × Nat)) :=
  flows.map fun fl => if fl.routed then some (fl.srcHost, fl.dstHost) else none

/-- Check that `er : ExpectedFlowRoutes` materializes the exact `(fwdLinks, revLinks)` returned
by `RailSpec.Fabric.routes`. -/
def ExpectedFlowMatches (fabric : VerifiedFabric) (src dst : Nat)
    (specPair : List (RailSpec.Node × RailSpec.Node) × List (RailSpec.Node × RailSpec.Node))
    (er : ExpectedFlowRoutes) : Prop :=
  er.srcHost = src ∧ er.dstHost = dst ∧
  (∃ fwdLinks dstLp,
    (specPair.1.map fun p => (endpointOf p.1, endpointOf p.2)).mapM fabric.linkByEndpoints.get? =
      some fwdLinks ∧
    fabric.hostLp.get? dst = some dstLp ∧
    er.forwardHops.toList = expectedHopsOf fwdLinks dstLp) ∧
  (∃ revLinks srcLp,
    (specPair.2.map fun p => (endpointOf p.1, endpointOf p.2)).mapM fabric.linkByEndpoints.get? =
      some revLinks ∧
    fabric.hostLp.get? src = some srcLp ∧
    er.reverseHops.toList = expectedHopsOf revLinks srcLp)

private abbrev RouteLoopState :=
  Std.HashMap Nat ExpectedFlowRoutes ×
  Std.HashMap Endpoint (Std.HashMap Endpoint Nat) ×
  Std.HashMap (Nat × Nat) Nat ×
  Std.HashMap Nat (List (FlowDecl × Nat)) ×
  Nat

private def CacheInv (fabric : VerifiedFabric)
    (c : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)) : Prop :=
  ∀ ep dm, c.get? ep = some dm → dm = computeReverseDistances fabric.revAdj ep

private theorem simai_route_loop_iff (f : Fabric) (fabric : VerifiedFabric)
    (step : FlowDecl → RouteLoopState → Except String (ForInStep RouteLoopState))
    (hNonRouted : ∀ fl r c o b eid, fl.flowId = eid → fl.routed = false →
      step fl (r, c, o, b, eid) = .ok (.yield (r, c, o, b, eid + 1)))
    (hRoutedOk : ∀ fl r c o eid, fl.flowId = eid → fl.routed = true →
      fl.srcHost < f.gpus → fl.dstHost < f.gpus → CacheInv fabric c →
      let ord := o.getD (fl.srcHost, fl.dstHost) 0
      ∃ er c',
        step fl (r, c, o, ∅, eid) =
          .ok (.yield (r.insert eid er, c', o.insert (fl.srcHost, fl.dstHost) (ord + 1), ∅, eid + 1)) ∧
        CacheInv fabric c' ∧
        ExpectedFlowMatches fabric fl.srcHost fl.dstHost
          (RailSpec.links fl.srcHost fl.dstHost (f.dataPath fl.srcHost fl.dstHost ord),
           RailSpec.links fl.dstHost fl.srcHost (f.feedbackPath fl.srcHost fl.dstHost ord)) er)
    (hRoutedBad : ∀ fl r c o eid, fl.flowId = eid → fl.routed = true →
      ¬ (fl.srcHost < f.gpus ∧ fl.dstHost < f.gpus) →
      ∃ e, step fl (r, c, o, ∅, eid) = .error e)
    (flows : List FlowDecl)
    (routes0 : Std.HashMap Nat ExpectedFlowRoutes)
    (cache0 : Std.HashMap Endpoint (Std.HashMap Endpoint Nat))
    (ords0 : Std.HashMap (Nat × Nat) Nat)
    (expId0 : Nat)
    (counts0 : Counts)
    (hContig : ∀ i (hi : i < flows.length), flows[i].flowId = expId0 + i)
    (hRoutesFresh : ∀ k ≥ expId0, routes0.get? k = none)
    (hCache : CacheInv fabric cache0)
    (hOrds : ∀ p, ords0.getD p 0 = counts0 p) :
    ((∃ out, (forIn flows (routes0, cache0, ords0, ∅, expId0) step : Except String RouteLoopState) = .ok out) ↔
      (f.routes counts0 (railFlowRequests flows)).isSome) ∧
    (∀ out rs t',
      (forIn flows (routes0, cache0, ords0, ∅, expId0) step : Except String RouteLoopState) = .ok out →
      f.routes counts0 (railFlowRequests flows) = some (rs, t') →
      out.2.2.2.1 = ∅ ∧
      rs.length = flows.length ∧
      (∀ k < expId0, out.1.get? k = routes0.get? k) ∧
      (∀ i (hi : i < flows.length),
        let fl := flows[i]
        if fl.routed then
          ∃ er, out.1.get? (expId0 + i) = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else out.1.get? (expId0 + i) = none ∧ rs[i]! = ([], []))) := by
  induction flows generalizing routes0 cache0 ords0 expId0 counts0 with
  | nil =>
    refine ⟨by simp [railFlowRequests, Fabric.routes], fun out rs t' hOk hSpec => ?_⟩
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hOk
    subst hOk
    simp only [railFlowRequests, List.map_nil, Fabric.routes, Option.some.injEq, Prod.mk.injEq] at hSpec
    obtain ⟨rfl, _⟩ := hSpec
    exact ⟨rfl, rfl, fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons fl rest ih =>
    have hFlId : fl.flowId = expId0 := by
      have h0 := hContig 0 (Nat.zero_lt_succ rest.length)
      simpa using h0
    have hContigRest : ∀ i (hi : i < rest.length), rest[i].flowId = (expId0 + 1) + i := by
      intro i hi
      have := hContig (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    cases hRouted : fl.routed with
    | false =>
      have hStep := hNonRouted fl routes0 cache0 ords0 ∅ expId0 hFlId hRouted
      have hForIn : (forIn (fl :: rest) (routes0, cache0, ords0, ∅, expId0) step : Except String RouteLoopState) =
          forIn rest (routes0, cache0, ords0, ∅, expId0 + 1) step := by
        rw [List.forIn_cons, hStep]; rfl
      have hReqCons : railFlowRequests (fl :: rest) = none :: railFlowRequests rest := by
        simp [railFlowRequests, hRouted]
      obtain ⟨ihIff, ihAgree⟩ := ih routes0 cache0 ords0 (expId0 + 1) counts0
        hContigRest (fun k hk => hRoutesFresh k (by omega)) hCache hOrds
      constructor
      · rw [hForIn, hReqCons]
        simp only [Fabric.routes, Option.isSome_map]
        exact ihIff
      · intro out rs t' hOk hSpec
        rw [hForIn] at hOk
        rw [hReqCons] at hSpec
        simp only [Fabric.routes] at hSpec
        cases hSpecRest : f.routes counts0 (railFlowRequests rest) with
        | none => rw [hSpecRest] at hSpec; simp at hSpec
        | some p =>
          obtain ⟨rs', t''⟩ := p
          rw [hSpecRest] at hSpec
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSpec
          obtain ⟨rfl, rfl⟩ := hSpec
          obtain ⟨hBy, hLen, hPres, hRestA⟩ := ihAgree out rs' t'' hOk hSpecRest
          refine ⟨hBy, by simp [hLen], fun k hk => hPres k (by omega), fun i hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, hRouted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ⟨by rw [hPres expId0 (by omega)]; exact hRoutesFresh expId0 (Nat.le_refl _), rfl⟩
          | succ j =>
            have hj : j < rest.length := by simpa using hi
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hRestA j hj
    | true =>
      by_cases hInBounds : fl.srcHost < f.gpus ∧ fl.dstHost < f.gpus
      · obtain ⟨hSrcLt, hDstLt⟩ := hInBounds
        obtain ⟨er0, cache2, hStep, hCache2, hMatch0⟩ :=
          hRoutedOk fl routes0 cache0 ords0 expId0 hFlId hRouted hSrcLt hDstLt hCache
        set ord := ords0.getD (fl.srcHost, fl.dstHost) 0
        have hOrdEq : ord = counts0 (fl.srcHost, fl.dstHost) := hOrds (fl.srcHost, fl.dstHost)
        set routes1 := routes0.insert expId0 er0
        set ords1 := ords0.insert (fl.srcHost, fl.dstHost) (ord + 1)
        have hForIn : (forIn (fl :: rest) (routes0, cache0, ords0, ∅, expId0) step : Except String RouteLoopState) =
            forIn rest (routes1, cache2, ords1, ∅, expId0 + 1) step := by
          rw [List.forIn_cons, hStep]; rfl
        have hReqCons : railFlowRequests (fl :: rest) = some (fl.srcHost, fl.dstHost) :: railFlowRequests rest := by
          simp [railFlowRequests, hRouted]
        have hOrds1 : ∀ p, ords1.getD p 0 = (counts0.bump (fl.srcHost, fl.dstHost)) p := by
          intro p
          simp only [ords1, Std.HashMap.getD_insert, Counts.bump]
          by_cases hEq : (fl.srcHost, fl.dstHost) == p
          · have hEq' : (fl.srcHost, fl.dstHost) = p := beq_iff_eq.mp hEq
            subst hEq'; simp [hOrdEq]
          · have hNe : p ≠ (fl.srcHost, fl.dstHost) := fun h => hEq (beq_iff_eq.mpr h.symm)
            simp [hEq, hNe, hOrds]
        have hFresh1 : ∀ k ≥ expId0 + 1, routes1.get? k = none := by
          intro k hk
          rw [hm_get?_insert, beq_false_of_ne (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hRoutesFresh k (by omega)
        obtain ⟨ihIff, ihAgree⟩ := ih routes1 cache2 ords1 (expId0 + 1)
          (counts0.bump (fl.srcHost, fl.dstHost)) hContigRest hFresh1 hCache2 hOrds1
        constructor
        · rw [hForIn, hReqCons]
          simp only [Fabric.routes, hSrcLt, hDstLt, and_self, ↓reduceIte, Option.isSome_map]
          exact ihIff
        · intro out rs t' hOk hSpec
          rw [hForIn] at hOk
          rw [hReqCons] at hSpec
          simp only [Fabric.routes, hSrcLt, hDstLt, and_self, ↓reduceIte] at hSpec
          cases hSpecRest : f.routes (counts0.bump (fl.srcHost, fl.dstHost)) (railFlowRequests rest) with
          | none => rw [hSpecRest] at hSpec; simp at hSpec
          | some p =>
            obtain ⟨rs', t''⟩ := p
            rw [hSpecRest] at hSpec
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSpec
            obtain ⟨rfl, rfl⟩ := hSpec
            obtain ⟨hBy, hLen, hPres, hRestA⟩ := ihAgree out rs' t'' hOk hSpecRest
            refine ⟨hBy, by simp [hLen], fun k hk => ?_, fun i hi => ?_⟩
            · rw [hPres k (by omega), hm_get?_insert, beq_false_of_ne (by omega)]; rfl
            · cases i with
              | zero =>
                simp only [List.getElem_cons_zero, hRouted, ↓reduceIte, Nat.add_zero]
                refine ⟨er0, ?_, by simpa [hOrdEq] using hMatch0⟩
                rw [hPres expId0 (by omega), hm_get?_insert]; simp
              | succ j =>
                have hj : j < rest.length := by simpa using hi
                simpa [Nat.add_assoc, Nat.add_comm 1 j] using hRestA j hj
      · obtain ⟨e, he⟩ := hRoutedBad fl routes0 cache0 ords0 expId0 hFlId hRouted hInBounds
        have hForErr : (forIn (fl :: rest) (routes0, cache0, ords0, ∅, expId0) step : Except String RouteLoopState) = .error e := by
          rw [List.forIn_cons, he]; rfl
        have hSpecNone : f.routes counts0 (railFlowRequests (fl :: rest)) = none := by
          simp [railFlowRequests, hRouted, Fabric.routes, hInBounds]
        rw [hForErr, hSpecNone]
        exact ⟨by simp, fun _ _ _ h => by cases h⟩

private theorem cache_insert {fabric : VerifiedFabric}
    {c : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)} (hC : CacheInv fabric c) (term : Endpoint) :
    CacheInv fabric (c.insert term (computeReverseDistances fabric.revAdj term)) := by
  intro ep d hQ
  rw [hm_get?_insert] at hQ
  by_cases hEq : term == ep
  · have : term = ep := beq_iff_eq.mp hEq
    subst this
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hQ
    exact hQ.symm
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hQ
    exact hC ep d hQ

/-- A step that stores the route `er` for flow `eid` and counts one more `src → dst` message. -/
private def Lands (fabric : VerifiedFabric) (r : Std.HashMap Nat ExpectedFlowRoutes)
    (o : Std.HashMap (Nat × Nat) Nat) (src dst eid : Nat) (er : ExpectedFlowRoutes)
    (e : Except String (ForInStep RouteLoopState)) : Prop :=
  ∃ c', e = .ok (.yield (r.insert eid er, c', o.insert (src, dst) (o.getD (src, dst) 0 + 1), ∅,
    eid + 1)) ∧ CacheInv fabric c'

private theorem Lands.elim {fabric : VerifiedFabric} {r : Std.HashMap Nat ExpectedFlowRoutes}
    {o : Std.HashMap (Nat × Nat) Nat} {src dst eid : Nat} {er : ExpectedFlowRoutes}
    {e : Except String (ForInStep RouteLoopState)} (h : Lands fabric r o src dst eid er e)
    {M : ExpectedFlowRoutes → Prop} (hM : M er) :
    ∃ er c', e = .ok (.yield (r.insert eid er, c',
      o.insert (src, dst) (o.getD (src, dst) 0 + 1), ∅, eid + 1)) ∧ CacheInv fabric c' ∧ M er :=
  let ⟨c', he, hc⟩ := h; ⟨er, c', he, hc, hM⟩

private theorem bind_forIn_routes_spec (f : Fabric) (fabric : VerifiedFabric)
    (flows : List FlowDecl)
    (step : FlowDecl → RouteLoopState → Except String (ForInStep RouteLoopState))
    (post : RouteLoopState →
      Except String (Std.HashMap Nat ExpectedFlowRoutes × Std.HashMap Endpoint (Std.HashMap Endpoint Nat)))
    (hNonRouted : ∀ fl r c o b eid, fl.flowId = eid → fl.routed = false →
      step fl (r, c, o, b, eid) = .ok (.yield (r, c, o, b, eid + 1)))
    (hRoutedOk : ∀ fl r c o eid, fl.flowId = eid → fl.routed = true →
      fl.srcHost < f.gpus → fl.dstHost < f.gpus → CacheInv fabric c →
      let ord := o.getD (fl.srcHost, fl.dstHost) 0
      ∃ er c',
        step fl (r, c, o, ∅, eid) =
          .ok (.yield (r.insert eid er, c', o.insert (fl.srcHost, fl.dstHost) (ord + 1), ∅, eid + 1)) ∧
        CacheInv fabric c' ∧
        ExpectedFlowMatches fabric fl.srcHost fl.dstHost
          (RailSpec.links fl.srcHost fl.dstHost (f.dataPath fl.srcHost fl.dstHost ord),
           RailSpec.links fl.dstHost fl.srcHost (f.feedbackPath fl.srcHost fl.dstHost ord)) er)
    (hRoutedBad : ∀ fl r c o eid, fl.flowId = eid → fl.routed = true →
      ¬ (fl.srcHost < f.gpus ∧ fl.dstHost < f.gpus) →
      ∃ e, step fl (r, c, o, ∅, eid) = .error e)
    (hPost : ∀ out : RouteLoopState, out.2.2.2.1 = ∅ → post out = .ok (out.1, out.2.1))
    (hContig : ∀ i (hi : i < flows.length), flows[i].flowId = i) :
    ((forIn flows ({}, {}, {}, ∅, 0) step >>= post).isOk ↔
      (f.routes (fun _ => 0) (railFlowRequests flows)).isSome) ∧
    (∀ routes cache rs t',
      (forIn flows ({}, {}, {}, ∅, 0) step >>= post) = .ok (routes, cache) →
      f.routes (fun _ => 0) (railFlowRequests flows) = some (rs, t') →
      rs.length = flows.length ∧
      ∀ i (hi : i < flows.length),
        let fl := flows[i]
        if fl.routed then
          ∃ er, routes.get? i = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else routes.get? i = none ∧ rs[i]! = ([], [])) := by
  obtain ⟨hLoopIff, hLoopAgree⟩ := simai_route_loop_iff f fabric step hNonRouted hRoutedOk hRoutedBad
    flows {} {} {} 0 (fun _ => 0)
    (fun i hi => by simpa using hContig i hi)
    (fun k _ => by simp [Std.HashMap.get?_eq_getElem?])
    (fun ep dm hG => by simp [Std.HashMap.get?_eq_getElem?] at hG)
    (fun p => by simp)
  have hUnfold : ∀ routes cache,
      (forIn flows ({}, {}, {}, ∅, 0) step >>= post) = .ok (routes, cache) ↔
      ∃ out : RouteLoopState,
        (forIn flows ({}, {}, {}, ∅, 0) step : Except String RouteLoopState) = .ok out ∧
        out.1 = routes ∧ out.2.1 = cache := by
    intro routes cache
    rw [bind_ok_iff]
    constructor
    · rintro ⟨out, hL, hP⟩
      obtain ⟨⟨rs, t'⟩, hSpec⟩ := Option.isSome_iff_exists.mp (hLoopIff.mp ⟨out, hL⟩)
      have hBy := (hLoopAgree out rs t' hL hSpec).1
      rw [hPost out hBy, Except.ok.injEq, Prod.mk.injEq] at hP
      exact ⟨out, hL, hP.1, hP.2⟩
    · rintro ⟨out, hL, rfl, rfl⟩
      obtain ⟨⟨rs, t'⟩, hSpec⟩ := Option.isSome_iff_exists.mp (hLoopIff.mp ⟨out, hL⟩)
      have hBy := (hLoopAgree out rs t' hL hSpec).1
      exact ⟨out, hL, hPost out hBy⟩
  constructor
  · constructor
    · intro hOk
      cases hC : (forIn flows ({}, {}, {}, ∅, 0) step >>= post) with
      | error _ => rw [hC] at hOk; cases hOk
      | ok res =>
        obtain ⟨out, hL, _, _⟩ := (hUnfold res.1 res.2).mp hC
        exact hLoopIff.mp ⟨out, hL⟩
    · intro hSome
      obtain ⟨out, hL⟩ := hLoopIff.mpr hSome
      rw [(hUnfold out.1 out.2.1).mpr ⟨out, hL, rfl, rfl⟩]
      rfl
  · intro routes cache rs t' hOk hSpec
    obtain ⟨out, hL, rfl, rfl⟩ := (hUnfold routes cache).mp hOk
    obtain ⟨_, hLen, _, hAgree⟩ := hLoopAgree out rs t' hL hSpec
    exact ⟨hLen, fun i hi => by simpa using hAgree i hi⟩

/-- The loop body of `computeFlowRoutes` stores the spec's two paths for a flow between GPUs. -/
private theorem routed_step (m : Manifest) (f : Fabric) (asws : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX f.gpus f.perServer f.nicsPerAsw asws f.psws)
    (hV : SpectrumXValid f) (hModel : FabricModel m (railEdge f) fabric)
    (hAttach : ∀ g < f.gpus, fabric.hostAttach.get? g = some (f.aswOf g))
    (hAttachInv : ∀ hid sw, fabric.hostAttach.get? hid = some sw → hid < f.gpus ∧ sw = f.aswOf hid)
    (hNodes : f.gpus + f.servers + f.asws < RailSpec.word)
    (hFlowSets : checkFlowSets m = .ok ()) :
    ∃ (step : FlowDecl → RouteLoopState → Except String (ForInStep RouteLoopState))
      (post : RouteLoopState →
        Except String (Std.HashMap Nat ExpectedFlowRoutes × Std.HashMap Endpoint (Std.HashMap Endpoint Nat))),
      computeFlowRoutes m fabric = (forIn m.flows ({}, {}, {}, ∅, 0) step >>= post) ∧
      (∀ fl r c o b eid, fl.flowId = eid → fl.routed = false →
        step fl (r, c, o, b, eid) = .ok (.yield (r, c, o, b, eid + 1))) ∧
      (∀ fl r c o eid, fl.flowId = eid → fl.routed = true →
        fl.srcHost < f.gpus → fl.dstHost < f.gpus → CacheInv fabric c →
        let ord := o.getD (fl.srcHost, fl.dstHost) 0
        ∃ er c',
          step fl (r, c, o, ∅, eid) =
            .ok (.yield (r.insert eid er, c', o.insert (fl.srcHost, fl.dstHost) (ord + 1), ∅, eid + 1)) ∧
          CacheInv fabric c' ∧
          ExpectedFlowMatches fabric fl.srcHost fl.dstHost
            (RailSpec.links fl.srcHost fl.dstHost (f.dataPath fl.srcHost fl.dstHost ord),
             RailSpec.links fl.dstHost fl.srcHost (f.feedbackPath fl.srcHost fl.dstHost ord)) er) ∧
      (∀ fl r c o eid, fl.flowId = eid → fl.routed = true →
        ¬ (fl.srcHost < f.gpus ∧ fl.dstHost < f.gpus) →
        ∃ e, step fl (r, c, o, ∅, eid) = .error e) ∧
      (∀ out : RouteLoopState, out.2.2.2.1 = ∅ → post out = .ok (out.1, out.2.1)) := by
  unfold computeFlowRoutes
  rw [hFlowSets, except_ok_bind]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · intro fl r c o b eid hId hNR
    subst hId
    refine GuardStep.bound (Q := (· = _)) (a := ()) (by simp [LeanGuard.Shared.require]) ?_
    dsimp -zeta only
    step_value
    exact GuardStep.yes (P := (· = _)) (by rw [hNR]; rfl) rfl
  · intro fl r c o eid hId hR hS hD hC ord
    subst hId
    obtain ⟨df, hdf, legF⟩ := leg hV hModel hS hD _ _ "SimAI data PSW"
      (simaiDataHash_val f hV.per_pos hV.nics_pos hNodes _ fl.dstHost ord hS)
    obtain ⟨dr, hdr, legR⟩ := leg hV hModel hD hS _ _ "SimAI feedback PSW"
      (simaiFeedbackHash_val f hV.per_pos hV.nics_pos hNodes fl.srcHost _ ord hD)
    obtain ⟨_, _, ⟨fwdHops, fwdLinks, dstLp, hMatF, hMapF, hLpF, hListF⟩,
      ⟨revHops, revLinks, srcLp, hMatR, hMapR, hLpR, hListR⟩⟩ :=
      rail_single_flow_agrees hV hNodes hModel fl.srcHost fl.dstHost ord hS hD
    refine Lands.elim (er := ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩) ?_
      ⟨rfl, rfl, ⟨fwdLinks, dstLp, hMapF, hLpF, hListF⟩, ⟨revLinks, srcLp, hMapR, hLpR, hListR⟩⟩
    dsimp -zeta only
    repeat step_value
    refine GuardStep.bound (a := ()) (by simp [LeanGuard.Shared.require]) ?_
    dsimp -zeta only
    step_value
    refine GuardStep.no (by rw [hR]; decide) ?_
    rw [hAttach _ hS, hAttach _ hD]
    dsimp -zeta only
    refine GuardStep.no (by rw [hPol]; decide) ?_
    step_value
    step_let route hRoute
    have atRoute : ∀ c1, CacheInv fabric c1 → Lands fabric r o fl.srcHost fl.dstHost fl.flowId
        ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
        (route (computeReverseDistances fabric.revAdj (.host fl.dstHost)) c1) := by
      intro c1 hC1
      rw [hRoute]
      dsimp -zeta only
      step_let store hStore
      have atStore : ∀ c2, CacheInv fabric c2 → Lands fabric r o fl.srcHost fl.dstHost fl.flowId
          ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
          (store (f.dataPath fl.srcHost fl.dstHost ord, f.feedbackPath fl.srcHost fl.dstHost ord) c2
            (o.insert (fl.srcHost, fl.dstHost) (ord + 1))) := by
        intro c2 hC2
        rw [hStore]
        dsimp -zeta only
        refine GuardStep.bound hMatF ?_
        refine GuardStep.bound hMatR ?_
        exact ⟨c2, rfl, hC2⟩
      clear hStore hRoute
      rw [hPol, hTopo]
      dsimp -zeta only
      step_value
      step_value
      rw [hdf]
      dsimp -zeta only
      step_let back hBack
      have atBack : Lands fabric r o fl.srcHost fl.dstHost fl.flowId
          ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
          (back (f.dataPath fl.srcHost fl.dstHost ord)) := by
        rw [hBack]
        dsimp -zeta only
        step_value
        step_let leg2 hLeg2
        have atLeg2 : ∀ c2, CacheInv fabric c2 → Lands fabric r o fl.srcHost fl.dstHost fl.flowId
            ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
            (leg2 (computeReverseDistances fabric.revAdj (.host fl.srcHost)) c2) := by
          intro c2 hC2
          rw [hLeg2]
          dsimp -zeta only
          rw [hdr]
          dsimp -zeta only
          step_let done hDone
          have atDone : Lands fabric r o fl.srcHost fl.dstHost fl.flowId
              ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
              (done (f.feedbackPath fl.srcHost fl.dstHost ord)) := by
            rw [hDone]
            exact atStore c2 hC2
          clear hDone hLeg2
          rcases legR with ⟨rfl, h⟩ | ⟨rfl, h, hN, p, _, hP, hCand, hLast⟩
          · refine GuardStep.yes (by decide) ?_
            simp only [Fabric.feedbackPath, ite_eq_left h.symm] at atDone
            exact atDone
          · simp only [Fabric.feedbackPath, ite_eq_right (Ne.symm h), hP] at atDone
            refine GuardStep.no (by decide) (GuardStep.yes (by decide) ?_)
            refine GuardStep.bound hN ?_
            step_value
            refine GuardStep.bound hCand ?_
            refine GuardStep.bound hLast ?_
            step_value
            exact GuardStep.yes (by simp) atDone
        clear hLeg2 hBack
        cases hG : c1.get? (.host fl.srcHost) with
        | some dm => cases hC1 _ _ hG; exact atLeg2 c1 hC1
        | none => exact atLeg2 _ (cache_insert hC1 _)
      clear hBack
      rcases legF with ⟨rfl, h⟩ | ⟨rfl, h, hN, p, _, hP, hCand, hLast⟩
      · refine GuardStep.yes (by decide) ?_
        simp only [Fabric.dataPath, ite_eq_left h] at atBack
        exact atBack
      · simp only [Fabric.dataPath, ite_eq_right h, hP] at atBack
        refine GuardStep.no (by decide) (GuardStep.yes (by decide) ?_)
        refine GuardStep.bound hN ?_
        step_value
        refine GuardStep.bound hCand ?_
        refine GuardStep.bound hLast ?_
        step_value
        exact GuardStep.yes (by simp) atBack
    clear hRoute
    cases hG : c.get? (.host fl.dstHost) with
    | some dm => cases hC _ _ hG; exact atRoute c hC
    | none => exact atRoute _ (cache_insert hC _)
  · intro fl r c o eid hId hR hOut
    subst hId
    refine GuardStep.bound (Q := GuardStep.Fails) (a := ())
      (by simp [LeanGuard.Shared.require]) ?_
    dsimp -zeta only
    step_value
    refine GuardStep.no (P := GuardStep.Fails) (by rw [hR]; decide) ?_
    cases hSG : fabric.hostAttach.get? fl.srcHost with
    | none => exact GuardStep.fails _
    | some _ =>
      cases hDG : fabric.hostAttach.get? fl.dstHost with
      | none => exact GuardStep.fails _
      | some _ => exact absurd ⟨(hAttachInv _ _ hSG).1, (hAttachInv _ _ hDG).1⟩ hOut
  · rintro ⟨rO, cO, oO, bO, eO⟩ hB
    dsimp only at hB
    subst hB
    have hEmp : (∅ : Std.HashMap Nat (List (FlowDecl × Nat))).isEmpty = true := rfl
    have hToList : (∅ : Std.HashMap Nat (List (FlowDecl × Nat))).toList = [] := by
      simp [EmptyCollection.emptyCollection]
    simp [hEmp, Std.HashMap.forIn_eq_forIn_toList, hToList, pure, Except.pure]
    rfl

/-- End-to-end bidirectional SimAI ECMP routing bridge: on a verified Spectrum-X manifest satisfying
the 32-bit SimAI node-ID bound, `checkFlowSets m = .ok ()`, and contiguous flow IDs,
`computeFlowRoutes m fabric` succeeds if and only if `RailSpec.Fabric.routes` succeeds, and
for every flow the materialized forward and feedback hops agree exactly with `RailSpec.Fabric.routes`. -/
theorem computeFlowRoutes_spectrumX_iff (m : Manifest) (gpus gps npa asws psws : Nat)
    (fabric : VerifiedFabric)
    (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws)
    (hVer : verifyFabric m = .ok fabric)
    (hNodes : (⟨gpus, gps, npa, psws⟩ : Fabric).gpus + (⟨gpus, gps, npa, psws⟩ : Fabric).servers +
      (⟨gpus, gps, npa, psws⟩ : Fabric).asws < RailSpec.word)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i) :
    let f : Fabric := ⟨gpus, gps, npa, psws⟩
    ((computeFlowRoutes m fabric).isOk ↔
      (f.routes (fun _ => 0) (railFlowRequests m.flows)).isSome) ∧
    (∀ routes cache rs t',
      computeFlowRoutes m fabric = .ok (routes, cache) →
      f.routes (fun _ => 0) (railFlowRequests m.flows) = some (rs, t') →
      rs.length = m.flows.length ∧
      ∀ i (hi : i < m.flows.length),
        let fl := m.flows[i]
        if fl.routed then
          ∃ er, routes.get? i = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else routes.get? i = none ∧ rs[i]! = ([], [])) := by
  set f : Fabric := ⟨gpus, gps, npa, psws⟩
  obtain ⟨hV, _, hModel, hAttach, hAttachInv⟩ :=
    verifyFabric_spectrumX_sound m gpus gps npa asws psws fabric hPol hTopo hVer
  obtain ⟨step, post, hEq, h1, h2, h3, h4⟩ := routed_step m f asws fabric hPol hTopo hV hModel
    hAttach hAttachInv hNodes hFlowSets
  rw [hEq]
  exact bind_forIn_routes_spec f fabric m.flows step post h1 h2 h3 h4 hContig

end RailGuard
