import Proof.Spray.Channels
import Proof.Spray.Feedback

/-!
# Premises of the R26 theorems, checked on captured executor tables

`decode_path_links_refines` and `collect_pair_forward_hops_covers_all_ranks` assume
`FabricWired`: every link table entry joins the two nodes its index names. The feedback
theorems assume `ConcreteFifoInv`. Here both follow from a finite check on captured values,
so `Witness.lean` can discharge them for the fabric and the checkpoint of a real run.
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

/-- One lowered link table, with the endpoints of every image link by link ID. Each endpoint
row is `[source kind, source ID, target kind, target ID]`; kind 0 is a host, 1 a switch. -/
structure FabricCapture where
  rail : Bool
  paramA : Nat
  paramB : Nat
  hostSwitch : List Nat
  hostUplink : List Nat
  hostDownlink : List Nat
  linkA : List Nat
  linkB : List Nat
  linkC : List Nat
  linkD : List Nat
  endpoints : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

def u32Of (n : Nat) : U32 := ⟨BitVec.ofNat _ n⟩
def u64Of (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

/-- The value of `U32.max`, which is irreducible and so would block kernel evaluation. -/
abbrev u32Max : Nat := 4294967295

/-- A Rust vector holding the first `u32Max` elements of `xs`. -/
def vecOf {α : Type} (xs : List α) : alloc.vec.Vec α :=
  .from (xs.take u32Max) (le_trans (List.length_take_le _ _) (by scalar_tac))

def linksOf (xs : List Nat) : alloc.vec.Vec event.LinkId := vecOf (xs.map u64Of)

/-- The captured table as the extracted Rust value. -/
def FabricCapture.rust (c : FabricCapture) : SprayFabric where
  kind := if c.rail then .Rail else .FatTree
  param_a := u32Of c.paramA
  param_b := u32Of c.paramB
  host_switch := vecOf (c.hostSwitch.map u32Of)
  host_uplink := linksOf c.hostUplink
  host_downlink := linksOf c.hostDownlink
  link_a := linksOf c.linkA
  link_b := linksOf c.linkB
  link_c := linksOf c.linkC
  link_d := linksOf c.linkD

def nodeOf (kind id : Nat) : RailSpec.Node := if kind = 0 then .host id else .switch id

/-- Physical endpoints of a captured link. -/
def FabricCapture.ends (c : FabricCapture) (l : event.LinkId) : RailSpec.Node × RailSpec.Node :=
  match c.endpoints[UScalar.val (ty := .U64) l]? with
  | some [a, i, b, j] => (nodeOf a i, nodeOf b j)
  | _ => (.host 0, .host 0)

/-- Entry `i` of a link table joins the nodes in `e`. -/
def Joins (ep : event.LinkId → RailSpec.Node × RailSpec.Node) (v : alloc.vec.Vec event.LinkId)
    (i : Nat) (e : RailSpec.Node × RailSpec.Node) : Prop :=
  (v.val[i]?).map ep = some e

instance (ep : event.LinkId → RailSpec.Node × RailSpec.Node) (v : alloc.vec.Vec event.LinkId)
    (i : Nat) (e : RailSpec.Node × RailSpec.Node) : Decidable (Joins ep v i e) :=
  inferInstanceAs (Decidable (_ = _))

theorem Joins.get {ep : event.LinkId → RailSpec.Node × RailSpec.Node}
    {v : alloc.vec.Vec event.LinkId} {i : Nat} {e : RailSpec.Node × RailSpec.Node}
    (h : Joins ep v i e) (hi : i < v.length) : ep (v.val[i]'hi) = e := by
  have hi' : i < v.val.length := hi
  unfold Joins at h
  rw [List.getElem?_eq_getElem hi'] at h
  exact Option.some.inj h

/-- Finite form of the host part of `FabricWired`. -/
def HostsWired (f : SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node) : Prop :=
  f.host_uplink.val.length = f.host_switch.val.length ∧
  f.host_downlink.val.length = f.host_switch.val.length ∧
  ∀ h < f.host_switch.val.length, ∃ s ∈ f.host_switch.val[h]?,
    s.val < f.param_a.val ∧
    Joins ep f.host_uplink h (.host h, .switch s.val) ∧
    Joins ep f.host_downlink h (.switch s.val, .host h)

/-- Finite form of the FatTree part of `FabricWired`. -/
def FatTreeWired (f : SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node) : Prop :=
  1 ≤ f.param_b.val ∧ f.param_a.val = 2 * f.param_b.val * f.param_b.val ∧
  2 * f.param_a.val ≤ u32Max + 1 ∧
  f.link_a.val.length = f.param_a.val * f.param_b.val ∧
  f.link_b.val.length = f.param_a.val * f.param_b.val ∧
  f.link_c.val.length = f.param_a.val * f.param_b.val ∧
  f.link_d.val.length = f.param_a.val * f.param_b.val ∧
  (∀ e < f.param_a.val, ∀ g < f.param_b.val,
    Joins ep f.link_a (e * f.param_b.val + g)
      (.switch e, .switch (f.param_a.val + (e / f.param_b.val) * f.param_b.val + g))) ∧
  (∀ p < 2 * f.param_b.val, ∀ g < f.param_b.val, ∀ i < f.param_b.val,
    Joins ep f.link_b ((p * f.param_b.val + g) * f.param_b.val + i)
      (.switch (f.param_a.val + p * f.param_b.val + g), .switch (p * f.param_b.val + i))) ∧
  (∀ p < 2 * f.param_b.val, ∀ g < f.param_b.val, ∀ c < f.param_b.val,
    Joins ep f.link_c ((p * f.param_b.val + g) * f.param_b.val + c)
      (.switch (f.param_a.val + p * f.param_b.val + g),
       .switch (2 * f.param_a.val + g * f.param_b.val + c))) ∧
  (∀ g < f.param_b.val, ∀ c < f.param_b.val, ∀ p < 2 * f.param_b.val,
    Joins ep f.link_d ((g * f.param_b.val + c) * (2 * f.param_b.val) + p)
      (.switch (2 * f.param_a.val + g * f.param_b.val + c),
       .switch (f.param_a.val + p * f.param_b.val + g)))

/-- Finite form of the Rail part of `FabricWired`. -/
def RailWired (f : SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node) : Prop :=
  1 ≤ f.param_a.val ∧ 1 ≤ f.param_b.val ∧
  f.link_a.val.length = f.param_a.val * f.param_b.val ∧
  f.link_b.val.length = f.param_a.val * f.param_b.val ∧
  (∀ s < f.param_a.val, ∀ p < f.param_b.val,
    Joins ep f.link_a (s * f.param_b.val + p) (.switch s, .switch (f.param_a.val + p))) ∧
  (∀ p < f.param_b.val, ∀ d < f.param_a.val,
    Joins ep f.link_b (p * f.param_a.val + d) (.switch (f.param_a.val + p), .switch d))

theorem HostsWired.get {f : SprayFabric} {ep : event.LinkId → RailSpec.Node × RailSpec.Node}
    (h : HostsWired f ep) (i : Nat) (hi : i < f.host_switch.length) :
    (f.host_switch.val[i]'hi).val < f.param_a.val ∧
    Joins ep f.host_uplink i (.host i, .switch (f.host_switch.val[i]'hi).val) ∧
    Joins ep f.host_downlink i (.switch (f.host_switch.val[i]'hi).val, .host i) := by
  have hi' : i < f.host_switch.val.length := hi
  obtain ⟨s, hs, h⟩ := h.2.2 i hi'
  rw [List.getElem?_eq_getElem hi'] at hs
  cases Option.some.inj hs
  exact h

theorem fat_tree_wired {f : SprayFabric} {ep : event.LinkId → RailSpec.Node × RailSpec.Node}
    (hk : f.kind = .FatTree) (hh : HostsWired f ep) (h : FatTreeWired f ep) :
    FabricWired f ep := by
  have hr : f.kind ≠ .Rail := by rw [hk]; simp
  obtain ⟨hb, ha, hmax, la, lb, lc, ld, ea, eb, ec, ed⟩ := h
  exact {
    params_match := by unfold ParamsMatch; rw [hk]; exact ⟨hb, ha, by rw [u32_max_val]; exact hmax⟩
    host_up_len := hh.1
    host_dn_len := hh.2.1
    host_leaves := fun i hi => (hh.get i hi).1
    host_up_ep := fun i hi hu => (hh.get i hi).2.1.get hu
    host_down_ep := fun i hi hd => (hh.get i hi).2.2.get hd
    ft_cap := fun _ => la ▸ f.link_a.property
    ft_len_a := fun _ => la
    ft_len_b := fun _ => lb
    ft_len_c := fun _ => lc
    ft_len_d := fun _ => ld
    ft_ep_a := fun _ e g he hg hi => (ea e he g hg).get hi
    ft_ep_b := fun _ p g i hp hg hi' hi => (eb p hp g hg i hi').get hi
    ft_ep_c := fun _ p g c hp hg hc hi => (ec p hp g hg c hc).get hi
    ft_ep_d := fun _ g c p hg hc hp hi => (ed g hg c hc p hp).get hi
    rail_cap := fun h => absurd h hr
    rail_len_a := fun h => absurd h hr
    rail_len_b := fun h => absurd h hr
    rail_ep_a := fun h => absurd h hr
    rail_ep_b := fun h => absurd h hr }

theorem rail_wired {f : SprayFabric} {ep : event.LinkId → RailSpec.Node × RailSpec.Node}
    (hk : f.kind = .Rail) (hh : HostsWired f ep) (h : RailWired f ep) :
    FabricWired f ep := by
  have hr : f.kind ≠ .FatTree := by rw [hk]; simp
  obtain ⟨ha, hb, la, lb, ea, eb⟩ := h
  exact {
    params_match := by unfold ParamsMatch; rw [hk]; exact ⟨ha, hb⟩
    host_up_len := hh.1
    host_dn_len := hh.2.1
    host_leaves := fun i hi => (hh.get i hi).1
    host_up_ep := fun i hi hu => (hh.get i hi).2.1.get hu
    host_down_ep := fun i hi hd => (hh.get i hi).2.2.get hd
    ft_cap := fun h => absurd h hr
    ft_len_a := fun h => absurd h hr
    ft_len_b := fun h => absurd h hr
    ft_len_c := fun h => absurd h hr
    ft_len_d := fun h => absurd h hr
    ft_ep_a := fun h => absurd h hr
    ft_ep_b := fun h => absurd h hr
    ft_ep_c := fun h => absurd h hr
    ft_ep_d := fun h => absurd h hr
    rail_cap := fun _ => la ▸ f.link_a.property
    rail_len_a := fun _ => la
    rail_len_b := fun _ => lb
    rail_ep_a := fun _ s p hs hp hi => (ea s hs p hp).get hi
    rail_ep_b := fun _ p d hp hd hi => (eb p hp d hd).get hi }

/-- Executable check that a captured table is wired. -/
def FabricCapture.check (c : FabricCapture) : Bool :=
  let f := c.rust
  let ep := c.ends
  let hosts :=
    f.host_uplink.val.length == f.host_switch.val.length &&
    f.host_downlink.val.length == f.host_switch.val.length &&
    decide (0 < f.host_switch.val.length) &&
    decide (∀ h < f.host_switch.val.length, ∃ s ∈ f.host_switch.val[h]?,
      s.val < f.param_a.val ∧
      Joins ep f.host_uplink h (.host h, .switch s.val) ∧
      Joins ep f.host_downlink h (.switch s.val, .host h))
  hosts && if c.rail then
    @decide (RailWired f ep) (by unfold RailWired; infer_instance)
  else
    @decide (FatTreeWired f ep) (by unfold FatTreeWired; infer_instance)

/-- A captured table that passes the check meets the premise of the path theorems. -/
theorem FabricCapture.wired {c : FabricCapture} (h : c.check = true) :
    FabricWired c.rust c.ends ∧ 0 < c.rust.host_switch.length := by
  simp only [FabricCapture.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu, hd⟩, hpos⟩, hh⟩, h⟩ := h
  have hosts : HostsWired c.rust c.ends := ⟨hu, hd, hh⟩
  refine ⟨?_, hpos⟩
  cases hr : c.rail with
  | true =>
    rw [hr] at h
    exact rail_wired (by simp [FabricCapture.rust, hr]) hosts (by simpa using h)
  | false =>
    rw [hr] at h
    exact fat_tree_wired (by simp [FabricCapture.rust, hr]) hosts (by simpa using h)

/-- The captured penalty state of one flow, in the layout of `SprayFeedbackState`. -/
structure FifoCapture where
  cursor : Nat
  blockedUntil : List Nat
  prev : List Nat
  next : List Nat
  head : Nat
  tail : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

def FifoCapture.rust (c : FifoCapture) : spray.SprayFeedbackState where
  cursor := u64Of c.cursor
  blocked_until := vecOf (c.blockedUntil.map u64Of)
  fifo_prev := vecOf (c.prev.map u32Of)
  fifo_next := vecOf (c.next.map u32Of)
  fifo_head := u32Of c.head
  fifo_tail := u32Of c.tail
  fifo_count := u32Of c.count

/-- The queue read from the captured `next` links, starting at `ev`. -/
def FifoCapture.walk (c : FifoCapture) : Nat → Nat → List FifoEntry
  | 0, _ => []
  | fuel + 1, ev =>
    match c.blockedUntil[ev]?, c.next[ev]? with
    | some t, some n => { ev := ev, untilNs := t } :: c.walk fuel n
    | _, _ => []

def FifoCapture.queue (c : FifoCapture) : List FifoEntry := c.walk c.blockedUntil.length c.head

/-- Element `i` of a vector has numeric value `n`. -/
def ValAt {ty : UScalarTy} (v : alloc.vec.Vec (UScalar ty)) (i n : Nat) : Prop :=
  (v.val[i]?).map UScalar.val = some n

instance {ty : UScalarTy} (v : alloc.vec.Vec (UScalar ty)) (i n : Nat) : Decidable (ValAt v i n) :=
  inferInstanceAs (Decidable (_ = _))

theorem ValAt.get {ty : UScalarTy} {v : alloc.vec.Vec (UScalar ty)} {i n : Nat}
    (h : ValAt v i n) (hi : i < v.length) : (v.val[i]'hi).val = n := by
  have hi' : i < v.val.length := hi
  unfold ValAt at h
  rw [List.getElem?_eq_getElem hi'] at h
  exact Option.some.inj h

/-- Finite form of `ConcreteFifoInv` for a nonempty queue. -/
def FifoLinked (E : Nat) (fb : spray.SprayFeedbackState) (q : List FifoEntry) : Prop :=
  1 ≤ E ∧ E ≤ maxEntropyCount ∧
  fb.fifo_prev.val.length = E ∧ fb.fifo_next.val.length = E ∧ fb.blocked_until.val.length = E ∧
  ((∀ e ∈ q, e.ev < E ∧ e.untilNs > 0) ∧ (q.map (·.ev)).Nodup ∧
    (q.map (·.untilNs)).Pairwise (· ≤ ·)) ∧
  fb.fifo_count.val = q.length ∧ 0 < q.length ∧
  q[0]?.map (·.ev) = some fb.fifo_head.val ∧
  q[q.length - 1]?.map (·.ev) = some fb.fifo_tail.val ∧
  (∀ i < q.length, ∃ e ∈ q[i]?,
    ValAt fb.fifo_prev e.ev (if i = 0 then u32Max else (q[i - 1]?.map (·.ev)).getD 0) ∧
    ValAt fb.fifo_next e.ev
      (if i + 1 = q.length then u32Max else (q[i + 1]?.map (·.ev)).getD 0)) ∧
  (∀ ev < E, ev ∉ q.map (·.ev) →
    ValAt fb.fifo_prev ev u32Max ∧ ValAt fb.fifo_next ev u32Max) ∧
  (∀ ev < E, ValAt fb.blocked_until ev (fifoLookup q ev))

instance (E : Nat) (fb : spray.SprayFeedbackState) (q : List FifoEntry) :
    Decidable (FifoLinked E fb q) := by
  unfold FifoLinked; infer_instance

theorem fifo_linked {E : Nat} {fb : spray.SprayFeedbackState} {q : List FifoEntry}
    (h : FifoLinked E fb q) : ConcreteFifoInv E fb q := by
  have hmax : U32.max = u32Max := u32_max_val
  obtain ⟨e1, e2, lp, ln, lu, hv, hc, hpos, hh, ht, hin, hout, hu⟩ := h
  refine ⟨⟨e1, e2, lp, ln, hv, hc, ?_, ?_, ?_, ?_⟩, lu, fun ev hev => (hu ev ?_).get hev⟩
  · intro h; simp [h] at hpos
  · intro hq
    have hl : q.length - 1 < q.length := by omega
    rw [List.getElem?_eq_getElem hpos] at hh
    rw [List.getElem?_eq_getElem hl] at ht
    exact ⟨(Option.some.inj hh).symm, (Option.some.inj ht).symm⟩
  · intro i hi hp hn
    obtain ⟨e, he, h1, h2⟩ := hin i hi
    rw [List.getElem?_eq_getElem hi] at he
    cases Option.some.inj he
    refine ⟨(h1.get hp).trans ?_, (h2.get hn).trans ?_⟩
    · by_cases h0 : i = 0
      · simp [h0, hmax]
      · have : i - 1 < q.length := by omega
        simp [h0, List.getElem?_eq_getElem this]
    · by_cases h0 : i + 1 = q.length
      · simp [h0, hmax]
      · have : i + 1 < q.length := by omega
        simp [h0, List.getElem?_eq_getElem this]
  · intro ev hp hn hev
    have : ev < E := by rw [← lp]; exact hp
    rw [hmax]; exact ⟨(hout ev this hev).1.get hp, (hout ev this hev).2.get hn⟩
  · rw [← lu]; exact hev

end SprayProof
