import Proof.Dispatch.Facts
import Proof.Dispatch.Sizes
import Proof.Spray.SpecLaws
import Proof.Plb.Path

/-! # A path for every successful choice

An ordinary draw supplies a rank for both directions. A label instead
selects a path with the key for the requested direction. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime SprayProof SpraySpec
open HostArm

/-! ## Every number below the count is a path -/

theorem switchPath_some {f : Fabric} {src dst rank : Nat} (less : rank < f.candidateCount src dst) :
    ∃ p, f.switchPath src dst rank = some p := by
  cases f with
  | fatTree t =>
    simp only [Fabric.candidateCount] at less
    simp only [Fabric.switchPath]
    split at less
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at less
      · rename_i eq; rw [ite_eq_left eq, ite_eq_left (by omega)]; exact ⟨_, rfl⟩
      · rename_i ne
        rw [ite_eq_right ne]
        split at less
        · rename_i pod; rw [ite_eq_left pod, ite_eq_left less]; exact ⟨_, rfl⟩
        · rename_i pods; rw [ite_eq_right pods, ite_eq_left less]; exact ⟨_, rfl⟩
    · exact absurd less (Nat.not_lt_zero _)
  | rail a p =>
    simp only [Fabric.candidateCount] at less
    simp only [Fabric.switchPath]
    split at less
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at less
      · rename_i eq; rw [ite_eq_left eq, ite_eq_left (by omega)]; exact ⟨_, rfl⟩
      · rename_i ne; rw [ite_eq_right ne, ite_eq_left less]; exact ⟨_, rfl⟩
    · exact absurd less (Nat.not_lt_zero _)

/-- The hash of a switch names a path for every value, if there is one. -/
theorem ecmpRank_some {f : Fabric} {src dst : Nat} (some' : 1 ≤ f.candidateCount src dst) (seed key ev : Nat) :
    ∃ r, f.ecmpRank seed key src dst ev = some r := by
  cases f with
  | fatTree t =>
    simp only [Fabric.candidateCount] at some'
    simp only [Fabric.ecmpRank]
    split at some'
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at some'
      · rename_i eq; rw [ite_eq_left eq]; exact ⟨_, rfl⟩
      · rename_i ne
        rw [ite_eq_right ne]
        split at some'
        · rename_i pod; rw [ite_eq_left pod, ite_eq_right (by omega)]; exact ⟨_, rfl⟩
        · rename_i pods
          rw [ite_eq_right pods, ite_eq_right (fun zero => by rw [zero] at some'; simp at some')]; exact ⟨_, rfl⟩
    · omega
  | rail a p =>
    simp only [Fabric.candidateCount] at some'
    simp only [Fabric.ecmpRank]
    split at some'
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at some'
      · rename_i eq; rw [ite_eq_left eq]; exact ⟨_, rfl⟩
      · rename_i ne; rw [ite_eq_right ne, ite_eq_right (by omega)]; exact ⟨_, rfl⟩
    · omega

/-- Two leaves of a wired fabric have a path. -/
theorem wired_ways {fabric : spray.SprayFabric} (match' : ParamsMatch fabric.kind fabric.param_a fabric.param_b) {src dst : Nat}
    (one : src < fabric.param_a.val) (two : dst < fabric.param_a.val) :
    1 ≤ (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).candidateCount src dst := by
  cases kind : fabric.kind with
  | FatTree =>
    simp only [ParamsMatch, kind] at match'
    have leaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
      rw [ft_tree_leaves]; omega
    simp only [fabricOf, Fabric.candidateCount, leaves, ft_tree_width, one, two, and_self, ite_true]
    split
    · omega
    · split
      · exact match'.1
      · exact Nat.mul_pos match'.1 match'.1
  | Rail =>
    simp only [ParamsMatch, kind] at match'
    simp only [fabricOf, Fabric.candidateCount, one, two, and_self, ite_true]
    split <;> omega

/-- **What the validator checks of the fabric and of each sprayed flow**: the link tables join
    the switches in this shape, and both hosts of the flow are in the table of hosts. -/
structure Charted (plan : spray.SprayImage) : Prop where
  wired : ∃ ep, FabricWired plan.fabric ep
  slots : ∀ f ∈ plan.flows.val, usesPaths f = true →
    f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length

/-- The two hosts of a sprayed flow have a path. -/
theorem Charted.some_way {plan : spray.SprayImage} (drawn : Charted plan) {f : spray.SprayFlowState} (mem : f ∈ plan.flows.val)
    (routed : usesPaths f = true) {m : U32} (count : ways plan f = ok m) : 1 ≤ m.val := by
  obtain ⟨ep, wired⟩ := drawn.wired
  obtain ⟨srcIn, dstIn⟩ := drawn.slots f mem routed
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := u32_to_usize_val _
  have srcIn' : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ srcIn
  have dstIn' : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ dstIn
  obtain ⟨m', counted, value⟩ := candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
    (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]) (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val])
    wired.params_match
  unfold ways at count
  rw [StoreProof.vindex _ _ srcIn', StoreProof.vindex _ _ dstIn', bind_ok, bind_ok, counted] at count
  rw [← same count, value]
  exact wired_ways wired.params_match (wired.host_leaves _ srcIn') (wired.host_leaves _ dstIn')

/-- Order the same pair of host slots for data or for its answer. -/
def fromSlot (f : spray.SprayFlowState) (data : Bool) : Usize :=
  UScalar.cast .Usize (if data then f.src_slot else f.dst_slot)

def toSlot (f : spray.SprayFlowState) (data : Bool) : Usize :=
  UScalar.cast .Usize (if data then f.dst_slot else f.src_slot)

theorem slots_for (f : spray.SprayFlowState) (data : Bool) :
    f.slots (¬ data) = ok (fromSlot f data, toSlot f data) := by
  rw [slots_refines]
  cases data <;> rfl

theorem slot_bounds {f : spray.SprayFlowState} {n : Nat} (data : Bool)
    (a : f.src_slot.val < n) (b : f.dst_slot.val < n) :
    (fromSlot f data).val < n ∧ (toSlot f data).val < n := by
  cases data <;> simp [fromSlot, toSlot, a, b]

/-- The choice `value` of a packet of the flow `f` names a path, and the engine decodes it. -/
def Decodable (plan : spray.SprayImage) (seed : U64) (f : spray.SprayFlowState) (value : U32) : Prop :=
  ∀ reply, ∃ path, f.path plan.fabric plan.config.mode seed reply value = ok (some path)

theorem Charted.leads {plan : spray.SprayImage} (drawn : Charted plan) {f : spray.SprayFlowState} (mem : f ∈ plan.flows.val)
    (routed : usesPaths f = true) (seed : U64) {value m : U32} (count : ways plan f = ok m)
    (plain : f.plb = none) (active : plan.config.mode ≠ .Static)
    (low : plan.config.mode = .Random ∨ plan.config.mode = .Permute ∨ plan.config.mode = .Adaptive → value.val < m.val) : Decodable plan seed f value := by
  obtain ⟨ep, wired⟩ := drawn.wired
  obtain ⟨srcIn, dstIn⟩ := drawn.slots f mem routed
  have some' := drawn.some_way mem routed count
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := u32_to_usize_val _
  have srcIn' : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ srcIn
  have dstIn' : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ dstIn
  have one := StoreProof.vindex plan.fabric.host_switch _ srcIn'
  have two := StoreProof.vindex plan.fabric.host_switch _ dstIn'
  obtain ⟨m', counted, value'⟩ := candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
    (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]) (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val])
    wired.params_match
  have : m' = m := by
    unfold ways at count
    rw [one, two, bind_ok, bind_ok, counted] at count
    exact same count
  subst this
  obtain ⟨r, ranked, spec⟩ := choice_to_rank_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b plan.config.mode seed
    f.flow_key (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val])
    (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val]) value wired.params_match active
  have named : ∃ k, (fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val).choiceToRank
      (modeToSpec plan.config.mode) seed.val f.flow_key.val (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]).val
      (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val]).val value.val = some k := by
    cases mode : plan.config.mode with
    | Static => exact False.elim (active mode)
    | Random => exact ⟨_, ite_eq_left (value' ▸ low (.inl mode))⟩
    | Permute => exact ⟨_, ite_eq_left (value' ▸ low (.inr (.inl mode)))⟩
    | Ecmp => exact ecmpRank_some (value' ▸ some') _ _ _
    | Feedback => exact ecmpRank_some (value' ▸ some') _ _ _
    | Adaptive => exact ⟨_, ite_eq_left (value' ▸ low (.inr (.inr mode)))⟩
  obtain ⟨k, named⟩ := named
  rw [named] at spec
  obtain ⟨rank, rfl, eq⟩ := Option.map_eq_some_iff.mp spec
  have less := choiceToRank_lt_candidateCount named
  obtain ⟨res, decoded, links⟩ := decode_path_links_refines plan.fabric ep wired (UScalar.cast .Usize f.src_slot)
    (UScalar.cast .Usize f.dst_slot) rank srcIn' dstIn'
  obtain ⟨p, path⟩ := switchPath_some (eq ▸ less)
  rw [Fabric.routeLinks, path] at links
  obtain ⟨dp, rfl, _⟩ := Option.map_eq_some_iff.mp links
  intro reply
  simp only [spray.SprayFlowState.path, plain, lift, one, two, bind_ok, ranked,
    spray.SprayFlowState.slots]
  cases reply <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  · exact ⟨dp, decoded⟩
  · obtain ⟨res, back, links⟩ := decode_path_links_refines plan.fabric ep wired _ _ rank dstIn' srcIn'
    rw [Fabric.routeLinks, switchPath_reverse, path] at links
    obtain ⟨ans, rfl, _⟩ := Option.map_eq_some_iff.mp links
    exact ⟨ans, back⟩

private theorem labelled_route {plan : spray.SprayImage} (drawn : Charted plan) (seed key : U64) (src dst label : U32)
    (hs : src.val < plan.fabric.host_switch.val.length) (hd : dst.val < plan.fabric.host_switch.val.length) :
    ∃ path, PlbProof.route plan.fabric seed key src dst label = ok (some path) := by
  obtain ⟨ep, wired⟩ := drawn.wired
  obtain ⟨res, run, links⟩ := PlbProof.route_refines plan.fabric ep wired seed key src dst label hs hd
  have ways := wired_ways (fabric := plan.fabric) wired.params_match (wired.host_leaves _ hs) (wired.host_leaves _ hd)
  obtain ⟨rank, ranked⟩ := ecmpRank_some ways seed.val key.val label.val
  obtain ⟨p, path⟩ := switchPath_some (ecmpRank_lt_candidateCount ranked)
  simp only [Fabric.ecmpRouteLinks, Fabric.ecmpSwitchPath, ranked, Option.bind_some, path, Option.map_some] at links
  obtain ⟨dp, rfl, _⟩ := Option.map_eq_some_iff.mp links
  exact ⟨dp, run⟩

/-- Feedback hashes the stored label with the reverse key. -/
theorem Charted.labelled {plan : spray.SprayImage} (drawn : Charted plan) {f : spray.SprayFlowState}
    (mem : f ∈ plan.flows.val) (routed : usesPaths f = true) (seed : U64) (value : U32)
    {row : plb.PlbFlow} (labelled : f.plb = some row) : Decodable plan seed f value := by
  obtain ⟨hs, hd⟩ := drawn.slots f mem routed
  intro reply
  rw [PlbProof.labelled_path _ _ row labelled, PlbProof.path_of_label_eq]
  cases reply with
  | false => exact labelled_route drawn seed f.flow_key _ _ value hs hd
  | true => exact labelled_route drawn seed row.feedback_key _ _ value hd hs

/-- The initial rank of an adaptive packet decodes in both directions. -/
theorem Charted.zero {plan : spray.SprayImage} (drawn : Charted plan) {f : spray.SprayFlowState}
    (mem : f ∈ plan.flows.val) (routed : usesPaths f = true) (seed : U64)
    (mode : plan.config.mode = .Adaptive) : Decodable plan seed f 0#u32 := by
  cases row : f.plb with
  | some label => exact drawn.labelled mem routed seed _ row
  | none =>
    obtain ⟨ep, wired⟩ := drawn.wired
    obtain ⟨a, b⟩ := drawn.slots f mem routed
    have src : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := by rw [u32_to_usize_val]; exact a
    have dst : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := by rw [u32_to_usize_val]; exact b
    obtain ⟨m, count, _⟩ := candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
      (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val])
      (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val]) wired.params_match
    have counted : ways plan f = ok m := by
      unfold ways
      rw [StoreProof.vindex _ _ src, bind_ok, StoreProof.vindex _ _ dst, bind_ok, count]
    exact drawn.leads mem routed seed counted row (by simp [mode]) (fun _ => drawn.some_way mem routed counted)

end DispatchProof.Completion
