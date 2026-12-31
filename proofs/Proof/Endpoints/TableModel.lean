import Proof.Endpoints.FlowTables
import Proof.Endpoints.SortModel

/-!
# A model of the flow table contracts

The sort contracts quantify over every slice, including keys with no entry
in any RoCE table. Sorting uses the numeric rank in those keys. Resolving the
rank is a separate step requiring a canonical table and valid lookups.
-/

namespace FlowProof.TableModel

open Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets EndpointProof KeyProof
open private termWords term_cmp from Proof.Endpoints.KeyCompare

def kind : TrafficKind → List Nat
  | .Constant => [0]
  | .Tcp .Reno sack => [1, sack.toNat]
  | .Tcp .Cubic sack => [2, sack.toNat]
  | .Tcp .Dctcp sack => [3, sack.toNat]
  | .Tcp .Bbr sack => [4, sack.toNat]
  | .Roce i => [5, i.val]

/-- The SACK flag breaks ties within each TCP algorithm, including mixed tables. -/
theorem compare_kind (a b : TrafficKind) :
    Compares (TrafficKind.Insts.CoreCmpOrd.cmp a b) (kind a) (kind b) := by
  cases a <;> cases b
  all_goals repeat' first | cases_type TcpAlgorithm | cases_type KeyFlag
  all_goals
    simp [Compares, TrafficKind.Insts.CoreCmpOrd.cmp, TcpAlgorithm.Insts.CoreCmpOrd.cmp,
      TrafficKind.read_discriminant, TcpAlgorithm.read_discriminant, kind, flag_cmp, bind_ok,
      List.compare_cons_cons, Nat.compare_eq_ite_lt]
  all_goals rfl

private def trafficWords (t : TrafficKey) : List Nat :=
  [t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val] ++
    termWords t.termination ++ kind t.kind

private theorem compare_traffic (a b : TrafficKey) :
    Compares (TrafficKey.Insts.CoreCmpOrd.cmp a b) (trafficWords a) (trafficWords b) := by
  have term := term_cmp a.termination b.termination
  have mode := compare_kind a.kind b.kind
  simp only [Compares, TrafficKey.Insts.CoreCmpOrd.cmp, term.1, mode.1, core.cmp.impls.OrdU64.cmp,
    lift, bind_ok, trafficWords, List.append_assoc, term.2, mode.2, List.cons_append,
    List.nil_append, List.compare_cons_cons, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

private def explicitWords (e : ExplicitFlowKey) : List Nat :=
  [e.source.val, e.target.val, e.priority.val] ++ trafficWords e.traffic

private theorem compare_explicit (a b : ExplicitFlowKey) :
    ExplicitFlowKey.Insts.CoreCmpOrd.cmp a b = ok (compare (explicitWords a) (explicitWords b)) := by
  simp only [ExplicitFlowKey.Insts.CoreCmpOrd.cmp, (compare_traffic a.traffic b.traffic).1,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU8.cmp, lift, bind_ok, explicitWords,
    List.cons_append, List.nil_append, List.compare_cons_cons]
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

private def setWords (s : FlowSetKey) : List Nat :=
  [s.flow_count.val, s.priority.val] ++ trafficWords s.traffic ++ [(pairing s.pairing).ordTag]

private theorem compare_set (a b : FlowSetKey) :
    FlowSetKey.Insts.CoreCmpOrd.cmp a b = ok (compare (setWords a) (setWords b)) := by
  have tr := compare_traffic a.traffic b.traffic
  simp only [FlowSetKey.Insts.CoreCmpOrd.cmp, tr.1, core.cmp.impls.OrdU64.cmp,
    core.cmp.impls.OrdU8.cmp, lift, bind_ok, pairing_cmp, setWords, tr.2,
    List.cons_append, List.nil_append, List.compare_cons_cons, List.compare_nil_nil,
    Ordering.then_eq]
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

private noncomputable def ordered {α β : Type} [LinearOrder β] (key : α → β) (s : Slice α) :
    { ys : Slice α // ys.val.Perm s.val ∧ ys.val.Pairwise (fun a b => key a ≤ key b) } :=
  Classical.indefiniteDescription _ (SortModel.slice s (fun a b => key a ≤ key b)
    (fun _ _ _ => le_trans) (fun a b => le_total (key a) (key b)))

private theorem sorted {α : Type} (key : α → List Nat) {cmp : α → α → Result Ordering}
    (agrees : ∀ a b, cmp a b = ok (compare (key a) (key b))) (s : Slice α) :
    SortedBy cmp (ordered key s).val.val := by
  refine List.Pairwise.imp ?_ (ordered key s).property.2
  intro a b le
  refine ⟨_, agrees a b, ?_⟩
  intro reverse
  apply not_lt_of_ge le
  rw [← list_before, Std.OrientedOrd.eq_swap, reverse]
  rfl

/-- Choose a sorted permutation for every slice. Membership uses the widened
host identity. Reservation models the vector length bound with no additional
resource failures and preserves the contents on both outcomes. -/
noncomputable def ops : Tables Unit where
  sort_explicit _ keys := ok (ordered explicitWords keys).val
  sort_sets _ keys := ok (ordered setWords keys).val
  sort_hosts _ ids := ok (ordered (fun i : Usize => i.val) ids).val
  contains _ ids host := ok (decide (host.val ∈ names ids.val))
  reserve _ flows n :=
    if flows.length + n.val ≤ Usize.max then ok (.Ok (), flows)
    else ok (.Err "capacity overflow", flows)

theorem reserve_ok (flows : Vec FlowInput) (n : Usize)
    (room : flows.length + n.val ≤ Usize.max) :
    ops.reserve () flows n = ok (.Ok (), flows) := by
  simp [ops, room]

theorem reserve_overflow (flows : Vec FlowInput) (n : Usize)
    (over : Usize.max < flows.length + n.val) :
    ops.reserve () flows n = ok (.Err "capacity overflow", flows) := by
  simp [ops, Nat.not_le.mpr over]

theorem valid : Library ops () where
  explicit keys := ⟨_, rfl, (ordered explicitWords keys).property.1,
    sorted explicitWords compare_explicit keys⟩
  sets keys := ⟨_, rfl, (ordered setWords keys).property.1, sorted setWords compare_set keys⟩
  hosts ids := by
    let hosts := ordered (fun i : Usize => i.val) ids
    refine ⟨hosts.val, rfl, hosts.property.1.map (fun i : Usize => i.val), ?_⟩
    rw [names, List.pairwise_map]
    exact hosts.property.2
  contains _ _ _ := rfl
  reserve flows n := by
    rcases le_or_gt (flows.length + n.val) Usize.max with room | over
    · exact .inl ⟨reserve_ok flows n room, room⟩
    · exact .inr ⟨_, reserve_overflow flows n over⟩

end FlowProof.TableModel
