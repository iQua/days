import Proof.Endpoints.KeyCompare
import Proof.Endpoints.KeyEq
import Batteries.Tactic.OpenPrivate

namespace KeyProof

open Aeneas.Std Result RustEndpoints.scenario.compile RustEndpoints.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog FlowSpec
open private flowSetOrdKey from LeanGuard.Days.EcmpEventLog

/-- The same key is used by the checker for two successive nonempty sets. -/
theorem checker_key (s : SetKey) :
    s.words = flowSetOrdKey s.count s.priority s.traffic s.pairing := rfl

theorem pairing_cmp (a b : PairingPolicy) :
    PairingPolicy.Insts.CoreCmpOrd.cmp a b = ok (compare (pairing a).ordTag (pairing b).ordTag) := by
  cases a <;> cases b <;> simp [PairingPolicy.Insts.CoreCmpOrd.cmp,
    PairingPolicy.read_discriminant, pairing, Pairing.ordTag] <;> rfl

private theorem pairing_words (a b : PairingPolicy) :
    (pairing a).ordTag = (pairing b).ordTag ↔ a = b := by
  cases a <;> cases b <;> simp [pairing, Pairing.ordTag]

variable {rs : List RoceTrafficKey}

section Sets
variable {x y : FlowSetKey} {a b : SetKey}

theorem set_cmp (canon : Canonical rs) (left : setKey rs x = some a) (right : setKey rs y = some b) :
    FlowSetKey.Insts.CoreCmpOrd.cmp x y = ok (compare a.words b.words) := by
  obtain ⟨tx, hx, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨ty, hy, rfl⟩ := Option.map_eq_some_iff.mp right
  have tr := traffic_cmp canon hx hy
  simp only [FlowSetKey.Insts.CoreCmpOrd.cmp, tr.1, core.cmp.impls.OrdU64.cmp,
    core.cmp.impls.OrdU8.cmp, lift, bind_ok, pairing_cmp, SetKey.words, tr.2,
    List.cons_append, List.nil_append, List.compare_cons_cons, List.compare_nil_nil,
    Ordering.then_eq]
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem set_partial_cmp (canon : Canonical rs)
    (left : setKey rs x = some a) (right : setKey rs y = some b) :
    FlowSetKey.Insts.CoreCmpPartialOrdFlowSetKey.partial_cmp x y =
      ok (some (compare a.words b.words)) := by
  simp [FlowSetKey.Insts.CoreCmpPartialOrdFlowSetKey.partial_cmp, set_cmp canon left right]

theorem set_eq_iff (canon : Canonical rs)
    (left : setKey rs x = some a) (right : setKey rs y = some b) :
    x = y ↔ a.words = b.words := by
  obtain ⟨tx, hx, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨ty, hy, rfl⟩ := Option.map_eq_some_iff.mp right
  simp only [SetKey.words, List.cons_append, List.nil_append, List.cons.injEq,
    (traffic_cmp canon hx hy).same, ← traffic_eq_iff canon hx hy, pairing_words]
  cases x
  cases y
  simp [UScalar.eq_equiv]

end Sets

section Explicit
variable {x y : ExplicitFlowKey} {a b : ExplicitKey}

theorem explicit_cmp (canon : Canonical rs)
    (left : explicitKey rs x = some a) (right : explicitKey rs y = some b) :
    ExplicitFlowKey.Insts.CoreCmpOrd.cmp x y = ok (compare a.words b.words) := by
  obtain ⟨tx, hx, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨ty, hy, rfl⟩ := Option.map_eq_some_iff.mp right
  simp only [ExplicitFlowKey.Insts.CoreCmpOrd.cmp, (traffic_cmp canon hx hy).1,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU8.cmp, lift, bind_ok, ExplicitKey.words,
    List.cons_append, List.nil_append, List.compare_cons_cons]
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem explicit_partial_cmp (canon : Canonical rs)
    (left : explicitKey rs x = some a) (right : explicitKey rs y = some b) :
    ExplicitFlowKey.Insts.CoreCmpPartialOrdExplicitFlowKey.partial_cmp x y =
      ok (some (compare a.words b.words)) := by
  simp [ExplicitFlowKey.Insts.CoreCmpPartialOrdExplicitFlowKey.partial_cmp,
    explicit_cmp canon left right]

theorem explicit_eq_iff (canon : Canonical rs)
    (left : explicitKey rs x = some a) (right : explicitKey rs y = some b) :
    x = y ↔ a.words = b.words := by
  obtain ⟨tx, hx, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨ty, hy, rfl⟩ := Option.map_eq_some_iff.mp right
  simp only [ExplicitKey.words, List.cons_append, List.nil_append, List.cons.injEq,
    ← traffic_eq_iff canon hx hy]
  cases x
  cases y
  simp [UScalar.eq_equiv]

end Explicit
end KeyProof
