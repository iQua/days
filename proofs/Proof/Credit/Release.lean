import Proof.Credit.Units

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec

theorem plus {a b : U64} (room : a.val + b.val ≤ U64.max) :
    ∃ x, U64.checked_add a b = some x ∧ x.val = a.val + b.val := by
  have spec := U64.checked_add_bv_spec a b
  cases h : U64.checked_add a b with
  | none => rw [h] at spec; omega
  | some x => rw [h] at spec; exact ⟨x, rfl, spec.2.1⟩

theorem minus {a b : U64} (enough : b.val ≤ a.val) :
    ∃ x, U64.checked_sub a b = some x ∧ x.val = a.val - b.val := by
  have spec := U64.checked_sub_bv_spec a b
  cases h : U64.checked_sub a b with
  | none => rw [h] at spec; omega
  | some x => rw [h] at spec; exact ⟨x, rfl, spec.2.1⟩

def amount (plan : Option CreditReturnPlan) : Option Nat :=
  plan.map fun r => r.header.credits.val

def routes (i : CreditIngressState) (pkt : PacketDescriptor) (plan : Option CreditReturnPlan) :
    Prop :=
  ∀ r ∈ plan, r.channel_index = i.control_channel_index ∧ r.flow = pkt.flow ∧
    r.header.controlled_link = i.controlled_link

def update (i : CreditIngressState) (held owed : U64) : CreditIngressState :=
  { i with occupancy_units := held, pending_return_units := owed }

/-- Release precisely one reservation, including any padding. The live
branch flushes the full accumulated debt for either reason, only once. -/
theorem release_refines (node : NodeId) (i : CreditIngressState) (pkt : PacketDescriptor)
    (hq : 0 < i.unit_bytes.val)
    (held : cost i.unit_bytes.val pkt.size_bytes.val ≤ i.occupancy_units.val)
    (bound : i.occupancy_units.val + i.pending_return_units.val ≤ U64.max) :
    ∃ plan left owed, credit.release node (some i) pkt =
        ok (.Ok plan, some (update i left owed)) ∧
      routes i pkt plan ∧ (pool (update i left owed), amount plan) =
        (pool i).release i.coalesce_units.val (cost i.unit_bytes.val pkt.size_bytes.val) := by
  obtain ⟨n, units, val⟩ := ingress_units i pkt.size_bytes hq
  obtain ⟨left, sub, remaining⟩ := minus (a := i.occupancy_units) (b := n) (by omega)
  obtain ⟨total, add, sum⟩ := plus (a := i.pending_return_units) (b := n) (by omega)
  simp only [credit.release, units, lift, bind_ok, sub, add, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv,
    show (0#u64).val = 0 from rfl]
  split_ifs <;> refine ⟨_, _, _, rfl, ?_, ?_⟩
  all_goals simp only [routes, Option.mem_def, Option.some.injEq, forall_eq', and_self,
    reduceCtorEq, IsEmpty.forall_iff, implies_true, Pool.release, pool, update, amount,
    Option.map_some, Option.map_none, show (0#u64).val = 0 from rfl]
  all_goals split_ifs <;> simp_all
  omega

theorem release_conserves {node : NodeId} {i : CreditIngressState} {pkt : PacketDescriptor}
    {g : Grant} {rest : Ledger} (whole : (rest.withPool (pool i)).conserved g)
    (word : g.units ≤ U64.max) (hq : 0 < i.unit_bytes.val) (size : 0 < pkt.size_bytes.val)
    (held : cost i.unit_bytes.val pkt.size_bytes.val ≤ i.occupancy_units.val) :
    ∃ plan left owed, credit.release node (some i) pkt =
        ok (.Ok plan, some (update i left owed)) ∧ routes i pkt plan ∧
      (∀ n ∈ amount plan, 0 < n) ∧
      ((rest.withPool (pool (update i left owed))).issue (amount plan)).conserved g := by
  have bound := tracker_bound whole
  simp only [pool] at bound
  obtain ⟨plan, left, owed, run, path, result⟩ :=
    release_refines node i pkt hq held (by omega)
  have transfer := release_conserved (n := cost i.unit_bytes.val pkt.size_bytes.val)
    i.coalesce_units.val whole held
  have positive := flush_rule (pool i) i.coalesce_units.val _ (cost_positive hq size)
  rw [← result] at transfer positive
  exact ⟨_, _, _, run, path, fun n hn => (positive.2.1 _ hn).1, transfer⟩

theorem unmonitored_release (node : NodeId) (pkt : PacketDescriptor) :
    credit.release node none pkt = ok (.Ok none, none) := rfl

end CreditProof
