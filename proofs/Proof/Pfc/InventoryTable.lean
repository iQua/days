import Proof.Pfc.Inventory
import Proof.Pfc.Effects

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate.parked
open LeanGuard.Days.Semantics

/-- The generator table is sorted by flow and its nonzero-sized elements
fit a Rust allocation. The two priority readers use the same flow table.
The numeric bounds come from admission, independent of the restart. -/
structure InventoryInputs {T : Type} (read : Priority T) (ctx : T) (now : Nat)
    (generators : Table) (stages : Slice (Option CollectiveStage))
    (classes : event.FlowId → Option U8) (mask : Pfc.PauseMask) : Prop where
  sorted : generators.val.Pairwise (fun g h => g.flow.val < h.flow.val)
  allocation : generators.val.length ≤ Isize.max.toNat
  lookup : ∀ id d, classes id = some d → read.call ctx id = ok (.Ok d)
  bounds : ∀ c i g r, Selected generators stages classes mask c i →
    generators.val[i]? = some g → g.kind = .Roce r →
      0 < r.pacer.pacing_interval_ns.val ∧ r.snd_una.val ≤ g.bytes_emitted.val ∧
      (r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) ∧
      WhenDue r.controller now

variable {P B V T S : Type} {lookup : PriorityRead P} {gate : PauseRead B}
  {visit : Visit V} {p : P} {b : B} {classes : event.FlowId → Option U8}
  {mask : Pfc.PauseMask} {put : V → Nat × Nat → V}
  {read : Priority T} {ctx : T} {next : Positions S} {it : S}
  {generators : Table} {stages : Slice (Option CollectiveStage)} {now : Nat}

private def slotOf (q : Pair) := (q.parked.priority, q.position)

private theorem pairs (input : InventoryInputs read ctx now generators stages classes mask)
    (entries : List (Nat × Nat)) (order : entries.Pairwise (fun x y => x.2 < y.2))
    (members : ∀ e ∈ entries, Selected generators stages classes mask e.1 e.2) :
    ∃ qs, qs.map slotOf = entries ∧ PairTable read ctx now generators qs := by
  induction entries with
  | nil => exact ⟨[], rfl, by constructor <;> simp⟩
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    obtain ⟨qs, all, table⟩ := ih rest (fun y hy => members y (.tail _ hy))
    have selected := members x (.head _)
    obtain ⟨g, r, d, here, kind, readClass, eq, valid⟩ := selected
    obtain ⟨positive, outstanding, maximum, due⟩ :=
      input.bounds _ _ _ _ (members x (.head _)) here kind
    let q : Pair := ⟨x.2, ⟨g.flow.val, x.1, r.pacing_timer_payload.val,
      r.pacer.first_pacing_time_ns.val, r.pacer.pacing_interval_ns.val⟩,
      Grid.senderConfig r, Grid.senderState g r, DcqcnProof.cfg r.controller.config,
      DcqcnProof.state r.controller⟩
    have parked : Grid.Input g r q.parked :=
      grid_input valid rfl rfl rfl rfl positive outstanding maximum
    refine ⟨q :: qs, ?_, ?_, ?_⟩
    · rw [List.map_cons, all]
      rfl
    · apply List.pairwise_cons.mpr
      refine ⟨fun y hy => first (slotOf y) ?_, table.order⟩
      rw [← all]
      exact List.mem_map_of_mem hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hit
      · exact ⟨g, r, here, ⟨kind, parked, rfl, rfl, rfl, rfl, due⟩, d,
          input.lookup _ _ readClass, eq⟩
      · exact table.atIndex y hit

/-- Strictly increasing positions select at most one pair per generator.
There is room for both a rate record and a sender record for every pair. -/
theorem PairTable.record_room {qs : List Pair} (table : PairTable read ctx now generators qs)
    (allocation : generators.val.length ≤ Isize.max.toNat) :
    2 * qs.length ≤ Usize.max := by
  have pos : (qs.map Pair.position).Pairwise (· < ·) := List.pairwise_map.mpr table.order
  have sub : qs.map Pair.position ⊆ List.range generators.val.length := by
    intro i hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, hit, _⟩ := table.atIndex q hq
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose
  have bound : qs.length ≤ generators.val.length := by
    simpa using pos.nodup.length_le_of_subset sub
  have width : 2 * Isize.max.toNat ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Isize.numBits, Usize.max, Usize.numBits, h]
  exact le_trans (Nat.mul_le_mul_left _ (bound.trans allocation)) width

/-- The set iterator exposes only generator positions. -/
def GetPositions {S : Type} (next : Positions S) : S → List Nat → Prop
  | it, [] => ∃ last, next.call_mut it () = ok (none, last)
  | it, x :: xs => ∃ i rest, next.call_mut it () = ok (some i, rest) ∧ i.val = x ∧
      GetPositions next rest xs

theorem enumerates_iff (qs : List Pair) :
    Enumerates next it qs ↔ GetPositions next it (qs.map Pair.position) := by
  induction qs generalizing it with
  | nil => rfl
  | cons q qs ih => simp only [Enumerates, List.map_cons, GetPositions, ih]

private theorem from_set {qs : List Pair} (table : PairTable read ctx now generators qs)
    (positions : List Nat) (strict : positions.Pairwise (· < ·))
    (same : ∀ i, i ∈ qs.map Pair.position ↔ i ∈ positions)
    (steps : GetPositions next it positions) : Enumerates next it qs := by
  have pairwise : (qs.map Pair.position).Pairwise (· < ·) := List.pairwise_map.mpr table.order
  have perm := (List.perm_ext_iff_of_nodup pairwise.nodup strict.nodup).mpr same
  rw [enumerates_iff, List.Perm.eq_of_pairwise' pairwise strict perm]
  exact steps

/-- Connect the actual scan to the host role. Admission compares the
computed sets with the stored sets. The addressed set is iterated in
strictly increasing position order. No sender views, timer or record
bounds are required from the iterator. -/
theorem inventory_table (f : Frame)
    (view : InventoryView lookup gate visit p b classes mask put)
    (input : InventoryInputs read ctx f.now generators stages classes mask)
    (noHpcc : ∀ g ∈ generators.val, ∀ h, g.kind ≠ .Hpcc h)
    (initial : V) (contains : V → Nat × Nat → Prop) (empty : ∀ x, ¬ contains initial x)
    (insert : ∀ v x y, y.1 < 8 → y.2 < generators.val.length →
      (contains (put v y) x ↔ x = y ∨ contains v x))
    (accepted : Nat × Nat → Prop)
    (checked : ∀ out, inventory lookup gate visit generators stages none none p b initial = ok out →
      ∀ e, contains out e ↔ accepted e)
    (positions : List Nat) (strict : positions.Pairwise (· < ·))
    (stored : ∀ i, i ∈ positions ↔ accepted (f.header.priority, i))
    (steps : GetPositions next it positions) :
    ∃ qs : List Pair, qs.Pairwise (fun q r => q.parked.flow < r.parked.flow) ∧
      (∀ c i, (∃ q ∈ qs, q.parked.priority = c ∧ q.position = i) ↔
        Selected generators stages classes mask c i) ∧
      PairTable read ctx f.now generators qs ∧
      let picked := qs.filter (fun q => q.parked.priority == f.header.priority)
      Enumerates next it picked ∧ PairTable read ctx f.now generators picked ∧
        2 * picked.length ≤ Usize.max := by
  obtain ⟨entries, _, order, listed⟩ := inventory_refines view generators stages noHpcc initial
  obtain ⟨out, run, sets⟩ := inventory_sets view generators stages noHpcc initial contains empty insert
  obtain ⟨qs, projected, table⟩ :=
    pairs input entries order (fun e he => (listed e.1 e.2).mp he)
  have complete (c i : Nat) : (∃ q ∈ qs, q.parked.priority = c ∧ q.position = i) ↔
      Selected generators stages classes mask c i := by
    rw [← listed, ← projected]
    simp only [List.mem_map, slotOf, Prod.mk.injEq]
  refine ⟨qs, ?_, complete, table, ?_⟩
  · have ordered := inventory_order order listed input.sorted
    rw [← projected, List.pairwise_map] at ordered
    apply ordered.imp_of_mem
    intro q r hq hr rel
    obtain ⟨g, h, atg, ath, lt⟩ := rel
    obtain ⟨_, _, x, qv, _⟩ := table.atIndex q hq
    obtain ⟨_, _, y, rv, _⟩ := table.atIndex r hr
    simp only [slotOf, x, y, Option.some.injEq] at atg ath
    subst g h
    rwa [qv.parked.flow, rv.parked.flow] at lt
  · let picked := qs.filter (fun q => q.parked.priority == f.header.priority)
    have subset : PairTable read ctx f.now generators picked :=
      ⟨table.order.filter _, fun q h => table.atIndex q (List.mem_filter.mp h).1⟩
    refine ⟨from_set subset positions strict ?_ steps, subset, subset.record_room input.allocation⟩
    intro i
    rw [stored, ← checked out run, sets, ← complete]
    simp only [List.mem_map, List.mem_filter, beq_iff_eq, and_assoc]

end PfcControl.Host
