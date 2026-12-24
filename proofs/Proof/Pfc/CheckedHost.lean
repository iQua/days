import Proof.Pfc.InventoryTable
import Proof.Pfc.CheckedQueue
import Proof.Pfc.ReceiveHost
import Proof.Pfc.Order

/-! Compose the checked class inventory and the receiving process with one
port, mask, generator table, and reverse-lane event. -/

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event RustTime.scalar
open EventProof (Children)

theorem child_room (p : Port) (f : Frame) (stop : Nat) (qs : List Pair) (children : Children)
    (room : 2 * qs.length ≤ Usize.max)
    (allocated : children.val.length ≤ Isize.max.toNat) :
    children.val.length + (proposal p f stop qs).children.length ≤ Usize.max := by
  have one : (wake p f).toList.length ≤ 1 := by cases wake p f <;> simp
  have width : 2 * Isize.max.toNat + 1 = Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Isize.numBits, Usize.max, Usize.numBits, h]
  have bound : (proposal p f stop qs).resumes.length ≤ qs.length := by
    simp only [proposal, step, restartPairs, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have armed := List.length_filter_le Restart.armed (proposal p f stop qs).resumes
  change children.val.length +
    (issue f p.cursor (requests (wake p f) (proposal p f stop qs).resumes)).length ≤ Usize.max
  rw [issue_length, requests, List.length_append, List.length_map, List.length_map]
  omega

/-- The host transition uses precisely the admitted entries, ordered by
flow. The primitive contracts describe reads and a sorted set iterator.
No enumeration of senders, effects, or capacity bound on the proposal is
assumed. Both checks and the running process use the same local state. -/
theorem checked_host {P B V T S C : Type} {lookup : PriorityRead P} {gate : PauseRead B}
    {visit : Visit V} {arg : P} {b : B} {classes : FlowId → Option U8}
    {put : V → Nat × Nat → V} {stages : Slice (Option CollectiveStage)}
    {read : Priority T} {ctx : T} {next : Positions S} {it : S} {table : Generators}
    {qlookup : Switch.ClassRead C} {c : C} {left right : Slice PayloadId}
    {port : pfc.Port} {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}
    (stop : U64) (children : Children) (inp : Switch.Input port parent header p f)
    {packets : List (FlowDescriptor × PacketDescriptor)}
    (queue : Switch.Resident qlookup c left right packets) (physical : packets.map Switch.waiter = p.waiting)
    (resolved : ∀ g ∈ table.items.val, ∃ d, classes g.flow = some d)
    (view : InventoryView lookup gate visit arg b classes p.mask put)
    (input : InventoryInputs read ctx f.now table.items stages classes p.mask)
    (noHpcc : ∀ g ∈ table.items.val, ∀ h, g.kind ≠ .Hpcc h)
    (initial : V) (contains : V → Nat × Nat → Prop) (empty : ∀ x, ¬ contains initial x)
    (insert : ∀ v x y, y.1 < 8 → y.2 < table.items.val.length →
      (contains (put v y) x ↔ x = y ∨ contains v x))
    (accepted : Nat × Nat → Prop)
    (checked : ∀ out, validate.parked.inventory lookup gate visit table.items stages none none arg b
      initial = ok out → ∀ e, contains out e ↔ accepted e)
    (positions : List Nat) (strict : positions.Pairwise (· < ·))
    (stored : ∀ i, i ∈ positions ↔ accepted (f.header.priority, i))
    (steps : GetPositions next it positions)
    (allocated : children.val.length ≤ Isize.max.toNat) :
    ∃ qs : List Pair, qs.Pairwise (fun q r => q.parked.flow < r.parked.flow) ∧
      (∀ d i, (∃ q ∈ qs, q.parked.priority = d ∧ q.position = i) ↔
        Selected table.items stages classes p.mask d i) ∧
      (∀ i g r, table.items.val[i]? = some g → g.kind = .Roce r →
        ∃ d, classes g.flow = some d ∧ d.val < 8 ∧
          ((∃ q ∈ qs, q.parked.priority = d.val ∧ q.position = i) ↔
            member (activeAt stages i) r.window_parked p.mask d.val
              (Grid.senderConfig r) (Grid.senderState g r))) ∧
      PairTable read ctx f.now table.items qs ∧
      ∃ actual final out,
        pfc.resume.Port.receive_host qlookup next read port parent header stop (left, right)
          c table none it ctx children = ok (actual, final, out) ∧
        Output parent p f stop.val qs table port.cursor children actual final out := by
  obtain ⟨qs, order, all, snapshot, enumeration, picked, capacity⟩ :=
    inventory_table f view input noHpcc initial contains empty insert accepted checked
      positions strict stored steps
  have rows := physical ▸ queue.rows
  refine ⟨qs, order, all, ?_, snapshot, receive_host_refines stop children inp rows enumeration picked
    capacity (child_room p f stop.val qs children (snapshot.record_room input.allocation) allocated)⟩
  intro i g r slot kind
  obtain ⟨d, hd⟩ := resolved g (List.mem_of_getElem? slot)
  refine ⟨d, hd, view.bound _ _ hd, ?_⟩
  rw [all]
  simp [Selected, slot, kind, hd]

end PfcControl.Host
