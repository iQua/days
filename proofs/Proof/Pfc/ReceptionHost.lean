import Proof.Pfc.ReceptionHostRead

/-! The host caller, including the mutable slices returned to the owner
and the subsequent observations and terminal operation. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open EventProof (Children)

/-- The host returns precisely these fields through its owner borrows. -/
structure HostSlots (S W : Type) where
  controllers : Sets S
  positions : Sets W
  ready : Bool
  cursor : U64
  generators : Host.Generators

/-- The storage projection used for classification also owns the control
descriptor that will be retired after the host writes. -/
def Reads {D : Type} (read : PacketRead D) (ctx : D) (packets : Packets) : Prop :=
  ∀ id, read.call ctx id = ok (match packets id with
    | none => .Err (.UnknownPacket id)
    | some x => .Ok x.descriptor)

private theorem installed_length {parent : Event} {xs ys es rows}
    (h : Host.Applied parent xs es rows ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

private theorem pair_count {X : Type} {read : Host.Priority X} {ctx : X}
    {now : Nat} {table : Host.Table} {qs : List Host.Pair}
    (h : Host.PairTable read ctx now table qs) : qs.length ≤ table.val.length := by
  have sorted : (qs.map Host.Pair.position).Pairwise (· < ·) := List.pairwise_map.mpr h.order
  have sub : qs.map Host.Pair.position ⊆ List.range table.val.length := by
    intro i hi
    obtain ⟨q, mem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, entry, _⟩ := h.atIndex _ mem
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp entry).choose
  simpa using sorted.nodup.length_le_of_subset sub

theorem log_space {log rows : List Row} (before : log.length ≤ Isize.max.toNat)
    (extra : rows.length ≤ Isize.max.toNat) : log.length + 1 + rows.length ≤ Usize.max := by
  have width : 2 * Isize.max.toNat + 1 = Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Isize.numBits, Usize.max, Usize.numBits, h]
  omega

variable {S W I C Q D F A B V O : Type}
  {ops : pfc.reception.Controllers S} {ids : S → List NodeId}
  {park : pfc.reception.Parked W} {entries : W → List Nat}
  {next : Host.Positions I} {it : I} {look : Switch.ClassRead C} {c : C}
  {prio : Host.Priority Q} {q : Q}
  {sets : Sets S} {holds : Sets W} {parked : Nat → List Nat} {service : Option PayloadId}
  {ready : Bool} {cursor : U64} {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}
  {read : PacketRead D} {flows : FlowRead F} {d : D} {fc : F}
  {left right : Slice PayloadId} {packets : List (FlowDescriptor × PacketDescriptor)}
  {table : Host.Generators} {stages : Slice (Option CollectiveStage)}
  {classes : FlowId → Option U8}
  {lookup : Host.PriorityRead A} {gate : Host.PauseRead B} {visit : Host.Visit V}
  {arg : A} {b : B} {put : V → Nat × Nat → V} {initial : V} {contains : V → Nat × Nat → Prop}
  {sink : pfc.reception.Sink O} {view : O → Projection (HostSlots S W)}

/-- The three live calls of the host handler on a controlled egress.
The owner projection returns a mutable slice of unchanged length. It
cannot select a priority, a parked position or an observation. -/
theorem host_refines (lib : Ordered ops ids) (inventory : ParkedOps park entries)
    (frame : Control parent header f) (state : State ids sets service ready cursor p)
    (original : Positions entries holds parked)
    (room : (p.mask.getD f.header.priority []).length < Usize.max)
    (queue : Ring read d flows fc left right p.waiting packets)
    (image : Senders flows fc f.now table.items stages classes p.mask)
    (check : Checked lookup gate visit arg b put initial contains table.items stages classes
      p.mask parked)
    (closures : Closures look c prio q read d flows fc)
    (iter : ∀ w, holds.val[f.header.priority]? = some w → Host.GetPositions next it (entries w))
    (stop : U64) (children : Children) (allocated : children.val.length ≤ Isize.max.toNat)
    (effects : SinkOps sink view) (owner : O)
    (fields : (view owner).owner = ⟨sets, holds, ready, cursor, table⟩)
    (reads : Reads read d (view owner).packets)
    (write : HostSlots S W → O)
    (restore : ∀ x, x.generators.items.val.length = table.items.val.length →
      view (write x) = { view owner with owner := x })
    (log : (view owner).log.length ≤ Isize.max.toNat) :
    let old := (view owner).owner
    ∃ qs actual final out controllers positions written status endState,
      let plan := Host.proposal p f stop.val qs
      let changed : HostSlots S W := ⟨controllers, positions, actual.ready, actual.cursor, final⟩
      let done := (Host.effects p f stop.val qs).takeWhile fun e => decide (e.restart.tick ≤ maxWord)
      pfc.reception.host ops look next prio parent header stop old.controllers service old.ready
        old.cursor (left, right) c old.generators none it q children = ok (actual, final, out) ∧
      pfc.reception.HostStep.store ops park actual old.controllers old.positions old.ready old.cursor =
        ok (hostReceipt actual, controllers, positions, actual.ready, actual.cursor) ∧
      pfc.reception.Receipt.finish sink (hostReceipt actual) (write changed) = ok (status, endState) ∧
      qs.Pairwise (fun a b : Host.Pair => a.parked.flow < b.parked.flow) ∧
      Host.PairTable prio q f.now table.items qs ∧
      (∀ c i, (∃ a ∈ qs, a.parked.priority = c ∧ a.position = i) ↔
        Host.Selected table.items stages classes p.mask c i) ∧
      Host.Applied parent table.items.val done written final.items.val ∧
      State ids controllers service actual.ready actual.cursor (committed p plan) ∧
      Positions entries positions (remaining p f parked) ∧
      Inventory entries positions final stages classes (f.maskAfter p.mask) ∧
      Numbered p plan children out actual.cursor ∧
      Delivered plan written { view owner with owner := changed } (view endState) status ∧
      (view endState).owner = changed ∧
      (∀ x ∈ packets, ∃ packet, (view owner).packets x.2.id = some packet ∧ packet.descriptor = x.2) := by
  rw [fields]
  obtain ⟨qs, actual, final, out, run, order, all, pairs, result⟩ :=
    host_read lib inventory frame state original room queue image check closures iter
      stop children allocated
  obtain ⟨controllers, positions, stored, installed, leftOver⟩ :=
    store_refines lib inventory frame state original room result
  obtain ⟨written, applied, prepared, numbered, size⟩ :=
    host_prefix result state.sequence (congrArg DaysExecutor.Event.target frame.frame)
  let changed : HostSlots S W := ⟨controllers, positions, actual.ready, actual.cursor, final⟩
  have binding := restore changed (installed_length applied)
  have space : (view (write changed)).log.length + 1 + actual.records.val.length ≤ Usize.max := by
    rw [binding]
    exact log_space log (size.trans ((Nat.mul_le_mul_left _ (pair_count pairs)).trans image.allocation))
  obtain ⟨status, endState, finish, delivery⟩ := finish_refines effects (write changed) prepared space
  rw [binding] at delivery
  refine ⟨qs, actual, final, out, controllers, positions, written, status, endState, run, stored,
    finish, order, pairs, all, applied, installed, leftOver, ?_, numbered, delivery, ?_, ?_⟩
  · exact leftOver.inventory (remaining_inventory result all check.members image.gates) check.view.bound
  · obtain ⟨_, _, _, _, installed, _⟩ := delivery.row
    rw [installed]
    rfl
  · intro x mem
    have packet := (queue.descriptors x mem).1
    rw [reads] at packet
    cases h : (view owner).packets x.2.id <;> simp [h] at packet ⊢
    exact packet

end PfcControl.Reception
