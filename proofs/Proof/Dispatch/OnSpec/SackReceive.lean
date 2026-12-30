import Proof.Sack.Witness
import Proof.PacketStore.Basic
import Proof.Tcp.HostBase

/-! The indexed data arrival, including the write-back into both shapes
of host storage. The stage index and any Swift tables stay in place. -/

namespace DispatchProof.OnSpec.Sack

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.scalar
open RustTime.stage_index (HostStageSlot)
open SackProof (Holds blocksOf)

def hostSlot (x : TransitionState) (node : NodeDescriptor) : Usize :=
  match x.local_node with
  | none => UScalar.cast .Usize node.state_slot
  | some _ => 0#usize

def AtHost (store : HostStore) (slot : Usize) (host : HostState) (index : HostStageSlot) : Prop :=
  match store with
  | .Empty => False
  | .Local e => slot = 0#usize ∧ e.state = host ∧ e.index = index
  | .LocalSwift e => slot = 0#usize ∧ e.entry.state = host ∧ e.entry.index = index
  | .Table t => t.states.val[slot.val]? = some host ∧ t.indices.val[slot.val]? = some index
  | .TableSwift t =>
    t.tables.states.val[slot.val]? = some host ∧ t.tables.indices.val[slot.val]? = some index

def replaceHost (store : HostStore) (slot : Usize) (host : HostState) : HostStore :=
  match store with
  | .Empty => .Empty
  | .Local e => .Local { e with state := host }
  | .LocalSwift e => .LocalSwift { e with entry.state := host }
  | .Table t => .Table { t with states := t.states.set slot host }
  | .TableSwift t => .TableSwift { t with tables.states := t.tables.states.set slot host }

/-- A view of the tables before the arrival. Splitting at the matching
entry makes preservation of every other flow literal list equality. -/
structure ReceiverRows where
  host : HostState
  index : HostStageSlot
  table : SackHost
  i : Usize
  row : TcpReceiverState
  held : sack.SackReceiver
  before : List (event.FlowId × sack.SackReceiver)
  after : List (event.FlowId × sack.SackReceiver)

structure ReceiveInputs (x : TransitionState) (node : NodeDescriptor) (p : PacketDescriptor)
    (h : TcpDataHeader) (a : ReceiverRows) (total : ℕ) (r : SackSpec.Receiver) : Prop where
  /-- Dispatch locates the destination in the global or local host store. -/
  selected : AtHost x.hosts (hostSlot x node) a.host a.index
  /-- The host dispatch selected its SACK table for this data packet. -/
  mode : a.host.tcp_receivers = .WithSack a.table
  /-- The stage index lookup supplies the receiver position for this flow. -/
  position : a.index.index.receivers_by_flow.first_position p.flow = ok (some a.i)
  /-- The receiver index invariant identifies that position in the host rows. -/
  atRow : a.table.rows.val[a.i.val]? = some a.row
  /-- Dispatch finds the corresponding held ranges in the SACK receiver map. -/
  entries : a.table.receivers.entries = a.before ++ (p.flow, a.held) :: a.after
  /-- The map's unique keys rule out an earlier entry for this flow. -/
  first : ∀ entry ∈ a.before, entry.1 ≠ p.flow
  /-- The receiver relation comes from initialization or the preceding data arrival. -/
  valid : Holds a.held a.row.next_expected_sequence.val total r
  /-- Validation of the TCP data interval puts its right edge within the flow. -/
  within : h.sequence.val + p.size_bytes.val ≤ total

def ReceiverRows.write (a : ReceiverRows) (flow : event.FlowId)
    (held : sack.SackReceiver) (frontier : U64) : HostState :=
  { a.host with tcp_receivers := .WithSack { a.table with
      rows := a.table.rows.set a.i { a.row with next_expected_sequence := frontier }
      receivers := ⟨a.before ++ (flow, held) :: a.after⟩ } }

def Received (x : TransitionState) (node : NodeDescriptor) (flow : event.FlowId)
    (a : ReceiverRows) (total : ℕ) (r r' : SackSpec.Receiver)
    (delta : U64) (blocks : sack.SackBlocks) (y : TransitionState) : Prop :=
  ∃ (held : sack.SackReceiver) (frontier : U64), Holds held frontier.val total r' ∧
    delta.val = r'.frontier - r.frontier ∧
    blocksOf blocks = r'.blocks ∧ blocks.count.val = r'.blocks.length ∧
    y = { x with hosts := replaceHost x.hosts (hostSlot x node) (a.write flow held frontier) }

section
open SackProof.Witness

/-- The received data extends the held block to 14,000. It advances
the cumulative frontier by zero and the reply still has one block. -/
theorem receive_witness (x : TransitionState) (node : NodeDescriptor) (a : ReceiverRows) :
    ∃ blocks y,
      Received x node 1#u64 a captured.before.total captured.receiverBefore.receiver
        (captured.receiverBefore.receiver.receive captured.data.sequence
          (captured.data.sequence + captured.data.size)) 0#u64 blocks y ∧
      blocksOf blocks = [(11000, 14000)] ∧ blocks.count.val = 1 := by
  obtain ⟨r, f, b, _, _, holds, _, blocks, count, _⟩ := (witnessed rfl).receiver
  exact ⟨b, _, ⟨r, f, holds, rfl, blocks, count, rfl⟩, blocks, count⟩

end

private theorem atHost_entry {store : HostStore} {slot : Usize} {host : HostState}
    {index : HostStageSlot} (h : AtHost store slot host index) :
    ∃ put, HostStore.entry_mut store slot = ok (some (host, index), put) ∧
      ∀ updated, put (some (updated, index)) = replaceHost store slot updated := by
  cases store with
  | Empty => exact False.elim h
  | Local e | LocalSwift e =>
    simp only [AtHost] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [HostStore.entry_mut, HostStore.swift_entry_mut, ↓reduceIte]
    exact ⟨_, rfl, fun _ => rfl⟩
  | Table t | TableSwift t =>
    simp only [AtHost] at h
    obtain ⟨hs, hi⟩ := h
    obtain ⟨sh, eh⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨si, ei⟩ := List.getElem?_eq_some_iff.mp hi
    subst host index
    simp only [HostStore.entry_mut, HostStore.swift_entry_mut, alloc.vec.Vec.len,
      Usize.ofNatCore_val_eq, UScalar.lt_equiv, sh, si, ↓reduceIte,
      StoreProof.vindex_mut _ _ sh, StoreProof.vindex_mut _ _ si, bind_ok, uncurry]
    refine ⟨_, rfl, fun updated => ?_⟩
    simp [replaceHost]
    apply alloc.vec.Vec.ext
    simp

private theorem split_receiver {flow : event.FlowId} {held : sack.SackReceiver}
    {before after : List (event.FlowId × sack.SackReceiver)}
    (first : ∀ item ∈ before, item.1 ≠ flow) :
    Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp flow (before ++ (flow, held) :: after) =
      ok (some (before, flow, held, after)) := by
  induction before with
  | nil => simp [Entries.split, event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
  | cons item tail ih =>
    obtain ⟨k, v⟩ := item
    have h : k ≠ flow := first _ List.mem_cons_self
    specialize ih (fun item hi => first item (List.mem_cons_of_mem _ hi))
    have ne : core.cmp.impls.OrdU64.cmp flow k ≠ .eq := by
      simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
    simp only [List.cons_append, Entries.split, bind_ok, event.FlowId.Insts.CoreCmpOrd.cmp]
    cases cmp : core.cmp.impls.OrdU64.cmp flow k <;> simp only [ih, bind_ok]

private theorem local_slot {x : TransitionState} {node : NodeDescriptor} {i : Usize}
    (run : x.local_state_slot node = ok (.Ok i)) : i = hostSlot x node := by
  cases localNode : x.local_node with
  | none =>
    simpa [TransitionState.local_state_slot, state_slot, localNode, hostSlot, lift] using run.symm
  | some n =>
    simp only [TransitionState.local_state_slot, state_slot, localNode] at run
    obtain ⟨b, _, run⟩ := StoreProof.returned run
    cases b <;> simp [hostSlot, localNode] at run ⊢
    exact run.symm

theorem receive_spec {x y : TransitionState} {node : NodeDescriptor} {p : PacketDescriptor}
    {h : TcpDataHeader} {a : ReceiverRows} {total : ℕ} {r : SackSpec.Receiver}
    {delta : U64} {blocks : sack.SackBlocks} (input : ReceiveInputs x node p h a total r)
    (run : scalar.sack.TransitionState.sack_receive x node p h = ok (.Ok (delta, blocks), y)) :
    Received x node p.flow a total r (r.receive h.sequence.val (h.sequence.val + p.size_bytes.val))
      delta blocks y := by
  obtain ⟨update, selected, frame⟩ := atHost_entry input.selected
  have get : a.table.rows.index_mut_usize a.i = ok (a.row, a.table.rows.set a.i) := by
    simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq, input.atRow]
  have splitMap : Entries.split (core.borrow.Borrow.Blanket event.FlowId).borrow
      event.FlowId.Insts.CoreCmpOrd.cmp p.flow a.table.receivers.entries =
      ok (some (a.before, p.flow, a.held, a.after)) := by
    rw [input.entries]
    exact split_receiver input.first
  unfold scalar.sack.TransitionState.sack_receive at run
  obtain ⟨slot, slotCall, run⟩ := StoreProof.returned run
  cases slot with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok i =>
    have slotEq := local_slot slotCall
    subst i
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, selected, uncurry,
      stage_index.HostStageSlot.parts_mut, stage_index.HostStageIndex.first_receiver,
      input.position, stage_index.StageScanProbe.note, input.mode, TcpReceivers.sack_mut,
      alloc.collections.btree.map.BTreeMap.get_mut, splitMap, get] at run
    by_cases room : h.sequence.val + p.size_bytes.val ≤ TcpProof.Host.word
    · obtain ⟨stop, added, sum⟩ := TcpProof.Host.add node.id h.sequence p.size_bytes room
      obtain ⟨held, f, arrived, holds⟩ :=
        SackProof.receive_spec input.valid h.sequence stop (by rw [sum]; exact input.within)
      obtain ⟨b, blockCall, ranges, count⟩ := SackProof.blocks_spec holds
      simp only [added, bind_ok, arrived, uncurry] at run
      obtain ⟨d, moved, run⟩ := StoreProof.returned run
      simp only [blockCall, bind_ok, ok.injEq, core.result.Result.Ok.injEq,
        Prod.mk.injEq] at run
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
      rw [sum] at holds ranges count
      refine ⟨held, f, holds, ?_, ranges, count, ?_⟩
      · have eq := UScalar.sub_equiv f a.row.next_expected_sequence
        rw [moved] at eq
        have eq : _ ∧ f.val = d.val + a.row.next_expected_sequence.val ∧ _ := eq
        rw [← holds.edge, ← input.valid.edge]
        omega
      · rw [frame]
        rfl
    · rw [TcpProof.Host.overflow node.id h.sequence p.size_bytes (Nat.lt_of_not_ge room)] at run
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

end DispatchProof.OnSpec.Sack
