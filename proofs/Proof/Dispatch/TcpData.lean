import Proof.Dispatch.StageReceive
import Proof.Dispatch.SackRow
import Proof.Dispatch.SackTable
import Proof.Sack.Receive
import Proof.Tcp.Arrival

/-! # TCP data at its receiver, on the shipped code

`tcp_data_with` merges the segment into the receiver, counts it and queues one
acknowledgment. The stages that wait for the flow count the segment, and those that are ready start after the
acknowledgment. A receiver with SACK merges the segment into its own ranges, and its acknowledgment carries the blocks.
`tcp_received` says what one successful call does to the run. DCTCP, SACK and per-packet spraying may be on or off. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The acknowledgment of a segment: the packet turned around, with the new frontier. -/
def acknowledgment (dctcp : Bool) (packet : image.PacketDescriptor) (sent : U64)
    (r : image.TcpReceiverState) (id : event.PayloadId) : image.PacketDescriptor :=
  { packet with
    id := id, size_bytes := r.ack_size_bytes, ecn_marked := dctcp && packet.ecn_marked
    kind := .TcpAck { acknowledgment := r.next_expected_sequence, acknowledged_bytes := packet.size_bytes
                      echoed_sent_time_ns := sent } }

private theorem one_more {node : event.NodeId} {n m : U64} (run : scalar.tcp.add node n 1#u64 = ok (.Ok m)) :
    m.val = n.val + 1 := by
  unfold scalar.tcp.add at run
  obtain ⟨o, sum, run⟩ := bound run
  have spec := U64.checked_add_bv_spec n 1#u64
  simp only [lift, ok.injEq] at sum
  rw [sum] at spec
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some k =>
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at run
    subst run; exact spec.2.1

/-- A successful allocation takes the id of the cursor and moves the cursor by one. -/
private theorem allocated {node : event.NodeId} {nodes c c' : U64} {id : event.PayloadId}
    (run : scalar.tcp.allocate node nodes c = ok (.Ok id, c')) :
    event.PayloadId.from_node_sequence node nodes c = ok (some id) ∧ c'.val = c.val + 1 := by
  unfold scalar.tcp.allocate at run
  obtain ⟨o, alloc, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some i =>
  simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at run
  have spec := U64.checked_add_bv_spec c 1#u64
  cases sum : U64.checked_add c 1#u64 with
  | none => rw [sum] at run; simp at run
  | some n =>
    rw [sum] at spec run
    simp only [bind_ok] at run
    cases same run
    exact ⟨alloc, spec.2.1⟩

/-- **A successful `reply`** takes the next id of the host and counts one packet in and one out. -/
theorem acknowledged {node : event.NodeId} {nodes : U64} {packet ack : image.PacketDescriptor} {sent : U64}
    {dctcp : Bool} {r : image.TcpReceiverState} {cursor received sourced cursor' received' sourced' : U64}
    (run : scalar.tcp.reply node nodes packet sent dctcp r cursor received sourced =
      ok (.Ok ack, cursor', received', sourced')) :
    ∃ id, event.PayloadId.from_node_sequence node nodes cursor = ok (some id) ∧
      ack = acknowledgment dctcp packet sent r id ∧ cursor'.val = cursor.val + 1 ∧
      received'.val = received.val + 1 ∧ sourced'.val = sourced.val + 1 := by
  unfold scalar.tcp.reply at run
  obtain ⟨⟨r0, c⟩, alloc, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok id =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨r1, first, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok m =>
  simp only [bind_ok] at run
  obtain ⟨r2, second, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok k =>
  simp only [bind_ok] at run
  cases same run
  obtain ⟨made, grown⟩ := allocated alloc
  exact ⟨id, made, rfl, grown, one_more first, one_more second⟩

/-! ## The receiver -/

/-- **What the receiver of a flow does with one segment.** `r` is its row in `table`, and `r'` the row after the segment. An
    ordinary receiver merges the segment into the ranges of its row. A receiver with SACK keeps its ranges apart, and tells the
    blocks for its answer. `advance` is what the frontier moved. -/
inductive Merges (node : event.NodeId) (flow : event.FlowId) (start size : U64) (table : image.TcpReceivers) (position : Usize)
    (r : image.TcpReceiverState) : image.TcpReceivers → image.TcpReceiverState → U64 → Option sack.SackBlocks → Prop
  | plain {r' : image.TcpReceiverState} {advance : U64} (row : sacked table flow false = false)
      (receives : scalar.tcp.receive node r start size = ok (.Ok advance, r')) :
      Merges node flow start size table position r (rerowed ((tcpRows table).set position r') table) r' advance none
  | sack {rows : image.SackHost} {held held' : sack.SackReceiver} {back} {stop frontier advance : U64} {blocks : sack.SackBlocks}
      (row : sacked table flow false = true) (is : table = .WithSack rows)
      (mine : alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd rows.receivers flow =
          ok (some held, back))
      (ends : scalar.tcp.add node start size = ok (.Ok stop))
      (merges : sack.SackReceiver.receive held r.next_expected_sequence start stop = ok (held', frontier))
      (moves : frontier - r.next_expected_sequence = ok advance)
      (tells : sack.SackReceiver.blocks held' = ok blocks) :
      Merges node flow start size table position r
        (.WithSack { rows with rows := rows.rows.set position { r with next_expected_sequence := frontier }, receivers := back (some held') })
        { r with next_expected_sequence := frontier } advance (some blocks)

/-- The table, the segment and the row fix what the receiver does. -/
theorem Merges.once {node : event.NodeId} {flow : event.FlowId} {start size : U64} {table t t' : image.TcpReceivers} {position : Usize}
    {r q q' : image.TcpReceiverState} {advance advance' : U64} {found found' : Option sack.SackBlocks}
    (one : Merges node flow start size table position r t q advance found)
    (two : Merges node flow start size table position r t' q' advance' found') : t = t' ∧ q = q' ∧ advance = advance' ∧ found = found' := by
  cases one with
  | plain row receives =>
    cases two with
    | plain _ receives' =>
      have e := same (receives.symm.trans receives')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, rfl, rfl, rfl⟩
    | sack row' => rw [row] at row'; cases row'
  | sack row is mine ends merges moves tells =>
    cases two with
    | plain row' => rw [row] at row'; cases row'
    | sack _ is' mine' ends' merges' moves' tells' =>
      obtain rfl := image.TcpReceivers.WithSack.inj (is.symm.trans is')
      have e := same (mine.symm.trans mine')
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have e := same (ends.symm.trans ends')
      simp only [core.result.Result.Ok.injEq] at e
      subst e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (merges.symm.trans merges'))
      obtain rfl := same (moves.symm.trans moves')
      obtain rfl := same (tells.symm.trans tells')
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- A segment keeps the flow of its receiver and the size of its acknowledgments. -/
theorem received_fixed {node : event.NodeId} {r r' : image.TcpReceiverState} {start size advance : U64}
    (run : scalar.tcp.receive node r start size = ok (.Ok advance, r')) :
    r'.flow = r.flow ∧ r'.ack_size_bytes = r.ack_size_bytes := by
  unfold scalar.tcp.receive at run
  obtain ⟨r0, _, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok stop =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨r1, merge, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  unfold scalar.tcp_receive_range at merge
  split at merge
  · cases same merge; exact ⟨rfl, rfl⟩
  split at merge
  · cases same merge; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, merge⟩ := bound merge
  obtain ⟨_, _, merge⟩ := bound merge
  obtain ⟨_, _, merge⟩ := bound merge
  obtain ⟨_, _, merge⟩ := bound merge
  cases same merge; exact ⟨rfl, rfl⟩

section
variable {node : event.NodeId} {flow : event.FlowId} {start size : U64} {table t : image.TcpReceivers} {position : Usize}
    {r r' : image.TcpReceiverState} {advance : U64} {found : Option sack.SackBlocks}

/-- One row changes, and it keeps its flow and the size of its acknowledgments. -/
theorem Merges.rows (M : Merges node flow start size table position r t r' advance found) :
    (tcpRows t).val = (tcpRows table).val.set position.val r' ∧ r'.flow = r.flow ∧ r'.ack_size_bytes = r.ack_size_bytes := by
  cases M with
  | plain _ receives => exact ⟨by cases table <;> simp [rerowed, tcpRows], received_fixed receives⟩
  | sack _ is => subst is; exact ⟨by simp [tcpRows], rfl, rfl⟩

/-- The receiver leaves the scoreboards of the senders. -/
theorem Merges.boards (M : Merges node flow start size table position r t r' advance found) : scores t = scores table := by
  cases M with
  | plain => cases table <;> rfl
  | sack _ is => subst is; rfl

/-- The receiver leaves the blocks of the packets on their way. -/
theorem Merges.options (M : Merges node flow start size table position r t r' advance found) : optionsOf t = optionsOf table := by
  cases M with
  | plain => cases table <;> rfl
  | sack _ is => subst is; rfl

/-- The receiver does not read the blocks of the packets on their way. -/
theorem Merges.erased (M : Merges node flow start size table position r t r' advance found) :
    Merges node flow start size (withoutOptions table) position r (withoutOptions t) r' advance found := by
  cases M with
  | plain row receives =>
    have := Merges.plain (table := withoutOptions table) (position := position) (by rw [sacked_withoutOptions]; exact row) receives
    rw [tcpRows_withoutOptions] at this
    cases table <;> exact this
  | sack row is mine ends merges moves tells =>
    subst is
    exact .sack (rows := { ‹image.SackHost› with live := ⟨[]⟩ }) (by exact row) rfl mine ends merges moves tells

end

/-! ## The answer -/

/-- **The answer with the blocks of its receiver.** Without a block the answer stays as it is. Else it grows by the bytes of the
    option, its kind tells how many blocks it has, and the blocks travel in `blocks`. -/
inductive Attached (ack : image.PacketDescriptor) : Option sack.SackBlocks → image.PacketDescriptor → Option image.SackReply → Prop
  | plain {found : Option sack.SackBlocks} (empty : ∀ b, found = some b → b.count = 0#usize) : Attached ack found ack none
  | blocks {b : sack.SackBlocks} {header : image.TcpAckHeader} {bytes size : U64} (some' : b.count ≠ 0#usize) (kind : ack.kind = .TcpAck header)
      (option : sack.option_bytes (UScalar.cast .U64 b.count) = ok bytes) (sum : ack.size_bytes + bytes = ok size) :
      Attached ack (some b)
        { ack with
          size_bytes := size
          kind := .TcpSackAck { acknowledgment := header.acknowledgment, echoed_sent_time_ns := header.echoed_sent_time_ns
                                block_count := UScalar.cast .U8 b.count } }
        (some { acknowledged_bytes := header.acknowledged_bytes, ranges := b.ranges })

theorem Attached.once {ack reply reply' : image.PacketDescriptor} {found : Option sack.SackBlocks} {blocks blocks' : Option image.SackReply}
    (one : Attached ack found reply blocks) (two : Attached ack found reply' blocks') : reply = reply' ∧ blocks = blocks' := by
  cases one with
  | plain empty =>
    cases two with
    | plain => exact ⟨rfl, rfl⟩
    | blocks some' => exact absurd (empty _ rfl) some'
  | blocks some' kind option sum =>
    cases two with
    | plain empty => exact absurd (empty _ rfl) some'
    | blocks _ kind' option' sum' =>
      obtain rfl := image.PacketKind.TcpAck.inj (kind.symm.trans kind')
      obtain rfl := same (option.symm.trans option')
      obtain rfl := same (sum.symm.trans sum')
      exact ⟨rfl, rfl⟩

/-- The answer keeps its id, its flow and its bit, and it is feedback without a packet edge. -/
theorem Attached.kept {ack reply : image.PacketDescriptor} {found : Option sack.SackBlocks} {blocks : Option image.SackReply}
    {header : image.TcpAckHeader} (kind : ack.kind = .TcpAck header) (A : Attached ack found reply blocks) :
    reply.id = ack.id ∧ reply.flow = ack.flow ∧ reply.ecn_marked = ack.ecn_marked ∧ kindOf reply.kind = .feedback ∧
      edgeOf reply = none ∧ SwitchArm.dated reply.kind = false := by
  cases A with
  | plain => exact ⟨rfl, rfl, rfl, by rw [kind]; rfl, by unfold edgeOf; rw [kind], by rw [kind]; rfl⟩
  | blocks => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A receiver tells four blocks at most. -/
private theorem few_loop {held : sack.SackReceiver} : ∀ (n : Nat) (b : sack.SackBlocks) (k : Usize) (a : Array sack.Range 4#usize),
    4 - b.count.val ≤ n → b.count.val ≤ 4 → sack.SackReceiver.blocks_loop held b = ok (k, a) → k.val ≤ 4 := by
  have most : sack.MAX_BLOCKS.val = 4 := by simp only [sack.MAX_BLOCKS]; rfl
  intro n
  induction n with
  | zero =>
    intro b k a fuel le run
    rw [sack.SackReceiver.blocks_loop] at run
    have no : ¬ b.count < sack.MAX_BLOCKS := fun h => by have : b.count.val < sack.MAX_BLOCKS.val := h; omega
    simp only [no, ite_false] at run
    cases same run; exact le
  | succ n more =>
    intro b k a fuel le run
    rw [sack.SackReceiver.blocks_loop] at run
    split at run
    · rename_i below
      have below : b.count.val < sack.MAX_BLOCKS.val := below
      obtain ⟨_, _, run⟩ := bound run
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨i, next, run⟩ := bound run
        have step := UScalar.add_equiv b.count 1#usize
        rw [next] at step
        have step : i.val = b.count.val + 1 := step.2.1
        exact more _ k a (by dsimp only; omega) (by dsimp only; omega) run
      · cases same run; exact le
    · cases same run; exact le

theorem few_blocks {held : sack.SackReceiver} {b : sack.SackBlocks} (run : sack.SackReceiver.blocks held = ok b) : b.count.val ≤ 4 := by
  unfold sack.SackReceiver.blocks at run
  obtain ⟨d, zero, run⟩ := bound run
  obtain ⟨⟨k, a⟩, loop, run⟩ := bound run
  cases same run
  refine few_loop 4 d k a (by omega) ?_ loop
  unfold sack.SackBlocks.Insts.CoreDefaultDefault.default at zero
  obtain ⟨r, _, zero⟩ := bound zero
  cases same zero
  exact Nat.zero_le 4

/-- **The size of the answer** is that of an acknowledgment of the receiver, with room for its blocks. -/
theorem Attached.sized {node : event.NodeId} {flow : event.FlowId} {start size : U64} {table t : image.TcpReceivers} {position : Usize}
    {r r' : image.TcpReceiverState} {advance : U64} {found : Option sack.SackBlocks} {ack reply : image.PacketDescriptor}
    {blocks : Option image.SackReply} (M : Merges node flow start size table position r t r' advance found)
    (A : Attached ack found reply blocks) : Edges.ReplySize ack.size_bytes reply.size_bytes := by
  cases A with
  | plain => exact .base _
  | @blocks b _ n z _ _ bytes sum =>
    cases M with
    | sack _ _ _ _ _ _ tells =>
      have few := few_blocks tells
      have cast64 : (UScalar.cast .U64 b.count).val = b.count.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨n', bytes', val⟩ := SackProof.option_bytes_spec (UScalar.cast .U64 b.count) (cast64.symm ▸ few)
      obtain rfl := same (bytes.symm.trans bytes')
      have total := UScalar.add_equiv ack.size_bytes n
      rw [sum] at total
      exact ⟨b.count.val, few, by rw [total.2.1, val, cast64]⟩

/-! ## The calls on the host -/

/-- A slice with a row written twice. -/
theorem slice_twice {T : Type} (v : Slice T) (i : Usize) (a b : T) : (v.set i a).set i b = v.set i b := by
  apply Slice.ext; simp

/-- The loan of one row of a table. -/
theorem row_lent {T : Type} {v : Slice T} {i : Usize} {t : T} {back : T → Slice T} (run : Slice.index_mut_usize v i = ok (t, back)) :
    v.val[i.val]? = some t ∧ back = v.set i := by
  unfold Slice.index_mut_usize at run
  obtain ⟨t2, look, run⟩ := bound run
  cases same run
  unfold Slice.index_usize at look
  split at look
  · simp at look
  · rename_i found
    cases same look; exact ⟨found, rfl⟩

/-- The search of a receiver leaves the index. -/
theorem index_still {i i' : stage_index.HostStageIndex} {flow : event.FlowId} {o : Option Usize}
    (run : stage_index.HostStageIndex.first_receiver i flow = ok (o, i')) : i' = i := by
  unfold stage_index.HostStageIndex.first_receiver at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, note, run⟩ := bound run
  cases same note
  cases same run; rfl

/-- **`sack_receive` on the shipped code**: the receiver of the flow takes the segment, and the rest of the host stays. -/
theorem sack_received {x w : Rust} {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {header : image.TcpDataHeader}
    {advance : U64} {blocks : sack.SackBlocks} (whole : x.local_node = none)
    (row : ∀ s, (states x.hosts)[node.state_slot.val]? = some s → sacked s.tcp_receivers packet.flow false = true)
    (run : scalar.sack.TransitionState.sack_receive x node packet header = ok (.Ok (advance, blocks), w)) :
    ∃ s i hs position r r' table, w = { x with hosts := hs } ∧ (states x.hosts)[node.state_slot.val]? = some s ∧
      (indices x.hosts)[node.state_slot.val]? = some i ∧ layout hs = layout x.hosts ∧
      states hs = (states x.hosts).set node.state_slot.val { s with tcp_receivers := table } ∧
      stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index) ∧
      (tcpRows s.tcp_receivers).val[position.val]? = some r ∧
      Merges node.id packet.flow header.sequence packet.size_bytes s.tcp_receivers position r table r' advance (some blocks) := by
  unfold scalar.sack.TransitionState.sack_receive at run
  obtain ⟨r1, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => simp [scalar.invalid_slot] at run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index1⟩, first, run⟩ := bound run
  obtain rfl := index_still first
  cases o1 with
  | none =>
    obtain ⟨_, _, run⟩ := bound run
    simp at run
  | some position =>
  obtain ⟨⟨o2, back2⟩, loan, run⟩ := bound run
  cases table : s.tcp_receivers with
  | Plain rows =>
    rw [table] at loan
    cases same loan
    obtain ⟨_, _, run⟩ := bound run
    simp at run
  | WithSack rows =>
  rw [table] at loan
  cases same loan
  dsimp only [uncurry] at run
  obtain ⟨⟨o3, back3⟩, mine, run⟩ := bound run
  cases o3 with
  | none =>
    obtain ⟨_, _, run⟩ := bound run
    simp at run
  | some held =>
  dsimp only [uncurry] at run
  obtain ⟨⟨r, back4⟩, item, run⟩ := bound run
  obtain ⟨there, rfl⟩ := row_lent item
  obtain ⟨r2, ends, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok stop =>
  simp only [bind_ok, uncurry] at run
  obtain ⟨⟨held', frontier⟩, merges, run⟩ := bound run
  obtain ⟨moved', moves, run⟩ := bound run
  obtain ⟨b, tells, run⟩ := bound run
  cases same run
  have host := at' ▸ E.state
  have mark := row s host
  refine ⟨s, i, _, position, r, _, _, rfl, host, at' ▸ E.index, E.kept _, at' ▸ E.stored _ _, first, by rw [table]; exact there,
    Merges.sack mark table mine ends merges moves tells⟩

/-- **`attach_sack` on the shipped code.** The answer gets its blocks at its host, and nothing else changes. -/
theorem sack_attached {x y : Rust} {node : image.NodeDescriptor} {ack reply : image.PacketDescriptor} {found : sack.SackBlocks}
    {s : image.HostState} (whole : x.local_node = none) (hostly : node.kind = .Host)
    (host : (states x.hosts)[node.state_slot.val]? = some s)
    (nonzero : ∀ h, ack.kind = .TcpAck h → h.acknowledged_bytes ≠ 0#u64)
    (run : scalar.sack.TransitionState.attach_sack x node ack found = ok (.Ok (), y, reply)) :
    ∃ blocks receivers hs, y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
      states hs = (states x.hosts).set node.state_slot.val { s with tcp_receivers := receivers } ∧ Attached ack (some found) reply blocks ∧
      Attaches s.tcp_receivers receivers (some ack.id.val) blocks ∧ withoutOptions receivers = withoutOptions s.tcp_receivers := by
  unfold scalar.sack.TransitionState.attach_sack at run
  split at run
  · rename_i none'
    cases same run
    refine ⟨none, s.tcp_receivers, x.hosts, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp host
      exact ((congrArg _ eq.symm).trans (List.set_getElem_self fits)).symm
    · exact .plain fun b is => by cases is; exact none'
  rename_i some'
  cases kind : ack.kind with
  | TcpAck header =>
    simp only [kind, lift, bind_ok] at run
    obtain ⟨bytes, option, run⟩ := bound run
    obtain ⟨size, sum, run⟩ := bound run
    obtain ⟨⟨r0, z⟩, put, run⟩ := bound run
    cases same run
    simp only [scalar.sack.TransitionState.put_sack, image.SackReply.is_bitmap, nonzero header kind,
      decide_false, bind_ok] at put
    obtain ⟨⟨r1, back⟩, lend, put⟩ := bound put
    cases r1 with
    | Err _ => cases same put
    | Ok live =>
    obtain ⟨⟨o, next⟩, insert, put⟩ := bound put
    cases o with
    | some _ => cases same put
    | none =>
    cases same put
    have change := SackTable.inserted insert
    unfold scalar.sack.TransitionState.live_sack at lend
    obtain ⟨r2, slot, lend⟩ := bound lend
    simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
    obtain rfl := same slot
    simp only [hostly] at lend
    obtain ⟨⟨o, entry⟩, read, lend⟩ := bound lend
    cases o with
    | none => simp [scalar.invalid_slot] at lend
    | some p =>
    obtain ⟨s2, i⟩ := p
    have E := entered read
    have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
    obtain rfl := Option.some.inj ((at' ▸ E.state).symm.trans host)
    simp only [Bool.false_eq_true, ite_false] at lend
    obtain ⟨⟨o2, back2⟩, loan, lend⟩ := bound lend
    cases table : s2.tcp_receivers with
    | Plain rows =>
      rw [table] at loan
      cases same loan
      obtain ⟨_, _, lend⟩ := bound lend
      cases same lend
    | WithSack rows =>
    rw [table] at loan
    cases same loan
    cases same lend
    refine ⟨some ⟨header.acknowledged_bytes, found.ranges⟩, .WithSack { rows with live := next }, _, rfl, E.kept _, at' ▸ E.stored _ _,
      .blocks some' kind option sum, ?_, rfl⟩
    refine ⟨?_, ?_⟩
    · intro q is; cases is; exact change.now
    · intro q away
      exact change.other q fun eq => away (by rw [eq])
  | _ => simp [kind] at run

/-! ## The whole call -/

/-- **What one TCP segment does to its host.** `r` is the receiver of the flow, `r'` the
    receiver after the segment, and `advance` the bytes that its frontier moved. `table` holds the side tables after the receiver, and
    `receivers` with the blocks of the answer `reply`. The segment has ended in `w`, where the host is `s'` with the new counters of the
    stages. Then `send_reply` queues the acknowledgment, which leads to `x1`, and the stages that are ready start. -/
structure Receives (SPRAY dctcp : Bool) (x w x1 y : Rust) (node : image.NodeDescriptor) (a : Raw)
    (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (blank mid children : Children)
    (s s' : image.HostState) (i : stage_index.HostStageSlot)
    (stages : stage_index.ProbedTable (Option image.CollectiveStage)) (index : stage_index.HostStageIndex)
    (causes : scalar.PendingCauses) (position : Usize) (r r' : image.TcpReceiverState) (advance : U64)
    (id : event.PayloadId) (count total cursor : U64) (echoed : Option U32) (table receivers : image.TcpReceivers)
    (found : Option sack.SackBlocks) (reply : image.PacketDescriptor) (blocks : Option image.SackReply) : Prop where
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index)
  receiver : (tcpRows s.tcp_receivers).val[position.val]? = some r
  receives : Merges node.id packet.flow header.sequence packet.size_bytes s.tcp_receivers position r table r' advance found
  minted : ∃ nodes : U64, nodes.val = x.image.nodes.val.length ∧
    event.PayloadId.from_node_sequence node.id nodes s.next_payload_seq = ok (some id)
  counts : count.val = s.received_packets.val + 1 ∧ total.val = s.sourced_packets.val + 1 ∧
    cursor.val = s.next_payload_seq.val + 1
  answers : Attached (acknowledgment dctcp packet header.sent_time_ns r' id) found reply blocks
  attaches : Attaches s.tcp_receivers receivers (some id.val) blocks
  stripped : withoutOptions receivers = withoutOptions table
  row : s' = { s with
      tcp_receivers := receivers, received_packets := count, sourced_packets := total
      next_payload_seq := cursor, tx_ready_pending := s.tx_ready_pending || s.in_service.isNone }
  tallies : scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
    (.Segment header.sequence packet.size_bytes advance) node.id noCauses = ok (.Ok (), lentSenders s.generators, stages, index, causes)
  taken : Taken x w node.state_slot.val packet s { s' with stages := keptStages stages } (some { i with index := index })
  echo : scalar.host.TransitionState.echoed_choice SPRAY x packet.id = ok echoed
  sent : scalar.host.TransitionState.send_reply SPRAY w node a reply
    echoed (s.in_service.isNone && !s.tx_ready_pending) blank = ok (.Ok (), x1, mid)
  act : scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, children)
  wrote : Completion.Wrote [.arrived packet a.key .Delivered] x w

section
variable {SPRAY dctcp : Bool} {x w x1 y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank mid children : Children}
    {s s' : image.HostState} {i : stage_index.HostStageSlot} {stages : stage_index.ProbedTable (Option image.CollectiveStage)}
    {index : stage_index.HostStageIndex} {causes : scalar.PendingCauses} {position : Usize} {r r' : image.TcpReceiverState} {advance : U64}
    {id : event.PayloadId} {count total cursor : U64} {echoed : Option U32} {table receivers : image.TcpReceivers}
    {found : Option sack.SackBlocks} {reply : image.PacketDescriptor} {blocks : Option image.SackReply}

/-- The rows of the receivers after the call. -/
theorem Receives.rows (does : Receives SPRAY dctcp x w x1 y node a packet header blank mid children s s' i stages index causes position r r' advance id
      count total cursor echoed table receivers found reply blocks) :
    (tcpRows s'.tcp_receivers).val = (tcpRows s.tcp_receivers).val.set position.val r' := by
  rw [does.row]
  have := congrArg tcpRows does.stripped
  rw [tcpRows_withoutOptions, tcpRows_withoutOptions] at this
  rw [this]; exact does.receives.rows.1

/-- **What the host owes the run**: no sender changes, and each receiver keeps what is fixed. -/
theorem Receives.hears (net : image.SimulationImage)
    (does : Receives SPRAY dctcp x w x1 y node a packet header blank mid children s s' i stages index causes position r r' advance id
      count total cursor echoed table receivers found reply blocks) : Reception net s s' := by
  obtain ⟨_, flow, size⟩ := does.receives.rows
  have rows := does.rows
  have others : s'.generators = s.generators ∧ s'.roce_selective = s.roce_selective ∧ s'.roce_receivers = s.roce_receivers ∧
      s'.swift_receivers = s.swift_receivers ∧ s'.stages = s.stages ∧ s'.pfc = s.pfc := by
    rw [does.row]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨gens, sel, roce, swift, plans, port⟩ := others
  have heard : (receiversOf s').roce = (receiversOf s).roce ∧ (receiversOf s').swift = (receiversOf s).swift := by
    unfold receiversOf; rw [roce, swift]; exact ⟨rfl, rfl⟩
  refine ⟨gens, by rw [sel], fun all => by rw [heard.1]; exact all, ?_, by rw [plans], ?_, by rw [port]; exact ⟨rfl, fun _ => rfl⟩⟩
  swap
  · rw [does.row]
    have := congrArg scores does.stripped
    rw [scores_withoutOptions, scores_withoutOptions] at this
    rw [this]; exact does.receives.boards
  have kept : (receiversOf s').tcp.map (fun r => (r.flow, r.ack_size_bytes)) =
      (receiversOf s).tcp.map fun r => (r.flow, r.ack_size_bytes) := by
    change (tcpRows s'.tcp_receivers).val.map _ = (tcpRows s.tcp_receivers).val.map _
    rw [rows]
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp does.receiver
    rw [List.map_set, flow, size, ← at', ← List.map_set, List.set_getElem_self]
  unfold Receivers.fixed
  have falcon : (receiversOf s').falcon = (receiversOf s).falcon := by unfold receiversOf; rw [swift]
  rw [kept, heard.1, heard.2, falcon]

end

/-- **`host_parts_mut` lends the parts of the host**, and takes them back. -/
private theorem view_lent {x : Rust} {node : image.NodeDescriptor} {o back} (whole : x.local_node = none)
    (run : scalar.TransitionState.host_parts_mut x node = ok (o, back)) (fine : ∃ p, o = .Ok p) :
    ∃ s i entry, o = .Ok (⟨lentSenders s.generators, lentStages s.stages, ⟨tcpRows s.tcp_receivers⟩, s.in_service, s.tx_ready_pending,
        s.next_payload_seq, s.next_origin_seq, s.sourced_packets, s.received_packets, s.pfc, s.roce_receivers, s.roce_selective,
        s.swift_receivers⟩, i.index) ∧ Entered x.hosts (UScalar.cast .Usize node.state_slot) s i entry ∧
      ∀ (stages : stage_index.ProbedTable (Option image.CollectiveStage)) rows wake (next total count : U64) index,
        back (.Ok (⟨lentSenders s.generators, stages, ⟨rows⟩, s.in_service, wake, next, s.next_origin_seq, total, count, s.pfc,
          s.roce_receivers, s.roce_selective, s.swift_receivers⟩, index)) =
        { x with hosts := entry (some ({ s with
            stages := keptStages stages, tcp_receivers := rerowed rows s.tcp_receivers, tx_ready_pending := wake, next_payload_seq := next
            sourced_packets := total, received_packets := count }, { i with index := index })) } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r1, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o1, entry⟩, read, run⟩ := bound run
  cases o1 with
  | none => cases same run; obtain ⟨_, no⟩ := fine; cases no
  | some p =>
  obtain ⟨s, i⟩ := p
  obtain ⟨put, lend, puts⟩ := rows_lent s.tcp_receivers
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry, lend] at run
  cases same run
  refine ⟨s, i, entry, rfl, entered read, fun stages rows wake next total count index => ?_⟩
  simp only [puts]
  rfl

/-- What the call does after the receiver, up to the claim of the transmitter. -/
private theorem noted_segment {node : event.NodeId} {nodes : U64} {packet : image.PacketDescriptor} {sent start size advance : U64} {dctcp : Bool} {s : image.HostState}
    {i : stage_index.HostStageIndex} {gens stages index causes causes'} {r' : image.TcpReceiverState} {ack : image.PacketDescriptor}
    {cursor count total : U64} {ready waiting : Bool} (fresh : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok causes)
    (progress : scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i packet.flow (.Segment start size advance) node causes =
      ok (.Ok (), gens, stages, index, causes'))
    (reply : scalar.tcp.reply node nodes packet sent dctcp r' s.next_payload_seq s.received_packets s.sourced_packets = ok (.Ok ack, cursor, count, total))
    (claim : scalar.source.claim s.in_service s.tx_ready_pending = ok (ready, waiting)) :
    gens = lentSenders s.generators ∧ causes = noCauses ∧ ready = (s.in_service.isNone && !s.tx_ready_pending) ∧
      waiting = (s.tx_ready_pending || s.in_service.isNone) ∧
      ∃ id, event.PayloadId.from_node_sequence node nodes s.next_payload_seq = ok (some id) ∧ ack = acknowledgment dctcp packet sent r' id ∧
        cursor.val = s.next_payload_seq.val + 1 ∧ count.val = s.received_packets.val + 1 ∧ total.val = s.sourced_packets.val + 1 := by
  obtain rfl := no_causes fresh
  obtain ⟨rfl, -, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) progress
  obtain ⟨rfl, rfl⟩ := claimed claim
  exact ⟨rfl, rfl, rfl, rfl, acknowledged reply⟩

/-- **`tcp_data_with` on the shipped code.** `row` says that the caller asked the right table of the host. -/
theorem tcp_received {SPRAY DCTCP SACK : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank children : Children}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (hostly : node.kind = .Host)
    (row : ∀ s, (states x.hosts)[node.state_slot.val]? = some s → sacked s.tcp_receivers packet.flow false = SACK)
    (nonzero : SACK = true → ∀ {s : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {r},
      (states x.hosts)[node.state_slot.val]? = some s → (indices x.hosts)[node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index) →
      (tcpRows s.tcp_receivers).val[position.val]? = some r → packet.size_bytes ≠ 0#u64)
    (run : scalar.host.TransitionState.tcp_data_with SPRAY DCTCP SACK x node a packet header blank = ok (.Ok (), y, children)) :
    ∃ w x1 mid s s' i stages index causes position r r' advance id count total cursor echoed table receivers found reply blocks,
      Receives SPRAY DCTCP x w x1 y node a packet header blank mid children s s' i stages index causes position r r' advance id count total cursor
        echoed table receivers found reply blocks := by
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  unfold scalar.host.TransitionState.tcp_data_with at run
  obtain ⟨echoed, echo, run⟩ := bound run
  obtain ⟨conv, convert, run⟩ := bound run
  obtain ⟨nodes, many, run⟩ := bound run
  obtain ⟨causes, fresh, run⟩ := bound run
  cases SACK with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r0, back⟩, borrow, run⟩ := bound run
    cases r0 with
    | Err e => simp at run
    | Ok p =>
    obtain ⟨s, i, entry, eq, E, back'⟩ := view_lent whole borrow ⟨p, rfl⟩
    obtain rfl := core.result.Result.Ok.inj eq
    simp only [uncurry] at run
    obtain ⟨⟨o1, index1⟩, first, run⟩ := bound run
    obtain rfl := index_still first
    cases o1 with
    | none => simp at run
    | some position =>
    obtain ⟨⟨r, putItem⟩, lent, run⟩ := bound run
    unfold stage_index.ProbedTable.into_item at lent
    obtain ⟨⟨r2, putBack⟩, taken', lent⟩ := bound lent
    cases same lent
    obtain ⟨item, rfl⟩ := row_lent taken'
    simp only [uncurry] at run
    obtain ⟨⟨r3, r'⟩, receives, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok advance =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨r4, gens, stages, index2, causes'⟩, progress, onward⟩ := bound run
    clear run
    cases r4 with
    | Err e => simp at onward
    | Ok _ =>
    simp only [bind_ok, uncurry] at onward
    obtain ⟨⟨r5, cursor, count, total⟩, reply, onward⟩ := bound onward
    cases r5 with
    | Err e => simp at onward
    | Ok ack =>
    simp only [bind_ok, uncurry] at onward
    obtain ⟨⟨ready, waiting⟩, claim, run⟩ := bound onward
    clear onward
    obtain ⟨rfl, rfl, rfl, rfl, id, minted, rfl, grown, received, sourced⟩ := noted_segment fresh progress reply claim
    simp only [back'] at run
    obtain ⟨⟨r6, x1⟩, ends, run⟩ := bound run
    cases r6 with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    obtain ⟨⟨r7, x2, kids⟩, answer, run⟩ := bound run
    cases r7 with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    exact ⟨x1, x2, kids, s, _, i, stages, index2, causes', position, r, r', advance, id, count, total, cursor, echoed, _, _, none, _, none,
      { slot := at' ▸ E.index
        first := first
        receiver := item
        receives := .plain (row s (at' ▸ E.state)) receives
        minted := ⟨nodes, Arrival.node_count convert many, minted⟩
        counts := ⟨received, sourced, grown⟩
        answers := .plain nofun
        attaches := by change optionsOf (rerowed _ _) = _; cases s.tcp_receivers <;> rfl
        stripped := rfl
        row := rfl
        tallies := progress
        taken := quiet (mark := some { i with index := index2 }) store (.inl rfl) (at' ▸ E.state)
          ⟨_, x.spray, x.mechanism_transitions, rfl⟩ (Prod.ext (at' ▸ E.indexed _ _) (E.formed _ _)) (at' ▸ E.stored _ _)
          (.of rfl rfl) ends
        echo := echo
        sent := answer
        act := run
        wrote := quiet_wrote store (.inl rfl) ⟨_, x.spray, x.mechanism_transitions, rfl⟩ ends }⟩
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨r0, z⟩, take, run⟩ := bound run
    cases r0 with
    | Err e => simp at run
    | Ok v =>
    obtain ⟨advance, blocks⟩ := v
    obtain ⟨s, i, hs, position, r, r', table, rfl, host, slot, lay, wrote, first, item, receives⟩ := sack_received whole row take
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨r0, back⟩, borrow, run⟩ := bound run
    cases r0 with
    | Err e => simp at run
    | Ok p =>
    obtain ⟨s2, i2, entry, eq, E, back'⟩ := view_lent (x := { x with hosts := hs }) whole borrow ⟨p, rfl⟩
    obtain rfl := core.result.Result.Ok.inj eq
    have inside := (List.getElem?_eq_some_iff.mp host).1
    have s2eq : { s with tcp_receivers := table } = s2 := by
      have := at' ▸ E.state
      rw [show states ({ x with hosts := hs } : Rust).hosts = _ from wrote, List.getElem?_set_self inside] at this
      exact Option.some.inj this
    have i2eq : i = i2 := by
      have := at' ▸ E.index
      rw [show indices ({ x with hosts := hs } : Rust).hosts = indices x.hosts from congrArg Prod.fst lay, slot] at this
      exact Option.some.inj this
    subst s2eq i2eq
    simp only [uncurry] at run
    obtain ⟨⟨o1, index1⟩, first', run⟩ := bound run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (first.symm.trans first'))
    obtain ⟨⟨r1, putItem⟩, lent, run⟩ := bound run
    unfold stage_index.ProbedTable.into_item at lent
    obtain ⟨⟨r2, putBack⟩, taken', lent⟩ := bound lent
    cases same lent
    obtain ⟨item', rfl⟩ := row_lent taken'
    obtain ⟨rows, _, _⟩ := receives.rows
    obtain rfl : r' = r1 := by
      have : (tcpRows table).val[position.val]? = some r1 := item'
      rw [rows, List.getElem?_set_self (List.getElem?_eq_some_iff.mp item).1] at this
      exact Option.some.inj this
    have again : rerowed ((tcpRows table).set position r') table = table := by
      have : (tcpRows table).set position r' = tcpRows table := by
        apply Slice.ext
        obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp item'
        rw [Slice.set_val_eq]
        exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)
      rw [this]; cases table <;> rfl
    simp only [uncurry] at run
    obtain ⟨⟨r4, gens, stages, index2, causes'⟩, progress, onward⟩ := bound run
    clear run
    cases r4 with
    | Err e => simp at onward
    | Ok _ =>
    simp only [bind_ok, uncurry] at onward
    obtain ⟨⟨r5, cursor, count, total⟩, reply, onward⟩ := bound onward
    cases r5 with
    | Err e => simp at onward
    | Ok ack =>
    simp only [bind_ok, uncurry] at onward
    obtain ⟨⟨ready, waiting⟩, claim, run⟩ := bound onward
    clear onward
    obtain ⟨rfl, rfl, rfl, rfl, id, minted, rfl, grown, received, sourced⟩ :=
      noted_segment (s := { s with tcp_receivers := table }) fresh progress reply claim
    simp only [back', again] at run
    obtain ⟨⟨r6, x3, reply'⟩, attach, run⟩ := bound run
    cases r6 with
    | Err e => simp at run
    | Ok _ =>
    have stored := at' ▸ E.stored { s with
      stages := keptStages stages, tcp_receivers := table, tx_ready_pending := s.tx_ready_pending || s.in_service.isNone
      next_payload_seq := cursor, sourced_packets := total, received_packets := count } { i with index := index2 }
    rw [show states ({ x with hosts := hs } : Rust).hosts = _ from wrote, List.set_set] at stored
    obtain ⟨sent, receivers, hs3, rfl, lay3, wrote3, answers, attaches, stripped⟩ := sack_attached (by exact whole) hostly
      (by change (states (entry _))[node.state_slot.val]? = _; rw [stored, List.getElem?_set_self inside])
      (fun h ack => by cases ack; exact nonzero rfl host slot first item) attach
    simp only [bind_ok, uncurry] at run
    obtain ⟨⟨r6, x1⟩, ends, run⟩ := bound run
    cases r6 with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    obtain ⟨⟨r7, x2, kids⟩, answer, run⟩ := bound run
    cases r7 with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    have final : states hs3 = (states x.hosts).set node.state_slot.val { s with
        stages := keptStages stages, tcp_receivers := receivers, tx_ready_pending := s.tx_ready_pending || s.in_service.isNone
        next_payload_seq := cursor, sourced_packets := total, received_packets := count } := by
      rw [wrote3]
      change (states (entry _)).set _ _ = _
      rw [stored, List.set_set]
    have placed : layout hs3 = relaid x.hosts node.state_slot.val (some { i with index := index2 }) := by
      rw [lay3]
      refine Prod.ext ((at' ▸ E.indexed _ _).trans ?_) ((E.formed _ _).trans (congrArg Prod.snd lay))
      change (indices hs).set _ _ = _
      rw [show indices hs = indices x.hosts from congrArg Prod.fst lay]
    have left : optionsOf table = optionsOf s.tcp_receivers := receives.options
    exact ⟨x1, x2, kids, s, _, i, stages, index2, causes', position, r, r', advance, id, count, total, cursor, echoed, table, receivers, some blocks,
      reply', sent,
      { slot := slot
        first := first
        receiver := item
        receives := receives
        minted := ⟨nodes, Arrival.node_count convert many, minted⟩
        counts := ⟨received, sourced, grown⟩
        answers := answers
        attaches := by
          cases sent with
          | none => exact (show optionsOf receivers = optionsOf table from attaches).trans left
          | some b => exact ⟨attaches.1, fun q away => by rw [attaches.2 q away, ← left]⟩
        stripped := stripped
        row := rfl
        tallies := progress
        taken := quiet (mark := some { i with index := index2 }) store (.inl rfl) host
          ⟨_, x.spray, x.mechanism_transitions, rfl⟩ placed final (.of rfl rfl) ends
        echo := echo
        sent := answer
        act := run
        wrote := quiet_wrote store (.inl rfl) ⟨_, x.spray, x.mechanism_transitions, rfl⟩ ends }⟩

end DispatchProof.HostArm
