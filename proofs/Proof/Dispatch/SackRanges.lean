import Proof.Dispatch.TcpData

/-! # The receivers with SACK along a run

A receiver with SACK has a row in the TCP table, which holds its frontier, and an entry in a map, which holds the blocks beyond the
frontier. `Ranged` says that the two together are a state of the specification (`SackSpec.Receiver`). A segment is one `receive` of the
specification (`Merges.merged`), so each segment keeps `Ranged` (`Merged.ranged`). The answer is the `reply` of the specification
(`Attached.replies`). The validator supplies `Ranged` for the image (`sack::receiver`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- The TCP sender of `flow` has `n` bytes to send. -/
def Transfer (net : image.SimulationImage) (flow : event.FlowId) (n : Nat) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ t, g.kind = .Tcp t ∧ n = t.total_bytes.val

/-- **Each receiver with SACK holds a state of the specification** at the frontier of its row, inside the bytes of its flow. Each flow
    has one row and one entry. -/
def Ranged (net : image.SimulationImage) (table : image.TcpReceivers) : Prop :=
  ∀ rows, table = .WithSack rows → (rows.rows.val.map (·.flow)).Nodup ∧ (rows.receivers.entries.map Prod.fst).Nodup ∧
    ∀ e ∈ rows.receivers.entries, ∀ r ∈ rows.rows.val, r.flow = e.1 →
      ∃ n s, Transfer net r.flow n ∧ SackProof.Holds e.2 r.next_expected_sequence.val n s

/-- **The receiver `r` of `flow` takes the bytes `[start, stop)`**: `s` is its state before the segment, and the state after it is that
    of the specification. No other row and no other entry of the table changes. -/
def Merged (table after : image.TcpReceivers) (position : Usize) (r r' : image.TcpReceiverState) (flow : event.FlowId) (start stop total : Nat)
    (s : SackSpec.Receiver) : Prop :=
  ∃ rows before held later held', table = .WithSack rows ∧ rows.receivers.entries = before ++ (flow, held) :: later ∧
    SackProof.Holds held r.next_expected_sequence.val total s ∧
    SackProof.Holds held' r'.next_expected_sequence.val total (s.receive start stop) ∧
    r' = { r with next_expected_sequence := r'.next_expected_sequence } ∧
    after = .WithSack { rows with rows := rows.rows.set position r', receivers := ⟨before ++ (flow, held') :: later⟩ }

private theorem compared (k t : event.FlowId) : event.FlowId.Insts.CoreCmpOrd.cmp k t = ok (compare k.val t.val) := by
  simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

private theorem find_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok ((es.find? fun e => e.1 = k).map (·.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k = t
    · subst eq; simp [Entries.find, compared]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h))
      simp only [Entries.find, bind_ok, compared, ih, List.find?_cons, show decide (t = k) = false by simp [Ne.symm eq]]

private theorem split_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok none ∨
    ∃ before w later, Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok (some (before, k, w, later)) ∧
      es = before ++ (k, w) :: later := by
  induction es with
  | nil => exact .inl rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases h : k = t
    · subst h
      exact .inr ⟨[], w, es, by simp [Entries.split, compared], rfl⟩
    · have c : compare k.val t.val ≠ .eq := fun h' => h (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h'))
      rcases ih with run | ⟨before, x, later, run, rfl⟩
      · refine .inl ?_
        cases o : compare k.val t.val <;> simp_all [Entries.split, compared]
      · refine .inr ⟨(t, w) :: before, x, later, ?_, rfl⟩
        cases o : compare k.val t.val <;> simp_all [Entries.split, compared]

/-- **The flow has a SACK row as a receiver** exactly if the map has an entry for it. -/
theorem sacked_receiver {rows : image.SackHost} {flow : event.FlowId} :
    sacked (.WithSack rows) flow false = true ↔ flow ∈ rows.receivers.entries.map Prod.fst := by
  have look : alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.FlowId)
      event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd rows.receivers flow =
      ok ((rows.receivers.entries.find? fun e => e.1 = flow).map (·.2)) := find_flow _ _
  have asks : sacked (.WithSack rows) flow false = (rows.receivers.entries.find? fun e => e.1 = flow).isSome := by
    simp only [sacked, asksRow, Bool.false_eq_true, ite_false, look, bind_ok, Option.isSome_map]; rfl
  rw [asks, List.find?_isSome]
  simp

/-- Two tables with entries for the same flows have SACK rows for the same receivers. -/
theorem sacked_alike {rows rows' : image.SackHost} (same : rows'.receivers.entries.map Prod.fst = rows.receivers.entries.map Prod.fst)
    (flow : event.FlowId) : sacked (.WithSack rows') flow false = sacked (.WithSack rows) flow false := by
  rw [Bool.eq_iff_iff, sacked_receiver, sacked_receiver, same]

section
variable {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {start size : U64} {table t : image.TcpReceivers} {position : Usize}
    {r r' : image.TcpReceiverState} {advance : U64} {found : Option sack.SackBlocks}

/-- **A segment at a receiver with SACK is a step of the specification.** `within` says that the segment ends inside the flow. -/
theorem Merges.merged (M : Merges node flow start size table position r t r' advance found) (named : r.flow = flow)
    (at' : (tcpRows table).val[position.val]? = some r) (old : Ranged net table)
    (within : ∀ n, Transfer net flow n → start.val + size.val ≤ n) (on : sacked table flow false = true) :
    ∃ n s b, Transfer net flow n ∧ Merged table t position r r' flow start.val (start.val + size.val) n s ∧
      advance.val = (s.receive start.val (start.val + size.val)).frontier - s.frontier ∧ found = some b ∧
      SackProof.blocksOf b = (s.receive start.val (start.val + size.val)).blocks ∧
      b.count.val = (s.receive start.val (start.val + size.val)).blocks.length := by
  cases M with
  | plain row => rw [on] at row; cases row
  | @sack rows held held' back stop frontier _ blocks _ is mine ends merges moves tells =>
    subst is
    obtain ⟨_, _, each⟩ := old _ rfl
    obtain ⟨before, later, split, put⟩ : ∃ before later, rows.receivers.entries = before ++ (flow, held) :: later ∧
        back (some held') = ⟨before ++ (flow, held') :: later⟩ := by
      simp only [alloc.collections.btree.map.BTreeMap.get_mut] at mine
      rcases split_flow flow rows.receivers.entries with look | ⟨before, w, later, look, eq⟩
      · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow rows.receivers.entries = _ := look
        simp only [look, bind_ok] at mine
        cases same mine
      · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow rows.receivers.entries = _ := look
        simp only [look, bind_ok] at mine
        have mine := same mine
        simp only [Prod.mk.injEq, Option.some.injEq] at mine
        obtain ⟨rfl, rfl⟩ := mine
        exact ⟨before, later, eq, rfl⟩
    obtain ⟨n, s, transfer, holds⟩ := each (flow, held) (by rw [split]; simp) r (List.mem_of_getElem? at') named
    rw [named] at transfer
    have room := within n transfer
    have sum : stop.val = start.val + size.val := by
      by_cases fits : start.val + size.val ≤ TcpProof.Host.word
      · obtain ⟨_, added, sum⟩ := TcpProof.Host.add node start size fits
        have := same (ends.symm.trans added)
        simp only [core.result.Result.Ok.injEq] at this
        rw [this, sum]
      · rw [TcpProof.Host.overflow node start size (Nat.lt_of_not_ge fits)] at ends
        have := same ends
        simp at this
    obtain ⟨held1, f1, ran, holds'⟩ := SackProof.receive_spec holds start stop (by rw [sum]; exact room)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (merges.symm.trans ran))
    obtain ⟨b, told, ranges, count⟩ := SackProof.blocks_spec holds'
    obtain rfl := same (tells.symm.trans told)
    rw [sum] at holds' ranges count
    refine ⟨n, s, blocks, transfer, ⟨rows, before, held, later, held', rfl, split, holds, holds', rfl, by rw [put]⟩, ?_, rfl, ranges, count⟩
    have less := UScalar.sub_equiv frontier r.next_expected_sequence
    rw [moves] at less
    have less : _ ∧ frontier.val = advance.val + r.next_expected_sequence.val ∧ _ := less
    rw [← holds.edge, ← holds'.edge]
    show advance.val = frontier.val - _
    omega

/-- **A step of the specification keeps each receiver with SACK a state of the specification.** -/
theorem Merged.ranged {start stop total : Nat} {s : SackSpec.Receiver} (merged : Merged table t position r r' flow start stop total s)
    (named : r.flow = flow) (at' : (tcpRows table).val[position.val]? = some r) (transfer : Transfer net flow total) (old : Ranged net table) :
    Ranged net t := by
  obtain ⟨rows, before, held, later, held', rfl, split, holds, holds', kept, rfl⟩ := merged
  obtain ⟨lone, keys, each⟩ := old _ rfl
  have named' : r'.flow = flow := by rw [kept]; exact named
  have at' : rows.rows.val[position.val]? = some r := at'
  intro rows' is
  cases is
  have flows : ((rows.rows.set position r').val.map (·.flow)) = rows.rows.val.map (·.flow) := by
    rw [Slice.set_val_eq, List.map_set]
    refine List.ext_getElem? fun j => ?_
    by_cases here : position.val = j
    · subst here
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
      simp [inside, value, named, named']
    · rw [List.getElem?_set_ne here]
  have keys' : ((before ++ (flow, held') :: later).map Prod.fst) = rows.receivers.entries.map Prod.fst := by rw [split]; simp
  refine ⟨by rw [flows]; exact lone, by rw [keys']; exact keys, fun e me r1 m1 same' => ?_⟩
  have new : r' ∈ (rows.rows.set position r').val := by
    rw [Slice.set_val_eq]
    exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)
  by_cases own : e.1 = flow
  · have own' : e = (flow, held') :=
      List.inj_on_of_nodup_map (f := Prod.fst) (l := before ++ (flow, held') :: later) (by rw [keys']; exact keys) me (by simp) own
    subst own'
    obtain rfl : r1 = r' := List.inj_on_of_nodup_map (f := fun r : image.TcpReceiverState => r.flow) (by rw [flows]; exact lone) m1 new
      (same'.trans named'.symm)
    exact ⟨total, _, by rw [named']; exact transfer, holds'⟩
  · have there : e ∈ rows.receivers.entries := by
      rw [split]
      rcases List.mem_append.mp me with left | right
      · exact List.mem_append_left _ left
      · rcases List.mem_cons.mp right with rfl | right
        · exact absurd rfl own
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
    rw [Slice.set_val_eq] at m1
    rcases List.mem_or_eq_of_mem_set m1 with was | rfl
    · exact each e there r1 was same'
    · exact absurd (same'.symm.trans named') own

/-- The step keeps the flows that have a SACK row. -/
theorem Merged.sacked {start stop total : Nat} {s : SackSpec.Receiver} (merged : Merged table t position r r' flow start stop total s)
    (other : event.FlowId) : HostArm.sacked t other false = HostArm.sacked table other false := by
  obtain ⟨rows, before, held, later, held', rfl, split, _, _, _, rfl⟩ := merged
  exact sacked_alike (by rw [split]; simp) other

/-- A receiver without SACK leaves the receivers with SACK alone. -/
theorem Ranged.rerowed (named : r.flow = flow) (kept : r'.flow = r.flow) (at' : (tcpRows table).val[position.val]? = some r)
    (off : HostArm.sacked table flow false = false) (old : Ranged net table) :
    Ranged net (HostArm.rerowed ((tcpRows table).set position r') table) := by
  cases table with
  | Plain => intro rows is; cases is
  | WithSack rows =>
    obtain ⟨lone, keys, each⟩ := old _ rfl
    have at' : rows.rows.val[position.val]? = some r := at'
    intro rows' is
    cases is
    refine ⟨?_, keys, fun e me r1 m1 same' => ?_⟩
    · change ((rows.rows.set position r').val.map (·.flow)).Nodup
      rw [Slice.set_val_eq, List.map_set]
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
      rw [show r'.flow = (rows.rows.val.map (·.flow))[position.val]'(by simpa using inside) by simp [value, kept], List.set_getElem_self]
      exact lone
    · change r1 ∈ (rows.rows.set position r').val at m1
      rw [Slice.set_val_eq] at m1
      rcases List.mem_or_eq_of_mem_set m1 with was | rfl
      · exact each e me r1 was same'
      · rw [Bool.eq_false_iff] at off
        exact absurd (sacked_receiver.mpr (List.mem_map.mpr ⟨e, me, by rw [← same', kept, named]⟩)) off

end

/-! ## The answer -/

/-- **The acknowledgment that a packet is**, with the blocks that travel beside it. -/
def ackOf (p : image.PacketDescriptor) (blocks : Option image.SackReply) : Option SackSpec.Ack :=
  match p.kind, blocks with
  | .TcpAck h, none => some ⟨h.acknowledgment.val, [], h.echoed_sent_time_ns.val, p.ecn_marked, p.size_bytes.val⟩
  | .TcpSackAck h, some row =>
    some ⟨h.acknowledgment.val, (row.ranges.val.take h.block_count.val).map SackProof.pair, h.echoed_sent_time_ns.val, p.ecn_marked, p.size_bytes.val⟩
  | _, _ => none

/-- **The answer of a receiver with SACK is the `reply` of the specification.** -/
theorem Attached.replies {dctcp : Bool} {packet reply : image.PacketDescriptor} {sent : U64} {r : image.TcpReceiverState} {id : event.PayloadId}
    {b : sack.SackBlocks} {blocks : Option image.SackReply} {s : SackSpec.Receiver}
    (A : Attached (acknowledgment dctcp packet sent r id) (some b) reply blocks) (edge : r.next_expected_sequence.val = s.frontier)
    (told : SackProof.blocksOf b = s.blocks) (count : b.count.val = s.blocks.length) :
    ackOf reply blocks = some (s.reply r.ack_size_bytes.val sent.val (dctcp && packet.ecn_marked)) ∧ reply.id = id ∧ reply.flow = packet.flow := by
  have few : b.count.val ≤ 4 := by rw [count]; exact List.length_take_le _ _
  cases A with
  | plain empty =>
    have zero : b.count.val = 0 := by rw [empty b rfl]; rfl
    have none' : s.blocks = [] := List.length_eq_zero_iff.mp (count ▸ zero)
    refine ⟨?_, rfl, rfl⟩
    simp only [ackOf, acknowledgment, SackSpec.Receiver.reply, none', edge]
    rfl
  | @blocks _ header bytes size some' kind option sum =>
    have kind := image.PacketKind.TcpAck.inj (show image.PacketKind.TcpAck _ = _ from kind)
    subst kind
    refine ⟨?_, rfl, rfl⟩
    have cast8 : (UScalar.cast .U8 b.count).val = b.count.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    have cast64 : (UScalar.cast .U64 b.count).val = b.count.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨n, bytes', val⟩ := SackProof.option_bytes_spec (UScalar.cast .U64 b.count) (cast64.symm ▸ few)
    obtain rfl := same (option.symm.trans bytes')
    have total := UScalar.add_equiv (acknowledgment dctcp packet sent r id).size_bytes bytes
    rw [sum] at total
    have total : size.val = r.ack_size_bytes.val + bytes.val := total.2.1
    simp only [ackOf, acknowledgment, SackSpec.Receiver.reply, cast8, edge, total, val, cast64, count]
    rw [← count]
    exact congrArg (fun rs => some (SackSpec.Ack.mk _ rs _ _ _)) told

end DispatchProof.HostArm
