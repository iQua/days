import Proof.Dispatch.Handover
import Proof.Dispatch.Library

/-! # Transport of the SACK option

The live option is keyed by the ACK id. The sender takes it after the
packet leaves its queue. The receiver gets it before the packet arrives.
At both points changing that entry leaves the visible queue unchanged. -/

namespace DispatchProof.HostArm.SackTable

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {bits : SentBits} {x y : Rust} {node : image.NodeDescriptor} {p : event.PayloadId}
  {v : image.SackReply} {old next : ReplyTable} {before after : Option image.SackReply}

def carries : image.PacketKind → Bool
  | .TcpSackAck _ | .FalconExtendedAck _ => true
  | _ => false

def bitmap : image.PacketKind → Bool
  | .FalconExtendedAck _ => true
  | _ => false

def tagged (v : image.SackReply) : Bool := decide (v.acknowledged_bytes = 0#u64)

/-- At the receiving LP the row selects its table by its tag. -/
def Delivered (r : SideRecords) (value : Option image.SackReply) : Prop :=
  ∃ v, value = some v ∧ r.read (tagged v) = some v

theorem carries_eq (k : image.PacketKind) : scalar.sack.carries_option k = ok (carries k) := by
  cases k <;> rfl

/-- The live table changes only at the named id. -/
structure Change (old next : ReplyTable) (p : Nat) (before after : Option image.SackReply) : Prop where
  was : replyIn old p = before
  now : replyIn next p = after
  other : ∀ q, q ≠ p → replyIn next q = replyIn old q

theorem Change.visible_eq {q : List Nat} (change : Change old next p.val before after)
    (away : p.val ∉ q) : visible q next = visible q old := by
  funext k
  by_cases h : k ∈ q
  · simp [visible, h, change.other k (fun eq => away (eq ▸ h))]
  · simp [visible, h]

/-- The reply table is shared by all ports, but each port sees only
    the entries for the packets waiting there. -/
theorem Change.more {qs : List image.SwitchQueueState} (change : Change old next p.val before after)
    (away : ∀ q ∈ qs, p.val ∉ (waitingPackets q).map (·.val)) (orders : Option scalar.PfcClassOrders)
    (slot : Nat) :
    qs.mapIdx (fun j => portInfo orders slot next (j+1)) =
      qs.mapIdx (fun j => portInfo orders slot old (j+1)) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
  cases read : qs[j]? with
  | none => rfl
  | some q =>
    have same := change.visible_eq (away q (List.mem_of_getElem? read))
    simp only [Option.map_some, portInfo, same]

theorem inserted (run : alloc.collections.btree.map.BTreeMap.insert
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd old p v = ok (none, next)) :
    Change old next p.val none (some v) := by
  rcases Library.split p old.entries with ⟨split, absent⟩ | ⟨_, _, _, _, split, _⟩
  · obtain ⟨rows, placed, look⟩ := Library.place p v old.entries absent
    simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, placed, bind_ok] at run
    cases same run
    refine ⟨?_, ?_, ?_⟩
    · simpa [replyIn, List.find?_eq_none] using absent
    · simp [replyIn, look]
    · intro q away
      simp [replyIn, look, away]
  · simp [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split] at run

theorem removed (run : alloc.collections.btree.map.BTreeMap.remove
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
    event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd old p = ok (some v, next)) :
    Change old next p.val (some v) none := by
  have borrow : (core.borrow.Borrow.Blanket.borrow : event.PayloadId → Result event.PayloadId) = ok := rfl
  simp only [alloc.collections.btree.map.BTreeMap.remove, Entries.remove, borrow, Library.found,
    Library.others, bind_ok] at run
  obtain ⟨was, rfl⟩ := Prod.mk.inj (same run)
  refine ⟨was, by simp [replyIn, List.find?_filter], ?_⟩
  intro q away
  simp only [replyIn, List.find?_filter]
  congr 2
  funext e
  by_cases h : e.1.val = q <;> simp [h, away]

/-- A change to a hidden option alters no row, including the HPCC table. -/
structure Wrote (bits : SentBits) (x y : Rust) (n : NodeDescriptor) (p : Nat) (bit : Bool)
    (before after : Option image.SackReply) : Prop where
  fields : ∃ hs ss, y = { x with hosts := hs, switch_states := ss } ∧ tabled hs = tabled x.hosts
  rows : hosts bits y = hosts bits x
  switches : (hostStorage bits).rows y .switch = (hostStorage bits).rows x .switch
  single : Routing.Inventory y.image y.switch_states.val
  was : (held x n p).read bit = before
  now : (held y n p).read bit = after
  telemetry : (held y n p).1 = (held x n p).1
  others : ∀ m q, held y m q = held x m q ∨ q = p ∧ m.kind = n.kind ∧ m.stateSlot = n.stateSlot

theorem live {bit : Bool} {back : core.result.Result ReplyTable scalar.ExecutionError → Rust}
    (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (away : Absent bits x (descriptor node) p.val)
    (run : scalar.sack.TransitionState.live_sack x node bit = ok (.Ok old, back))
    (change : Change old next p.val before after) :
    Wrote bits x (back (.Ok next)) (descriptor node) p.val bit before after := by
  unfold scalar.sack.TransitionState.live_sack at run
  obtain ⟨r, place, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
  cases same place
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  obtain ⟨id, k, slot⟩ := node
  cases k with
  | Host =>
    dsimp only at run
    obtain ⟨⟨o, put⟩, enter, run⟩ := bound run
    cases o with
    | none => simp [scalar.invalid_slot] at run
    | some pair =>
    obtain ⟨h, i⟩ := pair
    have E := entered enter
    have here := E.state
    rw [slotted] at here
    have gone : p.val ∉ h.queue.contents.map (·.val) := by
      have atRow := row_at (sentBits := bits) E.state
      rw [slotted] at atRow; exact away _ atRow
    cases bit with
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨o, putT⟩, loan, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      change image.HostState.falcon_mut h = _ at loan
      unfold image.HostState.falcon_mut at loan
      rcases port : h.swift_receivers with _ | ⟨rows, _ | ends⟩ <;> rw [port] at loan <;> cases same loan
      let h' := { h with swift_receivers := some ⟨rows, some { table with live := next }⟩ }
      have write := E.stored h' i
      rw [slotted] at write
      refine ⟨⟨_, _, rfl, E.formed _ _⟩, ?_, rfl, single, ?_, ?_, ?_, ?_⟩
      · change (states (put (some (h', i)))).mapIdx
          (row bits (indices (put (some (h', i)))) x.tcp_sent_segments x.image) = _
        have keep : indices (put (some (h', i))) = indices x.hosts := congrArg Prod.fst (E.kept h')
        rw [write, keep]
        refine set_same here ?_
        simp only [row, erase, h', port, bitmapsOf, withoutBitmaps, change.visible_eq gone]
      · simpa only [held, descriptor, role, here, Option.bind_some, port, bitmapsOf, SideRecords.read, ite_true] using change.was
      · simp only [held, descriptor, role, write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
          Option.bind_some, h', bitmapsOf, change.now, SideRecords.read, ite_true]
      · simp only [held, descriptor, role, write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
          here, Option.bind_some, h']
      · refine fun m q => or_iff_not_imp_right.mpr fun ne => ?_
        refine held_host here write rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun kind at' => ?_)
        simp only [h', port, bitmapsOf]
        exact change.other q fun same => ne ⟨same, kind, at'⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨o, putT⟩, loan, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      change image.TcpReceivers.sack_mut h.tcp_receivers = _ at loan
      cases port : h.tcp_receivers <;> rw [port] at loan <;> cases same loan
      let h' := { h with tcp_receivers := .WithSack { table with live := next } }
      have write := E.stored h' i
      rw [slotted] at write
      refine ⟨⟨_, _, rfl, E.formed _ _⟩, ?_, rfl, single, ?_, ?_, ?_, ?_⟩
      · change (states (put (some (h', i)))).mapIdx
          (row bits (indices (put (some (h', i)))) x.tcp_sent_segments x.image) = _
        have keep : indices (put (some (h', i))) = indices x.hosts := congrArg Prod.fst (E.kept h')
        rw [write, keep]
        refine set_same here ?_
        simp only [row, erase, h', port, optionsOf, withoutOptions, change.visible_eq gone]
      · simpa only [held, descriptor, role, here, Option.bind_some, port, optionsOf, SideRecords.read, Bool.false_eq_true, ite_false] using change.was
      · simp only [held, descriptor, role, write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
          Option.bind_some, h', optionsOf, change.now, SideRecords.read, Bool.false_eq_true, ite_false]
      · simp only [held, descriptor, role, write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
          here, Option.bind_some, h']
      · refine fun m q => or_iff_not_imp_right.mpr fun ne => ?_
        refine held_host here write rfl (fun _ _ => rfl) (fun kind at' => ?_)
        simp only [h', port, optionsOf]
        exact change.other q fun same => ne ⟨same, kind, at'⟩
  | Switch =>
    dsimp only at run
    obtain ⟨⟨s, put⟩, enter, run⟩ := bound run
    obtain ⟨here, wrote⟩ := taken enter
    rw [slotted] at here
    obtain ⟨⟨q, putQ⟩, enterQ, run⟩ := bound run
    obtain ⟨hereQ, wroteQ⟩ := taken enterQ
    obtain ⟨egress, scheduler, capacity, mark, control, waiting, serving, wake⟩ := q
    rcases control with _ | (_ | _ | _ | _ | _ | _ | table)
    all_goals first
      | (obtain ⟨_, _, fail⟩ := bound run; cases same fail; done)
      | cases same run
    let q : image.SwitchQueueState :=
      ⟨egress, scheduler, capacity, mark, some (.Sack table), waiting, serving, wake⟩
    have port : q.pfc = some (.Sack table) := rfl
    change s.queues.val[0]? = some q at hereQ
    obtain ⟨tail, lone⟩ : ∃ tail, s.queues.val = q :: tail := by
      cases eq : s.queues.val <;> simp [eq] at hereQ ⊢
      exact hereQ
    let q' := { q with pfc := some (.Sack { table with live := next }) }
    have write : (putQ q').val = q' :: tail := by rw [wroteQ, lone]; rfl
    have absent := away _ (SwitchArm.row_at (hosts := HostArm.hosts bits)
      (slot := slot) (by simpa using here))
    have clear : ∀ u ∈ q :: tail, p.val ∉ (waitingPackets u).map (·.val) := by
      intro u mem present
      apply absent
      change (p.val ∈ PortRow.waiting (s.queues.val.map (portRow bits slot)))
      rw [PortRow.waiting_eq, lone]
      exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem mem, present⟩
    have gone := clear q List.mem_cons_self
    have all := change.more (qs := tail) (fun u mem => clear u (List.mem_cons_of_mem q mem))
      x.switch_pfc_orders slot
    have queue : waitingPackets q' = waitingPackets q := by simp [waitingPackets, q', port, high]
    have stored := wrote { s with queues := putQ q' }
    rw [slotted] at stored
    refine ⟨⟨_, _, rfl, rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change List.mapIdx (SwitchArm.row bits x.switch_queue_bytes x.switch_pfc_orders x.image) _ = _
      rw [stored]
      refine set_same here ?_
      simp only [SwitchArm.row, replies, write, lone, List.head?_cons, Option.map_some,
        Option.bind_some, Option.getD_some, List.map_cons, List.tail_cons, portRow, queue]
      simp only [SwitchArm.erase, q', port, SwitchArm.recordsOf, SwitchArm.optionsOf, SwitchArm.unrecorded,
        change.visible_eq gone, all]
    · change Routing.Inventory x.image (put _).val
      rw [stored]
      exact single.write here hereQ (by rw [write, lone]; rfl) (q' := q') rfl
    · simpa only [held, descriptor, role, here, Option.bind_some, lone, List.head?_cons, port,
        SwitchArm.optionsOf, SideRecords.read_port] using change.was
    · simp only [held, descriptor, role]
      rw [stored]
      simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
        Option.bind_some, write, List.head?_cons, q', SwitchArm.optionsOf,
        SwitchArm.recordsOf, change.now, SideRecords.read_port]
    · simp only [held, descriptor, role, SideRecords.port]
      rw [stored]
      simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
        here, Option.bind_some, write, lone, List.head?_cons, q', port, SwitchArm.recordsOf]
    · refine fun m r => or_iff_not_imp_right.mpr fun ne => ?_
      refine held_switch here stored rfl (fun _ _ => ?_) (fun kind at' => ?_)
      · simp only [write, lone, List.head?_cons, Option.bind_some, q', port, SwitchArm.recordsOf]
      · simp only [write, lone, List.head?_cons, Option.bind_some, q', port, SwitchArm.optionsOf]
        exact change.other r fun same => ne ⟨same, kind, at'⟩

theorem put (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (away : Absent bits x (descriptor node) p.val)
    (run : scalar.sack.TransitionState.put_sack x node p v = ok (.Ok (), y)) :
    Wrote bits x y (descriptor node) p.val (tagged v) none (some v) := by
  simp only [scalar.sack.TransitionState.put_sack, image.SackReply.is_bitmap, bind_ok] at run
  obtain ⟨⟨r, back⟩, read, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok table =>
  obtain ⟨⟨o, next⟩, insert, run⟩ := bound run
  cases o with
  | some _ => cases same run
  | none =>
    cases same run
    exact live whole single away read (inserted insert)

theorem take {bit : Bool} (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (away : Absent bits x (descriptor node) p.val)
    (run : scalar.sack.TransitionState.take_sack x node p bit = ok (.Ok v, y)) :
    Wrote bits x y (descriptor node) p.val bit (some v) none := by
  unfold scalar.sack.TransitionState.take_sack at run
  obtain ⟨⟨r, back⟩, read, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok table =>
  obtain ⟨⟨o, next⟩, remove, run⟩ := bound run
  obtain ⟨r, get, run⟩ := bound run
  cases same run
  cases o with
  | none => cases same get
  | some record =>
    cases same get
    exact live whole single away read (removed remove)

/-- The whole-image dispatcher transfers the exact reply to the LP
selected by the packet route. A local dispatcher sends it separately. -/
theorem forwarded {packet : image.PacketDescriptor} {t : event.NodeId} (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (gone : Absent bits x (descriptor node) packet.id.val)
    (away : ∀ n ∈ x.image.nodes.val, n.id = t → Absent bits x (descriptor n) packet.id.val)
    (run : scalar.sack.TransitionState.forward_sack x node (.Ok t) packet = ok (.Ok (), y)) :
    ∃ n ∈ x.image.nodes.val, n.id = t ∧ ∃ z v,
      Wrote bits x z (descriptor node) packet.id.val (bitmap packet.kind) (some v) none ∧
      Wrote bits z y (descriptor n) packet.id.val (tagged v) none (some v) := by
  unfold scalar.sack.TransitionState.forward_sack at run
  simp only [whole, core.option.Option.is_none] at run
  obtain ⟨bit, read, run⟩ := bound run
  have eq : bit = bitmap packet.kind := by
    cases k : packet.kind <;> rw [k] at read <;> exact (same read).symm
  subst bit
  obtain ⟨⟨r, z⟩, remove, run⟩ := bound run
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok n =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, y'⟩, insert, run⟩ := bound run
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  cases same run
  have source := take whole single gone remove
  obtain ⟨_, _, rfl, _⟩ := source.fields
  obtain ⟨mem, named⟩ := node_lookup (nodes := alloc.vec.Vec.deref x.image.nodes) look
  have mem : n ∈ x.image.nodes.val := by simpa [alloc.vec.Vec.deref, Slice.from_val] using mem
  exact ⟨n, mem, named, _, v, source, put whole source.single
    ((away n mem named).same source.rows source.switches) insert⟩

end DispatchProof.HostArm.SackTable
