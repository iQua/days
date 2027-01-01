import Proof.Dispatch.Telemetry
import Proof.Dispatch.Route
import Proof.Hpcc.Int

/-! # Handing an HPCC record to the next LP

A host ACK or a stamped packet takes its record along. `take_host_int` removes
it from the sender's table, and `deliver_hpcc_int` puts it into the target's.
Neither changes a row, as long as the packet is not queued there. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

abbrev Table := alloc.vec.Vec hpcc.HpccPacketInt
abbrev read := alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hpcc.HpccPacketInt)

/-! ## One table -/

section Loops

variable {table next out : Table} {i j : Usize}

private theorem less (i j : Usize) : i < j ↔ i.val < j.val := UScalar.lt_equiv i j

private theorem added {i k : Usize} (run : i + 1#usize = ok k) : k.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize
  rw [run] at this; simpa using this.2.1

/-- The copy of the table from position `i` on. -/
private theorem suffix {loop : Table → Usize → Result Table}
    (step : ∀ next i, loop next i = if i < alloc.vec.Vec.len table then do
        let entry ← read table i
        let copy ← hpcc.HpccPacketInt.Insts.CoreCloneClone.clone entry
        let next1 ← alloc.vec.Vec.push next copy
        let i1 ← i + 1#usize
        loop next1 i1
      else ok next) (next : Table) (i : Usize) (run : loop next i = ok out) :
    out.val = next.val ++ table.val.drop i.val := by
  rw [step] at run
  split at run
  · rename_i more
    have inside : i.val < table.val.length := (less _ _).mp more
    rw [read, HpccProof.vec_index_usize_eq table i inside, bind_ok, HpccProof.clone_packet_int, bind_ok] at run
    obtain ⟨next1, push, run⟩ := bound run
    obtain ⟨i1, add, run⟩ := bound run
    have grown := DispatchProof.Route.pushed push
    have moved := added add
    rw [suffix step next1 i1 run, grown, moved, List.append_assoc, List.drop_eq_getElem_cons inside]
    rfl
  · rename_i stop
    cases same run
    have past : table.val.length ≤ i.val := Nat.not_lt.mp fun more =>
      stop ((less _ _).mpr (show i.val < (alloc.vec.Vec.len table).val from more))
    rw [List.drop_eq_nil_of_le past, List.append_nil]
termination_by table.val.length - i.val
decreasing_by omega

/-- The copy of the table between `i` and `pos`. -/
private theorem prefixed {pos : Usize} (fits : pos.val ≤ table.val.length)
    {loop : Table → Usize → Result (Table × Usize)}
    (step : ∀ next i, loop next i = if i < pos then do
        let entry ← read table i
        let copy ← hpcc.HpccPacketInt.Insts.CoreCloneClone.clone entry
        let next1 ← alloc.vec.Vec.push next copy
        let i1 ← i + 1#usize
        loop next1 i1
      else ok (next, i)) (next : Table) (i : Usize) (le : i.val ≤ pos.val)
    (run : loop next i = ok (out, j)) :
    out.val = next.val ++ (table.val.take pos.val).drop i.val ∧ j = pos := by
  rw [step] at run
  split at run
  · rename_i more
    have more : i.val < pos.val := (less _ _).mp more
    have inside : i.val < table.val.length := by omega
    rw [read, HpccProof.vec_index_usize_eq table i inside, bind_ok, HpccProof.clone_packet_int, bind_ok] at run
    obtain ⟨next1, push, run⟩ := bound run
    obtain ⟨i1, add, run⟩ := bound run
    have grown := DispatchProof.Route.pushed push
    have moved := added add
    obtain ⟨eq, last⟩ := prefixed fits step next1 i1 (by omega) run
    refine ⟨?_, last⟩
    have cut : i.val < (table.val.take pos.val).length := by simp; omega
    rw [eq, grown, moved, List.append_assoc, List.drop_eq_getElem_cons cut, List.getElem_take]
    rfl
  · rename_i stop
    have eq : i.val = pos.val := by have := mt (less i pos).mpr stop; omega
    cases same run
    refine ⟨?_, UScalar.eq_of_val_eq eq⟩
    rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
termination_by pos.val - i.val
decreasing_by omega

/-- **An insertion** puts the record behind entries of other packets. -/
private theorem inserting {record : hpcc.HpccPacketInt} (pos : Usize) (fits : pos.val ≤ table.val.length)
    (before : ∀ r ∈ table.val.take pos.val, r.payload.val ≠ record.payload.val)
    (run : hpcc.live_int_insert_loop0 table record pos = ok (true, out)) :
    ∃ front back, table.val = front ++ back ∧ out.val = front ++ record :: back ∧
      ∀ r ∈ front, r.payload.val ≠ record.payload.val := by
  have put : ∀ {next1 next2 next3 : Table}, next1.val = table.val.take pos.val →
      alloc.vec.Vec.push next1 record = ok next2 → next3.val = next2.val ++ table.val.drop pos.val →
      ∃ front back, table.val = front ++ back ∧ next3.val = front ++ record :: back ∧
        ∀ r ∈ front, r.payload.val ≠ record.payload.val := by
    intro next1 next2 next3 head push tail
    refine ⟨_, _, (List.take_append_drop pos.val table.val).symm, ?_, before⟩
    rw [tail, DispatchProof.Route.pushed push, head, List.append_assoc]; rfl
  have none' : ∀ n, (alloc.vec.Vec.with_capacity hpcc.HpccPacketInt n).val = [] := fun _ => rfl
  rw [hpcc.live_int_insert_loop0.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : pos.val < table.val.length := (less _ _).mp more
    rw [HpccProof.vec_index_usize_eq table pos inside, bind_ok] at run
    split at run
    · cases (Prod.mk.inj (same run)).1
    · rename_i differs
      split at run
      · obtain ⟨n, _, run⟩ := bound run
        obtain ⟨⟨next1, j⟩, first, run⟩ := bound run
        obtain ⟨next2, push, run⟩ := bound run
        obtain ⟨next3, second, run⟩ := bound run
        cases same run
        obtain ⟨head, rfl⟩ := prefixed fits (loop := hpcc.live_int_insert_loop0_loop0 table pos)
          (fun n i => by rw [hpcc.live_int_insert_loop0_loop0.eq_def]) _ 0#usize (Nat.zero_le _) first
        exact put (by rw [head, none']; rfl) push (suffix (loop := hpcc.live_int_insert_loop0_loop1 table)
          (fun n i => by rw [hpcc.live_int_insert_loop0_loop1.eq_def]) _ _ second)
      · obtain ⟨pos1, add, run⟩ := bound run
        have moved := added add
        refine inserting pos1 (by omega) ?_ run
        rw [moved, List.take_succ_eq_append_getElem inside]
        intro r mem
        rcases List.mem_append.mp mem with old | new
        · exact before r old
        · rw [List.mem_singleton.mp new]
          exact fun eq => differs (UScalar.eq_of_val_eq eq)
  · obtain ⟨n, _, run⟩ := bound run
    obtain ⟨⟨next1, j⟩, first, run⟩ := bound run
    obtain ⟨next2, push, run⟩ := bound run
    obtain ⟨next3, second, run⟩ := bound run
    cases same run
    obtain ⟨head, rfl⟩ := prefixed fits (loop := hpcc.live_int_insert_loop0_loop2 table pos)
      (fun n i => by rw [hpcc.live_int_insert_loop0_loop2.eq_def]) _ 0#usize (Nat.zero_le _) first
    exact put (by rw [head, none']; rfl) push (suffix (loop := hpcc.live_int_insert_loop0_loop3 table)
      (fun n i => by rw [hpcc.live_int_insert_loop0_loop3.eq_def]) _ _ second)
termination_by table.val.length - pos.val
decreasing_by omega

/-- **What an insertion does to the lookup**: the packet has its record now,
    and every other packet has what it had. -/
theorem inserted {record : hpcc.HpccPacketInt} (run : hpcc.live_int_insert table record = ok (true, out)) :
    recordIn out.val record.payload.val = some record.hops ∧
      ∀ p, p ≠ record.payload.val → recordIn out.val p = recordIn table.val p := by
  obtain ⟨front, back, old, new, others⟩ := inserting 0#usize (Nat.zero_le _) (by simp) run
  have miss : front.find? (fun r => decide (r.payload.val = record.payload.val)) = none :=
    List.find?_eq_none.mpr fun r mem => by simpa using others r mem
  constructor
  · simp [recordIn, new, List.find?_append, miss]
  · intro p ne
    simp [recordIn, new, old, List.find?_append, Ne.symm ne]

/-- The copy of the table from `i` on, without the entry at `pos`. -/
private theorem dropped (pos : Usize) (next : Table) (i : Usize)
    (run : hpcc.live_int_remove_loop0_loop0 table pos next i = ok out) :
    out.val = next.val ++ if i.val ≤ pos.val then
      (table.val.take pos.val).drop i.val ++ table.val.drop (pos.val + 1) else table.val.drop i.val := by
  rw [hpcc.live_int_remove_loop0_loop0.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : i.val < table.val.length := (less _ _).mp more
    obtain ⟨next1, copy, run⟩ := bound run
    obtain ⟨i1, add, run⟩ := bound run
    have moved := added add
    have rest := dropped pos next1 i1 run
    by_cases here : i = pos
    · subst here
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at copy
      cases same copy
      rw [rest, moved, ite_eq_right (by omega), ite_eq_left (Nat.le_refl _),
        List.drop_eq_nil_of_le (show (table.val.take i.val).length ≤ i.val by simp), List.nil_append]
    · have apart : i.val ≠ pos.val := fun eq => here (UScalar.eq_of_val_eq eq)
      rw [ite_eq_left (by simpa using here), HpccProof.vec_index_usize_eq table i inside, bind_ok,
        HpccProof.clone_packet_int, bind_ok] at copy
      rw [rest, DispatchProof.Route.pushed copy, moved, List.append_assoc]
      congr 1
      by_cases le : i.val ≤ pos.val
      · have cut : i.val < (table.val.take pos.val).length := by simp; omega
        rw [ite_eq_left (by omega), ite_eq_left le, List.drop_eq_getElem_cons cut, List.getElem_take]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right le, List.drop_eq_getElem_cons inside]
        rfl
  · rename_i stop
    cases same run
    have past : table.val.length ≤ i.val := Nat.not_lt.mp fun more =>
      stop ((less _ _).mpr (show i.val < (alloc.vec.Vec.len table).val from more))
    split
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]; simp
    · rw [List.drop_eq_nil_of_le past, List.append_nil]
termination_by table.val.length - i.val
decreasing_by omega

/-- **What a removal finds**: the packet's record. Every other packet keeps its own. -/
theorem removed {payload : event.PayloadId} {record : hpcc.HpccPacketInt}
    (run : hpcc.live_int_remove table payload = ok (some record, out)) :
    record.payload = payload ∧ recordIn table.val payload.val = some record.hops ∧
      ∀ p, p ≠ payload.val → recordIn out.val p = recordIn table.val p := by
  suffices scan : ∀ (pos : Usize), pos.val ≤ table.val.length →
      (∀ r ∈ table.val.take pos.val, r.payload.val ≠ payload.val) →
      hpcc.live_int_remove_loop0 table payload pos = ok (some record, out) →
      ∃ front back, table.val = front ++ record :: back ∧ out.val = front ++ back ∧
        record.payload = payload ∧ ∀ r ∈ front, r.payload.val ≠ payload.val by
    obtain ⟨front, back, old, new, named, others⟩ := scan 0#usize (Nat.zero_le _) (by simp) run
    have miss : front.find? (fun r => decide (r.payload.val = payload.val)) = none :=
      List.find?_eq_none.mpr fun r mem => by simpa using others r mem
    refine ⟨named, ?_, fun p ne => ?_⟩
    · simp [recordIn, old, List.find?_append, miss, named]
    · simp [recordIn, new, old, List.find?_append, named, Ne.symm ne]
  intro pos fits before run
  induction left : table.val.length - pos.val generalizing pos with
  | zero =>
    rw [hpcc.live_int_remove_loop0.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (fun more => by have : pos.val < table.val.length := (less _ _).mp more; omega)] at run
    cases (Prod.mk.inj (same run)).1
  | succ n ih =>
    have inside : pos.val < table.val.length := by omega
    rw [hpcc.live_int_remove_loop0.eq_def] at run
    dsimp only at run
    rw [ite_eq_left ((less _ _).mpr inside), HpccProof.vec_index_usize_eq table pos inside, bind_ok] at run
    split at run
    · rename_i hit
      rw [HpccProof.clone_packet_int, bind_ok] at run
      obtain ⟨n', _, run⟩ := bound run
      obtain ⟨next, copy, run⟩ := bound run
      obtain ⟨one, two⟩ := Prod.mk.inj (same run)
      subst two
      have kept := dropped pos _ _ copy
      refine ⟨_, table.val.drop (pos.val + 1), ?_, ?_, ?_, before⟩
      · rw [← Option.some.inj one, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
      · rw [kept, ite_eq_left (show (0#usize).val ≤ pos.val from Nat.zero_le _)]; rfl
      · rw [← Option.some.inj one]; exact hit
    · rename_i differs
      split at run
      · cases (Prod.mk.inj (same run)).1
      · obtain ⟨pos1, add, run⟩ := bound run
        have moved := added add
        refine ih pos1 (by omega) ?_ run (by omega)
        rw [moved, List.take_succ_eq_append_getElem inside]
        intro r mem
        rcases List.mem_append.mp mem with old | new
        · exact before r old
        · rw [List.mem_singleton.mp new]
          exact fun eq => differs (UScalar.eq_of_val_eq eq)

end Loops

/-! ## One borrow -/

/-- The table that a host lends, and what writing it back leaves. -/
theorem host_table {s : image.HostState} {state : hpcc.HostHpccState}
    {back : Option hpcc.HostHpccState → image.HostState}
    (run : image.HostState.hpcc_state_mut s = ok (some state, back)) :
    recordsOf s.pfc = state.live_int.val ∧ ∀ v, ∃ port,
      back (some { state with live_int := v }) = { s with pfc := port } ∧
        recordsOf port = v.val ∧ unrecorded port = unrecorded s.pfc := by
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 pfc f7 f8 f9 f10 f11 =>
  rcases pfc with _ | ⟨a, b, _ | (_ | _ | _)⟩
  all_goals simp only [image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (cases same run; exact ⟨rfl, fun v => ⟨_, rfl, rfl, rfl⟩⟩)

/-- The table that a switch queue lends, and what writing it back leaves. -/
theorem queue_table {q : image.SwitchQueueState} {state : hpcc.SwitchIntState}
    {back : Option hpcc.SwitchIntState → image.SwitchQueueState}
    (run : image.SwitchQueueState.int_state_mut q = ok (some state, back)) :
    SwitchArm.recordsOf q.pfc = state.live_int.val ∧ ∀ v, ∃ control,
      back (some { state with live_int := v }) = { q with pfc := control } ∧
        SwitchArm.recordsOf control = v.val ∧ SwitchArm.unrecorded control = SwitchArm.unrecorded q.pfc ∧
        SwitchArm.optionsOf control = SwitchArm.optionsOf q.pfc ∧ high control = high q.pfc := by
  cases q with
  | mk egress scheduler capacity mark control waiting serving wake =>
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩)
  all_goals simp only [image.SwitchQueueState.int_state_mut] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (cases same run; exact ⟨rfl, fun v => ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩)

/-! ## Rows -/

/-- Packet `p` does not wait at this LP. -/
def Absent (sentBits : SentBits) (x : Rust) (n : NodeDescriptor) (p : Nat) : Prop :=
  ∀ r, ((hostStorage sentBits).rows x n.kind)[n.stateSlot]? = some r → p ∉ r.queue

theorem Absent.same {x y : Rust} {n : NodeDescriptor} {p : Nat} (absent : Absent sentBits x n p)
    (rows : hosts sentBits y = hosts sentBits x)
    (switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch) :
    Absent sentBits y n p := by
  obtain ⟨id, k, slot⟩ := n
  cases k with
  | host => exact fun r found => absent r ((congrArg (·[slot]?) rows).symm.trans found)
  | switch => exact fun r found => absent r ((congrArg (·[slot]?) switches).symm.trans found)

/-- A call that writes one host, whose queue lacks the packet too. -/
theorem Absent.set {x y : Rust} {n : NodeDescriptor} {p i : Nat} {N : Row Kept} (absent : Absent sentBits x n p)
    (rows : hosts sentBits y = (hosts sentBits x).set i N)
    (switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch) (gone : p ∉ N.queue) :
    Absent sentBits y n p := by
  obtain ⟨id, k, slot⟩ := n
  cases k with
  | switch => exact fun r found => absent r ((congrArg (·[slot]?) switches).symm.trans found)
  | host =>
    intro r found
    have found : (hosts sentBits y)[slot]? = some r := found
    rw [rows, List.getElem?_set] at found
    split at found
    · split at found
      · obtain rfl := Option.some.inj found
        exact gone
      · cases found
    · exact absent r found

/-- A host row does not see the record of a packet that is not queued there. -/
theorem row_repacked {indices : List stage_index.HostStageSlot} {ledger : Ledger}
    {net : image.SimulationImage} {slot p : Nat} {s : image.HostState} {port : Option image.HostPfcState}
    (absent : p ∉ s.queue.contents.map (·.val)) (same : unrecorded port = unrecorded s.pfc)
    (others : ∀ q, q ≠ p → recordIn (recordsOf port) q = recordIn (recordsOf s.pfc) q) :
    row sentBits indices ledger net slot { s with pfc := port } = row sentBits indices ledger net slot s := by
  have records := shown_congr (queue := s.queue.contents.map (·.val)) (before := recordsOf s.pfc)
    (after := recordsOf port) fun q mem => others q fun eq => absent (eq ▸ mem)
  simp only [row, erase, same, records]

/-- **What a delivery leaves.** Only the record tables change, no row changes,
    and LP `n` holds the record now. -/
structure Delivered (sentBits : SentBits) (x y : Rust) (n : NodeDescriptor) (p : Nat) (hops : Hops) : Prop where
  fields : ∃ hs ss, y = { x with hosts := hs, switch_states := ss } ∧ tabled hs = tabled x.hosts
  rows : hosts sentBits y = hosts sentBits x
  switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch
  single : Routing.Inventory y.image y.switch_states.val
  held : held y n p = { HostArm.held x n p with hops := some hops }
  others : ∀ m q, HostArm.held y m q = HostArm.held x m q ∨ q = p ∧ m.kind = n.kind ∧ m.stateSlot = n.stateSlot

/-- Replacing an entry that maps to the same row changes no row. -/
theorem set_same {α β : Type} {f : Nat → α → β} {l : List α} {i : Nat} {a b : α}
    (at' : l[i]? = some a) (same : f i b = f i a) : (l.set i b).mapIdx f = l.mapIdx f := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_mapIdx, List.getElem?_set]
  by_cases here : i = j
  · subst here
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at'
    simp [fits, same, eq]
  · simp [here]

/-- **`install_hpcc_int_at` changes no row**, if the packet does not wait at the target. -/
theorem installed {x y : Rust} {n : image.NodeDescriptor} {packet : image.PacketDescriptor}
    {record : hpcc.HpccPacketInt} (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val) (ordinary : Routing.adaptive x.image = false)
    (absent : Absent sentBits x (descriptor n) record.payload.val)
    (run : scalar.TransitionState.install_hpcc_int_at x n packet record = ok (.Ok (), y)) :
    Delivered sentBits x y (descriptor n) record.payload.val record.hops := by
  unfold scalar.TransitionState.install_hpcc_int_at at run
  obtain ⟨r, place, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
  cases same place
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  have slotted : (UScalar.cast .Usize n.state_slot).val = n.state_slot.val := by simp
  obtain ⟨id, kind', slot⟩ := n
  cases kind' with
  | Host =>
    dsimp only at run
    obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; simp at run
    | some pair =>
    obtain ⟨s, i⟩ := pair
    have E := entered enter
    obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
    cases o with
    | none => simp at run
    | some state =>
    obtain ⟨old, wrote⟩ := host_table lend
    obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    cases same run
    obtain ⟨port, eq, now, calm⟩ := wrote v
    obtain ⟨mine, others⟩ := inserted insert
    have here := E.state
    rw [slotted] at here
    have away : record.payload.val ∉ s.queue.contents.map (·.val) := by
      have at_s := row_at (sentBits := sentBits) E.state
      rw [slotted] at at_s
      exact absent _ at_s
    have written := E.stored (put (some { state with live_int := v })) i
    have kept : HostArm.indices (back (some (put (some { state with live_int := v }), i))) =
        HostArm.indices x.hosts := by
      rw [E.indexed]
      obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp E.index
      rw [← at']; exact List.set_getElem_self fits
    rw [slotted, eq] at written
    refine { fields := ⟨_, _, rfl, E.formed _ _⟩, rows := ?_, switches := rfl, single := single, held := ?_, others := ?_ }
    · simp only [HostArm.hosts]
      rw [eq] at kept ⊢
      rw [written, kept]
      exact set_same here (row_repacked away calm fun q ne => by rw [now, old]; exact others q ne)
    · simp only [held, descriptor, eq, written, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
        here, Option.bind_some, now]
      exact SideRecords.ext mine rfl rfl
    · refine fun m q => or_iff_not_imp_right.mpr fun away => ?_
      rw [eq]
      refine held_host here written rfl (fun kind at' => ?_) (fun _ _ => rfl)
      change recordIn (recordsOf port) q = _
      rw [now, old]; exact others q fun same => away ⟨same, kind, at'⟩
  | Switch =>
    dsimp only at run
    obtain ⟨r, route, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok link =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    dsimp only at run
    obtain ⟨⟨s, back⟩, enter, run⟩ := bound run
    obtain ⟨here, wrote⟩ := taken enter
    rw [slotted] at here
    obtain ⟨queue_slot, _, run⟩ := bound run
    split at run
    · simp at run
    obtain ⟨⟨q, putQ⟩, enterQ, run⟩ := bound run
    obtain ⟨hereQ, wroteQ⟩ := taken enterQ
    obtain ⟨zero, lone⟩ := lone ((Routing.Inventory.one ordinary).mp single s (List.mem_of_getElem? here)) hereQ
    obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
    cases o with
    | none => simp at run
    | some state =>
    obtain ⟨old, wroteT⟩ := queue_table lend
    obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    cases same run
    obtain ⟨control, eq, now, calm, options, highEq⟩ := wroteT v
    obtain ⟨mine, others⟩ := inserted insert
    have after : (putQ (put (some { state with live_int := v }))).val = [{ q with pfc := control }] := by
      rw [wroteQ, lone, zero, eq]; rfl
    have away : record.payload.val ∉ (waitingPackets q).map (·.val) := by
      have := absent _ (SwitchArm.row_at (hosts := HostArm.hosts sentBits) (slot := slot) (by simpa using here))
      simpa [SwitchArm.row, lone, Row.queue, PortRow.waiting, portRow] using this
    have queue : waitingPackets { q with pfc := control } = waitingPackets q := by
      simp only [waitingPackets, highEq]
    have records := shown_congr (queue := (waitingPackets q).map (·.val))
      (before := SwitchArm.recordsOf q.pfc) (after := SwitchArm.recordsOf control)
      fun p mem => by rw [now, old]; exact others p fun eq => away (eq ▸ mem)
    refine { fields := ⟨_, _, rfl, rfl⟩, rows := rfl, switches := ?_, single := ?_, held := ?_, others := ?_ }
    · change List.mapIdx (SwitchArm.row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image) _ = _
      rw [wrote, slotted]
      refine set_same here ?_
      simp only [SwitchArm.row, after, lone, List.head?_cons, Option.map_some, Option.bind_some,
        Option.getD_some, List.map_cons, List.map_nil, SwitchArm.erase, calm, queue, records, options,
        portRow, List.tail_cons, List.mapIdx_nil]
    · apply (Routing.Inventory.one (by exact ordinary)).mpr
      intro t mem
      rw [wrote] at mem
      rcases List.mem_or_eq_of_mem_set mem with old' | rfl
      · exact (Routing.Inventory.one ordinary).mp single t old'
      · simp [after]
    · simp only [held, descriptor, wrote, slotted, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,
        here, Option.bind_some, after, lone, List.head?_cons, now, options]
      exact SideRecords.ext mine rfl rfl
    · refine fun m q => or_iff_not_imp_right.mpr fun away => ?_
      refine held_switch here ((wrote _).trans (by rw [slotted])) rfl (fun kind at' => ?_) (fun _ _ => ?_)
      · simp only [after, lone, List.head?_cons, Option.bind_some, now, old]
        exact others q fun same => away ⟨same, kind, at'⟩
      · simp only [after, lone, List.head?_cons, Option.bind_some, options]

/-- **`deliver_hpcc_int` reaches a declared LP with the target's id.** -/
theorem delivered {x y : Rust} {target : event.NodeId} {packet : image.PacketDescriptor}
    {record : hpcc.HpccPacketInt} {rest : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val) (ordinary : Routing.adaptive x.image = false)
    (absent : ∀ n ∈ x.image.nodes.val, n.id = target → Absent sentBits x (descriptor n) record.payload.val)
    (run : scalar.TransitionState.deliver_hpcc_int x target packet record none = ok (.Ok (), y, rest)) :
    ∃ n ∈ x.image.nodes.val, n.id = target ∧
      Delivered sentBits x y (descriptor n) record.payload.val record.hops := by
  unfold scalar.TransitionState.deliver_hpcc_int at run
  dsimp only at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok n =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, z⟩, install, run⟩ := bound run
  cases same run
  obtain ⟨mem, named⟩ := node_lookup (nodes := alloc.vec.Vec.deref x.image.nodes) look
  have mem : n ∈ x.image.nodes.val := by simpa [alloc.vec.Vec.deref, Slice.from_val] using mem
  exact ⟨n, mem, named, installed whole single ordinary (absent n mem named) install⟩

end DispatchProof.HostArm
