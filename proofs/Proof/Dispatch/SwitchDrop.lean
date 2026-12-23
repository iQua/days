import Proof.Dispatch.SwitchAdmit
import Proof.Dispatch.SourceStore
import Proof.Dispatch.SwitchTelemetry

/-! # A dropped packet takes its telemetry with it

An HPCC packet arrives after its record: the LP before this one has put the record in the
telemetry of the port. If the port drops the packet, the record goes too. A row shows only
the records of packets that wait, so the row does not change. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady

/-- The removal of a record that was there. -/
theorem int_removed {int int' : hpcc.SwitchIntState} {packet : image.PacketDescriptor} {e : scalar.ExecutionError}
    (run : (do
      let (o, v) ← hpcc.live_int_remove int.live_int packet.id
      if core.option.Option.is_none o then ok (core.result.Result.Err e, { int with live_int := v })
      else ok (core.result.Result.Ok (), { int with live_int := v })) = ok (.Ok (), int')) :
    ∃ table, int' = { int with live_int := table } ∧
      ∀ p, p ≠ packet.id.val → recordIn table.val p = recordIn int.live_int.val p := by
  obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
  cases o with
  | none => cases same run
  | some r => cases same run; exact ⟨table, rfl, (HostArm.removed remove).2.2⟩

/-- **A drop changes the records only, and only the packet's own.** -/
theorem int_dropped {int int' : hpcc.SwitchIntState} {packet : image.PacketDescriptor} {first : Bool}
    (run : scalar.hpcc.switch_int_drop int packet first = ok (.Ok (), int')) :
    ∃ table, int' = { int with live_int := table } ∧
      ∀ p, p ≠ packet.id.val → recordIn table.val p = recordIn int.live_int.val p := by
  unfold scalar.hpcc.switch_int_drop at run
  split at run
  case h_21 =>
    split at run
    · cases same run; exact ⟨_, rfl, fun _ _ => rfl⟩
    · exact int_removed run
  all_goals first
    | (cases same run; exact ⟨_, rfl, fun _ _ => rfl⟩)
    | exact int_removed run

/-- With spraying, a packet that left the table loses its path choice, and no other does. -/
theorem retired_paths {SPRAY : Bool} {x y : Rust} {payload : event.PayloadId}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.mark_terminal_mode SPRAY x payload = ok (.Ok (), y)) :
    ∃ ps sp, y = { x with packets := ps, spray := sp } ∧ StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) payload.val false = .ok (packets y) ∧ KeepsPaths x y := by
  have split : ∃ w, scalar.TransitionState.mark_terminal_mode false x payload = ok (.Ok (), w) ∧
      (StoreProof.StoreInv StoreProof.payloadOf w.packets → KeepsPaths w y) ∧ ∃ choices, y = { w with spray := choices } := by
    unfold scalar.TransitionState.mark_terminal_mode at run ⊢
    obtain ⟨⟨r, w⟩, mark, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine ⟨w, by simp [mark, uncurry, core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    cases SPRAY with
    | false => cases same run; exact ⟨fun _ => .of rfl rfl, _, rfl⟩
    | true =>
    simp only [ite_true] at run
    obtain ⟨o, look, run⟩ := bound (m := packet_store.PacketStore.get _ _ _ _) run
    cases gone : core.option.Option.is_none o with
    | false => simp only [gone] at run; cases same run; exact ⟨fun _ => .of rfl rfl, _, rfl⟩
    | true =>
    simp only [gone, ite_true] at run
    obtain ⟨v, drop, run⟩ := bound run
    cases same run
    exact dropped look gone drop
  obtain ⟨w, mark, keeps, choices, rfl⟩ := split
  obtain ⟨⟨ps, rfl⟩, inv', step⟩ := _root_.DispatchProof.SourceTick.retired (by exact inv) mark
  exact ⟨ps, choices, rfl, inv', step, (keeps inv').around rfl rfl rfl rfl rfl⟩

/-- **What `drop_arrival` does**: the packet ends, and the records of the other packets stay. The statement says nothing about its own record. -/
theorem drop_emptied {HPCC SPRAY : Bool} {x y : Rust} {slot zero : Usize} {packet : image.PacketDescriptor}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q]) (first : zero.val = 0)
    (run : scalar.switch.TransitionState.drop_arrival HPCC SPRAY x slot zero packet = ok (.Ok (), y)) :
    ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
      queues.val = [{ q with pfc := control }] ∧ unrecorded control = unrecorded q.pfc ∧
      (∀ p, p ≠ packet.id.val → recordIn (recordsOf control) p = recordIn (recordsOf q.pfc) p) ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y := by
  -- Nothing to remove.
  have plain (run : scalar.TransitionState.mark_terminal_mode SPRAY x packet.id = ok (.Ok (), y)) :
      ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
        states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
        queues.val = [{ q with pfc := control }] ∧ unrecorded control = unrecorded q.pfc ∧
        (∀ p, p ≠ packet.id.val → recordIn (recordsOf control) p = recordIn (recordsOf q.pfc) p) ∧
        StoreProof.StoreInv StoreProof.payloadOf ps ∧
        StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y := by
    obtain ⟨ps, sp, rfl, inv', step, keeps⟩ := retired_paths inv run
    obtain ⟨fits, here⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨q.pfc, x.switch_states, s.queues, ps, sp, rfl, by rw [← here]; exact (List.set_getElem_self fits).symm, lone, rfl,
      fun _ _ => rfl, inv', step, keeps⟩
  unfold scalar.switch.TransitionState.drop_arrival at run
  cases HPCC with
  | false => exact plain (by simpa only [Bool.false_eq_true, ite_false] using run)
  | true =>
  rw [ite_eq_left rfl] at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readS))
  obtain rfl : q = q0 := by have := looked readQ; rw [lone, first] at this; simpa using this
  rw [int_read, bind_ok] at run
  cases is : intOf q.pfc with
  | none => rw [is] at run; exact plain run
  | some int =>
  rw [is] at run
  simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at run
  obtain ⟨⟨r, z⟩, drop, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  -- The port gives the record away.
  obtain ⟨control, states, queues, rfl, wrote, one, same', others⟩ : ∃ control states queues,
      z = { x with switch_states := states } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
      queues.val = [{ q with pfc := control }] ∧ unrecorded control = unrecorded q.pfc ∧
      ∀ p, p ≠ packet.id.val → recordIn (recordsOf control) p = recordIn (recordsOf q.pfc) p := by
    unfold scalar.switch.TransitionState.switch_hpcc_drop at drop
    obtain ⟨_, _, drop⟩ := bound drop
    obtain ⟨_, _, drop⟩ := bound drop
    obtain ⟨⟨kind, data⟩, _, drop⟩ := bound drop
    dsimp only at drop
    cases data
    case' true =>
      simp only [uncurry, ite_true] at drop
      obtain ⟨r, _, drop⟩ := bound drop
      replace drop := passed drop
      rcases drop with ⟨f, rfl, drop⟩ | ⟨_, rfl, drop⟩
      swap
      · failed drop
      dsimp only at drop
      obtain ⟨head, _, drop⟩ := bound drop
    case' false => simp only [uncurry, Bool.false_eq_true, ite_false] at drop
    all_goals
      obtain ⟨⟨s0, putState⟩, readS, drop⟩ := bound drop
      obtain ⟨⟨q0, putQueue⟩, readQ, drop⟩ := bound drop
      obtain ⟨atS, writeS⟩ := taken readS
      obtain ⟨atQ, writeQ⟩ := taken readQ
      obtain rfl : s = s0 := Option.some.inj (read.symm.trans atS)
      obtain rfl : q = q0 := by rw [lone, first] at atQ; simpa using atQ
      obtain ⟨⟨found, back⟩, lend, drop⟩ := bound drop
      obtain ⟨rfl, wrote⟩ := int_lent lend
      rw [is] at drop
      obtain ⟨⟨r, int'⟩, gone, drop⟩ := bound drop
      replace drop := passed drop
      rcases drop with ⟨_, rfl, drop⟩ | ⟨_, rfl, drop⟩
      swap
      · failed drop
      cases same drop
      obtain ⟨table, rfl, others⟩ := int_dropped gone
      refine ⟨withInt q.pfc { int with live_int := table }, _, _, rfl, writeS _, by rw [writeQ, lone, first, wrote]; rfl, ?_, ?_⟩
      · rcases h : q.pfc with _ | (_ | _ | _ | _ | _) <;> rw [h] at is <;> cases is <;> rfl
      · intro p ne
        rw [recordsOf_int is, recordsOf_withInt is]
        exact others p ne
  obtain ⟨ps, sp, rfl, inv', step, keeps⟩ := retired_paths (by exact inv) run
  exact ⟨control, states, queues, ps, sp, rfl, wrote, one, same', others, inv', step, keeps.around rfl rfl rfl rfl rfl⟩

/-- The paths after a drop, seen from the state before the call. `z` is the state when the
    packet is dropped. -/
theorem drop_paths {x z w y : Rust} (keeps : KeepsPaths z w) (net : z.image = x.image) (spray : z.spray = x.spray)
    (net' : y.image = w.image) (spray' : y.spray = w.spray) (table' : y.packets = w.packets)
    (table : packets z = packets x) : KeepsPaths x y := by
  refine keeps.around net spray net' spray' table' fun p _ was none => was ?_
  rw [← StoreProof.storeView_eq] at none ⊢
  have same := congrFun table p
  change (StoreProof.storeView z.packets p).map _ = (StoreProof.storeView x.packets p).map _ at same
  rw [none] at same
  exact Option.map_eq_none_iff.mp same.symm

/-! ## The records of a row -/

/-- The records that a port shows after packet `p` joined its queue. -/
theorem shown_joins {queue : List Nat} {table : List hpcc.HpccPacketInt} {p i : Nat} (within : i ≤ queue.length) :
    shown (queue.insertIdx i p) table = brought (shown queue table) p (recordIn table p) := by
  funext k
  unfold shown brought
  by_cases here : k = p
  · subst here; simp [List.mem_insertIdx within]
  · simp [here, List.mem_insertIdx within]

/-- What this LP holds for a packet is in the telemetry of its port. -/
theorem held_here {x : Rust} {slot id p : Nat} {s : image.SwitchState} {q : image.SwitchQueueState}
    (read : x.switch_states.val[slot]? = some s) (lone : s.queues.val = [q]) :
    HostArm.held x ⟨id, .switch, slot⟩ p = recordIn (recordsOf q.pfc) p := by
  simp [HostArm.held, read, lone]

variable {sentBits : SentBits} {bytes bytes' : Slice (alloc.vec.Vec U64)} {orders orders' : Option scalar.PfcClassOrders}
  {net : image.SimulationImage} {slot : Nat} {s t : image.SwitchState} {q q' : image.SwitchQueueState}
  {control : Option image.SwitchLinkControl}

/-- **The row after an arrival**: the queue `q'` with the link control `control`. -/
theorem row_after (lone : s.queues.val = [q]) (lone' : t.queues.val = [{ q' with pfc := control }])
    (same : unrecorded control = unrecorded q'.pfc) (busy : q'.in_service = q.in_service)
    (physical : t.physical_switch = s.physical_switch) (departed : t.departed_packets = s.departed_packets) :
    row sentBits bytes' orders' net slot t = { row sentBits bytes orders net slot s with
      queue := q'.queue.contents.map (·.val), wake := q'.tx_ready_pending, cursor := t.next_origin_seq.val
      rest := { (row sentBits bytes orders net slot s).rest with
        queues := [erase q'], arrived := t.arrived_packets, dropped := t.dropped_packets, bytes := bytes'.val[slot]?
        order := orderAt orders' slot
        records := shown (q'.queue.contents.map (·.val)) (recordsOf control) } } := by
  simp [row, lone, lone', busy, physical, departed, erase, same]

/-- The records after packet `p` joined. -/
theorem records_join {x : Rust} {id p i : Nat} {r : Option Hops} (read : x.switch_states.val[slot]? = some s)
    (lone : s.queues.val = [q]) (found : HostArm.held x ⟨id, .switch, slot⟩ p = r)
    (within : i ≤ (q.queue.contents.map (·.val)).length) (same : recordsOf control = recordsOf q.pfc) :
    shown ((q.queue.contents.map (·.val)).insertIdx i p) (recordsOf control) =
      brought (row sentBits bytes orders net slot s).rest.records p r := by
  rw [shown_joins within, same, ← held_here read lone, found]
  simp [row, lone]

/-- The records after packet `p` was dropped. -/
theorem records_drop {p : Nat} (lone : s.queues.val = [q]) (absent : p ∉ q.queue.contents.map (·.val))
    (others : ∀ k, k ≠ p → recordIn (recordsOf control) k = recordIn (recordsOf q.pfc) k) :
    shown (q.queue.contents.map (·.val)) (recordsOf control) = (row sentBits bytes orders net slot s).rest.records := by
  rw [HostArm.shown_congr (before := recordsOf q.pfc) fun k mem => others k fun eq => absent (eq ▸ mem)]
  simp [row, lone]

/-- A drop changes one record at most, the packet's own at this LP. -/
theorem held_drop {x y : Rust} {p : Nat} {node : NodeDescriptor} (kind : node.kind = .switch) (at' : node.stateSlot = slot)
    (read : x.switch_states.val[slot]? = some s) (lone : s.queues.val = [q])
    (states : y.switch_states.val = x.switch_states.val.set slot t) (hosts : y.hosts = x.hosts)
    (lone' : t.queues.val = [{ q' with pfc := control }])
    (others : ∀ k, k ≠ p → recordIn (recordsOf control) k = recordIn (recordsOf q.pfc) k) (n : NodeDescriptor) (k : Nat) :
    HostArm.held y n k = HostArm.held x n k ∨ HostArm.At n node.kind node.stateSlot ∧ k = p := by
  refine or_iff_not_imp_right.mpr fun away => HostArm.held_switch read states hosts fun is there => ?_
  simp only [lone, lone', List.head?_cons, Option.bind_some]
  exact others k fun eq => away ⟨⟨is.trans kind.symm, there.trans at'.symm⟩, eq⟩

end DispatchProof.SwitchArrive
