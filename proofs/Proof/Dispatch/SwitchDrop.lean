import Proof.Dispatch.SwitchAdmit
import Proof.Dispatch.SourceStore
import Proof.Dispatch.SwitchTelemetry
import Proof.Dispatch.SackTable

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
  split at run <;> try split at run
  all_goals first
    | (cases same run; exact ⟨_, rfl, fun _ _ => rfl⟩)
    | exact int_removed run

/-- The packets that stay in the table keep their saved sizes. -/
theorem retired_lengths {SPRAY : Bool} {x y : Rust} {payload : event.PayloadId}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.mark_terminal_mode SPRAY x payload = ok (.Ok (), y)) :
    ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p := by
  have rest : ∀ {w : Rust}, scalar.residency.terminal StoreProof.shippedStore x.packets payload = ok (.Ok (), w.packets) →
      ∀ p, packets w p ≠ none → saved w.packets p = saved x.packets p := fun mark p stays =>
    terminal_saved inv mark p fun gone => stays (by simp only [packets, StoreProof.specOf, gone, Option.map_none])
  unfold scalar.TransitionState.mark_terminal_mode at run
  obtain ⟨⟨r, w⟩, mark, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  have first : ∀ p, packets w p ≠ none → saved w.packets p = saved x.packets p := by
    unfold scalar.TransitionState.mark_terminal at mark
    obtain ⟨⟨r, ps⟩, end', mark⟩ := bound mark
    cases same mark
    exact rest (w := { x with packets := ps }) end'
  cases SPRAY with
  | false => cases same run; exact first
  | true =>
    simp only [ite_true] at run
    obtain ⟨o, look, run⟩ := bound (m := packet_store.PacketStore.get _ _ _ _) run
    cases gone : core.option.Option.is_none o with
    | false => simp only [gone] at run; cases same run; exact first
    | true =>
    simp only [gone, ite_true] at run
    obtain ⟨v, drop, run⟩ := bound run
    obtain ⟨_, _, rfl⟩ := dropped look gone drop
    cases same run
    exact first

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
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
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

/-- The HPCC record and the SACK blocks that a port holds for packet `p`. -/
def sides (control : Option image.SwitchLinkControl) (p : Nat) : SideRecords :=
  .port (recordIn (recordsOf control) p) (replyIn (optionsOf control) p)

/-- `drop_arrival` after it removed the SACK blocks of an acknowledgment. -/
def dropRest (HPCC SPRAY : Bool) (x : Rust) (slot zero : Usize) (packet : image.PacketDescriptor) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust) := do
  if HPCC then
    let ss ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwitchState) x.switch_states slot
    let sqs ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) ss.queues zero
    let o ← image.SwitchQueueState.int_state sqs
    if core.option.Option.is_some o then
      let (r, z) ← scalar.switch.TransitionState.switch_hpcc_drop x slot zero packet
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => scalar.TransitionState.mark_terminal_mode SPRAY z packet.id
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (r1, z)
    else scalar.TransitionState.mark_terminal_mode SPRAY x packet.id
  else scalar.TransitionState.mark_terminal_mode SPRAY x packet.id

/-- The packet ends, and its HPCC record goes. -/
theorem rest_emptied {HPCC SPRAY : Bool} {x y : Rust} {slot zero : Usize} {packet : image.PacketDescriptor}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q]) (first : zero.val = 0)
    (run : dropRest HPCC SPRAY x slot zero packet = ok (.Ok (), y)) :
    ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
      queues.val = [{ q with pfc := control }] ∧ unrecorded control = unrecorded q.pfc ∧
      (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y ∧
      (∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p) := by
  -- Nothing to remove.
  have plain (run : scalar.TransitionState.mark_terminal_mode SPRAY x packet.id = ok (.Ok (), y)) :
      ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
        states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
        queues.val = [{ q with pfc := control }] ∧ unrecorded control = unrecorded q.pfc ∧
        (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) ∧
        StoreProof.StoreInv StoreProof.payloadOf ps ∧
        StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y ∧
      (∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p) := by
    have lengths := retired_lengths inv run
    obtain ⟨ps, sp, rfl, inv', step, keeps⟩ := retired_paths inv run
    obtain ⟨fits, here⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨q.pfc, x.switch_states, s.queues, ps, sp, rfl, by rw [← here]; exact (List.set_getElem_self fits).symm, lone, rfl,
      fun _ _ => rfl, inv', step, keeps, lengths⟩
  unfold dropRest at run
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
      ∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p := by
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
      · rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> rw [h] at is <;> cases is <;> rfl
      · intro p ne
        unfold sides
        rw [recordsOf_int is, recordsOf_withInt is, optionsOf_withInt, others p ne]
  have lengths := retired_lengths (by exact inv) run
  obtain ⟨ps, sp, rfl, inv', step, keeps⟩ := retired_paths (by exact inv) run
  exact ⟨control, states, queues, ps, sp, rfl, wrote, one, same', others, inv', step, keeps.around rfl rfl rfl rfl rfl, lengths⟩

theorem drop_tail {HPCC SPRAY : Bool} {x y : Rust} {slot zero : Usize} {packet : image.PacketDescriptor}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[slot.val]? = some s) (head : s.queues.val[0]? = some q)
    (single : HPCC = true → s.queues.val.length = 1 ∧ zero.val = 0)
    (run : dropRest HPCC SPRAY x slot zero packet = ok (.Ok (), y)) :
    ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
      queues.val = s.queues.val.set 0 { q with pfc := control } ∧ unrecorded control = unrecorded q.pfc ∧
      (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y ∧
      (∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p) := by
  cases HPCC with
  | true =>
    obtain ⟨one, first⟩ := single rfl
    have lone := (SwitchArm.lone one head).2
    obtain ⟨c, states, queues, ps, sp, frame, wrote, saved', h⟩ := rest_emptied inv read lone first run
    exact ⟨c, states, queues, ps, sp, frame, wrote, by rw [saved', lone]; rfl, h⟩
  | false =>
    have mark : scalar.TransitionState.mark_terminal_mode SPRAY x packet.id = ok (.Ok (), y) := run
    have lengths := retired_lengths inv mark
    obtain ⟨ps, sp, rfl, inv', step, keeps⟩ := retired_paths inv mark
    obtain ⟨fits, here⟩ := List.getElem?_eq_some_iff.mp read
    obtain ⟨len, eq⟩ := List.getElem?_eq_some_iff.mp head
    exact ⟨q.pfc, x.switch_states, s.queues, ps, sp, rfl, by rw [← here]; exact (List.set_getElem_self fits).symm,
      by rw [← eq]; exact (List.set_getElem_self len).symm, rfl, fun _ _ => rfl, inv', step, keeps, lengths⟩

/-- **What `drop_arrival` does**: the packet ends, and the records of the other packets stay. The statement says nothing about its own record. -/
theorem drop_head {HPCC SPRAY PORTS : Bool} {x y : Rust} {slot zero : Usize} {packet : image.PacketDescriptor}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[slot.val]? = some s) (head : s.queues.val[0]? = some q)
    (single : HPCC = true → s.queues.val.length = 1 ∧ zero.val = 0)
    (run : scalar.switch.TransitionState.drop_arrival HPCC SPRAY PORTS x slot zero packet = ok (.Ok (), y)) :
    ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
      queues.val = s.queues.val.set 0 { q with pfc := control } ∧ unrecorded control = unrecorded q.pfc ∧
      (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y ∧
      (∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p) := by
  unfold scalar.switch.TransitionState.drop_arrival at run
  cases PORTS with
  | false => exact drop_tail inv read head single run
  | true =>
  rw [ite_eq_left rfl] at run
  obtain ⟨acks, _, run⟩ := bound run
  cases acks with
  | false => exact drop_tail inv read head single run
  | true =>
  simp only [ite_true] at run
  obtain ⟨⟨s0, putState⟩, readS, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQ, run⟩ := bound run
  obtain ⟨atS, writeS⟩ := taken readS
  obtain ⟨atQ, writeQ⟩ := taken readQ
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atS)
  obtain rfl : q = q0 := Option.some.inj (head.symm.trans atQ)
  have inside := (List.getElem?_eq_some_iff.mp read).1
  -- The rest runs on a port whose control is `control`.
  have next : ∀ control, unrecorded control = unrecorded q.pfc → (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) →
      dropRest HPCC SPRAY { x with switch_states := putState { s with queues := putQueue { q with pfc := control } } } slot zero packet =
        ok (.Ok (), y) →
      ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
        states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
        queues.val = s.queues.val.set 0 { q with pfc := control } ∧ unrecorded control = unrecorded q.pfc ∧
        (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) ∧
        StoreProof.StoreInv StoreProof.payloadOf ps ∧
        StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y ∧
      (∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p) := by
    intro control shape others run
    have wrote := writeS { s with queues := putQueue { q with pfc := control } }
    have updated : (putQueue { q with pfc := control }).val = s.queues.val.set 0 { q with pfc := control } := writeQ _
    have front : (putQueue { q with pfc := control }).val[0]? = some { q with pfc := control } := by
      rw [updated, List.getElem?_set_self (List.getElem?_eq_some_iff.mp head).1]
    obtain ⟨control', states, queues, ps, sp, rfl, wrote', one, shape', others', inv', step, keeps, lengths⟩ :=
      drop_tail (x := { x with switch_states := putState { s with queues := putQueue { q with pfc := control } } }) (by exact inv)
        (by change (putState _).val[_]? = _; rw [wrote]; exact List.getElem?_set_self inside) front
        (fun hp => ⟨by rw [updated, List.length_set]; exact (single hp).1, (single hp).2⟩) run
    exact ⟨control', states, queues, ps, sp, rfl, by rw [wrote']; change (putState _).val.set _ _ = _; rw [wrote, List.set_set],
      by rw [one]; change (putQueue _).val.set _ _ = _; rw [updated, List.set_set],
      shape'.trans shape, fun p ne => (others' p ne).trans (others p ne), inv', step, keeps.around rfl rfl rfl rfl rfl, lengths⟩
  obtain ⟨c, ctl⟩ : ∃ c, q.pfc = c := ⟨_, rfl⟩
  dsimp only [uncurry] at run
  cases c with
  | none => simp only [ctl] at run; exact next q.pfc rfl (fun _ _ => rfl) run
  | some c =>
    simp only [ctl] at run
    cases c with
    | Sack port =>
      dsimp only at run
      obtain ⟨⟨o, live⟩, remove, run⟩ := bound run
      cases o with
      | none => simp only [core.option.Option.ok_or, bind_ok] at run; stopped run
      | some reply =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      have change := HostArm.SackTable.removed remove
      refine next (some (.Sack { port with live := live })) (by rw [ctl]; rfl) (fun p ne => ?_) run
      rw [ctl]
      exact SideRecords.ext rfl (change.other p ne) (change.other p ne)
    | _ => exact next q.pfc rfl (fun _ _ => rfl) run

/-- **What `drop_arrival` does**: the packet ends, and the records of the other packets stay. The statement says nothing about its own record. -/
theorem drop_emptied {HPCC SPRAY PORTS : Bool} {x y : Rust} {slot zero : Usize} {packet : image.PacketDescriptor}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q]) (first : zero.val = 0)
    (run : scalar.switch.TransitionState.drop_arrival HPCC SPRAY PORTS x slot zero packet = ok (.Ok (), y)) :
    ∃ control states queues ps sp, y = { x with switch_states := states, packets := ps, spray := sp } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues } ∧
      queues.val = [{ q with pfc := control }] ∧ unrecorded control = unrecorded q.pfc ∧
      (∀ p, p ≠ packet.id.val → sides control p = sides q.pfc p) ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) packet.id.val false = .ok (packets y) ∧ KeepsPaths x y ∧
      (∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p) := by
  obtain ⟨c, states, queues, ps, sp, frame, wrote, saved', rest⟩ :=
    drop_head inv read (q := q) (by rw [lone]; rfl) (fun _ => ⟨by rw [lone]; rfl, first⟩) run
  exact ⟨c, states, queues, ps, sp, frame, wrote, by rw [saved', lone]; rfl, rest⟩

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

/-- The table that a port shows after packet `p` joined its queue. -/
theorem table_joins {T : Type} {queue : List Nat} {table : Nat → Option T} {p i : Nat} (within : i ≤ queue.length) :
    (fun k => if k ∈ queue.insertIdx i p then table k else none) =
      brought (fun k => if k ∈ queue then table k else none) p (table p) := by
  funext k
  unfold brought
  by_cases here : k = p
  · subst here; simp [List.mem_insertIdx within]
  · simp [here, List.mem_insertIdx within]

/-- What this LP holds for a packet is in the tables of its port. -/
theorem held_here {x : Rust} {slot id p : Nat} {s : image.SwitchState} {q : image.SwitchQueueState}
    (read : x.switch_states.val[slot]? = some s) (lone : s.queues.val = [q]) :
    HostArm.held x ⟨id, .switch, slot⟩ p = sides q.pfc p := by
  simp [HostArm.held, read, lone, sides]

variable {sentBits : SentBits} {bytes bytes' : Slice (alloc.vec.Vec U64)} {orders orders' : Option scalar.PfcClassOrders}
  {net : image.SimulationImage} {slot : Nat} {s t : image.SwitchState} {q q' : image.SwitchQueueState}
  {control : Option image.SwitchLinkControl}

/-- **The row after an arrival**: the queue `q'` with the link control `control`. -/
theorem row_after (lone : s.queues.val = [q]) (lone' : t.queues.val = [{ q' with pfc := control }])
    (same : unrecorded control = unrecorded q'.pfc) (busy : q'.in_service = q.in_service)
    (physical : t.physical_switch = s.physical_switch) (departed : t.departed_packets = s.departed_packets) :
    row sentBits bytes' orders' net slot t = Row.one ((waitingPackets q').map (·.val))
      (row sentBits bytes orders net slot s).busy (row sentBits bytes orders net slot s).sent
      q'.tx_ready_pending (row sentBits bytes orders net slot s).departed t.next_origin_seq.val
      { (row sentBits bytes orders net slot s).rest with
        queues := [erase q'], arrived := t.arrived_packets, dropped := t.dropped_packets, bytes := bytes'.val[slot]?
        order := orderAt orders' slot
        records := shown ((waitingPackets q').map (·.val)) (recordsOf control)
        options := visible ((waitingPackets q').map (·.val)) (optionsOf control) } := by
  have fifo : high control = high q'.pfc := by
    rw [← high_erase { q' with pfc := control }, ← high_erase q']
    exact congrArg high same
  simp [row, lone, lone', Row.one, portRow, Row.busy, Row.sent, busy, physical, departed, erase, same, waitingPackets, fifo]

/-- The records after packet `p` joined. -/
theorem records_join {x : Rust} {id p i : Nat} {r : SideRecords} (read : x.switch_states.val[slot]? = some s)
    (lone : s.queues.val = [q]) (found : HostArm.held x ⟨id, .switch, slot⟩ p = r)
    (within : i ≤ ((waitingPackets q).map (·.val)).length) (same : recordsOf control = recordsOf q.pfc)
    (same' : optionsOf control = optionsOf q.pfc) :
    shown (((waitingPackets q).map (·.val)).insertIdx i p) (recordsOf control) =
        brought (row sentBits bytes orders net slot s).rest.records p r.1 ∧
      visible (((waitingPackets q).map (·.val)).insertIdx i p) (optionsOf control) =
        brought (row sentBits bytes orders net slot s).rest.options p r.2 := by
  subst found
  rw [held_here read lone, same, same']
  refine ⟨(table_joins (table := recordIn (recordsOf q.pfc)) within).trans ?_,
    (table_joins (table := replyIn (optionsOf q.pfc)) within).trans ?_⟩ <;>
    simp only [row, lone, List.head?_cons, Option.map_some, Option.bind_some, Option.getD_some] <;> rfl

/-- The records after packet `p` was dropped. -/
theorem records_drop {p : Nat} (lone : s.queues.val = [q]) (absent : p ∉ (waitingPackets q).map (·.val))
    (others : ∀ k, k ≠ p → sides control k = sides q.pfc k) :
    shown ((waitingPackets q).map (·.val)) (recordsOf control) = (row sentBits bytes orders net slot s).rest.records ∧
      visible ((waitingPackets q).map (·.val)) (optionsOf control) = (row sentBits bytes orders net slot s).rest.options := by
  have stays : ∀ {T : Type} {f g : Nat → Option T}, (∀ k, k ≠ p → f k = g k) →
      (fun k => if k ∈ (waitingPackets q).map (·.val) then f k else none) =
        fun k => if k ∈ (waitingPackets q).map (·.val) then g k else none := by
    intro T f g eq
    funext k
    split
    · rename_i mem; exact eq k fun is => absent (is ▸ mem)
    · rfl
  refine ⟨(stays fun k ne => congrArg SideRecords.hops (others k ne)).trans ?_, (stays fun k ne => congrArg SideRecords.sack (others k ne)).trans ?_⟩ <;>
    simp only [row, lone, List.head?_cons, Option.map_some, Option.bind_some, Option.getD_some] <;> rfl

/-- A drop changes one record at most, the packet's own at this LP. -/
theorem held_drop {x y : Rust} {p : Nat} {node : NodeDescriptor} (kind : node.kind = .switch) (at' : node.stateSlot = slot)
    (read : x.switch_states.val[slot]? = some s) (lone : s.queues.val = [q])
    (states : y.switch_states.val = x.switch_states.val.set slot t) (hosts : y.hosts = x.hosts)
    (lone' : t.queues.val = [{ q' with pfc := control }])
    (others : ∀ k, k ≠ p → sides control k = sides q.pfc k) (n : NodeDescriptor) (k : Nat) :
    HostArm.held y n k = HostArm.held x n k ∨ HostArm.At n node.kind node.stateSlot ∧ k = p := by
  refine or_iff_not_imp_right.mpr fun away => ?_
  refine HostArm.held_switch read states hosts (fun is there => ?_) (fun is there => ?_) <;>
    simp only [lone, lone', List.head?_cons, Option.bind_some]
  · exact congrArg SideRecords.hops (others k fun eq => away ⟨⟨is.trans kind.symm, there.trans at'.symm⟩, eq⟩)
  · exact congrArg SideRecords.sack (others k fun eq => away ⟨⟨is.trans kind.symm, there.trans at'.symm⟩, eq⟩)

end DispatchProof.SwitchArrive
