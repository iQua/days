import Proof.Departure.Service
import Proof.Dispatch.Recording
import Proof.Dispatch.PortAddress
import Proof.Dispatch.SwitchTelemetry

/-! # What `switch_tx_ready` does between the service and the launch

A port that marks at departure decides the CE bit of the packet that `serve` took, on the bytes that
the packet leaves behind. It also records the packet. `left` reads this part of the call and the rest
behind it: the row of the service, the SACK blocks that go to the next LP, the launch and the children. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

private abbrev draw :=
  scalar.switch.TransitionState.mark_leaving.closure.Insts.CoreOpsFunctionFnOnceTupleU64

/-- **The CE decision of a port for a packet that leaves it**, on the bytes behind the packet: the shipped
    `mark_point::leaving`. `DepartureProof.service_decision` says that this is the decision of the specification. -/
def marksAt (net : image.SimulationImage) (node : event.NodeId) (behind : U64) (packet : image.PacketDescriptor)
    (policy : model.EcnRampPolicy) (slot : U64 := 0#u64) : Bool :=
  match ControlFrame.result (mark_point.leaving draw policy behind (EcnProof.data packet.kind) (net, node, slot, packet.id)) with
  | some .Mark => true
  | _ => false

/-- The table after a decision with this mark. -/
def marking (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (p : Nat) (mark : Bool) :
    StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor) := fun q =>
  if q = p then (table q).map fun e =>
    { e with descriptor := { e.descriptor with ecn_marked := e.descriptor.ecn_marked || mark } }
  else table q

theorem marking_none (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (p : Nat) :
    marking table p false = table := by
  funext q
  unfold marking
  split
  · simp only [Bool.or_false]; exact Option.map_id'
  · rfl

/-- **`record::marked` sets the CE bit of one stored packet.** -/
theorem marked_store {x y : Rust} {p : event.PayloadId} {packet wire : image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.record.marked sink x p packet = ok (.Ok wire, y)) :
    wire = { packet with ecn_marked := true } ∧ ∃ ps, y = { x with packets := ps } ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧ saved ps = saved x.packets ∧
      StoreProof.specOf StoreProof.storeView ps = marking (packets x) p.val true := by
  unfold scalar.record.marked at run
  obtain ⟨⟨o, back⟩, look, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.resident] at look
  obtain ⟨⟨o', back'⟩, get, look⟩ := bound look
  cases same look
  obtain ⟨back, get', absent, written⟩ := StoreProof.packet_store_ops.get_mut x.packets p store
  cases same (get.symm.trans get')
  cases entry : StoreProof.storeView x.packets p.val with
  | none => simp only [entry] at run; cases (Prod.mk.inj (same run)).1
  | some e =>
  simp only [entry] at run
  cases same run
  have key : e.descriptor.id = p :=
    UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ store _ _ entry)
  obtain ⟨inv, view⟩ := written { e with descriptor := { e.descriptor with ecn_marked := true } } key
    (by simp [entry])
  refine ⟨rfl, _, rfl, inv, saved_put view (by simp [saved, entry]), ?_⟩
  funext q
  simp only [StoreProof.specOf, view, marking, StoreSpec.Map.put]
  split
  · rename_i eq
    subst eq
    simp [packets, StoreProof.specOf, entry, StoreProof.entryOf]
  · rfl

/-- **A port that marks at departure decides and records the packet `p`**, which gets the copy `q`. -/
structure Noted (x y : Rust) (slot : Nat) (queue : Usize) (node : event.NodeId) (policy : model.EcnRampPolicy)
    (p q : image.PacketDescriptor) (bit : Bool) : Prop where
  packet : q = { p with ecn_marked := p.ecn_marked || bit }
  frame : ∃ ps aqm, Recorded { x with packets := ps, aqm_transitions := aqm } y
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  lengths : saved y.packets = saved x.packets
  table : packets y = marking (packets x) p.id.val bit
  wrote : Wrote [.noted q] x y
  bit : ∃ behind, (x.switch_queue_bytes.val[slot]?).bind (·.val[queue.val]?) = some behind ∧
    bit = marksAt x.image node behind p policy (UScalar.cast .U64 queue)

private theorem recording (m : scalar.ObservationMode) :
    scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq m .Full =
      ok (match m with | .Full => true | .Summary => false) := by
  cases m <;> simp [scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq,
    scalar.ObservationMode.read_discriminant]

private theorem flag (a : ecn_ramp.EcnRampAction) :
    ecn_ramp.EcnRampAction.Insts.CoreCmpPartialEqEcnRampAction.eq a .Mark =
      ok (match a with | .Mark => true | _ => false) := by
  cases a <;> simp [ecn_ramp.EcnRampAction.Insts.CoreCmpPartialEqEcnRampAction.eq,
    ecn_ramp.EcnRampAction.read_discriminant]

theorem noted_leaving {x y : Rust} {parent : event.Event} {port : scalar.switch.SwitchPort}
    {p q : image.PacketDescriptor} {policy : model.EcnRampPolicy} {bit : Bool}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.switch.TransitionState.mark_leaving x parent port p policy = ok (.Ok bit, y, q)) :
    Noted x y port.state_slot.val port.queue_slot parent.target policy p q bit := by
  unfold scalar.switch.TransitionState.mark_leaving at run
  obtain ⟨v, readV, run⟩ := bound run
  obtain ⟨behind, readB, run⟩ := bound run
  simp only [lift, bind_ok, (EcnProof.packet_kind_refines p.kind).2] at run
  obtain ⟨action, decide, run⟩ := bound run
  have at' : (x.switch_queue_bytes.val[port.state_slot.val]?).bind (·.val[port.queue_slot.val]?) = some behind := by
    have one := DispatchProof.Route.slice_at readV
    have two := looked readB
    rw [one]; exact two
  -- In Full observation the call also records the packet, with the CE bit that it has now.
  have records : ∀ {z w : Rust} {d : image.PacketDescriptor} {act : scalar.QueueAdmissionAction} {b : Bool},
      ledger z = ledger x →
      (do
        let b1 ← scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq z.observation_mode scalar.ObservationMode.Full
        if b1 then
          let (r1, self2) ← scalar.record.observe sink z d
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let atr ← scalar.queue.aqm_record parent (UScalar.cast .U64 port.queue_slot) behind p policy act
            let v1 ← alloc.vec.Vec.push self2.aqm_transitions atr
            ok (core.result.Result.Ok b, { self2 with aqm_transitions := v1 }, d)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame scalar.ExecutionError) residual
            ok (r2, self2, d)
        else ok (core.result.Result.Ok b, z, d)) = ok (.Ok bit, w, q) →
      q = d ∧ bit = b ∧ (∃ aqm, Recorded { z with aqm_transitions := aqm } w) ∧ w.packets = z.packets ∧ Wrote [.noted d] x w := by
    intro z w d act b same' run
    rw [recording, bind_ok] at run
    split at run
    · rename_i full
      obtain ⟨⟨r, u⟩, note, run⟩ := bound run
      cases r with
      | Err e => stopped run
      | Ok _ =>
      kept run
      obtain ⟨row, _, run⟩ := bound run
      obtain ⟨rows, _, run⟩ := bound run
      cases same run
      obtain ⟨_, _, _, _, frame⟩ := Completion.observed note
      obtain ⟨valid, after⟩ := observed_ledger note
      refine ⟨rfl, rfl, ⟨rows, ?_⟩, by rw [frame], noted_wrote ?_ fun _ => same' ▸ valid⟩
      · subst frame; exact ⟨_, _, _, _, rfl⟩
      · have on : (ledger x).full = true := by
          rw [← same']; simp only [ledger]; revert full; cases z.observation_mode <;> simp
        rw [ite_eq_left on, ← same']; exact after
    · rename_i summary
      cases same run
      refine ⟨rfl, rfl, ⟨z.aqm_transitions, .refl z⟩, rfl, noted_wrote ?_ fun on => ?_⟩
      all_goals have off : (ledger x).full = false := by
                  rw [← same']; simp only [ledger]; revert summary; cases z.observation_mode <;> simp
      · rw [off]; exact same'
      · rw [off] at on; cases on
  cases action with
  | Drop => cases (Prod.mk.inj (same run)).1
  | Enqueue =>
    dsimp only at run
    simp only [flag, bind_ok] at run
    obtain ⟨rfl, rfl, ⟨aqm, frame⟩, packets', wrote⟩ := records rfl run
    exact { packet := by simp
            frame := ⟨x.packets, aqm, frame⟩
            store := packets' ▸ store, lengths := by rw [packets']
            table := by rw [marking_none]; simp only [packets, packets']
            wrote := wrote
            bit := ⟨behind, at', by simp only [marksAt]; rw [decide, ControlFrame.result_ok]⟩ }
  | Mark =>
    dsimp only at run
    obtain ⟨⟨r, z⟩, mark, run⟩ := bound run
    cases r with
    | Err e => stopped run
    | Ok wire =>
    kept run
    obtain ⟨rfl, ps, rfl, inv, lengths, table⟩ := marked_store store mark
    simp only [flag, bind_ok] at run
    obtain ⟨rfl, rfl, ⟨aqm, frame⟩, packets', wrote⟩ := records (z := { x with packets := ps }) rfl run
    exact { packet := by simp
            frame := ⟨ps, aqm, frame⟩
            store := packets' ▸ inv, lengths := by rw [packets']; exact lengths
            table := by simp only [packets, packets']; exact table
            wrote := wrote
            bit := ⟨behind, at', by simp only [marksAt]; rw [decide, ControlFrame.result_ok]⟩ }

/-! ## The rest of the call -/

/-- The SACK blocks of a reply go to the next LP. Only a run with `TRIM` has such replies. -/
def Forwards (TRIM : Bool) (x z : Rust) (node : image.NodeDescriptor)
    (target : core.result.Result event.NodeId scalar.ExecutionError) (packet : image.PacketDescriptor) : Prop :=
  if TRIM then HostArm.SackTable.Pass x z node target packet else z = x

/-- The rest of the call behind the CE decision. -/
def Finishes (HPCC TRIM : Bool) (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (port : scalar.switch.SwitchPort)
    (served : scalar.switch.ServedPacket) (packet : image.PacketDescriptor) (before out : alloc.vec.Vec event.Event) : Prop :=
  ∃ z w v bag suffix, scalar.switch.TransitionState.observe_service x node parent port.queue_slot packet served.update.2 served.row =
      ok (.Ok (), z) ∧ Forwards TRIM z w node served.target packet ∧
    scalar.switch.TransitionState.launch HPCC w node parent port packet served.target none = ok (.Ok suffix, v, bag) ∧
    scalar.switch.TransitionState.publish_switch_children v port.state_slot parent served.update.1 suffix before = ok (.Ok (), y, out)

/-- **The CE decision for the packet `p` that `serve` took**: `p` leaves as `q`, at a port in the state `x`. -/
inductive Decides (TRIM : Bool) (x : Rust) (parent : event.Event) (port : scalar.switch.SwitchPort) (p : image.PacketDescriptor) :
    Rust → image.PacketDescriptor → Prop
  | none (quiet : TRIM = true → ∀ s q, x.switch_states.val[port.state_slot.val]? = some s → s.queues.val[port.queue_slot.val]? = some q →
      atDeparture q.drop_mark = none ∨ trimOf q.pfc ≠ none ∧ EcnProof.data p.kind = false) : Decides TRIM x parent port p x p
  | mark {y : Rust} {q : image.PacketDescriptor} {s : image.SwitchState} {queue : image.SwitchQueueState}
      {policy : model.EcnRampPolicy} {bit : Bool} (on : TRIM = true)
      (state : x.switch_states.val[port.state_slot.val]? = some s) (at' : s.queues.val[port.queue_slot.val]? = some queue)
      (which : atDeparture queue.drop_mark = some policy) (takes : trimOf queue.pfc = .none ∨ EcnProof.data p.kind = true)
      (run : scalar.switch.TransitionState.mark_leaving x parent port p policy = ok (.Ok bit, y, q)) : Decides TRIM x parent port p y q

theorem trim_read (q : image.SwitchQueueState) : image.SwitchQueueState.trim_state q = ok (trimOf q.pfc) := by
  cases q with
  | mk egress scheduler capacity mark control waiting serving wake =>
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> first
    | rfl
    | simp [image.SwitchQueueState.trim_state, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, trimOf]

/-- Reads the launch and the children. -/
local macro "launches " h:ident note:term ", " pass:term : tactic =>
  `(tactic| (
    obtain ⟨⟨r, v', bag'⟩, send, $h:ident⟩ := bound $h
    cases r with
    | Err e => stopped $h
    | Ok suffix =>
    kept $h
    obtain ⟨⟨r, u, sent⟩, publish, $h:ident⟩ := bound $h
    cases r with
    | Err e => stopped $h
    | Ok _ =>
    kept $h
    cases same $h
    exact ⟨_, _, _, _, suffix, $note, $pass, send, publish⟩))

/-- Reads the end of the call for the packet `p` in a run with `TRIM`. -/
local macro "finishes " h:ident p:term : tactic =>
  `(tactic| (
    obtain ⟨⟨r, z⟩, note, $h:ident⟩ := bound $h
    cases r with
    | Err e => stopped $h
    | Ok _ =>
    kept $h
    simp only [HostArm.SackTable.carries_eq, bind_ok] at $h:ident
    cases yes : HostArm.SackTable.carries (image.PacketDescriptor.kind $p) with
    | true =>
      simp only [yes, ite_true] at $h:ident
      obtain ⟨⟨r, w⟩, forward, $h:ident⟩ := bound $h
      cases r with
      | Err e => stopped $h
      | Ok _ =>
      kept $h
      launches $h note, (by simp only [Forwards, HostArm.SackTable.Pass, yes, ite_true]; exact forward)
    | false =>
      simp only [yes, Bool.false_eq_true, ite_false] at $h:ident
      launches $h note, (by simp only [Forwards, HostArm.SackTable.Pass, yes, ite_true, Bool.false_eq_true, ite_false])))

theorem arm_served_at {HPCC SPRAY TRIM : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (whole : x.local_node = none)
    (free : ∀ s (i : Nat) q, x.switch_states.val[node.state_slot.val]? = some s → s.queues.val[i]? = some q →
      image.SwitchLinkControl.credit_in HPCC q.pfc = ok none)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ port s q served z, port.state_slot.val = node.state_slot.val ∧
      scalar.TransitionState.switch_port x node parent.payload = ok (.Ok (port.state_slot, port.queue_slot)) ∧
      x.switch_states.val[port.state_slot.val]? = some s ∧ s.queues.val[port.queue_slot.val]? = some q ∧ q.egress_link = some port.egress_link ∧
      scalar.switch.TransitionState.serve HPCC SPRAY TRIM x node parent port = ok (.Ok served, z) ∧
      match served with
      | none => y = z ∧ out = before
      | some v => ∃ w packet, Decides TRIM z parent port v.packet w packet ∧ Finishes HPCC TRIM w y node parent port v packet before out := by
  unfold step at run
  obtain ⟨⟨r, y', out', bag⟩, run, eq⟩ := bound run
  cases r with
  | Err e => cases (Prod.mk.inj (same eq)).1
  | Ok bit =>
  cases same eq
  unfold scalar.switch.TransitionState.switch_tx_ready_with at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨a, b⟩, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  have home := port_address whole port
  dsimp only at run
  obtain ⟨s, readS, run⟩ := bound run
  obtain ⟨q, readQ, run⟩ := bound run
  have at' := looked readS
  have found := looked readQ
  have noCredit := free s _ q (home ▸ at') found
  cases link' : q.egress_link with
  | none => rw [link'] at run; cases (Prod.mk.inj (same run)).1
  | some egress =>
  rw [link'] at run
  simp only [noCredit, bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ite_false] at run
  obtain ⟨⟨r, x1⟩, serve, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨served, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  refine ⟨⟨a, b, egress⟩, s, q, served, x1, home, port, at', found, link', serve, ?_⟩
  cases served with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some v =>
  dsimp only at run ⊢
  obtain ⟨_, _, run⟩ := bound run
  cases TRIM with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    refine ⟨x1, v.packet, .none nofun, ?_⟩
    obtain ⟨⟨r, z⟩, note, run⟩ := bound run
    cases r with
    | Err e => stopped run
    | Ok _ =>
    kept run
    launches run note, rfl
  | true =>
    simp only [ite_true] at run
    obtain ⟨s1, readS, run⟩ := bound run
    obtain ⟨q1, readQ, run⟩ := bound run
    have atS := looked readS
    have atQ := looked readQ
    have sole : ∀ s q, x1.switch_states.val[a.val]? = some s → s.queues.val[b.val]? = some q → q = q1 := by
      intro s q one two
      obtain rfl := Option.some.inj (one.symm.trans atS)
      exact Option.some.inj (two.symm.trans atQ)
    cases policy : q1.drop_mark with
    | TailDrop =>
      rw [policy] at run
      dsimp only at run
      refine ⟨x1, v.packet, .none fun _ s q one two => .inl (by rw [sole s q one two, policy]; rfl), ?_⟩
      finishes run v.packet
    | EcnRamp ramp =>
      rw [policy] at run
      dsimp only at run
      refine ⟨x1, v.packet, .none fun _ s q one two => .inl (by rw [sole s q one two, policy]; rfl), ?_⟩
      finishes run v.packet
    | EcnRampAtDeparture ramp =>
      rw [policy] at run
      dsimp only at run
      rw [trim_read, bind_ok] at run
      cases trims : trimOf q1.pfc with
      | none =>
        simp only [trims, core.option.Option.is_none, Option.isNone_none, ite_true] at run
        obtain ⟨⟨r, x2, packet⟩, mark, run⟩ := bound run
        cases r with
        | Err e => stopped run
        | Ok bit =>
        kept run
        refine ⟨x2, packet, .mark rfl atS atQ (by rw [policy]; rfl) (.inl trims) mark, ?_⟩
        finishes run packet
      | some port =>
        simp only [trims, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
          (EcnProof.packet_kind_refines v.packet.kind).2, bind_ok] at run
        cases data : EcnProof.data v.packet.kind with
        | true =>
          simp only [data, ite_true] at run
          obtain ⟨⟨r, x2, packet⟩, mark, run⟩ := bound run
          cases r with
          | Err e => stopped run
          | Ok bit =>
          kept run
          refine ⟨x2, packet, .mark rfl atS atQ (by rw [policy]; rfl) (.inr data) mark, ?_⟩
          finishes run packet
        | false =>
          simp only [data, Bool.false_eq_true, ite_false] at run
          refine ⟨x1, v.packet, .none fun _ s q one two => .inr (by rw [sole s q one two, trims]; exact ⟨nofun, data⟩), ?_⟩
          finishes run v.packet

theorem arm_served {HPCC SPRAY TRIM : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (whole : x.local_node = none)
    (single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1)
    (free : ∀ s q, x.switch_states.val[node.state_slot.val]? = some s → s.queues.val = [q] →
      image.SwitchLinkControl.credit_in HPCC q.pfc = ok none)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ port s q served z, port.state_slot.val = node.state_slot.val ∧ port.queue_slot.val = 0 ∧
      x.switch_states.val[port.state_slot.val]? = some s ∧ s.queues.val = [q] ∧ q.egress_link = some port.egress_link ∧
      scalar.switch.TransitionState.serve HPCC SPRAY TRIM x node parent port = ok (.Ok served, z) ∧
      match served with
      | none => y = z ∧ out = before
      | some v => ∃ w packet, Decides TRIM z parent port v.packet w packet ∧ Finishes HPCC TRIM w y node parent port v packet before out := by
  obtain ⟨port, s, q, served, z, home, selected, read, got, link, service, rest⟩ :=
    arm_served_at whole (fun s i q read got => free s q read (lone
      (single s (List.mem_of_getElem? read)) got).2) run
  obtain ⟨zero, shape⟩ := lone (single s (List.mem_of_getElem? read)) got
  exact ⟨port, s, q, served, z, home, zero, read, shape, link, service, rest⟩

end DispatchProof.SwitchReady
