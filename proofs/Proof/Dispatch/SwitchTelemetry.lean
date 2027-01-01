import Proof.Dispatch.Handover
import Proof.Dispatch.SwitchReady

/-! # HPCC at a switch port: the stamp of a departing packet

A port with telemetry counts the bytes that leave. An HPCC data packet gets one
more hop: the bytes that still wait, the time, and the counter before it left.
An ACK or NACK takes its record along unchanged. The next LP gets the record. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame (result)
open HostArm (linkOf link_found Carried)

/-- **What a departure does to the telemetry of its port**: the new byte counter, and
    the record that goes to the next LP. `first` says that this is the first switch
    of the packet's route, `waiting` is what the queue still holds. -/
def stamp (first : Bool) (int : hpcc.SwitchIntState) (packet : image.PacketDescriptor) (waiting now : U64)
    (record : Option Hops) : Option (U64 × Option Hops) :=
  let counted := if int.stamps then U64.checked_add int.tx_bytes packet.size_bytes else some int.tx_bytes
  match packet.kind with
  | .HpccData _ => do
    let next ← if int.stamps then U64.checked_add int.tx_bytes packet.size_bytes else none
    let hops ← if first then some (alloc.vec.Vec.new hpcc.HpccIntHop) else record
    let hops ← result (alloc.vec.Vec.push hops ⟨waiting, now, int.tx_bytes⟩)
    some (next, some hops)
  | .HpccAck _ | .HpccNack _ => do
    let next ← counted
    let hops ← record
    some (next, some hops)
  | _ => counted.map (·, none)

/-- The shipped stamp of an HPCC data packet. -/
private theorem stamped {waiting now before size : U64} {hops hops' : alloc.vec.Vec hpcc.HpccIntHop} {next : U64}
    (run : hpcc.stamp_dequeue true true waiting now before size hops = ok (some next, hops')) :
    U64.checked_add before size = some next ∧ alloc.vec.Vec.push hops ⟨waiting, now, before⟩ = ok hops' := by
  unfold hpcc.stamp_dequeue at run
  simp only [lift, bind_ok] at run
  cases add : U64.checked_add before size with
  | none => rw [add] at run; cases (Prod.mk.inj (same run)).1
  | some n =>
    rw [add] at run
    simp only [ite_true] at run
    obtain ⟨h, push, run⟩ := bound run
    cases same run
    exact ⟨rfl, push⟩

/-- **The shipped accounting of one departure is `stamp`.** Every other packet keeps
    its record. -/
theorem int_dequeued {node : event.NodeId} {int int' : hpcc.SwitchIntState} {packet : image.PacketDescriptor}
    {waiting now : U64} {first : Bool} {out : Option hpcc.HpccPacketInt}
    (run : scalar.hpcc.switch_int_dequeue node int packet waiting now first = ok (.Ok out, int')) :
    stamp first int packet waiting now (recordIn int.live_int.val packet.id.val) =
        some (int'.tx_bytes, out.map (·.hops)) ∧
      int'.stamps = int.stamps ∧ (∀ r ∈ out, r.payload = packet.id) ∧
      ∀ p, p ≠ packet.id.val → recordIn int'.live_int.val p = recordIn int.live_int.val p := by
  unfold scalar.hpcc.switch_int_dequeue at run
  -- A packet without a record: only the counter moves.
  have plain : (∀ h, packet.kind ≠ .HpccData h) → (∀ h, packet.kind ≠ .HpccAck h) → (∀ h, packet.kind ≠ .HpccNack h) →
      (if int.stamps = true then do
        let o ← lift (U64.checked_add int.tx_bytes packet.size_bytes)
        let r ← core.option.Option.ok_or o (scalar.ExecutionError.CounterOverflow node)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok none, { int with tx_bytes := val })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option hpcc.HpccPacketInt) (core.convert.FromSame scalar.ExecutionError) residual
          ok (r1, int)
      else ok (core.result.Result.Ok none, int)) = ok (core.result.Result.Ok out, int') →
      stamp first int packet waiting now (recordIn int.live_int.val packet.id.val) =
          some (int'.tx_bytes, out.map (·.hops)) ∧
        int'.stamps = int.stamps ∧ (∀ r ∈ out, r.payload = packet.id) ∧
        ∀ p, p ≠ packet.id.val → recordIn int'.live_int.val p = recordIn int.live_int.val p := by
    intro data ack nack run
    have which : stamp first int packet waiting now (recordIn int.live_int.val packet.id.val) =
        (if int.stamps then U64.checked_add int.tx_bytes packet.size_bytes else some int.tx_bytes).map (·, none) := by
      unfold stamp
      cases kind' : packet.kind <;> first | rfl | (exact absurd kind' (by first | exact data _ | exact ack _ | exact nack _))
    rw [which]
    split at run
    · rename_i counts
      simp only [lift, bind_ok] at run
      cases add : U64.checked_add int.tx_bytes packet.size_bytes with
      | none => rw [add] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some next =>
        rw [add] at run
        obtain ⟨_, yes, run⟩ := bound run
        cases same yes
        kept run
        cases same run
        rw [ite_eq_left counts]
        exact ⟨rfl, rfl, fun _ no => (by cases no), fun _ _ => rfl⟩
    · rename_i quiet
      cases same run
      rw [ite_eq_right quiet]
      exact ⟨rfl, rfl, fun _ no => (by cases no), fun _ _ => rfl⟩
  -- A packet that takes its record along unchanged.
  have reply : (∃ h, packet.kind = .HpccAck h) ∨ (∃ h, packet.kind = .HpccNack h) → ∀ {next : U64} {table},
      (if int.stamps then U64.checked_add int.tx_bytes packet.size_bytes else some int.tx_bytes) = some next →
      ∀ {r}, hpcc.live_int_remove int.live_int packet.id = ok (some r, table) → out = some r →
      int' = { int with tx_bytes := next, live_int := table } →
      stamp first int packet waiting now (recordIn int.live_int.val packet.id.val) =
          some (int'.tx_bytes, out.map (·.hops)) ∧
        int'.stamps = int.stamps ∧ (∀ r ∈ out, r.payload = packet.id) ∧
        ∀ p, p ≠ packet.id.val → recordIn int'.live_int.val p = recordIn int.live_int.val p := by
    intro kind next table counted r remove outEq eq
    subst outEq eq
    obtain ⟨named, mine, others⟩ := HostArm.removed remove
    refine ⟨?_, rfl, fun s is => by obtain rfl := Option.some.inj is; exact named, others⟩
    rcases kind with ⟨h, kind⟩ | ⟨h, kind⟩ <;>
      simp only [stamp, kind, counted, mine, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  cases kind' : packet.kind <;> rw [kind'] at run <;> dsimp only at run
  case HpccData h =>
    split at run
    swap
    · cases same run
    rename_i counts
    split at run
    · rename_i begins
      obtain ⟨⟨o, hops⟩, mark, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some next =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      cases same run
      obtain ⟨add, push⟩ := stamped mark
      have push : alloc.vec.Vec.push (alloc.vec.Vec.new hpcc.HpccIntHop) ⟨waiting, now, int.tx_bytes⟩ = ok hops := by
        rw [← push]; exact congrArg (alloc.vec.Vec.push · _) (alloc.vec.Vec.ext _ _ rfl)
      refine ⟨?_, rfl, fun r is => by obtain rfl := Option.some.inj is; rfl, fun _ _ => rfl⟩
      simp only [stamp, kind', begins, ite_true, counts, add, push, ControlFrame.result_ok, Option.bind_eq_bind,
        Option.bind_some, Option.map_some]
    · rename_i later
      obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some r =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨⟨o, hops⟩, mark, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some next =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      cases same run
      obtain ⟨add, push⟩ := stamped mark
      obtain ⟨_, mine, others⟩ := HostArm.removed remove
      refine ⟨?_, rfl, fun r is => by obtain rfl := Option.some.inj is; rfl, others⟩
      simp only [stamp, kind', later, Bool.false_eq_true, ite_false, ite_true, counts, add, mine, push,
        ControlFrame.result_ok, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  case HpccAck h =>
    split at run
    · rename_i counts
      simp only [lift, bind_ok] at run
      cases add : U64.checked_add int.tx_bytes packet.size_bytes with
      | none => rw [add] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some next =>
      rw [add] at run
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some r =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨one, two⟩ := Prod.mk.inj (same run)
      exact reply (.inl ⟨h, kind'⟩) (by rw [ite_eq_left counts]; exact add) remove (core.result.Result.Ok.inj one).symm two.symm
    · rename_i quiet
      obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some r =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨one, two⟩ := Prod.mk.inj (same run)
      exact reply (.inl ⟨h, kind'⟩) (ite_eq_right quiet) remove (core.result.Result.Ok.inj one).symm two.symm
  case HpccNack h =>
    split at run
    · rename_i counts
      simp only [lift, bind_ok] at run
      cases add : U64.checked_add int.tx_bytes packet.size_bytes with
      | none => rw [add] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some next =>
      rw [add] at run
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some r =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨one, two⟩ := Prod.mk.inj (same run)
      exact reply (.inr ⟨h, kind'⟩) (by rw [ite_eq_left counts]; exact add) remove (core.result.Result.Ok.inj one).symm two.symm
    · rename_i quiet
      obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some r =>
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨one, two⟩ := Prod.mk.inj (same run)
      exact reply (.inr ⟨h, kind'⟩) (ite_eq_right quiet) remove (core.result.Result.Ok.inj one).symm two.symm
  all_goals exact plain (by simp [kind']) (by simp [kind']) (by simp [kind']) run

/-! ## The port -/

/-- The telemetry that a queue lends, and what writing it back leaves. -/
theorem int_lent {q : image.SwitchQueueState} {found : Option hpcc.SwitchIntState}
    {back : Option hpcc.SwitchIntState → image.SwitchQueueState}
    (run : image.SwitchQueueState.int_state_mut q = ok (found, back)) :
    found = intOf q.pfc ∧ ∀ int, back (some int) = { q with pfc := withInt q.pfc int } := by
  cases q with
  | mk egress scheduler capacity mark control waiting serving wake =>
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;>
    simp only [image.SwitchQueueState.int_state_mut] at run <;>
    cases same run <;> exact ⟨rfl, fun _ => rfl⟩

theorem int_read (q : image.SwitchQueueState) : image.SwitchQueueState.int_state q = ok (intOf q.pfc) := by
  cases q with
  | mk egress scheduler capacity mark control waiting serving wake =>
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> first
    | rfl
    | simp [image.SwitchQueueState.int_state, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, intOf]

/-- Whether an HPCC data packet begins its record here: the port's link is the second
    of its route, behind the link of the host. -/
def begins (net : image.SimulationImage) (egress : event.LinkId) (packet : image.PacketDescriptor) : Option Bool :=
  match packet.kind with
  | .HpccData _ => (HostArm.flowOf net packet.flow).bind fun f =>
    result (scalar.switch.leaves_first_switch f (some egress))
  | _ => some false

/-- **What a departure does at a port with telemetry**: the port's state gets the new
    counter and gives up the packet's record, and the record goes to the next LP. -/
theorem dequeued_int {x y : Rust} {node : event.NodeId} {port : scalar.switch.SwitchPort} {target : event.NodeId}
    {packet : image.PacketDescriptor} {now : U64} {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    {s : image.SwitchState} {q : image.SwitchQueueState} {int : hpcc.SwitchIntState}
    (read : x.switch_states.val[port.state_slot.val]? = some s) (lone : s.queues.val = [q])
    (zero : port.queue_slot.val = 0) (is : intOf q.pfc = some int)
    (run : scalar.switch.TransitionState.switch_hpcc_dequeue x node port target packet now none =
      ok (.Ok (), y, bag)) :
    ∃ first v waiting int' out states queues, begins x.image port.egress_link packet = some first ∧
      x.switch_queue_bytes.val[port.state_slot.val]? = some v ∧ v.val[0]? = some waiting ∧
      scalar.hpcc.switch_int_dequeue node int packet waiting now first = ok (.Ok out, int') ∧
      states.val = x.switch_states.val.set port.state_slot.val { s with queues := queues } ∧
      queues.val = [{ q with pfc := withInt q.pfc int' }] ∧
      (∀ r, out = some r → scalar.TransitionState.deliver_hpcc_int { x with switch_states := states } target packet r
        none = ok (.Ok (), y, bag)) ∧
      (out = none → y = { x with switch_states := states }) := by
  unfold scalar.switch.TransitionState.switch_hpcc_dequeue at run
  obtain ⟨⟨kind, data⟩, which, run⟩ := bound run
  obtain ⟨rfl, sort⟩ : kind = packet.kind ∧
      if data then ∃ h, packet.kind = .HpccData h else ∀ h, packet.kind ≠ .HpccData h := by
    generalize packet.kind = k at which
    cases k <;> (have which := same which; cases which; simp)
  dsimp only at run
  cases data
  case' true =>
    simp only [ite_true] at run sort
    obtain ⟨h, kind'⟩ := sort
    obtain ⟨r, look, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨f, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    dsimp only at run
    obtain ⟨first, begin', run⟩ := bound run
    have start : begins x.image port.egress_link packet = some first := by
      simp only [begins, kind', HostArm.flow_found look, Option.bind_some, begin', ControlFrame.result_ok]
  case' false =>
    simp only [Bool.false_eq_true, ite_false] at run sort
    have start : begins x.image port.egress_link packet = some false := by
      unfold begins
      split
      · rename_i kind'; exact absurd kind' (sort _)
      · rfl
  all_goals
    obtain ⟨v, readV, run⟩ := bound run
    obtain ⟨waiting, readW, run⟩ := bound run
    obtain ⟨⟨s0, putState⟩, readS, run⟩ := bound run
    obtain ⟨⟨q0, putQueue⟩, readQ, run⟩ := bound run
    obtain ⟨atS, writeS⟩ := taken readS
    obtain ⟨atQ, writeQ⟩ := taken readQ
    obtain rfl : s = s0 := Option.some.inj (read.symm.trans atS)
    obtain rfl : q = q0 := by rw [lone, zero] at atQ; simpa using atQ
    obtain ⟨⟨found, back⟩, lend, run⟩ := bound run
    obtain ⟨rfl, wrote⟩ := int_lent lend
    rw [is] at run
    obtain ⟨⟨r, int'⟩, count, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨out, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    dsimp only at run
    have atV := DispatchProof.Route.slice_at readV
    have atW := looked readW
    rw [zero] at atW
    refine ⟨_, v, waiting, int', out, putState { s with queues := putQueue (back (some int')) },
      putQueue (back (some int')), start, atV, atW, count, writeS _, ?_, ?_, ?_⟩
    · rw [writeQ, lone, zero, wrote]; rfl
    · rintro r rfl
      dsimp only at run
      obtain ⟨⟨r', z, bag'⟩, deliver, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      cases same run
      exact deliver
    · rintro rfl
      cases same run; rfl

/-- **The launch of the packet in service**, with HPCC or without: its times on the
    link of the port, and what its departure does to the telemetry. -/
theorem launched_int {HPCC : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {packet : image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {suffix : scalar.pfc.egress.Suffix}
    {q : image.SwitchQueueState}
    (found : HPCC = true → ∃ s, x.switch_states.val[port.state_slot.val]? = some s ∧
      s.queues.val[port.queue_slot.val]? = some q)
    (run : scalar.switch.TransitionState.launch HPCC x node parent port packet target none =
      ok (.Ok suffix, y, bag)) :
    (∃ link arrival departure, linkOf x.image port.egress_link = some link ∧ link.source = node.id ∧
      link.arrival_time_ns parent.key.time_ns packet.size_bytes = ok (.Ok arrival) ∧
      U64.checked_sub arrival link.propagation_ns = some departure ∧
      suffix = .Service packet.id departure arrival target) ∧
    ((y = x ∧ ∀ t, target = .Ok t → (if HPCC then intOf q.pfc else none) = none) ∨
      ∃ t, target = .Ok t ∧ HPCC = true ∧ (∃ int, intOf q.pfc = some int) ∧
        scalar.switch.TransitionState.switch_hpcc_dequeue x node.id port t packet parent.key.time_ns none =
          ok (.Ok (), y, bag)) := by
  unfold scalar.switch.TransitionState.launch at run
  obtain ⟨r, look, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨link, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  dsimp only at run
  obtain ⟨other, differ, run⟩ := bound run
  cases other with
  | true => cases same run
  | false =>
  have source := DispatchProof.Route.same_node differ
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨r, arrives, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok arrival =>
  kept run
  simp only [lift, bind_ok] at run
  cases departs : U64.checked_sub arrival link.propagation_ns with
  | none => rw [departs] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some departure =>
  rw [departs] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  have times : ∀ {suffix}, suffix = scalar.pfc.egress.Suffix.Service packet.id departure arrival target →
      ∃ link arrival departure, linkOf x.image port.egress_link = some link ∧ link.source = node.id ∧
        link.arrival_time_ns parent.key.time_ns packet.size_bytes = ok (.Ok arrival) ∧
        U64.checked_sub arrival link.propagation_ns = some departure ∧
        suffix = .Service packet.id departure arrival target := fun eq =>
    ⟨link, arrival, departure, link_found look, source, arrives, departs, eq⟩
  cases HPCC with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨times rfl, .inl ⟨rfl, fun _ _ => rfl⟩⟩
  | true =>
    simp only [ite_true] at run
    obtain ⟨s0, readS, run⟩ := bound run
    obtain ⟨q0, readQ, run⟩ := bound run
    obtain ⟨s, read, hit⟩ := found rfl
    obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readS))
    obtain rfl : q = q0 := Option.some.inj (hit.symm.trans (looked readQ))
    rw [int_read, bind_ok] at run
    cases is : intOf q.pfc with
    | none =>
      rw [is] at run
      cases same run
      exact ⟨times rfl, .inl ⟨rfl, fun _ _ => rfl⟩⟩
    | some int =>
      rw [is] at run
      simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at run
      cases target with
      | Err e => cases same run; exact ⟨times rfl, .inl ⟨rfl, fun _ no => (by cases no)⟩⟩
      | Ok t =>
        dsimp only at run
        obtain ⟨⟨r, z, bag'⟩, count, run⟩ := bound run
        replace run := passed run
        rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
        swap
        · failed run
        cases same run
        exact ⟨times rfl, .inr ⟨t, rfl, rfl, ⟨int, rfl⟩, count⟩⟩

/-! ## The policy -/

/-- A telemetry state without its records, as a row shows it. -/
def bared (int : hpcc.SwitchIntState) : hpcc.SwitchIntState := { int with live_int := alloc.vec.Vec.new _ }

/-- `stamp` with the state that it reads: the port's new telemetry and the record that
    leaves. -/
def gauged (int : Option hpcc.SwitchIntState) (first : Option Bool) (waiting : Option U64)
    (packet : image.PacketDescriptor) (now : U64) (record : Option Hops) :
    Option (hpcc.SwitchIntState × Option Hops) :=
  int.bind fun int => first.bind fun first => waiting.bind fun waiting =>
    (stamp first int packet waiting now record).map fun out => ({ bared int with tx_bytes := out.1 }, out.2)

/-- **The telemetry of a start**: the port's new counter, and the record that the
    packet at position `i` takes to the next LP. -/
def departing (kept : Kept) (seen : List Seen) (i : Nat) (now : U64) : Option (hpcc.SwitchIntState × Option Hops) :=
  match kept.queues, seen[i]?.join with
  | [q], some (_, packet) => gauged (intOf q.pfc) (q.egress_link.bind fun egress => begins kept.net egress packet)
      ((charged kept.bytes seen i).bind (·.val[0]?)) packet now (kept.records packet.id.val)
  | _, _ => none

/-- `policy` at a port that also counts the bytes that leave, if the run has HPCC. -/
def counting (HPCC : Bool) (policy : Policy) : Policy where
  pick := policy.pick
  sends := policy.sends
  owes := policy.owes
  start kept seen i a :=
    let after := policy.start kept seen i a
    match if HPCC then departing kept seen i a.key.time_ns else none with
    | some (int, _) => { after with queues := after.queues.map fun q => { q with pfc := withInt q.pfc int } }
    | none => after

/-- **A port with telemetry accounts for each packet that leaves**, and the record that a start hands to the
    next LP is the one with which the packet arrives there. -/
def handsOver (HPCC : Bool) (carried : Carried) (kept : Kept) (seen : List Seen) (i : Nat) (v : Service) : Prop :=
  HPCC = true →
    (∀ q int, kept.queues = [q] → intOf q.pfc = some int → departing kept seen i v.parent.key.time_ns ≠ none) ∧
    ∀ int hops, departing kept seen i v.parent.key.time_ns = some (int, some hops) →
      (carried v.payload.val v.target.val).1 = some hops

/-! ## The departure at the port and at the next LP -/

variable {sentBits : SentBits}

theorem intOf_unrecorded (control : Option image.SwitchLinkControl) :
    intOf (unrecorded control) = (intOf control).map bared := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> rfl

theorem unrecorded_withInt (control : Option image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    unrecorded (withInt control int) = withInt (unrecorded control) (bared int) := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> rfl

theorem recordsOf_int {control : Option image.SwitchLinkControl} {int : hpcc.SwitchIntState}
    (is : intOf control = some int) : recordsOf control = int.live_int.val := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> cases is <;> rfl

theorem recordsOf_withInt {control : Option image.SwitchLinkControl} {int int' : hpcc.SwitchIntState}
    (is : intOf control = some int) : recordsOf (withInt control int') = int'.live_int.val := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> cases is <;> rfl

theorem optionsOf_withInt (control : Option image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    optionsOf (withInt control int) = optionsOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem waiting_withInt (q : image.SwitchQueueState) (int : hpcc.SwitchIntState) :
    waitingPackets { q with pfc := withInt q.pfc int } = waitingPackets q := by
  cases q with
  | mk egress scheduler capacity mark control waiting serving wake =>
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- A queue with a new telemetry state. -/
def counted (int : Option hpcc.SwitchIntState) (q : image.SwitchQueueState) : image.SwitchQueueState :=
  match int with
  | some int => { q with pfc := withInt q.pfc int }
  | none => q

/-- **What the launch of packet `p` leaves.** The port's row gets the new counter. No other
    row changes. LP `n`, the next one, holds the packet's record. `left` is the
    telemetry of the departure. -/
structure Departed (sentBits : SentBits) (x y : Rust) (slot : Nat) (s : image.SwitchState) (q : image.SwitchQueueState)
    (target : event.NodeId) (p : Nat) (left : Option (hpcc.SwitchIntState × Option Hops)) : Prop where
  fields : ∃ hs ss, y = { x with hosts := hs, switch_states := ss } ∧ HostArm.tabled hs = HostArm.tabled x.hosts
  hosts : HostArm.hosts sentBits y = HostArm.hosts sentBits x
  single : Routing.Inventory y.image y.switch_states.val
  port : (y.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)) =
    (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)).set slot
      { row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s with
        rest := { (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest with
          queues := [counted (left.map (·.1)) (erase q)] } }
  records : ∀ m r, HostArm.held y m r = HostArm.held x m r ∨ r = p ∧ (HostArm.At m .switch slot ∨
    ∃ n ∈ x.image.nodes.val, n.id = target ∧ HostArm.At m (descriptor n).kind (descriptor n).stateSlot)
  handed : ∀ int hops, left = some (int, some hops) → ∃ n ∈ x.image.nodes.val, n.id = target ∧
    (HostArm.held y (descriptor n) p).1 = some hops

/-- What an LP holds depends on its kind and its slot only. -/
theorem held_at (x : Rust) {m n : NodeDescriptor} (kind : m.kind = n.kind) (slot : m.stateSlot = n.stateSlot) (p : Nat) :
    HostArm.held x m p = HostArm.held x n p := by
  simp only [HostArm.held, kind, slot]

/-- **The telemetry of one launch**: `left` is `stamp` of the port's state. There is none only at a port without telemetry. -/
theorem departed {HPCC : Bool} {x y : Rust} {node : event.NodeId} {port : scalar.switch.SwitchPort}
    {target : event.NodeId} {packet : image.PacketDescriptor} {now : U64}
    {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {s : image.SwitchState} {q : image.SwitchQueueState}
    (whole : x.local_node = none) (single : Routing.Inventory x.image x.switch_states.val)
    (ordinary : HPCC = true → Routing.adaptive x.image = false)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (lone : s.queues.val = [q])
    (zero : port.queue_slot.val = 0) (gone : packet.id.val ∉ (waitingPackets q).map (·.val))
    (absent : ∀ n ∈ x.image.nodes.val, n.id = target → HostArm.Absent sentBits x (descriptor n) packet.id.val)
    (run : (y = x ∧ (if HPCC then intOf q.pfc else none) = none) ∨
      HPCC = true ∧ (∃ int, intOf q.pfc = some int) ∧
        scalar.switch.TransitionState.switch_hpcc_dequeue x node port target packet now none =
          ok (.Ok (), y, bag)) :
    ∃ left, Departed sentBits x y port.state_slot.val s q target packet.id.val left ∧
      left = gauged (if HPCC then intOf q.pfc else none) (begins x.image port.egress_link packet)
        (x.switch_queue_bytes.val[port.state_slot.val]?.bind (·.val[0]?)) packet now
        (recordIn (recordsOf q.pfc) packet.id.val) ∧
      (left = none → (if HPCC then intOf q.pfc else none) = none) ∧
      ∀ m r bit, (HostArm.held y m r).read bit = (HostArm.held x m r).read bit := by
  have rows0 := row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) read
  have rows0 : (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image))[port.state_slot.val]? =
      some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) := rows0
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues = [erase q] := by
    simp [row, lone]
  rcases run with ⟨still, none'⟩ | ⟨rfl, ⟨int, is⟩, run⟩
  · obtain rfl := still.symm
    refine ⟨none, ⟨⟨_, _, rfl, rfl⟩, rfl, single, ?_, fun _ _ => .inl rfl, fun _ _ no => (by cases no)⟩, by rw [none']; rfl, fun _ => none', fun _ _ _ => rfl⟩
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp rows0
    have same' : { row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s with
        rest := { (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest with
          queues := [erase q] } } = row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s := by
      rw [← queues]
    simp only [Option.map_none, counted]
    rw [same', ← at']
    exact (List.set_getElem_self fits).symm
  · obtain ⟨first, v, waiting, int', out, zs, qs, start, atV, atW, count, wrote, one, some', none'⟩ :=
      dequeued_int read lone zero is run
    obtain ⟨stamped', stamps, named, others⟩ := int_dequeued count
    have after : recordsOf (withInt q.pfc int') = int'.live_int.val := recordsOf_withInt is
    have before : recordsOf q.pfc = int.live_int.val := recordsOf_int is
    -- The row of the port after the charge.
    have rowZ : row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val { s with queues := qs } =
        { row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s with
          rest := { (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest with
            queues := [counted (some { bared int with tx_bytes := int'.tx_bytes }) (erase q)] } } := by
      have records : shown ((waitingPackets q).map (·.val)) (recordsOf (withInt q.pfc int')) =
          shown ((waitingPackets q).map (·.val)) (recordsOf q.pfc) :=
        HostArm.shown_congr fun p mem => by
          rw [after, before]; exact others p fun eq => gone (eq ▸ mem)
      have shape : erase { q with pfc := withInt q.pfc int' } =
          counted (some { bared int with tx_bytes := int'.tx_bytes }) (erase q) := by
        simp only [erase, counted, unrecorded_withInt, bared, stamps]
      simp only [row, one, lone, List.head?_cons, Option.map_some, Option.getD_some, Option.bind_some, Option.any_some,
        List.map_cons, List.map_nil, shape, waiting_withInt, optionsOf_withInt, records, portRow, List.tail_cons, List.mapIdx_nil, replies]
    have rowsZ : zs.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image) =
        (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)).set port.state_slot.val
          (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val { s with queues := qs }) := by
      rw [wrote]
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
      by_cases here : port.state_slot.val = i
      · subst here
        by_cases fits : port.state_slot.val < x.switch_states.val.length <;> simp [fits]
      · simp only [here, ite_false]
    have singleZ : Routing.Inventory x.image zs.val := by
      rw [wrote]
      apply single.replace read
      simp [Routing.links, one, lone]
    have heldZ : ∀ m r, HostArm.held { x with switch_states := zs } m r = HostArm.held x m r ∨
        r = packet.id.val ∧ HostArm.At m .switch port.state_slot.val := by
      intro m r
      by_cases mine : r = packet.id.val ∧ HostArm.At m .switch port.state_slot.val
      · exact .inr mine
      · refine .inl (HostArm.held_switch read (y := { x with switch_states := zs }) wrote rfl (fun kind at' => ?_) fun _ _ => by
          rw [one, lone]; exact congrArg (replyIn · r) (optionsOf_withInt q.pfc int'))
        change recordIn (recordsOf (qs.val.head?.bind (·.pfc))) r = recordIn (recordsOf (s.queues.val.head?.bind (·.pfc))) r
        rw [one, lone]
        change recordIn (recordsOf (withInt q.pfc int')) r = recordIn (recordsOf q.pfc) r
        rw [after, before]
        exact others r fun eq => mine ⟨eq, kind, at'⟩
    have repliesZ : ∀ m r bit, (HostArm.held { x with switch_states := zs } m r).read bit =
        (HostArm.held x m r).read bit := by
      intro m r bit
      cases kind : m.kind with
      | host => simp only [HostArm.held, kind]
      | switch =>
        simp only [HostArm.held, kind, wrote, List.getElem?_set]
        split
        · rename_i here
          rw [← here, read, ite_eq_left (List.getElem?_eq_some_iff.mp read).1]
          simp only [Option.bind_some, one, lone, List.head?_cons, optionsOf_withInt, SideRecords.read_port]
        · rfl
    have value : gauged (if (true : Bool) then intOf q.pfc else none) (begins x.image port.egress_link packet)
        (x.switch_queue_bytes.val[port.state_slot.val]?.bind (·.val[0]?)) packet now
        (recordIn (recordsOf q.pfc) packet.id.val) =
          some ({ bared int with tx_bytes := int'.tx_bytes }, out.map (·.hops)) := by
      simp only [gauged, ite_true, is, start, atV, atW, before, stamped', Option.bind_some, Option.map_some]
    suffices both : Departed sentBits x y port.state_slot.val s q target packet.id.val
        (some ({ bared int with tx_bytes := int'.tx_bytes }, out.map (·.hops))) ∧
          ∀ m r bit, (HostArm.held y m r).read bit = (HostArm.held x m r).read bit from
      ⟨_, both.1, value.symm, fun no => (by cases no), both.2⟩
    cases out with
    | none =>
      obtain rfl := none' rfl
      clear run
      refine ⟨⟨⟨_, _, rfl, rfl⟩, rfl, singleZ, rowsZ.trans (congrArg _ rowZ),
        fun m r => (heldZ m r).imp_right fun h => ⟨h.1, .inl h.2⟩, fun _ _ no => ?_⟩, repliesZ⟩
      cases (Prod.mk.inj (Option.some.inj no)).2
    | some r =>
      have deliver := some' r rfl
      have titled := named r rfl
      have absentZ : ∀ n ∈ x.image.nodes.val, n.id = target →
          HostArm.Absent sentBits { x with switch_states := zs } (descriptor n) r.payload.val := by
        intro n mem eq
        rw [titled]
        have clear := absent n mem eq
        generalize descriptor n = m at clear ⊢
        obtain ⟨id, k, place⟩ := m
        cases k with
        | host => exact fun R found => clear R found
        | switch =>
          intro R found
          have found : (zs.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image))[place]? = some R := found
          rw [rowsZ, List.getElem?_set] at found
          split at found
          · rename_i eq'
            split at found
            · obtain rfl := Option.some.inj found
              rw [rowZ]
              subst eq'
              exact clear (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) rows0
            · cases found
          · exact clear R found
      obtain ⟨n, mem, aim, D⟩ := HostArm.delivered (sentBits := sentBits) (x := { x with switch_states := zs }) whole singleZ (ordinary rfl) absentZ deliver
      obtain ⟨hs, ss, rfl, form⟩ := D.fields
      refine ⟨⟨⟨_, _, rfl, form⟩, D.rows, D.single, ?_, fun m p => ?_, fun int hops is => ?_⟩, fun m p bit => ?_⟩
      · exact D.switches.trans (rowsZ.trans (congrArg _ rowZ))
      · rcases D.others m p with same | ⟨same, kind, at'⟩
        · rcases heldZ m p with same' | ⟨same', here⟩
          · exact .inl (same.trans same')
          · exact .inr ⟨same', .inl here⟩
        · exact .inr ⟨by rw [same, titled], .inr ⟨n, mem, aim, kind, at'⟩⟩
      · obtain rfl : r.hops = hops := by simpa using (Prod.mk.inj (Option.some.inj is)).2
        exact ⟨n, mem, aim, by rw [← titled]; exact congrArg SideRecords.hops D.held⟩
      · refine Eq.trans ?_ (repliesZ m p bit)
        rcases D.others m p with same | ⟨rfl, kind, at'⟩
        · rw [same]
        · rw [held_at _ kind at', held_at _ kind at', D.held]; rfl

end DispatchProof.SwitchReady
