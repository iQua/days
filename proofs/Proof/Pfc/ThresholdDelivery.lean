import Proof.Pfc.ThresholdMonitor
import Proof.Pfc.Append
import Proof.Time.Channel

namespace PfcControl.Threshold

open Aeneas Aeneas.Std Result RustTime.image RustTime.scalar RustTime.event
open EventProof (Children wire)

/-- Image validation resolves the dedicated channel to the controller and
the upstream logical process. The physical reverse link supplies timing.
Its endpoint IDs may differ from the logical process IDs. -/
structure Routed (channels : Slice RemoteChannel) (parent : Event) (r : Request)
    (lane : Lane) : Prop where
  route : ∃ (channel : RemoteChannel) (reverse : LinkDescriptor),
    channels.val[r.channel]? = some channel ∧ channel.event_kind = .RemoteArrival ∧
    channel.source = parent.target ∧ channel.target.val = lane.target ∧
    channel.link = reverse.id ∧ TimeProof.link reverse = lane.reverse ∧
    reverse.delay_ns 64#u64 = ok (.Ok channel.min_delay_ns)

/-- Projection of the packet table passed by the switch. -/
structure Resident where
  descriptor : PacketDescriptor
  created : Option U64
  transmitters : U64
  terminal : Bool

abbrev Inventory := Nat → Option Resident
abbrev Insert (T : Type) := core.ops.function.FnMut T (PacketDescriptor × U64)
  (core.result.Result Unit ExecutionError)

/-- Contract of the executor's packet insertion callback for every descriptor
and timestamp. It checks identity only. The controller computes the descriptor,
its identity, creation time, error order and whether to call this operation. -/
def Store {T : Type} (put : Insert T) (ctx : T) (table : T → Inventory) : Prop :=
  ∀ packet now,
    if (table ctx packet.id.val).isSome then
      put.call_mut ctx (packet, now) = ok (.Err (.DuplicatePayload packet.id), ctx)
    else ∃ ctx', put.call_mut ctx (packet, now) = ok (.Ok (), ctx') ∧
      table ctx' = Function.update (table ctx) packet.id.val
        (some ⟨packet, some now, 0#u64, false⟩)

def packetView (p : PacketDescriptor) : Option DaysExecutor.PacketDescriptor :=
  match p.kind with
  | .Pfc h => some ⟨p.id.val, p.flow.val, p.size_bytes.val, p.ecn_marked,
      .pfc ⟨h.controlled_link.val, h.priority.val, h.pause⟩⟩
  | _ => none

def Installed (before after : Inventory) (d : Delivery) : Prop :=
  ∃ packet, ∃ now : U64, packetView packet = some d.packet ∧ now.val = d.created ∧
    after = Function.update before d.packet.id (some ⟨packet, some now, 0#u64, false⟩)

/-- Packet insertion precedes the checked arrival time. A time failure
leaves the new packet resident but does not consume a sequence number. -/
def DeliveryView {T : Type} (table : T → Inventory) (ctx ctx' : T) (parent : Event)
    (seq next : U64) (before after : Children) (status : core.result.Result Unit ExecutionError)
    (d : Delivery) : Prop :=
  if d.next ≤ maxWord ∧ d.packet.id ≤ maxWord then
    if (table ctx d.packet.id).isSome then
      (∃ id, id.val = d.packet.id ∧ status = .Err (.DuplicatePayload id)) ∧
        ctx' = ctx ∧ next = seq ∧ after = before
    else Installed (table ctx) (table ctx') d ∧
      if d.frame.now ≤ maxWord then
        status = .Ok () ∧ next.val = d.next ∧
          ∃ child, after.val = before.val ++ [child] ∧ wire child false = d.frame.event
      else status = .Err (.Time .ArrivalOverflow) ∧ next = seq ∧ after = before
  else status = .Err (.PayloadSequenceOverflow parent.target) ∧
    ctx' = ctx ∧ next = seq ∧ after = before

variable {T : Type} {put : Insert T} {ctx ctx' : T} {table : T → Inventory}
  {parent : Event} {seq next : U64} {before after : Children} {d : Delivery}
  {status : core.result.Result Unit ExecutionError} {channels : Slice RemoteChannel}
  {plan : PfcFramePlan} {lane : Lane}

theorem DeliveryView.success_iff
    (view : DeliveryView table ctx ctx' parent seq next before after status d) :
    status = .Ok () ↔ d.canIssue (fun id => (table ctx id).isSome) := by
  unfold DeliveryView at view
  unfold Delivery.canIssue
  split_ifs at view <;> grind

private theorem delay (reverse : LinkDescriptor) (time : U64)
    (run : reverse.delay_ns 64#u64 = ok (.Ok time)) :
    time.val = DaysExecutor.linkDelayNs (TimeProof.link reverse) 64 ∧ 0 < time.val := by
  have exactTime := TimeProof.delay_ns_refines reverse 64#u64
  simp only [TimeProof.Refines, run, show (64#u64).val = 64 from rfl] at exactTime
  split_ifs at exactTime <;> simp at exactTime
  refine ⟨exactTime, ?_⟩
  have rate : 0 < (TimeProof.link reverse).rateBps := by omega
  have positive := TimeProof.ceil_le (8 * 64 * 1000000000) _ 0 rate
  rw [exactTime, DaysExecutor.linkDelayNs, DaysExecutor.serializationTimeNs]
  rw [Nat.zero_mul] at positive
  omega

/-- Even without a resolved channel, no descriptor is supplied to the
store, no cursor is advanced and no child is issued. -/
theorem missing_channel (put : Insert T) (ctx : T) (count : U64)
    (parent : Event) (seq : U64) (children : Children)
    (missing : channels.val[plan.channel_index.val]? = none) :
    pfc.threshold.deliver put plan channels count parent seq ctx children =
      ok (.Err (.UnknownLink plan.header.controlled_link), seq, ctx, children) := by
  simp only [pfc.threshold.deliver, lift, bind_ok, ge_iff_le, UScalar.le_equiv,
    U32.cast_Usize_val_eq, Slice.len_val, Slice.length, List.getElem?_eq_none_iff.mp missing,
    ↓reduceIte]

private theorem append (parent : Event) (target : NodeId) (id : PayloadId) (due seq : U64)
    (children : Children) (room : seq.val < U64.max)
    (later : parent.key.time_ns.val < due.val) (space : children.val.length < Usize.max) :
    ∃ next out, RustTime.scalar.switch.ChildEmission.emit
      ⟨target, .RemoteArrival, id, due⟩ parent.target seq parent children =
        ok (.Ok (), next, out) ∧ next.val = seq.val + 1 ∧
      ∃ child, out.val = children.val ++ [child] ∧ wire child false =
        ⟨⟨due.val, DaysExecutor.eventPhase .remoteArrival, parent.target.val, seq.val⟩,
          target.val, .remoteArrival, id.val, false⟩ := by
  let proposal : Event := ⟨{ parent.key with time_ns := due }, target, .RemoteArrival, id⟩
  rw [Switch.emit_eq parent proposal seq children]
  obtain ⟨next, phase, advance, _, hp, run⟩ := EventProof.emit_exact parent proposal seq children room
  have ordered : EventProof.key parent.key <
      EventProof.key (EventProof.stamped parent proposal seq phase).key := Or.inl later
  dsimp only at run
  rw [ite_eq_left ordered, ite_eq_left space] at run
  obtain ⟨out, done, val⟩ := run
  refine ⟨_, _, done, advance, _, val, ?_⟩
  simp only [wire, EventProof.stamped, EventProof.key, hp, proposal, EventProof.kind]

/-- The real transmission path from a computed frame plan through the
checked node-strided identity, packet insertion, reverse lane, stamped
remote arrival and append. Neither freshness nor word space is assumed. -/
theorem deliver_refines (route : Routed channels parent (request plan) lane)
    (store : Store put ctx table) (count seq : U64) (children : Children)
    (space : children.val.length < Usize.max) :
    let d := deliver (request plan) lane parent.target.val count.val parent.key.time_ns.val seq.val
    ∃ status next ctx' out, pfc.threshold.deliver put plan channels count parent seq ctx children =
      ok (status, next, ctx', out) ∧ DeliveryView table ctx ctx' parent seq next children out status d := by
  intro d
  obtain ⟨c, reverse, lookup, _, _, target, _, descriptor, time⟩ := route.route
  change channels.val[plan.channel_index.val]? = some c at lookup
  have index : plan.channel_index.val < channels.val.length :=
    List.getElem?_eq_some_iff.mp lookup |>.choose
  obtain ⟨delayTime, positive⟩ := delay reverse _ time
  rw [descriptor] at delayTime
  have due : d.frame.now = parent.key.time_ns.val + c.min_delay_ns.val := by rw [delayTime]; rfl
  have payload := EventProof.from_node_sequence_refines parent.target count seq
  dsimp only at payload
  have fits : (d.next ≤ maxWord ∧ d.packet.id ≤ maxWord) ↔
      seq.val < U64.max ∧ parent.target.val + count.val * seq.val ≤ U64.max := by
    rw [show maxWord = U64.max from U64.max_eq.symm]
    exact Iff.rfl
  simp only [pfc.threshold.deliver, lift, bind_ok, ge_iff_le, UScalar.le_equiv,
    U32.cast_Usize_val_eq, Slice.len_val, Slice.length, Nat.not_le_of_lt index, ↓reduceIte,
    Slice.index_usize, Slice.getElem?_Usize_eq, lookup]
  split at payload
  case isFalse =>
    rename_i full
    simp only [payload, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine ⟨_, _, _, _, rfl, ?_⟩
    rw [DeliveryView, ite_eq_right (mt fits.mp full)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case isTrue =>
    rename_i room
    obtain ⟨id, run, value⟩ := payload
    let packet : PacketDescriptor := ⟨id, plan.flow, 64#u64, false, .Pfc plan.header⟩
    have key : packet.id.val = d.packet.id := value
    have write := store packet parent.key.time_ns
    simp only [run, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases duplicate : (table ctx d.packet.id).isSome
    · rw [ite_eq_left (show (table ctx packet.id.val).isSome from key.symm ▸ duplicate)] at write
      dsimp only [packet] at write
      simp only [write, bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, _, _, _, rfl, ?_⟩
      rw [DeliveryView, ite_eq_left (fits.mpr room), ite_eq_left duplicate]
      exact ⟨⟨id, value, rfl⟩, rfl, rfl, rfl⟩
    rw [ite_eq_right (show ¬(table ctx packet.id.val).isSome from key.symm ▸ duplicate)] at write
    obtain ⟨ctx', putPacket, installed⟩ := write
    have saved : Installed (table ctx) (table ctx') d := by
      refine ⟨packet, parent.key.time_ns, ?_, rfl, by rw [← key]; exact installed⟩
      simp only [packetView, packet, value, d, deliver, request]
      rfl
    dsimp only [packet] at putPacket
    simp only [putPacket, bind_ok, uncurry]

    have checked := U64.checked_add_bv_spec parent.key.time_ns c.min_delay_ns
    cases add : U64.checked_add parent.key.time_ns c.min_delay_ns with
    | none =>
      rw [add] at checked
      have late : ¬d.frame.now ≤ maxWord := by
        rw [due, show maxWord = U64.max from U64.max_eq.symm]
        exact Nat.not_le_of_gt checked
      simp only [bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, _, _, _, rfl, ?_⟩
      rw [DeliveryView, ite_eq_left (fits.mpr room), ite_eq_right duplicate, ite_eq_right late]
      exact ⟨saved, rfl, rfl, rfl⟩
    | some arrival =>
      rw [add] at checked
      have stamp : arrival.val = d.frame.now := checked.2.1.trans due.symm
      have inTime : d.frame.now ≤ maxWord := by
        rw [due, show maxWord = U64.max from U64.max_eq.symm]
        exact checked.1
      obtain ⟨next, out, sent, advance, child, suffix, event⟩ :=
        append parent c.target id arrival seq children room.1 (by omega) space
      simp only [bind_ok,
        sent, uncurry]
      refine ⟨_, _, _, _, rfl, ?_⟩
      rw [DeliveryView, ite_eq_left (fits.mpr room), ite_eq_right duplicate, ite_eq_left inTime]
      refine ⟨saved, rfl, advance, child, suffix, ?_⟩
      rw [event, stamp, target, value]
      rfl

/-- Compose a monitor output with transmission. The actual control plan is
forced by the specified edge, including its flow and controlled link. -/
theorem Output.transmit {i j : Option PfcIngressState} {p : Usize} {h : p.val < 8}
    {actual : Signals} {u : Update} {r : Request}
    (out : Output i j p h actual u) (edge : u.record.bind Record.request = some r)
    (route : Routed channels parent r lane) (store : Store put ctx table)
    (count seq : U64) (children : Children) (space : children.val.length < Usize.max) :
    let d := deliver r lane parent.target.val count.val parent.key.time_ns.val seq.val
    ∃ plan status next ctx' result, actual.1 = some plan ∧ request plan = r ∧
      pfc.threshold.deliver put plan channels count parent seq ctx children =
        ok (status, next, ctx', result) ∧
      DeliveryView table ctx ctx' parent seq next children result status d := by
  obtain ⟨plan, chosen, rfl⟩ := Option.map_eq_some_iff.mp (out.frame.trans edge)
  obtain ⟨status, next, ctx', result, run, sent⟩ := deliver_refines route store count seq children space
  exact ⟨plan, status, next, ctx', result, chosen, rfl, run, sent⟩

end PfcControl.Threshold
