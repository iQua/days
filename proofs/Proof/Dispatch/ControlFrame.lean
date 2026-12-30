import Proof.Dispatch.HostArm
import Proof.PacketStore.Shipped2

/-! # The control frame that an LP sends

A pause or a resume of PFC and a returned credit are packets that a switch
creates. The shipped code makes the id from the LP's event cursor, stores the
packet and emits its arrival at the LP on the other end of the link. This file
says what a successful call did, for all callers. -/

namespace DispatchProof.ControlFrame

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

abbrev Stored := StoreProof.StoreInv StoreProof.payloadOf
abbrev entries := StoreProof.specOf StoreProof.storeView

/-- What `m` returns, if it returns. -/
def result {α : Type} (m : Result α) : Option α := match m.match with
  | .ok a => some a
  | _ => none

@[simp] theorem result_ok {α : Type} (a : α) : result (ok a) = some a := rfl

/-- The number of nodes, as the shipped code computes it. -/
def nodes (net : image.SimulationImage) : Option U64 := result do
  let r ← U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len net.nodes)
  lift (core.result.Result.unwrap_or r core.num.U64.MAX)

/-- The count is the number of LPs. -/
theorem _root_.DispatchProof.HostArm.nodes_total {net : image.SimulationImage} {count : U64} (run : nodes net = some count) :
    count.val = net.nodes.val.length := by
  unfold nodes U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from at run
  simp only [lift, bind_ok, result_ok, Option.some.injEq] at run
  subst run
  have : net.nodes.val.length ≤ Usize.max := net.nodes.property
  simp [core.result.Result.unwrap_or, U64.ofNatCore]

/-- The packet of a PFC frame. -/
def pfcPacket (plan : scalar.PfcFramePlan) (id : event.PayloadId) : image.PacketDescriptor :=
  ⟨id, plan.flow, 64#u64, false, .Pfc plan.header⟩

/-- The arrival of a control packet over `channel`. -/
def arrivalOf (channel : image.RemoteChannel) (parent : Raw) (seq : U64) (id : event.PayloadId) (at' : U64) : Raw :=
  { key := { time_ns := at', phase := 0#u16, origin_node := parent.target, origin_seq := seq }
    target := channel.target, kind := .RemoteArrival, payload := id }

/-- **The arrival of a control packet** over the channel `index`, sent from cursor `seq`. -/
def sentOver (net : image.SimulationImage) (index : U32) (parent : Raw) (seq : U64) : Option Recorded := do
  let channel ← net.channels.val[index.val]?
  let count ← nodes net
  let id ← (result (event.PayloadId.from_node_sequence parent.target count seq)).join
  let at' ← U64.checked_add parent.key.time_ns channel.min_delay_ns
  return ⟨arrivalOf channel parent seq id at', none, false⟩

/-- **The frame of a PFC plan**, sent from cursor `seq`. -/
abbrev pfcFrame (net : image.SimulationImage) (plan : scalar.PfcFramePlan) (parent : Raw) (seq : U64) :
    Option Recorded := sentOver net plan.channel_index parent seq

/-- The packet of returned credits. -/
def creditPacket (plan : scalar.CreditReturnPlan) (id : event.PayloadId) : image.PacketDescriptor :=
  ⟨id, plan.flow, image.CREDIT_RETURN_FRAME_BYTES, false, .CreditReturn plan.header⟩

/-- The credit frame of the plan, if there is one, with its packet. -/
def returnOf (net : image.SimulationImage) (plan : Option scalar.CreditReturnPlan) (parent : Raw) (seq : U64) :
    Option (Recorded × image.PacketDescriptor) :=
  plan.bind fun plan => (sentOver net plan.channel_index parent seq).map fun f => (f, creditPacket plan f.event.payload)

/-- The frame of the plan, if there is one, with its packet. -/
def frameOf (net : image.SimulationImage) (plan : Option scalar.PfcFramePlan) (parent : Raw) (seq : U64) :
    Option (Recorded × image.PacketDescriptor) :=
  plan.bind fun plan => (pfcFrame net plan parent seq).map fun f => (f, pfcPacket plan f.event.payload)

/-- The packet store with the frame's packet. -/
def joined (parent : Raw) (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) :
    Option (Recorded × image.PacketDescriptor) → StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)
  | none => table
  | some (r, d) => table.put r.event.payload.val ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩

/-- What the call that sent `frame` did to the packet store. -/
def Enters (before after : packet_store.PacketStore scalar.ResidentPacket) (id : event.PayloadId)
    (packet : image.PacketDescriptor) (time : U64) : Prop :=
  entries before id.val = none ∧ Stored after ∧
    entries after = (entries before).put id.val ⟨packet, some time.val, ⟨0, false⟩⟩ ∧ SwitchArm.saved after = SwitchArm.saved before

/-- **A control packet that was sent**, from the steps of the shipped code: it makes the id,
    stores the packet and emits the arrival. -/
theorem sent_over {net : image.SimulationImage} {index : U32} {count cursor next due : U64} {id : event.PayloadId}
    {parent : Raw} {ps ps' : packet_store.PacketStore scalar.ResidentPacket}
    {before out : alloc.vec.Vec Raw} {channels : Slice image.RemoteChannel} {channel : image.RemoteChannel}
    {packet : image.PacketDescriptor} (channels' : channels.val = net.channels.val) (count' : nodes net = some count)
    (inv : Stored ps)
    (named : packet.id = id)
    (read : Slice.index_usize channels (UScalar.cast .Usize index) = ok channel)
    (made : event.PayloadId.from_node_sequence parent.target count cursor = ok (some id))
    (enter : scalar.residency.enter packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore ps
      packet (some parent.key.time_ns) = ok (.Ok (), ps'))
    (add : U64.checked_add parent.key.time_ns channel.min_delay_ns = some due)
    (emit : scalar.switch.ChildEmission.emit
      { target := channel.target, kind := .RemoteArrival, payload := id, time_ns := due }
      parent.target cursor parent before = ok (.Ok (), next, out)) :
    ∃ frame, sentOver net index parent cursor = some frame ∧ frame.event.payload = id ∧
      EventProof.Wrote parent frame.event cursor before next out ∧ Enters ps ps' id packet parent.key.time_ns := by
  subst named
  have at' : net.channels.val[index.val]? = some channel := by
    rw [← channels']
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq] at read
    cases h : channels.val[index.val]? <;> rw [h] at read
    · simp at read
    · cases same read; rfl
  have spec := StoreProof.shipped_enter_returned ps inv packet (some parent.key.time_ns) packet.flow enter
  have lengths := SwitchArm.enter_saved inv enter
  unfold StoreSpec.enter at spec
  cases free : entries ps packet.id.val with
  | some e =>
    simp only [entries] at free spec
    rw [free] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (enter.symm.trans ran)
  | none =>
  simp only [entries] at free spec
  rw [free] at spec
  obtain ⟨t, ran, kept, view⟩ := spec
  cases same (enter.symm.trans ran)
  obtain ⟨phase, named, wrote⟩ := emitted_one rfl emit
  obtain rfl : phase = 0#u16 := UScalar.eq_of_val_eq named
  refine ⟨⟨arrivalOf channel parent cursor packet.id due, none, false⟩, ?_, rfl, wrote, free, kept, view, lengths⟩
  simp [sentOver, at', count', made, add]

/-- **A PFC frame that was sent.** -/
theorem delivered {net : image.SimulationImage} {plan : scalar.PfcFramePlan} {count cursor next : U64}
    {parent : Raw} {ps ps' : packet_store.PacketStore scalar.ResidentPacket}
    {before out : alloc.vec.Vec Raw} {channels : Slice image.RemoteChannel}
    (channels' : channels.val = net.channels.val) (count' : nodes net = some count)
    (inv : Stored ps)
    (run : scalar.pfc.threshold.deliver
      packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore plan channels count
      parent cursor ps before = ok (.Ok (), next, ps', out)) :
    ∃ frame, pfcFrame net plan parent cursor = some frame ∧
      EventProof.Wrote parent frame.event cursor before next out ∧
      Enters ps ps' frame.event.payload (pfcPacket plan frame.event.payload) parent.key.time_ns := by
  unfold scalar.pfc.threshold.deliver at run
  simp only [lift, bind_ok] at run
  split at run
  · cases same run
  obtain ⟨channel, read, run⟩ := bound run
  obtain ⟨o, made, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some id =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, ps1⟩, enter, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  cases add : U64.checked_add parent.key.time_ns channel.min_delay_ns with
  | none =>
    rw [add] at run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some due =>
  rw [add] at run
  simp only [bind_ok] at run
  obtain ⟨_, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, last, out'⟩, emit, run⟩ := bound run
  cases same run
  obtain ⟨frame, spoke, named, wrote, enters⟩ :=
    sent_over (packet := pfcPacket plan id) channels' count' inv rfl read made enter add emit
  exact ⟨frame, spoke, wrote, by rw [named]; exact enters⟩

/-- **A credit frame that was sent**, before the rest of the call's children. -/
theorem delivered_return {net : image.SimulationImage} {plan : scalar.CreditReturnPlan} {count cursor last : U64}
    {parent : Raw} {ps ps' : packet_store.PacketStore scalar.ResidentPacket} {suffix : scalar.pfc.egress.Suffix}
    {before out : alloc.vec.Vec Raw} {channels : Slice image.RemoteChannel}
    (channels' : channels.val = net.channels.val) (count' : nodes net = some count)
    (inv : Stored ps)
    (run : scalar.credit.publish packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore
      parent (some plan) suffix channels count cursor ps before = ok (.Ok (), last, ps', out)) :
    ∃ frame next mid, sentOver net plan.channel_index parent cursor = some frame ∧
      EventProof.Wrote parent frame.event cursor before next mid ∧
      suffix.emit parent next mid = ok (.Ok (), last, out) ∧
      Enters ps ps' frame.event.payload (creditPacket plan frame.event.payload) parent.key.time_ns := by
  unfold scalar.credit.publish at run
  simp only [lift, bind_ok] at run
  split at run
  · cases same run
  obtain ⟨channel, read, run⟩ := bound run
  obtain ⟨o, made, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some id =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, ps1⟩, enter, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  cases add : U64.checked_add parent.key.time_ns channel.min_delay_ns with
  | none =>
    rw [add] at run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some due =>
  rw [add] at run
  simp only [bind_ok] at run
  obtain ⟨_, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, next, mid⟩, emit, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  obtain ⟨_, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, last', out'⟩, rest, run⟩ := bound run
  cases same run
  obtain ⟨frame, spoke, named, wrote, enters⟩ :=
    sent_over (packet := creditPacket plan id) channels' count' inv rfl read made enter add emit
  exact ⟨frame, next, mid, spoke, wrote, rest, by rw [named]; exact enters⟩

end DispatchProof.ControlFrame
