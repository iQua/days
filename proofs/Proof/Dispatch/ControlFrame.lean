import Proof.Dispatch.HostArm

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

/-- The packet of a PFC frame. -/
def pfcPacket (plan : scalar.PfcFramePlan) (id : event.PayloadId) : image.PacketDescriptor :=
  ⟨id, plan.flow, 64#u64, false, .Pfc plan.header⟩

/-- The arrival of a control packet over `channel`. -/
def arrivalOf (channel : image.RemoteChannel) (parent : Raw) (seq : U64) (id : event.PayloadId) (at' : U64) : Raw :=
  { key := { time_ns := at', phase := 0#u16, origin_node := parent.target, origin_seq := seq }
    target := channel.target, kind := .RemoteArrival, payload := id }

/-- **The frame of a PFC plan**, sent from cursor `seq`. -/
def pfcFrame (net : image.SimulationImage) (plan : scalar.PfcFramePlan) (parent : Raw) (seq : U64) :
    Option Recorded := do
  let channel ← net.channels.val[plan.channel_index.val]?
  let count ← nodes net
  let id ← (result (event.PayloadId.from_node_sequence parent.target count seq)).join
  let at' ← U64.checked_add parent.key.time_ns channel.min_delay_ns
  return ⟨arrivalOf channel parent seq id at', none, false⟩

/-- The frame of the plan, if there is one, with its packet. -/
def frameOf (net : image.SimulationImage) (plan : Option scalar.PfcFramePlan) (parent : Raw) (seq : U64) :
    Option (Recorded × image.PacketDescriptor) :=
  plan.bind fun plan => (pfcFrame net plan parent seq).map fun f => (f, pfcPacket plan f.event.payload)

/-- The packet store with the frame's packet. -/
def joined (parent : Raw) (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) :
    Option (Recorded × image.PacketDescriptor) → StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)
  | none => table
  | some (r, d) => table.put r.event.payload.val ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩

/-- One more packet fits into every layout of the packets stored in `x`. It holds
    while fewer than `2^30` packets are stored. -/
def Roomy (x : Rust) : Prop := ∀ ps, Stored ps →
  (∀ p, (entries ps p).isSome = (entries x.packets p).isSome) → StoreProof.storeRoom ps

/-- What the call that sent `frame` did to the packet store. -/
def Enters (before after : packet_store.PacketStore scalar.ResidentPacket) (id : event.PayloadId)
    (packet : image.PacketDescriptor) (time : U64) : Prop :=
  entries before id.val = none ∧ Stored after ∧
    entries after = (entries before).put id.val ⟨packet, some time.val, ⟨0, false⟩⟩

/-- **A PFC frame that was sent.** -/
theorem delivered {net : image.SimulationImage} {plan : scalar.PfcFramePlan} {count cursor next : U64}
    {parent : Raw} {ps ps' : packet_store.PacketStore scalar.ResidentPacket}
    {before out : alloc.vec.Vec Raw} {channels : Slice image.RemoteChannel}
    (channels' : channels.val = net.channels.val) (count' : nodes net = some count)
    (inv : Stored ps) (room : ∀ p, StoreProof.storeView ps p = none → StoreProof.storeRoom ps)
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
  have at' : net.channels.val[plan.channel_index.val]? = some channel := by
    rw [← channels']
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq] at read
    cases h : channels.val[plan.channel_index.val]? <;> rw [h] at read
    · simp at read
    · cases same read; rfl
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
  have spec := StoreProof.shipped_enter ps inv (pfcPacket plan id) (some parent.key.time_ns) plan.flow (room _)
  unfold StoreSpec.enter at spec
  cases free : entries ps id.val with
  | some e =>
    simp only [entries, pfcPacket] at free spec
    rw [free] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (enter.symm.trans ran)
  | none =>
  simp only [entries, pfcPacket] at free spec
  rw [free] at spec
  obtain ⟨t, ran, kept, view⟩ := spec
  cases same (enter.symm.trans ran)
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
  obtain ⟨phase, named, wrote⟩ := emitted_one rfl emit
  obtain rfl : phase = 0#u16 := UScalar.eq_of_val_eq named
  refine ⟨⟨arrivalOf channel parent cursor id due, none, false⟩, ?_, wrote, free, kept, view⟩
  simp [pfcFrame, at', count', made, add]

end DispatchProof.ControlFrame
