import Proof.Dispatch.OnSpec.PfcArrival

/-! # Projecting a physical gate write back to the base and PFC queues -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive
open PfcControl.Threshold (Update)
open PfcControl.SwitchRole (Traffic)
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

/-- Resolve the incoming hop both where the monitor charges the packet
    and where it will be read back from a waiting copy. -/
structure Ingress (via : HostArm.Paths) (v : View) (a : Raw)
    (q : image.SwitchQueueState) (d : image.PacketDescriptor)
    (flow : image.FlowDescriptor) (link : event.LinkId) : Prop where
  identity : d.id = a.payload
  known : HostArm.flowOf v.privateState.rest.net d.flow = some flow
  attached : q.egress_link.isSome
  entered : enteredOver v.privateState.rest.net (via d.id) a.target q.egress_link flow d.kind = some link
  saved : incoming via v.privateState.rest.net q d = some link.val

abbrev arrivalPacket (q : image.SwitchQueueState) (d : image.PacketDescriptor) :=
  QueueRole.onEntry q.drop_mark d

theorem entry_fields (q : image.SwitchQueueState) (d : image.PacketDescriptor) :
    (arrivalPacket q d).payload = d.id.val ∧ (arrivalPacket q d).bytes = d.size_bytes.val := by
  unfold arrivalPacket
  cases q.drop_mark <;> exact ⟨rfl, rfl⟩

variable {st : State} {sw : AdaptiveSpec.Switch} {n : Node} {via : HostArm.Paths}
    {a : Raw} {v w : View} {b : Landing Kept} {act : QueueSpec.Action} {u : Update}
    {q after : image.SwitchQueueState} {d : image.PacketDescriptor}
    {flow : image.FlowDescriptor} {link : event.LinkId} {time : Option Nat}

def arrived (q : image.SwitchQueueState) (d : image.PacketDescriptor) (flow : image.FlowDescriptor)
    (link : event.LinkId) : Traffic :=
  entering (arrivalPacket q d) d.flow.val (PfcControl.Admission.packetClass flow d.kind) link.val

theorem Ingress.recorded (input : Ingress via v a q d flow link) :
    traffic via v.privateState.rest.net q (a.payload.val, some (time, {d with ecn_marked := false})) =
      arrived q d flow link := by
  have known : flowAt v.privateState.rest.net d.flow = some flow := input.known
  have saved : incoming via v.privateState.rest.net q {d with ecn_marked := false} = some link.val :=
    input.saved
  simp only [traffic, sizeOfCopy, HostArm.seenClass, known, saved, Option.bind_some, Option.map_some,
    Option.getD_some, arrived, entering, (entry_fields q d).1, (entry_fields q d).2, ← input.identity]

theorem joined_fields {net : image.SimulationImage} {line : List Seen} {now : U64}
    {id : event.NodeId} {i : Nat} (joined : SwitchArrive.joined net q line d now id = some (i, after)) :
    after.egress_link = q.egress_link ∧ after.pfc = q.pfc := by
  unfold SwitchArrive.joined at joined
  split at joined
  · cases joined; exact ⟨rfl, rfl⟩
  · split at joined
    · cases joined; exact ⟨rfl, rfl⟩
    · cases joined
  · cases joined; exact ⟨rfl, rfl⟩

/-- The queue and monitor fields common to both admission paths. -/
structure Written (v : View) (q : image.SwitchQueueState) (d : image.PacketDescriptor)
    (t : Traffic) (act : QueueSpec.Action) (wake : Bool) (u : Update) (b : Landing Kept) : Prop where
  place : b.place.isSome = QueueSpec.kept act
  copy : b.place.isSome → ∃ time, b.seen = some (time, {d with ecn_marked := false})
  mark : b.mark = decide (act = .mark)
  wake : b.wake = (v.privateState.wake || wake)
  count : b.rest.dropped.val = v.privateState.rest.dropped.val + (if act = .drop then 1 else 0)
  output : ∃ after, b.rest.queues = [after] ∧ after.egress_link = q.egress_link ∧ held after = held q ∧
    ∀ l i, monitor after l i = if t.incoming = some l ∧ i = t.priority then u.state else monitor q l i

private theorem fit {q : image.SwitchQueueState} {via : HostArm.Paths}
    (length : v.privateState.waiting.length = v.serviceQueue.length) :
    (waiting via q v).length = v.serviceQueue.length := by
  simp [waiting, copies, length]

theorem inserted (source : Ingress via v a q d flow link) (post : Applied v w a b)
    (length : v.privateState.waiting.length = v.serviceQueue.length)
    (within : ∀ i, b.place = some i → i ≤ v.serviceQueue.length)
    (same : after.egress_link = q.egress_link)
    (pos : b.place.isSome = QueueSpec.kept act)
    (copy : b.place.isSome → ∃ time, b.seen = some (time, {d with ecn_marked := false})) :
    AdaptivePfcSpec.join act (waiting via q v) (b.place.getD 0) (arrived q d flow link) =
      some (waiting via after w) := by
  unfold AdaptivePfcSpec.join
  rw [← pos]
  cases where' : b.place with
  | none => rw [post.kept where' same]; rfl
  | some i =>
    obtain ⟨_, entry⟩ := copy (by rw [where']; rfl)
    have fits := within i where'
    rw [post.joined where' same fits length, entry, source.recorded]
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      fit length, fits]

end DispatchProof.OnSpec.Adaptive.Pause
