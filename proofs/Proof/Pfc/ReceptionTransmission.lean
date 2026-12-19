import Proof.Pfc.SwitchEffects
import Proof.Pfc.ReceptionSwitch

/-!
The descriptor installed for a reverse edge is the one read at reception.
Across T11 we require preservation of the event and that descriptor only.
Scalar retains the creation time. A CPU envelope carries just the event
and descriptor, and a new local resident starts without a source time.
The reception proof uses the receiving owner's own transmitter count.
-/

namespace PfcControl

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open EventProof (Children wire)
open LeanGuard.Days.Semantics

namespace Threshold

open LeanGuard.Days.LinkReplay (Monitor)

private theorem request_source {s : Trigger} {m : Monitor} {move : Movement}
    {amount : Nat} {r : Request}
    (edge : (change s m move amount).record.bind Record.request = some r) :
    r.header.controlledLink = s.link ∧ r.flow = s.flow ∧
      (some m).map Monitor.channel = some r.channel := by
  simp only [change, Option.bind, Record.request, Option.map_eq_some_iff] at edge
  obtain ⟨_, _, rfl⟩ := edge
  exact ⟨rfl, rfl, rfl⟩

/-- Routing the reverse lane does not choose the controlled forward link.
The monitor supplies the lane number and the triggering arrival supplies
the controlled link and flow. -/
theorem arrival_source {ε : Type} {s : Trigger} {m : Option Monitor} {r : Request}
    {policy : Except ε Aqm.Action} {result : Arrival}
    (run : arrive s m policy = .ok result)
    (edge : result.update.record.bind Record.request = some r) :
    r.header.controlledLink = s.link ∧ r.flow = s.flow ∧
      m.map Monitor.channel = some r.channel := by
  unfold arrive at run
  split at run
  · cases run; cases edge
  cases policy with
  | error error => cases run
  | ok choice =>
    cases run
    cases m with
    | none => cases edge
    | some current =>
      simp only at edge
      split at edge
      · cases edge
      · exact request_source edge

/-- A service edge refers to the served packet's trigger, which may
differ from the token that made service ready. -/
theorem drain_source {s : Trigger} {m : Option Monitor} {r : Request} {u : Update}
    (run : drain s m = some u) (edge : u.record.bind Record.request = some r) :
    r.header.controlledLink = s.link ∧ r.flow = s.flow ∧
      m.map Monitor.channel = some r.channel := by
  cases m with
  | none => cases run; cases edge
  | some current =>
    rw [drain] at run
    split_ifs at run <;> cases run
    · cases edge
    · exact request_source edge

variable {table : Inventory} {child arrival : Event} {header : PfcHeader} {d : Delivery}

theorem Transmission.control (sent : Transmission table child header d)
    (bound : d.frame.header.priority < 8) : Reception.Control child header d.frame :=
  ⟨sent.frame.event, congrArg DaysExecutor.PfcHeader.controlledLink sent.frame.header,
    congrArg DaysExecutor.PfcHeader.priority sent.frame.header,
    congrArg DaysExecutor.PfcHeader.pause sent.frame.header, bound⟩

/-- The receiving handler obtains the header from its own packet lookup.
No hypothesis about controller, class, command or successful lookup is
needed in addition to the two projection equalities. -/
theorem Transmission.forwarded {packets : Reception.Packets}
    (sent : Transmission table child header d) (bound : d.frame.header.priority < 8)
    (event : wire arrival false = wire child false)
    (descriptor : (packets arrival.payload).map Reception.Resident.descriptor =
      (table child.payload.val).map Resident.descriptor) :
    Reception.Control arrival header d.frame ∧
      (∀ o : Owner, ∃ h, RustTime.model.resolve_transition (EventProof.rustRole o.role) arrival.kind =
        ok (some h) ∧ EventProof.handler h = (o.role, .remoteArrival)) ∧
      ∃ localPacket, packets arrival.payload = some localPacket ∧
        localPacket.descriptor.id = arrival.payload ∧ localPacket.descriptor.kind = .Pfc header ∧
        packetView localPacket.descriptor = some d.packet := by
  obtain ⟨packet, created, present, id, kind, view, _⟩ := sent.packet
  have ctrl := sent.control bound
  refine ⟨{ ctrl with frame := event.trans ctrl.frame },
    fun o => arrival_supported o d.frame arrival (event.trans ctrl.frame), ?_⟩
  have same : child.payload = arrival.payload :=
    UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.payload event.symm)
  rw [present] at descriptor
  cases slot : packets arrival.payload with
  | none => simp [slot] at descriptor
  | some entry =>
    have actual : entry.descriptor = packet := by simpa [slot] using descriptor
    exact ⟨entry, rfl, actual ▸ id.trans same, actual ▸ kind, actual ▸ view⟩

end Threshold

namespace Switch

variable {T : Type} {table : T → Threshold.Inventory} {ctx ctx' : T} {lanes : ChannelMap}
  {e : Event} {count seq next : U64} {before after : Children} {s : SwitchRole.Suffix}
  {u : Threshold.Update} {trigger : Threshold.Trigger} {m : Option LeanGuard.Days.LinkReplay.Monitor}
  {r : Threshold.Request}

/-- The first appended child and its installed packet supply the common
control input. The priority bound follows from the triggering packet. -/
theorem Publication.control
    (published : Publication table ctx ctx' lanes e count seq next before after (.Ok ())
      (u.record.bind Threshold.Record.request) s)
    (crossing : Threshold.Edges trigger m u) (priority : trigger.priority < 8)
    (edge : u.record.bind Threshold.Record.request = some r) :
    let d := delivery lanes e count seq r
    ∃ child header, after.val[before.val.length]? = some child ∧
      Threshold.Transmission (table ctx') child header d ∧ Reception.Control child header d.frame := by
  obtain ⟨child, header, first, sent⟩ := published.success.2.2 r edge
  have bound : r.header.priority < 8 := (crossing.signal r edge).1 ▸ priority
  exact ⟨_, _, first, sent, sent.control bound⟩

end Switch

namespace Reception

variable {arrival : Event} {header : PfcHeader} {f : Frame} {p : Port} {o : Owner}

/-- Both the host proposal and the switch proposal are instances of
`step`. Retirement consumes the incoming control on deferred failures as
well as successes. Other resident entries are unchanged. -/
theorem Delivered.retire {B : Type} {before after : Projection B} {written : List Row}
    {status : Status} {packet : Resident}
    (applied : Delivered (step o p f) written before after status)
    (input : Control arrival header f) (resident : before.packets arrival.payload = some packet) :
    Exit f.node ((step o p f).failure.map Error.deferred) status ∧
      after.packets arrival.payload =
        (if packet.transmitters.val = 0 then none else some { packet with terminal := true }) ∧
      ∀ id, id ≠ arrival.payload → after.packets id = before.packets id := by
  obtain ⟨_, id, _, identity, write, status⟩ := applied.row
  have payload : arrival.payload.val = f.payload := congrArg DaysExecutor.Event.payload input.frame
  have same : id = arrival.payload := UScalar.eq_of_val_eq (identity.trans payload.symm)
  subst id
  refine ⟨?_, ?_, ?_⟩
  · rw [resident] at status
    exact status
  · simp [write, Projection.consume, Projection.append, consumed, resident]
  · intro q ne
    have diff : q.val ≠ arrival.payload.val := fun eq => ne (UScalar.eq_of_val_eq eq)
    simp [write, Projection.consume, Projection.append, consumed, diff]

/-- Each caller's persistent controller array supplies the next
selection's eight counts. The physical slot changes only for the
addressed priority and only for the controller that sent the child. -/
theorem State.next {S : Type} {ops : pfc.reception.Controllers S} {ids : S → List NodeId}
    {prior current : Sets S} {busy : Option PayloadId} {ready : Bool} {cursor : U64}
    (state : State ids current busy ready cursor (committed p (step o p f)))
    (lib : Ordered ops ids) (initial : Holds ids prior p.mask) (input : Control arrival header f) :
    Counts ops current (f.maskAfter p.mask) ∧
      ∀ i : Nat, i < 8 → ∃ s, current.val[i]? = some s ∧
        ∀ a : Nat, a ∈ (ids s).map (·.val) ↔
          if i = f.header.priority ∧ a = f.controller then f.header.pause = true
          else a ∈ p.mask.getD i [] := by
  refine ⟨state.mask.counts lib, ?_⟩
  intro i small
  obtain ⟨s, slot, members⟩ := state.mask i small
  refine ⟨s, slot, ?_⟩
  intro a
  rw [members]
  change a ∈ (step o p f).port.mask.getD i [] ↔ _
  by_cases hit : i = f.header.priority
  · subst i
    simpa only [true_and] using step_controller_mem o p f a (initial.strict lib _ input.bound).nodup
  · simp [step_other_priority o p f hit, hit]

end Reception

end PfcControl
