import Proof.Dispatch.OnSpec.FalconRows

/-! # The children of a Falcon service decision -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}

open ServiceProof
variable {o : Shipment} {link : image.LinkDescriptor} {place : Usize} {token : event.PayloadId}
  {class' : U8} {count : U64} {port : Option image.HostPfcState} {model : SimulationImage Rows}
  {write : U64 → image.PacketDescriptor → image.PacketDescriptor} {marks : Mark}
  {target front due dest next : U64}

abbrev shipment (model : SimulationImage Rows) (slot : Nat) (a : Raw) (seq : U64)
    (input : RoleState Rows .host) (o : Shipment)
    (write : U64 → image.PacketDescriptor → image.PacketDescriptor) (place : Usize)
    (link : image.LinkDescriptor) (token : event.PayloadId) (port : Option image.HostPfcState)
    (target front due dest next : U64) : TransitionResult Rows .host :=
  let D := o.draft write input.privateState.rest a place link token port target
  built model (n := ⟨a.target.val, .host, slot⟩) a seq.val input.privateState
    input.serviceQueue input.marked D (servicePair (D.service a front) due dest next)

theorem service_children (keep : (write a.key.time_ns o.packet).id = o.packet.id)
    (data : (model.packetIdentity o.packet.id.val).kind = .data) :
    ServiceDecisionChildrenMatch model (shipment model slot a seq input o write place link token port target front due dest next) := by
  let D := o.draft write input.privateState.rest a place link token port target
  let r := shipment model slot a seq input o write place link token port target front due dest next
  let pair := servicePair (D.service a front) due dest next
  have lane : (model.packetIdentity (D.service a front).payload.val).kind.deliveryLane = some .service := by
    change (model.packetIdentity (write a.key.time_ns o.packet).id.val).kind.deliveryLane = _
    rw [keep, data]; rfl
  have bare := (service_decision (D.service a front) due dest next model lane
    {r with children := pair.map Recorded.wire} rfl).mpr rfl
  have skip (f : DaysExecutor.Event → Bool) (timer : ∀ e : DaysExecutor.Event,
      e.kind = .pacingTimer ∨ e.kind = .retransmissionTimeout → f e = false) :
      r.children.filter f = (pair.map Recorded.wire).filter f := by
    change (emits a seq.val (asks a.target token o.new.tick o.new.deadline) ++ pair.map Recorded.wire).filter f = _
    rw [List.filter_append]
    have empty : (emits a seq.val (asks a.target token o.new.tick o.new.deadline)).filter f = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e mem
      rw [Bool.not_eq_true]
      apply timer e
      cases t : o.new.tick <;> cases d : o.new.deadline <;>
        simp [t, d, asks, emits] at mem <;> first | (subst e; simp [kind]) | (rcases mem with rfl | rfl <;> simp [kind])
    rw [empty, List.nil_append]
  change ServiceDecisionChildrenMatch model r
  unfold ServiceDecisionChildrenMatch
  rw [skip _ (by rintro e (eq | eq) <;> simp [eq]),
    skip _ (by rintro e (eq | eq) <;> simp [eq])]
  exact bare

theorem timeout_children :
    ((shipment model slot a seq input o write place link token port target front due dest next).children.filter
      fun child => child.kind == .retransmissionTimeout) =
      (o.new.deadline.map fun t => (⟨⟨t.val, eventPhase .retransmissionTimeout, a.target.val, seq.val + o.new.tick.toList.length⟩,
        a.target.val, .retransmissionTimeout, token.val, false⟩ : DaysExecutor.Event)).toList := by
  change (emits a seq.val (asks a.target token o.new.tick o.new.deadline) ++ _).filter _ = _
  rw [List.filter_append, asked_timer]
  simp [servicePair, Service.done, Service.arrival, Recorded.wire, wire, kind]

theorem timeout_schedule {old : U64} (later : ∀ t, o.new.deadline = some t → a.key.time_ns.val < t.val) :
    let events := (shipment model slot a seq input o write place link token port target front due dest next).children.filter
      fun child => child.kind == .retransmissionTimeout
    (∀ e ∈ events, a.key.time_ns.val < e.key.timeNs) ∧
      timerScheduleMatches a.target.val (some ⟨.roce token.val, old.val⟩)
        (falconArm token o.new.deadline) events = true := by
  dsimp only
  rw [timeout_children]
  cases eq : o.new.deadline with
  | none => exact ⟨fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
  | some time =>
    constructor
    · intro e mem
      obtain rfl := List.mem_singleton.mp mem
      exact later time eq
    · simp [falconArm, timerScheduleMatches, TimerToken.canRearm, ArmedTimer.carries, TimerToken.payload]

end DispatchProof.OnSpec.Falcon
