import Proof.Dispatch.OnSpec.FalconRenewal

/-! # The model's tick rule for a transmission at phase two -/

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

variable {old : U64}

theorem arms (B : Attempts.Basis run)
    (one : (input.privateState.rest.state.generators.val.map (·.flow)).Nodup)
    (kind : g.kind = .Falcon h)
    (send : Sending run.net input.privateState.rest.state a place class' link g count token o port)
    (new : Renewal a run.net.stop_time_ns.val g input.privateState.rest.state.roce_selective o token old) :
    let n : NodeDescriptor := ⟨a.target.val, .host, slot⟩
    let after := (shipment run.image slot a seq input o write place link token port target front due dest next).nextState
    run.image.armedTimer n input g.flow.val = some ⟨.roce token.val, old.val⟩ ∧
    run.image.armedTimer n after g.flow.val = falconArm token o.new.deadline ∧
    releasedTcpTimersMatch run.image n input after g.flow.val [] = true := by
  have flow : o.new.generator.flow = g.flow := congrArg Prod.fst send.fixed
  obtain ⟨others, before, after⟩ := one_timer (sel := input.privateState.rest.state.roce_selective)
    (position := place) one send.sender flow
  simp only [Slice.set_val_eq] at others after
  refine ⟨?_, ?_, none_released B.armed ?_⟩
  · rw [SimulationImage.armedTimer, B.armed]
    exact before.trans new.before
  · simp only [SimulationImage.armedTimer, B.armed, armedTimers, armedAt, shipment, built, Shipment.draft, HostArm.Kept.sends,
      alloc.vec.Vec.set_val_eq, send.separate h kind]
    exact after.trans new.after
  · simp only [armedAt, shipment, built, Shipment.draft, HostArm.Kept.sends, alloc.vec.Vec.set_val_eq, send.separate h kind]
    exact List.Perm.of_eq others

theorem tick (B : Attempts.Basis run) (limit : run.image.stopTimeNs = run.net.stop_time_ns.val)
    (ready : a.kind = .TxReady) (here : a.key.origin_node = a.target)
    (who : FalconOwner run.image a.target.val g.flow token)
    (N : Attempts.Named run.image run.net a.target.val input.privateState.rest.state.generators.val)
    (clean : Attempts.Clean run.net input) (missing : ¬Attempts.Missing run.net o.packet.id)
    (kind : g.kind = .Falcon h)
    (send : Sending run.net input.privateState.rest.state a place class' link g count token o port)
    (later : ∀ t, o.new.deadline = some t → a.key.time_ns.val < t.val)
    (keep : (write a.key.time_ns o.packet).id = o.packet.id) (data : (run.image.packetIdentity o.packet.id.val).kind = .data)
    (flow : (run.image.packetIdentity o.packet.id.val).flow = g.flow.val) (fresh : o.packet.id.val ∉ input.wireCopies)
    (retired : o.superseded = some old)
    (new : Renewal a run.net.stop_time_ns.val g input.privateState.rest.state.roce_selective o token old) :
    TimerAction run.image ⟨a.target.val, .host, slot⟩ (project marks a) input
      (shipment run.image slot a seq input o write place link token port target front due dest next) := by
  have active : run.image.tickSenders.isEmpty = false := by
    have exists' := who.sender
    cases eq : run.image.tickSenders with
    | nil => rw [eq] at exists'; cases exists'
    | cons => rfl
  unfold TimerAction
  rw [ite_eq_right (by simp [active])]
  right
  let n : NodeDescriptor := ⟨a.target.val, .host, slot⟩
  let outcome := shipment run.image slot a seq input o write place link token port target front due dest next
  have release : outcome.supersededTimer = some ⟨.roce token.val, old.val⟩ := by
    change o.superseded.map _ = _
    rw [retired]; rfl
  obtain ⟨before, after, others⟩ := arms (slot := slot) (seq := seq) (write := write)
    (target := target) (front := front) (due := due) (dest := dest) (next := next) B N.single kind send new
  obtain ⟨strict, exchange⟩ := timeout_schedule (model := run.image) (slot := slot) (seq := seq) (input := input)
    (write := write) (place := place) (link := link) (token := token) (port := port)
    (target := target) (front := front) (due := due) (dest := dest) (next := next) (old := old) later
  change TickTimerEffect run.image n (project marks a) input outcome
  unfold TickTimerEffect
  rw [release]
  dsimp only
  rw [who.names, who.sender]
  refine ⟨rfl, rfl, ?_, before, others, strict, ?_, service_children keep data, ?_⟩
  · rw [timerTokenOwned, decide_eq_true_eq]
    exact ⟨who.pins, who.names, who.kind⟩
  · rw [show run.image.armedTimer n outcome.nextState g.flow.val = _ from after]
    exact exchange
  · refine ⟨congrArg EventProof.kind ready, congrArg UScalar.val here, N.valid B clean,
      post_valid B N clean missing kind send keep, rfl, new.limit.trans_eq limit.symm, ⟨_, List.mem_singleton_self _, rfl, ?_⟩, ?_⟩
    · change (run.image.packetIdentity (write a.key.time_ns o.packet).id.val).kind = .data ∧
        (run.image.packetIdentity (write a.key.time_ns o.packet).id.val).flow = g.flow.val ∧
        (write a.key.time_ns o.packet).id.val ∉ input.wireCopies ∧
        (write a.key.time_ns o.packet).id.val ∉ input.serviceQueue
      rw [keep]
      exact ⟨data, flow, fresh, fun mem => fresh (List.mem_append_left _ mem)⟩
    · obtain ⟨d, raw, lt, ne, actual⟩ := new.deadline
      refine ⟨d, ?_, lt, ne, ?_⟩
      · change d ∈ (falconDue g.flow o.ends).toList
        rw [raw]; exact List.mem_singleton_self _
      · rw [limit]
        exact after.trans actual

end DispatchProof.OnSpec.Falcon
