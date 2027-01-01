import Proof.Dispatch.OnSpec.FalconFrameOut

/-! # A turn of the transmitter in the shared history -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

open ServiceProof
variable {o : Shipment} {link : image.LinkDescriptor} {place : Usize} {token : event.PayloadId}
  {class' : U8} {count : U64} {port : Option image.HostPfcState} {hop : TimeProof.Hop} {target : U64}
  {write : U64 → image.PacketDescriptor → image.PacketDescriptor}

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem turn (row : HostTurns run stamped a seq input res) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨place, cls, link, g, count, token, o, port, hop, target, turn, effect⟩ := row
  obtain rfl := Option.some.inj (turn.egress.symm.trans (via_link turn.path))
  obtain ⟨mid, due, dest, next, ends, arrives, children⟩ := turn.children
  let send : Service := ⟨a, link, o.packet.id, target, o.packet.size_bytes, mid, 0, false⟩
  have finish : (send.done due).wire ∈ res.children := by
    rw [children]; exact List.mem_append_right _ List.mem_cons_self
  have busy : Occupied u id due.val := .service c.step finish rfl c.step.owner rfl
  have off : Other run p (wire a mark) := Other.notPacing (by
    change EventProof.kind a.kind ≠ _; rw [turn.ready]; decide)
  obtain ⟨source, same, air⟩ :
      SentStep run p u b id slot a res.nextState.privateState.rest.state ∧
      receiverAt o.ends p.flow = receiverAt input.privateState.rest.state.swift_receivers p.flow ∧
      FrameOut p b o.packet a.key.time_ns due.val := by
    by_cases own : g.flow = p.flow
    · obtain ⟨sends, same, packet⟩ := c.own_frame turn own busy ends
      refine ⟨?_, same, packet⟩
      intro _
      rw [turn.state.2]
      simpa only [HostArm.Kept.sends, alloc.vec.Vec.set_val_eq] using sends
    have early : a.key.time_ns.val ≤ input.privateState.rest.net.stop_time_ns.val := by
      rw [c.localFacts.now.occurs.image]; exact c.step.early
    obtain ⟨sender, receiver, packet⟩ := other_frame (p := p) (b := b) (T := due.val) early turn effect own
    refine ⟨?_, receiver, packet⟩
    intro home
    have ne := other_place c.loc home turn.sender own
    apply c.beside c.post _ _ home
    · rw [turn.state.2]
      simp only [HostArm.Kept.sends, alloc.vec.Vec.set_val_eq]
      exact .other ne .same
    · rw [turn.state.2]; exact sender
  apply c.finish source
  · rw [turn.state.2]; exact c.unaltered off same
  · rw [turn.state.2]; exact c.waiting
  intro e child remote d carried
  have sent : e ∈ res.children := child
  rw [children] at sent
  rcases List.mem_append.mp sent with timer | sent
  · obtain ⟨op, inside, eq, _⟩ := emitted timer
    have away : ∀ op ∈ asks a.target token o.new.tick o.new.deadline, EventProof.kind op.kind ≠ .remoteArrival := by
      cases o.new.tick <;> cases o.new.deadline <;> simp [asks, EventProof.kind]
    exact (away op inside (eq.symm.trans remote)).elim
  simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
  rcases sent with rfl | rfl
  · cases remote
  have packet : res.nextState.privateState.serving =
      [some (some a.key.time_ns.val, stamped a.key.time_ns o.packet)] := by rw [turn.state.2]
  obtain ⟨y, written⟩ := c.step.served child remote carried (by
    change res.nextState.committedService = [o.packet.id.val]; rw [turn.state.2]) packet
  have trip := air dest.val (run.values.carried o.packet.id.val target.val).bitmap (by rw [arrives]; omega)
  rw [written] at trip
  exact trip.transmitted

theorem wake {arm rows req} (options : run.TRIM = true)
    (does : Wakes run.image stamped (pathsOf run.values.chosen) (writing stamped run.port) arm
      (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  rcases does with ⟨_, call⟩ | ⟨_, call⟩
  · exact c.turn (turns_of stamped_writes c.localFacts.now (fun pos => c.localFacts.stands.senders.waits pos) call)
  obtain ⟨ready, same, queue, sent⟩ := service options c.step c.initial.limit c.old.queue call
  exact c.unchanged (.notPacing (by change EventProof.kind a.kind ≠ _; rw [ready]; decide)) sent same queue

end AtCall

end DispatchProof.OnSpec.Falcon
