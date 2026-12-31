import Proof.Dispatch.OnSpec.FalconFrameEvents

/-! # A frame that actually replaces a timeout -/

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

variable {old : U64} {sel : Option roce_selective.HostSelectiveRoceState}

/-- The raw deadline comes from the new endpoint. The model reads it
    independently of the value stored in the timer handle. -/
structure Renewal (a : Raw) (stop : Nat) (g : image.FlowGeneratorState) (sel : Option roce_selective.HostSelectiveRoceState)
    (o : Shipment) (token : event.PayloadId) (old : U64) : Prop where
  before : armedOf sel g = some ⟨.roce token.val, old.val⟩
  after : armedOf sel o.new.generator = falconArm token o.new.deadline
  limit : old.val ≤ stop
  deadline : ∃ d, falconDue g.flow o.ends = some d ∧ a.key.time_ns.val < d ∧ d ≠ old.val ∧
    falconArm token o.new.deadline = if d ≤ stop then some ⟨.roce token.val, d⟩ else none

theorem renewed (small : net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs)
    (kind : g.kind = .Falcon h) (bound : Window.Bounded tx k)
    (here : senderAt s.swift_receivers g.flow = some tx)
    (deadline : Deadline tx h.timer_ns a.key.time_ns.val net.stop_time_ns.val)
    (order : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (send : Sending net s a place class' link g count token o port)
    (later : ∀ t, o.new.deadline = some t → a.key.time_ns.val < t.val)
    (retired : o.superseded = some old) :
    token = h.pacing_timer_payload ∧ Renewal a net.stop_time_ns.val g s.roce_selective o token old := by
  have own := send.owned
  simp only [scalar.card.token, kind, ok.injEq, Option.some.injEq] at own
  subst token
  obtain ⟨_, call⟩ := send.builds
  have frame := frame_endpoint (o := o) kind order call
  obtain ⟨x, y, sent, h', loaded, put, step, packet, flow, oldKind, status, settle⟩ := frame.emits
  cases here.symm.trans put.changed.1
  obtain ⟨bounded, tr⟩ := bound.frame step
  have removed : o.superseded = if h'.timer_ns = h.timer_ns then none else h.timer_ns := settle.replaces.superseded
  have changed : h'.timer_ns ≠ h.timer_ns := by
    intro eq
    rw [ite_eq_left eq, retired] at removed
    cases removed
  rw [ite_eq_right changed, retired] at removed
  have posted : o.new.deadline = h'.timer_ns := settle.replaces.timer.trans (ite_eq_right changed)
  have same : h'.pacing_timer_payload = h.pacing_timer_payload := by rw [settle.handle]
  have post : Deadline y h'.timer_ns a.key.time_ns.val net.stop_time_ns.val := settle.due
  rw [← removed] at deadline changed
  rw [posted] at later
  obtain ⟨d, raw, lt, ne, eq⟩ := tr.rearmed bounded small deadline post later (Ne.symm changed)
  refine ⟨rfl, ?_, ?_, deadline.named.2, d.val, ?_, lt, ne, ?_⟩
  · simp [armedOf, kind, ← removed]
  · simp [armedOf, settle.kind, falconArm, same, posted]
  · exact (falcon_due ((put.changed.2.senders _).trans (ite_eq_left rfl)) raw)
  · rw [posted, eq]
    split <;> rfl

theorem not_missing {x : Rust} (B : Attempts.Basis run) (p : Premises run)
    (small : a.target.val < run.image.nodes.length)
    (mem : (⟨a.target.val, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes)
    (sync : Synced run.image run.shape x m)
    (state : (m.localState ⟨a.target.val, .host, slot⟩).privateState.rest.state = s)
    (send : Sending run.net s a place class' link g count token o port) :
    ¬Attempts.Missing run.net o.packet.id := by
  intro miss
  have during : run.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  have below := (B.vacant during miss).1
  have eq : count.val = run.image.nodes.length := (nodes_total send.counted).trans (by rw [p.nodes, List.length_map])
  rw [DispatchProof.made send.names, eq] at below
  have bad := below _ mem (idOf_mod small).symm
  rw [idOf_div small] at bad
  change s.next_payload_seq.val < (m.localState ⟨a.target.val, .host, slot⟩).privateState.rest.state.next_payload_seq.val at bad
  rw [state] at bad
  exact (Nat.lt_irrefl _ bad)

theorem post_valid (B : Attempts.Basis run)
    (N : Attempts.Named run.image run.net a.target.val input.privateState.rest.state.generators.val)
    (clean : Attempts.Clean run.net input)
    (fresh : ¬Attempts.Missing run.net o.packet.id)
    (kind : g.kind = .Falcon h)
    (send : Sending run.net input.privateState.rest.state a place class' link g count token o port)
    (keep : (write a.key.time_ns o.packet).id = o.packet.id) :
    senderTimersValid run.image ⟨a.target.val, .host, slot⟩
      (shipment run.image slot a seq input o write place link token port target front due dest next).nextState = true := by
  obtain ⟨h', tag⟩ := fixed_falcon send.fixed kind
  refine Attempts.Named.valid ?_ B ?_
  · change Attempts.Named _ _ _ (input.privateState.rest.state.generators.set place o.new.generator).val
    simp only [alloc.vec.Vec.set_val_eq]
    refine N.frame (set_view send.sender fixedOf send.fixed) ?_
    intro g' member t type
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp member
    rcases at_place send.sender at' with ⟨_, rfl⟩ | ⟨_, was⟩
    · cases tag.symm.trans type
    · exact List.mem_of_getElem? was
  · intro p missing
    obtain ⟨off, out⟩ := clean missing
    refine ⟨?_, out⟩
    change p.val ∉ input.serviceQueue ++ [(write a.key.time_ns o.packet).id.val]
    rw [keep]
    intro mem
    rcases List.mem_append.mp mem with wait | held
    · exact off (List.mem_append_left _ wait)
    · have same : p = o.packet.id := UScalar.eq_of_val_eq (List.mem_singleton.mp held)
      exact fresh (same ▸ missing)

end DispatchProof.OnSpec.Falcon
