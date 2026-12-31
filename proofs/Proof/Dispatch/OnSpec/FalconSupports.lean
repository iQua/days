import Proof.Dispatch.OnSpec.FalconTickEffect

/-! # From the prefix invariant to the obligations of the card and the timer -/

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

/-- The pacing-token branch of the packet check. -/
def Pacing (net : image.SimulationImage) : Prop :=
  ∀ d ∈ net.initial_packets.val, d.kind = .FalconPacingTimer → ∃ s ∈ net.host_states.val,
    ∃ g ∈ s.generators.val, g.flow = d.flow ∧ ∃ h, g.kind = .Falcon h

theorem pacing_owner (boot : ∃ mode, Start.Starts run.net mode run.x₀)
    (one : OneSender run.net) (tokens : Pacing run.net) {u : Content}
    (loaded : run.values.loaded a.payload.val = some u) (tag : u.2.kind = .FalconPacingTimer)
    (now : OccursAt run.net slot input.privateState.rest)
    (gen : g ∈ input.privateState.rest.state.generators.val) (flow : g.flow = u.2.flow) :
    ∃ h, g.kind = .Falcon h := by
  obtain ⟨_, start⟩ := boot
  obtain ⟨e, stored, eq⟩ := Option.bind_eq_some_iff.mp (show SwitchArm.content run.x₀ a.payload.val = some u from loaded)
  obtain ⟨inside, _, live⟩ := start.entry stored
  rw [ite_eq_right (by simp [live])] at eq
  cases eq
  obtain ⟨s, host, g₀, was, named, h, kind⟩ := tokens _ (Start.image_packet inside) tag
  obtain ⟨s', first⟩ := now.host
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp gen
  obtain ⟨g', before, fixed⟩ := now.fixed_at first at'
  have same : g'.flow = g₀.flow := (congrArg Prod.fst fixed).trans (flow.trans named.symm)
  cases one.single s' (List.mem_of_getElem? first) g' (List.mem_of_getElem? before) s host g₀ was same
  exact fixed_falcon fixed.symm kind

theorem Standing.alarms (old : Standing run m) (p : Premises run) (tokens : Pacing run.net) :
    AlarmSupport run.image run.net run.values.marks run.values.loaded run.d.cut m := by
  intro slot a state g u n mem least loaded tag eq gen flow
  obtain ⟨x, sync⟩ := old.present
  obtain ⟨h, kind⟩ := pacing_owner p.boot p.one tokens (a := a) loaded tag (input := m.localState n)
    (occurs sync mem) (g := g) (by rw [eq]; exact gen) flow
  obtain ⟨tx, found, good⟩ := old.read mem eq gen kind
  exact ⟨h, tx, kind, found, good.covered, good.deadline (earlier least) least.1 rfl⟩

theorem Standing.frames_at (old : Standing run m) (p : Premises run) (B : Attempts.Basis run)
    (small : ∀ n ∈ run.image.nodes, n.id < run.image.nodes.length)
    (limit : run.net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs) :
    Supported run.image run.net run.values.marks run.d.cut m := by
  intro slot a s place g n mem ready least state at' orig h kind
  obtain ⟨x, sync⟩ := old.present
  have gen := List.mem_of_getElem? at'
  have now := occurs sync mem
  obtain ⟨tx, found, good⟩ := old.read mem state gen kind
  have order : a.key.time_ns.val ≤ run.net.stop_time_ns.val := least.2.1.1.trans_eq p.stop
  constructor
  · intro class' blank out link count token o port cursor placed waits
    exact placed.falcon waits kind order found good.stream
  · intro class' link count token o port write seq target front due dest next mid before D send later keep data flow fresh
    change TimerAction run.image n (project run.values.marks a) before
      (shipment run.image slot a seq before o write place link token port target front due dest next)
    cases retired : o.superseded with
    | none =>
      apply TimerAction.feedback
      have off : (project run.values.marks a).kind ≠ .remoteArrival := by simp [ready, EventProof.kind]
      unfold FeedbackTimerEffect
      rw [ite_eq_right (fun ok => off ok.2.1)]
      change o.superseded.map _ = _
      rw [retired]; rfl
    | some deadline =>
      have clock : Deadline tx h.timer_ns a.key.time_ns.val run.net.stop_time_ns.val :=
        good.deadline (earlier least) least.1 rfl
      obtain ⟨_, bounded⟩ := good.bound
      have there : senderAt (HostArm.erase s).swift_receivers g.flow = some tx := by
        simpa only [HostArm.erase, senderAt_withoutBitmaps] using found
      obtain ⟨rfl, new⟩ := renewed limit kind bounded there clock order send later retired
      have who := owner_of p B mem now (g := g) (by rw [state]; exact gen) kind
      have local' : a.key.origin_node = a.target := UScalar.eq_of_val_eq
        (old.wakes _ least.1 (congrArg EventProof.kind ready))
      have N := B.named p.one mem now (old.hosts mem).owns
      have missing := not_missing B p (small _ mem) mem sync state send
      rw [← state] at send new
      exact tick B p.stop ready local' who N (B.clean sync mem) missing kind send later keep data flow fresh retired new

end DispatchProof.OnSpec.Falcon
