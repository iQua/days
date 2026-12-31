import Proof.Dispatch.OnSpec.FalconReplyRows
import Proof.Dispatch.SwiftOpen

/-! # Every dispatcher prefix has the rows needed by the next call -/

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

theorem Standing.host_step (p : Premises run) (B : Attempts.Basis run) (pins : FalconPins run.net run.values.loaded)
    (pass : Pass run m (hostFrame id slot a mark input res) u)
    (action : TimerAction run.image ⟨id, .host, slot⟩ (wire a mark) input res)
    (resting : Resting run m) (old : Standing run m)
    (branch : handler arm = (NodeKind.host, EventProof.kind a.kind))
    (call : swiftBodies run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Host run u id res.nextState.privateState.rest.state := by
  have step := crossing p.stop pass
  have local' := p.localFacts step resting
  have mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes := step.member
  have eq : input = m.localState ⟨id, .host, slot⟩ := step.input
  have host : Host run m id input.privateState.rest.state := by rw [eq]; exact old.hosts mem
  have names := B.named p.one mem local'.now host.owns
  obtain ⟨x, sync⟩ := step.source
  have clear : Attempts.Clean run.net input := by rw [eq]; exact B.clean sync mem
  have c : AtHost run m u id slot a mark input res :=
    ⟨p, B, pins, step, pass.step.1.1, action, local', host, names.valid B clear, names.single⟩
  exact c.next (interaction p local' branch call)

theorem Standing.step (p : Premises run) (B : Attempts.Basis run) (pins : FalconPins run.net run.values.loaded)
    (pass : Pass run m frame u) (action : TimerAction run.image frame.node frame.parent frame.input frame.result)
    (resting : Resting run m) (old : Standing run m) : Standing run u := by
  have step := crossing p.stop pass
  refine ⟨pass.result, old.wakes.next p pass, ?_⟩
  intro id slot n mem
  by_cases here : n = frame.node
  · obtain ⟨node, parent, input, res⟩ := frame
    change (⟨id, .host, slot⟩ : NodeDescriptor) = node at here
    subst node
    rw [step.here]
    obtain ⟨arm, a, mark, seq, rows, req, eq, branch, call⟩ := called pass
    change parent = wire a mark at eq
    subst parent
    exact host_step p B pins pass action resting old branch call
  · have off : id ≠ frame.node.id := fun eq => here (List.inj_on_of_nodup_map p.machine.ids mem step.member eq)
    rw [step.away n here]
    have prev := old.hosts mem
    refine ⟨prev.owns, ?_, prev.receives⟩
    intro i g at' h kind
    obtain ⟨tx, read, before⟩ := prev.sends at' kind
    exact ⟨tx, read, before.away step off⟩

theorem ready_of (p : Premises run) (B : Attempts.Basis run) (pins : FalconPins run.net run.values.loaded)
    (tokens : Pacing run.net) (small : ∀ n ∈ run.image.nodes, n.id < run.image.nodes.length)
    (limit : run.net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs)
    (first : ∀ {i}, InitialMachine run.image i → Synced run.image run.shape run.x₀ i → Standing run i) :
    FalconReady run := by
  have standing {s} (before : Prior run (swiftBodies run) s) : Standing run s :=
    p.prior (Standing run) first (Standing.step p B pins) before
  exact ⟨fun h => (standing h).alarms p tokens, fun h => (standing h).frames_at p B small limit,
    fun h => (standing h).replies p B, fun h => (standing h).acks⟩

end DispatchProof.OnSpec.Falcon
