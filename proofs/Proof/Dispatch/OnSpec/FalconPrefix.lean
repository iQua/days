import Proof.Dispatch.OnSpec.StageSwift
import Proof.Dispatch.OnSpec.HistoryClock
import Proof.Dispatch.OnSpec.Prefix

/-! # What is available before a Falcon call

The dispatcher only knows the calls through the current cut. The same
stage invariant as for a completed execution holds along that prefix.
In particular, no pending ACK can wake a dormant queue pair. -/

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

abbrev hostFrame (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Frame Rows := ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

abbrev Pass (r : Setting HeapT M A Y) :=
  Across r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape r.d.cut

structure Premises (r : Setting HeapT M A Y) : Prop where
  machine : Machine r
  listed : Listed r.image r.values.identity
  mapped : ∃ t, Mapped r t
  nodes : r.image.nodes = r.net.nodes.val.map descriptor
  events : r.image.initialEvents = r.net.initial_events.val.map (project (Start.bitOf r.net))
  stop : r.image.stopTimeNs = r.net.stop_time_ns.val
  fits : r.fits = Edges.Fits r.net
  hpcc : r.HPCC = false
  boot : ∃ mode, Start.Starts r.net mode r.x₀
  one : OneSender r.net
  bound : Start.Bound r.net
  first : HostsStart r.net
  separate : SeparatePackets r.net
  sources : FalconSources r.net

theorem called (step : Pass run m frame u) :
    ∃ h a mark seq rows req, frame.parent = wire a mark ∧ handler h = (frame.node.kind, kind a.kind) ∧
      swiftBodies run h h frame.node a mark frame.input seq rows req frame.result := by
  obtain ⟨a, mark, b, parent, returned⟩ := step.step.2.2.1.2.2.2.1
  exact ⟨_, _, _, _, _, _, parent, by rw [(handler_iff ..).mp returned.selected, role_round_trip], returned.called.1⟩

theorem Premises.resting (p : Premises run) (step : Pass run m frame u) (old : Resting run m) :
    Resting run u := by
  have c := crossing (r := run) p.stop step
  obtain ⟨t, map⟩ := p.mapped
  obtain ⟨_, inN, _⟩ := List.mem_map.mp (p.nodes ▸ c.member)
  obtain ⟨x, sync⟩ := c.source
  exact old.step (swift_walks _ p.sources) p.machine p.listed map p.one p.first.stages.joined p.bound.controlled
    p.first.stages.staffed p.first.constants p.first.uncut p.first.silent (List.length_pos_of_mem inN) p.fits
    c.member c.live c.input c.here c.away (fun _ mem => c.sent mem) c.early (called step) ⟨x, m, sync, c.live, c.input⟩

/-- Induction up to, but excluding, the current call. -/
theorem Premises.prior (p : Premises run) (I : MachineState Rows → Prop)
    (start : ∀ {i}, InitialMachine run.image i → Synced run.image run.shape run.x₀ i → I i)
    (step : ∀ {m f u}, Pass run m f u → TimerAction run.image f.node f.parent f.input f.result →
      Resting run m → I m → I u)
    (history : Prior run (swiftBodies run) u) : I u := by
  obtain ⟨protocol, i, frames, init, sync, through⟩ := history
  obtain ⟨mode, boot⟩ := p.boot
  have base := Resting.initial p.first p.bound.ascending p.nodes p.events p.listed boot sync init
  have held := start init sync
  clear init sync
  induction through with
  | done => exact held
  | next action _ ih => exact ih (p.resting action base) (step action (protocol.timers action.step.2.2.1.2.2.2.1) base held)

/-- These local facts depend only on the state at the current host. -/
structure Input (run : Setting HeapT M A Y) (slot : Nat) (a : Raw) (input : RoleState Rows .host) : Prop where
  now : OccursAt run.net slot input.privateState.rest
  stands : HostStands run.net input.privateState.rest
  heeds : Heeds run a input.privateState.rest
  covers : AllFound input.privateState.rest

theorem Premises.localFacts (p : Premises run) (step : Crossing run m (hostFrame id slot a mark input res) u)
    (old : Resting run m) : Input run slot a input := by
  obtain ⟨x, sync⟩ := step.source
  have member : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes := step.member
  have eq : input = m.localState ⟨id, .host, slot⟩ := step.input
  have live : wire a mark ∈ m.pending := step.live
  obtain ⟨stands, heeds⟩ := old.heeds p.listed p.one p.first.constants p.first.uncut p.first.silent
    p.fits member sync live live eq eq step.early step.owner.symm
  have now : OccursAt run.net slot input.privateState.rest := by rw [eq]; exact occurs sync member
  refine ⟨now, stands, heeds, ?_⟩
  obtain ⟨s₀, first⟩ := now.host
  have finds := (old.hosts member first).2.1
  rw [← eq] at finds
  intro l is i g at'
  obtain ⟨g₀, at₀, same, _⟩ := now.before first at'
  rw [← same]
  exact finds l is g₀ (List.mem_of_getElem? at₀)

end DispatchProof.OnSpec.Falcon
