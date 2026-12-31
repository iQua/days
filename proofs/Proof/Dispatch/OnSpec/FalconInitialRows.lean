import Proof.Dispatch.OnSpec.FalconStanding

/-! # Initial rows at both ends of each Falcon flow

An ACK already owed at the cut is a user of the reverse route. A saved
timeout is both an event in the initial queue and a bound on its first
time. Neither argument requires a history before the cut. -/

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


def Active (net : image.SimulationImage) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, ∃ h, g.kind = .Falcon h

structure InitialSender (net : image.SimulationImage) (node : event.NodeId)
    (g : image.FlowGeneratorState) (h : image.FalconHandle) (tx : falcon.FalconSender) : Prop where
  stream : SameStream h tx
  bound : ∃ k, Window.Bounded tx k
  covered : Idle g → FalconCovered tx
  checked : ∃ first : U64, (∀ e ∈ net.initial_events.val, first.val ≤ e.key.time_ns.val) ∧
    validate.falcon.timer_agrees h.timer_ns tx first net.stop_time_ns = ok true
  named : ∀ d, h.timer_ns = some d → ∃ e ∈ net.initial_events.val, e.target = node ∧
    e.kind = .RetransmissionTimeout ∧ e.payload = h.pacing_timer_payload ∧ e.key.time_ns = d

structure Boot (net : image.SimulationImage) : Prop where
  checked : Attempts.Reservations net
  hosts : HostsStart net
  limit : net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs
  sends : ∀ n ∈ net.nodes.val, n.kind = .Host → ∀ {s}, net.host_states.val[n.state_slot.val]? = some s →
    ∀ {g}, g ∈ s.generators.val → ∀ {h}, g.kind = .Falcon h →
      ∃ tx, senderAt s.swift_receivers g.flow = some tx ∧ InitialSender net n.id g h tx
  receives : ∀ n ∈ net.nodes.val, n.kind = .Host → ∀ {s}, net.host_states.val[n.state_slot.val]? = some s →
    ∀ f r, (f, r) ∈ (receiversOf s).falcon → ∃ flow, flowOf net f = some flow ∧ flow.target = n.id

theorem entry_mem {V : Type} {xs : List (event.FlowId × V)} {v : V}
    (given : FalconProof.entry f xs = some v) : (f, v) ∈ xs := by
  induction xs with
  | nil => cases given
  | cons a xs ih =>
    rcases a with ⟨i, w⟩
    rw [FalconProof.entry] at given
    split at given
    · rename_i eq
      cases eq
      cases given
      exact .head _
    · exact .tail _ (ih given)

theorem receiver_mem {r : falcon.FalconReceiver} (found : receiverAt ends f = some r) :
    (f, r) ∈ falconReceivers ends := by
  obtain ⟨host, at', read⟩ := Option.bind_eq_some_iff.mp found
  unfold falconReceivers
  rw [show ends.bind (·.falcon) = some host from at']
  exact entry_mem read

variable {n : image.NodeDescriptor}

theorem Boot.acks (good : Boot net) (sources : FalconSources net)
    (mem : n ∈ net.nodes.val) (kind : n.kind = .Host) (first : net.host_states.val[n.state_slot.val]? = some s) :
    Receivers net n.id.val s.swift_receivers := by
  intro f r at'
  have listed : (f, r) ∈ (receiversOf s).falcon := receiver_mem at'
  obtain ⟨flow, read, target⟩ := good.receives n mem kind first f r listed
  refine ⟨⟨flow, read, congrArg UScalar.val target⟩, ?_⟩
  intro d due le
  have ms := List.mem_of_getElem? first
  obtain ⟨t, mt, g, mg, eq, fal⟩ := sources s ms (f, r) listed
  change g.flow = f at eq
  refine .inl ⟨t, mt, g, mg, eq, .inr ⟨fal, ?_⟩, fal⟩
  rw [eq]
  exact ⟨s, ms, r, listed, d, due, le⟩

def Queue (net : image.SimulationImage) (m : MachineState Rows) : Prop :=
  ∀ b, b ∈ m.pending ↔ b ∈ net.initial_events.val.map (project (Start.bitOf net))

theorem queue (p : Premises run) (init : InitialMachine run.image m) : Queue run.net m := by
  intro b
  rw [init.1, canonicalizeEvents, p.events]
  simp [mem_insertEvents_iff]

theorem InitialSender.starts (row : InitialSender net node g h tx) (pending : Queue net m) :
    Sender m node.val net.stop_time_ns.val g h tx := by
  obtain ⟨first, early, check⟩ := row.checked
  refine ⟨row.stream, row.bound, row.covered, ⟨first.val, ?_, Deadline.checked check ?_⟩, ?_⟩
  · intro b mem
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp ((pending b).mp mem)
    exact early e me
  · intro d listed
    obtain ⟨e, me, _, _, _, rfl⟩ := row.named d (by simpa using listed)
    exact early e me
  · intro d eq
    obtain ⟨e, me, target, kind, pin, time⟩ := row.named d eq
    refine ⟨_, (pending _).mpr (List.mem_map.mpr ⟨e, me, rfl⟩), ?_⟩
    exact ⟨congrArg UScalar.val target, by change EventProof.kind e.kind = _; rw [kind]; rfl,
      congrArg UScalar.val pin, congrArg UScalar.val time⟩

theorem Queue.localWakes (pending : Queue net m)
    (own : ∀ e ∈ net.initial_events.val, e.kind ≠ .RemoteArrival → e.kind ≠ .RetransmissionTimeout →
      e.key.origin_node = e.target) : LocalWakes m := by
  intro b mem wake
  obtain ⟨e, me, rfl⟩ := List.mem_map.mp ((pending b).mp mem)
  change EventProof.kind e.kind = _ at wake
  exact congrArg UScalar.val (own e me (by intro l; rw [l] at wake; cases wake) (by intro l; rw [l] at wake; cases wake))

theorem Standing.initial (p : Premises run) (B : Attempts.Basis run) (good : Boot run.net)
    (own : ∀ e ∈ run.net.initial_events.val, e.kind ≠ .RemoteArrival → e.kind ≠ .RetransmissionTimeout →
      e.key.origin_node = e.target)
    (init : InitialMachine run.image m) (sync : Synced run.image run.shape run.x₀ m) : Standing run m := by
  have pending := queue p init
  refine ⟨⟨_, sync⟩, pending.localWakes own, ?_⟩
  intro id slot host declared
  obtain ⟨n, mem, eq⟩ := List.mem_map.mp (p.nodes ▸ declared)
  obtain ⟨s, first⟩ := (occurs sync declared).host
  obtain ⟨_, start⟩ := p.boot
  obtain ⟨t, current, state, _⟩ := host_at sync declared
  have copy := (List.forall₂_iff_get.mp start.hosts).2 slot (List.getElem?_eq_some_iff.mp first).1
    (List.getElem?_eq_some_iff.mp current).1
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp current).2] at copy
  have kind : n.kind = .Host := by
    have role' : role n.kind = .host := congrArg NodeDescriptor.kind eq
    cases k : n.kind <;> simp [k, role] at *
  have at' : run.net.host_states.val[n.state_slot.val]? = some s := by
    rw [show n.state_slot.val = slot from congrArg NodeDescriptor.stateSlot eq]
    exact first
  rw [state, copy.1, ← show n.id.val = id from congrArg NodeDescriptor.id eq]
  refine ⟨B.first (List.mem_of_getElem? first), ?_, ?_⟩
  · intro i g get h tag
    obtain ⟨tx, read, row⟩ := good.sends n mem kind at' (List.mem_of_getElem? get) tag
    exact ⟨tx, by simpa only [HostArm.erase, senderAt_withoutBitmaps] using read, row.starts pending⟩
  · intro f r read
    exact good.acks p.sources mem kind at' f r (by simpa only [HostArm.erase, receiverAt_withoutBitmaps] using read)

end DispatchProof.OnSpec.Falcon
