import Proof.Dispatch.OnSpec.AttemptPlans
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.RunImage

/-! # Old attempts and new data

An active TCP timer need not have a packet in the image. The validator
reserves its number even in that case. A new claim has an actual queued
packet, whose identity is fixed for the rest of the run. -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm
open TcpIssued (Reserves Inherits)

variable {g g' g'' : image.FlowGeneratorState} {s t : image.TcpGenerator}
  {p : event.PayloadId} {f : event.FlowId} {gs hs js : List image.FlowGeneratorState}
  {q q' : List Seen} {ps : List image.PacketDescriptor}


open FelProof SwitchArm Assembly
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m : MachineState Rows} {x : Rust} {n : NodeDescriptor} {net : image.SimulationImage}
  {model : SimulationImage Rows} {node : event.NodeId} {id slot : Nat}
  {input : RoleState Rows .host} {f' : event.FlowId}

def Claimed (net : image.SimulationImage) (f : event.FlowId) (p : event.PayloadId) : Prop :=
  ∃ s ∈ net.host_states.val, Held s.generators.val f p

def Missing (net : image.SimulationImage) (p : event.PayloadId) : Prop :=
  (∃ f, Claimed net f p) ∧ ∀ d ∈ net.initial_packets.val, d.id ≠ p

/-- The two claims made by the validator for a blocked TCP sender.
    They may be the same number. -/
structure Reservations (net : image.SimulationImage) : Prop where
  single : ∀ {f f' p}, Claimed net f p → Claimed net f' p → f = f'
  represented : ∀ {f p}, Claimed net f p → ∀ d ∈ net.initial_packets.val, d.id = p →
    d.flow = f ∧ kindOf d.kind = .data
  allocated : ∀ {f p}, Claimed net f p → ∃ n ∈ net.nodes.val, n.kind = .Host ∧
    n.id.val = p.val % net.nodes.val.length ∧ ∃ s, net.host_states.val[n.state_slot.val]? = some s ∧
      p.val / net.nodes.val.length < s.next_payload_seq.val

def Data (model : SimulationImage Rows) (f : event.FlowId) (p : event.PayloadId) : Prop :=
  (model.packetIdentity p.val).flow = f.val ∧ (model.packetIdentity p.val).kind = .data

def Rightful (model : SimulationImage Rows) (net : image.SimulationImage) (f : event.FlowId) (p : event.PayloadId) : Prop :=
  Missing net p ∧ Claimed net f p ∨ ¬Missing net p ∧ Data model f p

def Own (model : SimulationImage Rows) (net : image.SimulationImage) (gs : List image.FlowGeneratorState) : Prop :=
  ∀ {f p}, Held gs f p → Rightful model net f p

def Absent (run : Setting HeapT M A Y) (p : event.PayloadId) : Prop :=
  p.val ∉ initialPayloadIds run.image ∧
    (∀ i, InitialMachine run.image i → Below run.image run.facts.counter i p.val ∧
      ∀ m ∈ run.image.nodes, p.val ∉ (i.localState m).committedService) ∧
    run.facts.identity run.x₀ p.val = none ∧ ¬run.facts.listed run.x₀ p.val

structure Pin (model : SimulationImage Rows) (id : Nat) (f : event.FlowId) (p : event.PayloadId) : Prop where
  pinned : p.val ∈ model.pinnedPayloads id
  named : (model.packetIdentity p.val).flow = f.val
  kind : (model.packetIdentity p.val).kind = .rocePacingTimer
  initial : p.val ∈ initialPayloadIds model

structure Basis (run : Setting HeapT M A Y) : Prop where
  checked : Reservations run.net
  armed : run.image.armedTimers = HostArm.armedTimers
  ticks : run.image.tickSenders = tickSenders run.net
  pins : ∀ {id slot}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes →
    ∀ {s}, run.net.host_states.val[slot]? = some s → ∀ {g}, g ∈ s.generators.val →
      ∀ {p}, tokenIn (fixedOf g) = some p → Pin run.image id g.flow p
  segments : run.image.tcpSegments = fun _ => Start.sentAt
  attempts : ∀ {p : event.PayloadId} {n}, run.image.tcpAttempt p.val = some n → ¬Missing run.net p
  listed : Listed run.image run.values.identity
  original : ∀ d ∈ run.net.initial_packets.val, kindOf d.kind = .data → Data run.image d.flow d.id
  absent : ∀ {p}, Missing run.net p → Absent run p

theorem Rightful.single (one : Reservations net) (a : Rightful model net f p) (b : Rightful model net f' p) :
    f = f' := by
  rcases a with ⟨miss, was⟩ | ⟨real, data⟩ <;> rcases b with ⟨miss', was'⟩ | ⟨real', data'⟩
  · exact one.single was was'
  · exact absurd miss real'
  · exact absurd miss' real
  · exact UScalar.eq_of_val_eq (data.1.symm.trans data'.1)

theorem Basis.first (B : Basis run) {s : image.HostState} (mem : s ∈ run.net.host_states.val) :
    Own run.image run.net s.generators.val := by
  intro f p held
  have old : Claimed run.net f p := ⟨s, mem, held⟩
  by_cases yes : ∃ d ∈ run.net.initial_packets.val, d.id = p
  · obtain ⟨d, md, rfl⟩ := yes
    obtain ⟨rfl, data⟩ := B.checked.represented old d md rfl
    exact .inr ⟨fun miss => miss.2 d md rfl, B.original d md data⟩
  · exact .inl ⟨⟨⟨f, old⟩, fun d md eq => yes ⟨d, md, eq⟩⟩, old⟩

theorem Basis.vacant (B : Basis run) (during : run.During x m) (miss : Missing run.net p) :
    Below run.image run.facts.counter m p.val ∧ run.facts.identity x p.val = none ∧
      ¬run.facts.listed x p.val ∧ ∀ n ∈ run.image.nodes, p.val ∉ (m.localState n).committedService := by
  obtain ⟨_, issued, gone, off⟩ := B.absent miss
  exact during.vacant _ issued gone off

theorem Basis.joined (B : Basis run) (sync : Synced run.image run.shape x m) (mem : n ∈ run.image.nodes)
    (now : Joined (m.localState n).privateState.waiting f p) : Rightful run.image run.net f p := by
  obtain ⟨stamp, d, wait, rfl, rfl, data⟩ := now
  obtain ⟨arena, _, _, _, inv⟩ := sync
  have at' := arena _ mem
  change (((hostStorage run.values.sent).rows x n.kind).map (decode ((hostStorage run.values.sent).table x)))[n.stateSlot]? = _ at at'
  obtain ⟨R, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [← eq] at wait
  obtain ⟨j, _, found⟩ := List.mem_map.mp (show _ ∈ R.queue.map _ from wait)
  obtain ⟨u, table, is⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp (show (packets x j).map resident = some u from table)
  cases is
  have named := stored_id inv.1.store stored
  have during : run.During x m := inv.2.2.2.2.2.2.2
  change kindOf e.descriptor.kind = .data at data
  change Rightful _ _ e.descriptor.flow e.descriptor.id
  refine .inr ⟨fun miss => ?_, ?_⟩
  · have missing := (B.vacant during miss).2.1
    rw [named, SwitchArm.identity_of stored] at missing
    cases missing
  · unfold Data
    rw [named, B.listed.packet (known_of during stored)]
    refine ⟨congrArg UScalar.val (Facts.original_flow run.net (factsOf e.descriptor)), ?_⟩
    change ((factsOf e.descriptor).original run.net).kind = _
    rw [Facts.original_kind, show (factsOf e.descriptor).kind = .data from data]
    rfl

theorem Own.next (old : Own run.image run.net gs) (B : Basis run) (sync : Synced run.image run.shape x m)
    (mem : n ∈ run.image.nodes) (changes : Origin gs hs (m.localState n).privateState.waiting) :
    Own run.image run.net hs := by
  intro f p later
  exact (changes f p later).elim old (B.joined sync mem)

end DispatchProof.OnSpec.Attempts
