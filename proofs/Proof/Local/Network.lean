import Proof.Local.Spray
import Proof.Dispatch.Evaluate

/-! # A small network and its states

Two hosts and two switches in a row, for the cases that meet the premises of the theorems. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof (Held)

/-! ## The network -/

def nodes : List image.NodeDescriptor := [⟨0#u64, .Host, 0#u32⟩, ⟨1#u64, .Host, 1#u32⟩, ⟨2#u64, .Switch, 0#u32⟩, ⟨3#u64, .Switch, 1#u32⟩]
def n₀ : image.NodeDescriptor := ⟨0#u64, .Host, 0#u32⟩
def n₁ : image.NodeDescriptor := ⟨1#u64, .Host, 1#u32⟩
def n₂ : image.NodeDescriptor := ⟨2#u64, .Switch, 0#u32⟩
def n₃ : image.NodeDescriptor := ⟨3#u64, .Switch, 1#u32⟩
def links : List image.LinkDescriptor := [
  ⟨0#u64, 0#u64, 2#u64, 8000000000#u64, 0#u64⟩, ⟨1#u64, 2#u64, 3#u64, 8000000000#u64, 0#u64⟩, ⟨2#u64, 3#u64, 1#u64, 8000000000#u64, 0#u64⟩]
def flows : List image.FlowDescriptor := [⟨0#u64, 0#u64, 1#u64, 0#u8, 0#u8, true, vec [0#u64, 1#u64, 2#u64], vec []⟩,
  ⟨1#u64, 1#u64, 0#u64, 0#u8, 0#u8, false, vec [], vec []⟩]
def net : image.SimulationImage :=
  ⟨1000#u64, vec nodes, vec [], vec [], vec flows, vec [], vec links, vec [], vec [], 16#u64, vec [], vec [], slice [], none⟩

/-- A host with the link `link`, the packets `queue` and the packet `busy` in service. -/
def host (link : U64) (queue : List U64) (busy : Option U64) (n : U64) : image.HostState :=
  { egress_link := link, queue := ⟨queue, queue.length⟩, in_service := busy, tx_ready_pending := false,
    generators := vec [], stages := vec [], tcp_receivers := .Plain (slice []), roce_receivers := none,
    roce_selective := none, swift_receivers := none, pfc := none, next_origin_seq := n, next_payload_seq := n,
    sourced_packets := n, departed_packets := 0#u64, received_packets := 0#u64 }
def seat : stage_index.HostStageSlot := ⟨⟨.Many (vec []), .Many (vec []), none, ()⟩, (), (), ()⟩

/-- A switch with one FIFO port on `link` that marks from 1 byte on. -/
def switch (link : U64) (busy : Option U64) : image.SwitchState :=
  { physical_switch := link, next_origin_seq := 5#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some link, scheduler := .Fifo, queue_capacity_packets := 100#u64, drop_mark := .EcnRamp ⟨9000#u64, 1#u64, 1#u64, 1#u64, 1#u64⟩,
      pfc := none, queue := ⟨[], 0⟩, in_service := busy, tx_ready_pending := false }] (by simp) }

/-! ## The states -/

def segment (id seq : U64) : image.PacketDescriptor := ⟨id, 0#u64, 1000#u64, false, .TcpData ⟨seq, 0#u64, false⟩⟩
def held (id seq count : U64) : scalar.ResidentPacket := ⟨segment id seq, some 0#u64, count, 0#u32, false⟩

def state (mode : scalar.ObservationMode) (node : Option image.NodeDescriptor) (hosts : scalar.HostStore) (switches : List image.SwitchState) (bytes : List (alloc.vec.Vec U64))
    (ps : List scalar.ResidentPacket) (hb : bytes.length ≤ 4294967295) (h : switches.length ≤ 4294967295) (hp : ps.length ≤ 4294967295) : scalar.TransitionState :=
  { hosts := hosts, switch_states := vec switches h, switch_queue_bytes := slice bytes hb, switch_pfc_orders := none, spray := none, local_node := node
    packets := .Small (vec ps hp), observation_mode := mode, has_selective_roce := false
    summary := ⟨0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128⟩
    observed_packets := ⟨[]⟩, departures := vec [], arrivals := vec [], tcp_transitions := vec [], aqm_transitions := vec []
    mechanism_transitions := vec [], tcp_sent_segments := ⟨[]⟩, superseded_timers := vec [], stage_probe := (), pfc_service_probe := (), image := net }

/-- Without a spray plan there is no path choice. -/
theorem bare {n net a b mode} : LocalProof.Sprays n net none none a b mode :=
  ⟨rfl, nofun, nofun, fun _ _ => rfl, fun _ => .inl (by simp [LocalProof.picked]), fun _ _ => rfl, by rintro _ ⟨_, _, _, ⟨⟩, _⟩, by simp [LocalProof.OwnMemory, LocalProof.memoryAt]⟩

/-- Then no packet needs one. -/
theorem needless {n A o} (no : o.1.image.spray = none) : LocalProof.Ready n A o := fun _ _ _ _ h => by simp [HostArm.sprays, no] at h
theorem unpicked {g l p} (no : g.spray = none) : LocalProof.Plain g l p := fun _ _ _ => by rw [no]; rfl

/-! ## Its packets -/

theorem entries (mode node hosts sw b ps x y z) (p : ℕ) : packets (state mode node hosts sw b ps x y z) p =
    (ps.find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := by
  simp [packets, StoreProof.specOf, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, state, vec_val]
  rfl

/-- No switch has cut a packet of the table. -/
theorem uncut {g : scalar.TransitionState} {ps hp} (is : g.packets = .Small (vec ps hp) := by exact rfl) (full : ps.all (fun e => e.before_trim.val == 0) = true := by rfl) (p : ℕ) :
    SwitchArm.saved g.packets p = 0#u32 := by
  have read : StoreProof.storeView g.packets p = ps.find? fun e => decide (e.descriptor.id.val = p) := by
    rw [is]; simp [StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_val]
    rfl
  unfold SwitchArm.saved
  rw [read]
  cases here : ps.find? fun e => decide (e.descriptor.id.val = p) with
  | none => rfl
  | some e => exact UScalar.eq_of_val_eq (by simpa using List.all_eq_true.mp full e (List.mem_of_find?_eq_some here))

/-- So a packet that a switch has cut has one transmission. -/
theorem lone {g : scalar.TransitionState} (none : ∀ p, SwitchArm.saved g.packets p = 0#u32) : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → LocalProof.sent (packets g p) = 1 :=
  fun p cut => absurd (none p) cut

/-- The packets 7, 8 and 9, and no others. -/
theorem each {P : ℕ → Prop} (seven : P 7) (eight : P 8) (nine : P 9) (no : ∀ p, p ≠ 7 → p ≠ 8 → p ≠ 9 → P p) (p : ℕ) : P p := by
  by_cases a : p = 7
  · exact a ▸ seven
  · by_cases b : p = 8
    · exact b ▸ eight
    · by_cases c : p = 9
      · exact c ▸ nine
      · exact no p a b c

theorem gone {w : Prop} {a : Option LocalProof.Entry} {s : U32} (out : ¬w) : Held w s a none :=
  ⟨fun _ h => (by cases h), fun h => (out h).elim⟩

/-- Nothing waits at the host of a switch. -/
theorem quiet {mode node sw b ps x y z} (p : ℕ) : p ∉ LocalProof.waiting (state mode node .Empty sw b ps x y z) := by
  simp [LocalProof.waiting, state, LocalProof.seats, HostArm.states]

/-- Both states hold the packet. -/
theorem both {w : Prop} {a b : LocalProof.Entry} {s : U32} (copy : LocalProof.Copy s a b) (waits : w → b.resident.transmitters = 0 ∧ a.sourceTime = b.sourceTime) :
    Held w s (some a) (some b) := ⟨fun _ e => by cases e; exact ⟨_, rfl, copy⟩, fun h => ⟨_, _, rfl, rfl, waits h⟩⟩

macro "stores" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp +decide [StoreProof.StoreInv, StoreProof.Distinct, StoreProof.payloadOf, state, vec_val, held, segment, $ls,*])

end LocalCase
