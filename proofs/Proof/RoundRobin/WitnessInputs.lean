import Proof.RoundRobin.Service
import Proof.Pfc.SwitchWitnessSelect

/-! Apply the live service theorem to the switch 14 cuts. Its FIFO
index is absent for both round-robin disciplines. The packet table,
PFC controllers, ingress meters and egress queue are the monitored
switch witness's actual inputs. -/

namespace RoundProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open Aeneas.Std.alloc.vec (Vec)
open PfcControl Switch.Witness Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)

def pair (x y : U64) : Vec U64 := Vec.from [x, y] (by simp; scalar_tac)

structure Case where
  physical : Switch.Witness.Service
  buffer : pfc.egress.Buffer (Slice U64)
  kind : RoundSpec.Kind
  shares : Vec U64
  counters : Vec U64
  after : Vec U64
  next : U64
  skips : Nat

/-- An imported three-hundred-byte grant must not grow while class
zero is paused. Two wraps pay for the first class-one frame. -/
def paused : Case :=
  ⟨bypass, blocked none, .drr, pair 500#u64 600#u64, pair 300#u64 0#u64,
    pair 300#u64 200#u64, 1#u64, 4⟩

/-- An exhausted three-packet quota forces a new visit to class zero.
Its service also releases the upstream sender. -/
def exhausted : Case :=
  ⟨resume, loaded, .wrr, pair 2#u64 3#u64, pair 0#u64 3#u64, pair 1#u64 0#u64, 0#u64, 0⟩

def Case.initial (c : Case) := profile c.kind c.shares c.counters 1#u64
def Case.result (c : Case) : RoundSpec.Service :=
  ⟨packet c.physical.chosen.packet, profile c.kind c.shares c.after c.next, c.skips⟩

private def reader {T A B : Type} (get : T → A → B) : core.ops.function.Fn T A B :=
  ⟨⟨⟨fun t id => ok (get t id)⟩, fun t id => ok (get t id, t)⟩, fun t id => ok (get t id)⟩

/-- The incoming link of a packet, by its flow. -/
def link (d : PacketDescriptor) : Option LinkId :=
  match [flow0, flow1].find? (·.id == d.flow) with
  | some f => incoming f d.kind
  | none => none

def lookup : Lookup (List PacketDescriptor) :=
  reader fun xs id => (xs.find? (·.id == id)).map PacketDescriptor.flow

private theorem reads (c : Switch.Witness.Service) (which : Example c) :
    Reads lookup c.packets ((trafficOf c.waiting).map RoundSpec.packet) := by
  intro p member id value
  obtain ⟨t, mt, rfl⟩ := List.mem_map.mp member
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mt
  obtain rfl : id = x.2.id := UScalar.eq_of_val_eq value
  have read := (supplied which).1.packet x mx
  change ok (match c.packets.find? (·.id == x.2.id) with
    | some p => core.result.Result.Ok p
    | none => .Err (ExecutionError.UnknownPacket x.2.id)) = ok (.Ok x.2) at read
  refine ⟨x.2.flow, ?_, rfl⟩
  change ok ((c.packets.find? (·.id == x.2.id)).map PacketDescriptor.flow) = _
  cases h : c.packets.find? (·.id == x.2.id) <;> simp [h] at read
  simp [read]

def Applied (c : Case) : Prop :=
  let s := c.physical
  let m := mask s.holders
  ∃ eligible, pfc.order.candidates PhysicalQueue.ops OrderedSet.ops PhysicalQueue.read
      kinds s.queue (some (sets s.holders)) s.packets [flow0, flow1] =
        ok (.Ok eligible) ∧
    eligible.packets.deref.val.map packet = RoundSpec.offered m (trafficOf s.waiting) ∧
    pfc.egress.claim s.e 14#u64 none true = ok (.Ok (), false) ∧
    ServiceView Switch.Storage.bounded Slice.val c.buffer s.cursor PhysicalQueue.contents s.queue
      (trafficOf s.waiting) m s.e true c.kind c.shares c.counters 1#u64
      (served Switch.Storage.bounded PhysicalQueue.ops lookup link s.e 0#u64
        (wrap Unit c.kind c.shares c.counters 1#u64) eligible c.buffer s.queue s.packets true)

theorem applied {c : Case} (w : c = paused ∨ c = exhausted) : Applied c := by
  have which : Example c.physical := by
    rcases w with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨ds, positive⟩ := supplied which
  have pre : Switch.BufferView Slice.val c.buffer (trafficOf c.physical.waiting) c.physical.cursor := by
    rcases w with rfl | rfl
    · exact ⟨rfl, healthy _ 1000#u64 false (by decide) (by decide) rfl rfl,
        by simp [Switch.IndexAt, Indexed, paused, blocked]⟩
    · exact at_resume
  have linked : ∀ v ∈ c.physical.waiting, link v.2 = incoming v.1 v.2.kind := by
    intro v mem
    have found := ds.flow v mem
    change ok (match [flow0, flow1].find? (·.id == v.2.flow) with
      | some f => core.result.Result.Ok f
      | none => .Err (ExecutionError.UnknownFlow v.2.flow)) = ok (.Ok v.1) at found
    unfold link
    cases h : [flow0, flow1].find? (·.id == v.2.flow) <;> simp [h] at found
    subst found; rfl
  have active : Switch.Active false c.buffer.order.isSome (mask c.physical.holders) := by
    rcases w with rfl | rfl <;> exact ⟨fun h => h, fun h => by contradiction⟩
  have shape : Shape c.shares c.counters 1#u64 := by
    rcases w with rfl | rfl <;> refine ⟨by decide, rfl, ?_⟩ <;>
      simp [paused, exhausted, values, pair]
  have frames : Frames c.kind c.shares c.physical.waiting := by
    intro drr v mem
    rcases w with rfl | rfl
    · simp only [paused, bypass, bypassQueue, thirdQueue, Fifo.pause, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    · cases drr
  exact switch_tx_ready_refines Unit true pre PhysicalQueue.model ds
    (ctrl := OrderedSet.ops) (sets := some (sets c.physical.holders)) (Switch.classified ds) (counts _)
    active linked Switch.Storage.bounded_rings
    (e := c.physical.e) (by rcases w with rfl | rfl <;> rfl) positive
    (by rcases w with rfl | rfl <;> decide) (reads c.physical which) shape frames 14#u64 none true

end RoundProof.Witness
