import Proof.Dispatch.OnSpec.MeteredPort
import Proof.Accept.Hpcc

/-! # A compiled image has a port that stamps

The image is the one that the compiler makes of `tests/accept/Hpcc.toml`, and the validator accepts it (`image_accepted`). Its flow
crosses the ports of the links 3 and 4. The rows of the telemetry have no other premise about the image. -/

open Aeneas Aeneas.Std Result RustTime DispatchProof DispatchProof.Accept DispatchProof.Accept.Hpcc
open HpccProof (hopOf)
open SwitchReady (begins)
open DispatchProof.Small (vec_val slice_val')

namespace DispatchProof.OnSpec.MeteredWitness

attribute [local congr] DispatchProof.Small.lazy

/-- The telemetry of the port of the link 3, the first switch of the route. -/
def firstPort : hpcc.SwitchIntState := ⟨0#u64, true, Small.vec []⟩

theorem first_port : ∃ s q, compiled.switch_states.val[1]? = some s ∧ s.queues.val = [q] ∧ q.egress_link = some 3#u64 ∧
    SwitchReady.intOf q.pfc = some firstPort := by
  refine ⟨_, _, by look []; rfl, by look []; rfl, rfl, rfl⟩

/-- A data packet of the flow. -/
def packet (header : hpcc.HpccDataHeader) : image.PacketDescriptor := ⟨10#u64, 0#u64, 1000#u64, false, .HpccData header⟩

/-- The record after one port and after two. -/
def once : alloc.vec.Vec hpcc.HpccIntHop := Small.vec [⟨2000#u64, 5000#u64, 0#u64⟩]
def twice : alloc.vec.Vec hpcc.HpccIntHop := Small.vec [⟨2000#u64, 5000#u64, 0#u64⟩, ⟨0#u64, 7000#u64, 0#u64⟩]

/-- **The first port of the route starts the record**: 2000 bytes wait, the time is 5000 ns, and the port has sent nothing. -/
theorem first_stamp (header) : Stamped compiled 3#u64 firstPort (packet header) 2000#u64 5000#u64 none (some once) 1000#u64 :=
  stamp_spec (first := true) (left := some once) (by unfold begins HostArm.flowOf ControlFrame.result packet; compute)
    (by compute [SwitchReady.stamp, packet, firstPort, once, ControlFrame.result])
    fun _ is => is

/-- **The second port extends the record.** Its queue is empty when the packet leaves at 7000 ns. -/
theorem second_stamp (header) : Stamped compiled 4#u64 firstPort (packet header) 0#u64 7000#u64 (some once) (some twice) 1000#u64 :=
  stamp_spec (first := false) (left := some twice) (by unfold begins HostArm.flowOf ControlFrame.result packet; compute)
    (by compute [SwitchReady.stamp, packet, firstPort, once, twice, ControlFrame.result])
    fun _ is => is

/-- The shipped accounting of the two departures gives these records. -/
theorem shipped (header) :
    scalar.hpcc.switch_int_dequeue 3#u64 firstPort (packet header) 2000#u64 5000#u64 true =
      ok (.Ok (some ⟨10#u64, once⟩), { firstPort with tx_bytes := 1000#u64 }) ∧
    scalar.hpcc.switch_int_dequeue 4#u64 { firstPort with live_int := Small.vec [⟨10#u64, once⟩] } (packet header) 0#u64 7000#u64 false =
      ok (.Ok (some ⟨10#u64, twice⟩), { firstPort with tx_bytes := 1000#u64 }) := by
  constructor
  · compute [packet, firstPort, once, alloc.vec.Vec.with_capacity]
  · compute [packet, firstPort, once, twice, alloc.vec.Vec.with_capacity, hpcc.HpccPacketInt.Insts.CoreCloneClone.clone,
      HpccProof.clone_vec_int_hop, event.PayloadId.Insts.CoreCloneClone.clone]

/-- An acknowledgment of the flow. -/
def reply (header : image.RoceAckHeader) : image.PacketDescriptor := ⟨11#u64, 0#u64, 64#u64, false, .HpccAck header⟩

/-- **The port of the link 5 lies on no forward route of HPCC, and it does not count.** The specification counts there
    (see `Counts`). The acknowledgment takes its record along. -/
theorem reply_stamp (header) :
    Stamped compiled 5#u64 { firstPort with stamps := false } (reply header) 0#u64 9000#u64 (some twice) (some twice) 0#u64 :=
  stamp_spec (first := false) (left := some twice) (by unfold begins reply; rfl)
    (by compute [SwitchReady.stamp, reply, firstPort, twice]) fun _ is => is

end DispatchProof.OnSpec.MeteredWitness
