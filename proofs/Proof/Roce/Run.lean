import Proof.Roce.Capture

/-! One sender, one receiver, two marked packets. Each distinct owner
state is used both as a post-state and as the next pre-state. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.dcqcn
open PfcControl.HostRole.Witness (flowRow packetRow)

def stop := 200000#u64
def nodes := 8#u64

def flow : FlowDescriptor :=
  ⟨0#u64, 0#u64, 1#u64, 3#u8, 3#u8, false,
    alloc.vec.Vec.from [0#u64, 3#u64, 5#u64, 6#u64] (by scalar_tac),
    alloc.vec.Vec.from [1#u64, 7#u64, 4#u64, 2#u64] (by scalar_tac)⟩

def initial : DcqcnController :=
  ⟨⟨1000000000#u64, 10000000#u64, 1000000000#u64, 250000000#u64, 250000000#u64,
    4611686018427387904#u64, 1000#u64, 1000#u64, 5000#u64, 1#u32, false⟩,
    9223372036854775808#u64, 1000000000#u64, 1000000000#u64,
    0#u64, 0#u64, 0#u64, 0#u32, false, false, false, false⟩

def marked := {initial with
  armed := true, decrease_pending := true, next_alpha_ns := 35048#u64, next_decrease_ns := 35049#u64}

def cut := {marked with
  alpha_q63 := 4611686018427387904#u64, current_rate_bps := 937500000#u64
  next_alpha_ns := 36048#u64, next_decrease_ns := 36049#u64, next_increase_ns := 50049#u64
  stage := 2#u32, decrease_pending := false, increase_armed := true}

def finalController := {cut with
  alpha_q63 := 1073741824#u64, current_rate_bps := 996093750#u64
  next_alpha_ns := 68048#u64, next_decrease_ns := 68049#u64, next_increase_ns := 70049#u64}

def sender : RoceGenerator :=
  ⟨⟨0#u64, 50000#u64, 1000#u64, 1500#u64, 0#u128⟩, initial,
    0#u64, 0#u64, 0#u64, 0#u64, 30000#u64, 1000#u64, true, true, false, .Dcqcn⟩

def start : Pair :=
  ⟨⟨flow.id, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, 0#u64⟩,
    13037464221810071267#u64, ⟨0#u64, 0#u64, 0#u64⟩, .Roce sender⟩, sender,
    ⟨flow.id, 1500#u64, 0#u64, 1#u64, 0#u64, 64#u64, 500000#u64, none, true⟩,
    ⟨1#u64, 0#u64, 0#u64⟩, ⟨0#u64, 0#u64, 0#u64⟩⟩

def sent : Pair :=
  let r := {sender with
    pacer := {sender.pacer with credit_quanta := 42000000000000#u128}
    next_psn := 1000#u64, rto_deadline_ns := 30000#u64
    pacer_armed := false, window_parked := true}
  let g := {start.g with
    packets_emitted := 1#u64, bytes_emitted := 1000#u64, kind := .Roce r
    next_emission := ⟨.Blocked, 50000#u64, 0#u64⟩, feedback := ⟨0#u64, 1000#u64, 1000#u64⟩}
  {start with r, g, src := ⟨2#u64, 1#u64, 0#u64⟩}

def rewound : Pair :=
  let r := {sent.r with
    next_psn := 0#u64, rto_deadline_ns := 60000#u64,
    pacer_armed := true, window_parked := false}
  {sent with r, g := {sent.g with kind := .Roce r, next_emission := ⟨.Scheduled, 50000#u64, 0#u64⟩}}

def received : Pair :=
  {rewound with peer := {start.peer with expected_psn := 1000#u64}, dst := ⟨1#u64, 1#u64, 1#u64⟩}

def acknowledged : Pair :=
  let r := {rewound.r with
    controller := marked, next_psn := 1000#u64, snd_una := 1000#u64,
    rto_deadline_ns := 0#u64}
  {received with r, g := {received.g with kind := .Roce r, feedback := ⟨1#u64, 0#u64, 0#u64⟩}}

def lastSent : Pair :=
  let r := {acknowledged.r with
    controller := cut, pacer := {sender.pacer with credit_quanta := 84875000000000#u128}
    next_psn := 1500#u64, rto_deadline_ns := 80000#u64, pacer_armed := false}
  let g := {acknowledged.g with
    packets_emitted := 2#u64, bytes_emitted := 1500#u64, kind := .Roce r
    next_emission := ⟨.Blocked, 50000#u64, 0#u64⟩, feedback := ⟨1#u64, 500#u64, 500#u64⟩}
  {acknowledged with r, g, src := ⟨3#u64, 2#u64, 0#u64⟩}

def lastReceived : Pair :=
  {lastSent with peer := {start.peer with expected_psn := 1500#u64}, dst := ⟨2#u64, 2#u64, 2#u64⟩}

def complete : Pair :=
  let r := {lastReceived.r with
    controller := finalController, snd_una := 1500#u64,
    rto_deadline_ns := 0#u64}
  {lastReceived with r, g := {lastReceived.g with
    kind := .Roce r, next_emission := ⟨.Finished, 50000#u64, 0#u64⟩, feedback := ⟨2#u64, 0#u64, 0#u64⟩}}

def token : PacketDescriptor := ⟨0#u64, flow.id, 0#u64, false, .RocePacingTimer⟩
def firstData : RoceDataHeader := ⟨0#u64, 0#u64, false⟩
def lastData : RoceDataHeader := ⟨1000#u64, 50000#u64, false⟩
def firstAck : RoceAckHeader := ⟨1000#u64, 0#u64, 1000#u32, true⟩
def lastAck : RoceAckHeader := ⟨1500#u64, 50000#u64, 500#u32, true⟩

def data1 : PacketDescriptor := ⟨8#u64, flow.id, 1000#u64, false, .RoceData firstData⟩
def data2 : PacketDescriptor := ⟨16#u64, flow.id, 500#u64, false, .RoceData lastData⟩
def ack1 : PacketDescriptor := ⟨1#u64, flow.id, 64#u64, false, .RoceAck firstAck⟩
def ack2 : PacketDescriptor := ⟨9#u64, flow.id, 64#u64, false, .RoceAck lastAck⟩

def tick (t n : U64) : Event := ⟨⟨t, 1#u16, flow.source, n⟩, flow.source, .PacingTimer, token.id⟩
def timeout (t n : U64) : Event := {tick t n with kind := .RetransmissionTimeout}
def ready (t node n id : U64) : Event := ⟨⟨t, 2#u16, node, n⟩, node, .TxReady, id⟩
def arrive (t fromNode n node id : U64) : Event :=
  ⟨⟨t, 0#u16, fromNode, n⟩, node, .RemoteArrival, id⟩

def tick1 := tick 0#u64 0#u64
def alarm1 := timeout 30000#u64 1#u64
def arrive1 := arrive 32000#u64 6#u64 2#u64 flow.target data1.id
def reply1 := arrive 34048#u64 2#u64 2#u64 flow.source ack1.id
def tick2 := tick 50000#u64 5#u64
def arrive2 := arrive 66000#u64 6#u64 5#u64 flow.target data2.id
def reply2 := arrive 68048#u64 2#u64 5#u64 flow.source ack2.id

end RoceProof.Witness
