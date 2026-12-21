import Proof.Tcp.Enqueue
import Proof.Tcp.Trace
import Proof.Tcp.BankModel

/-! Scalar's first sending flow in the Reno loss fixture and its CUBIC
variant. The sender words include every generator, feedback, transport,
controller and active timer field. Data is ordered by service, then queue.
See tests/tcp_witness/host.rs for the capture and CheckHost.lean for replay. -/

namespace TcpHostWitness

open Aeneas Aeneas.Std RustTime TcpProof TcpProof.Host

structure Output where
  generator : List ℕ
  data : List (List ℕ)
  timer : List ℕ
  cursor : ℕ
  sourced : ℕ
  deriving DecidableEq, Repr

structure Capture where
  nodes : ℕ
  stop : ℕ
  generator : List ℕ
  counters : List ℕ
  start : List ℕ
  reserved : List ℕ
  launch : Output
  preAck : List ℕ
  arrival : List ℕ
  header : List ℕ
  record : List ℕ
  progress : Output
  deriving DecidableEq, Repr

/-- Words pinned independently of both the input constructors and
the extracted execution. -/
def reno : Capture where
  nodes := 96
  stop := 3000000000
  generator := [0, 0, 0, 0, 0, 0, 11381332733859540852, 0, 0, 0, 3500, 1460, 40, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1000000000, 0, 1460, 2920, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  counters := [1, 0, 1]
  start := [0, 0, 0, 0, 0, 0]
  reserved := [0, 0, 1460, 0, 0, 0, 0]
  launch := {
    generator := [0, 2, 2920, 1, 0, 0, 11381332733859540852, 0, 2920, 2920, 3500, 1460, 40, 2920, 0,
      2920, 0, 0, 96, 1, 0, 0, 1000000000, 0, 1460, 2920, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0,
      1000000000, 1, 1000000000]
    data := [[0, 0, 1460, 0, 0, 0, 0], [96, 0, 1460, 0, 1460, 0, 0]]
    timer := [1000000000, 1, 0, 1, 0, 96]
    cursor := 2
    sourced := 2
  }
  preAck := [4, 4, 14]
  arrival := [12726, 0, 16, 8, 0, 196]
  header := [1460, 1460, 0]
  record := [0, 0, 12726, 1460, 12726, 2920, 1460, 0, 1460, 2920, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1460, 4380, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  progress := {
    generator := [0, 3, 3500, 1, 0, 0, 11381332733859540852, 1, 2040, 2040, 3500, 1460, 40, 3500,
      1460, 2040, 0, 0, 384, 2, 12726, 6363, 1000000000, 0, 1460, 4380, 65535, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 384, 1460, 1000012726, 2, 1000000000]
    data := [[384, 0, 580, 0, 2920, 12726, 0]]
    timer := [1000012726, 1, 0, 14, 0, 384]
    cursor := 5
    sourced := 5
  }

def cubic : Capture where
  nodes := 96
  stop := 3000000000
  generator := [0, 0, 0, 0, 0, 0, 3206954277675040549, 0, 0, 0, 100000, 1460, 40, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1000000000, 1, 1460, 1000000000, 44886986301, 0, 0, 0, 0, 0, 0, 18446744073709551615,
    0, 0]
  counters := [1, 0, 1]
  start := [0, 0, 0, 0, 0, 0]
  reserved := [0, 0, 1460, 0, 0, 0, 0]
  launch := {
    generator := [0, 1, 1460, 1, 0, 0, 3206954277675040549, 0, 1460, 1460, 100000, 1460, 40, 1460,
      0, 1460, 0, 0, 0, 1, 0, 0, 1000000000, 1, 1460, 1000000000, 44886986301, 0, 0, 0, 0, 0, 0,
      18446744073709551615, 0, 0, 0, 0, 1000000000, 1, 1000000000]
    data := [[0, 0, 1460, 0, 0, 0, 0]]
    timer := [1000000000, 1, 0, 1, 0, 0]
    cursor := 1
    sourced := 1
  }
  preAck := [2, 2, 8]
  arrival := [12726, 0, 16, 5, 0, 100]
  header := [1460, 1460, 0]
  record := [1, 0, 12726, 1460, 12726, 1460, 1460, 0, 1460, 1000000000, 44886986301, 0, 0, 0, 0, 0,
    0, 18446744073709551615, 0, 0, 1460, 2000000000, 44886986301, 0, 0, 0, 0, 0, 0,
    18446744073709551615, 12726, 0]
  progress := {
    generator := [0, 3, 4380, 1, 0, 0, 3206954277675040549, 1, 2920, 2920, 100000, 1460, 40, 4380,
      1460, 2920, 0, 0, 288, 2, 12726, 6363, 1000000000, 1, 1460, 2000000000, 44886986301, 0, 0, 0,
      0, 0, 0, 18446744073709551615, 12726, 0, 288, 1460, 1000012726, 2, 1000000000]
    data := [[192, 0, 1460, 0, 1460, 12726, 0], [288, 0, 1460, 0, 2920, 12726, 0]]
    timer := [1000012726, 1, 0, 8, 0, 288]
    cursor := 4
    sourced := 4
  }

def sample (cc : Bool) := if cc then cubic else reno

def owner : Node := 0#u64
def source : Source := ⟨owner,96#u64,0#u64,0#u64⟩
def packet := segment source 0#u64 0#u64 1460#u64 false
def header : Header := ⟨0#u64,0#u64,false⟩
def parent : event.Event := ⟨⟨0#u64,0#u16,owner,0#u64⟩,owner,.PacketArrival,packet.id⟩
def wireAck : image.TcpAckHeader := ⟨1460#u64,1460#u64,0#u64⟩
def acknowledgement : AckHeader := ⟨wireAck.acknowledgment,wireAck.echoed_sent_time_ns,false⟩
def arrival (cc : Bool) : event.Event :=
  ⟨⟨12726#u64,0#u16,16#u64,if cc then 5#u64 else 8#u64⟩,owner,.RemoteArrival,
    if cc then 100#u64 else 196#u64⟩

def sender (cc : Bool) : Sender :=
  let control : Controller :=
    if cc then .Cubic ⟨1460#u64,1000000000#u64,44886986301#u64,.SlowStart,0#u64,0#u64,
      0#u64,0#u64,0#u64,18446744073709551615#u64,0#u64,0#u64⟩
    else .Reno ⟨1460#u64,2920#u64,65535#u64,.SlowStart,0#u64,0#u64,0#u64⟩
  ⟨if cc then 100000#u64 else 3500#u64,1460#u64,40#u64,0#u64,0#u64,0#u64,
    0#u64,0#u64,0#u64,0#u64,none,0#u64,0#u64,1000000000#u64,control⟩

def gen (cc : Bool) : Gen :=
  ⟨0#u64,0#u64,0#u64,⟨.Scheduled,0#u64,0#u64⟩,
    if cc then 3206954277675040549#u64 else 11381332733859540852#u64,
    ⟨0#u64,0#u64,0#u64⟩,.Tcp (sender cc)⟩

def running (cc : Bool) : Sender :=
  let flight := if cc then 1460#u64 else 2920#u64
  let id := if cc then 0#u64 else 96#u64
  { sender cc with
    next_sequence := flight, bytes_in_flight := flight, last_attempt := id
    timer_generation := 1#u64
    active_timer := some ⟨id,0#u64,1000000000#u64,1#u64,1000000000#u64⟩ }

theorem ordinary_mode (cc : Bool) : mode (running cc).control = false := by
  cases cc <;> rfl

def active (cc : Bool) : Gen :=
  stored (blocked (gen cc) (if cc then 1#u64 else 2#u64) (running cc).next_sequence) (running cc)

end TcpHostWitness
