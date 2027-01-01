import Proof.Round.Adaptive.Process
import Proof.Round.Adaptive.Eight

/-! # The messages between the two rounds

The worker sends each batch to itself because it owns every slot.
The first batch brings rank zero to the leaf. The second batch carries
the two chosen ranks to the spines. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo quiet none₃ v wires okay okay_is)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def data₀ : image.PacketDescriptor := ⟨0#u64, 0#u64, 1000#u64, false, .TcpData ⟨0#u64, 0#u64, false⟩⟩
def data₁ : image.PacketDescriptor := ⟨6#u64, 0#u64, 1000#u64, false, .TcpData ⟨1000#u64, 0#u64, false⟩⟩

noncomputable def toLeaf : cpu.rounds.Batch :=
  ⟨0#u64, v [⟨six.event, data₀⟩, ⟨eight.event, data₁⟩],
    some ⟨v [(2#u64, ⟨0#u64, 0#u32⟩), (2#u64, ⟨6#u64, 0#u32⟩)], .Int (v [])⟩⟩

def toSpines : cpu.rounds.Batch :=
  ⟨1#u64, v [⟨⟨⟨300#u64, 0#u16, 2#u64, 2#u64⟩, 5#u64, .RemoteArrival, 0#u64⟩, data₀⟩,
    ⟨⟨⟨350#u64, 0#u16, 2#u64, 5#u64⟩, 4#u64, .RemoteArrival, 6#u64⟩, data₁⟩],
    some ⟨v [(5#u64, ⟨0#u64, 1#u32⟩), (4#u64, ⟨6#u64, 0#u32⟩)], .Int (v [])⟩⟩

def go₀ : cpu.rounds.Inbound := .Command (.Run 101#u64 0#u64)
def go₁ : cpu.rounds.Inbound := .Command (.Run 201#u64 1#u64)
def finish : cpu.rounds.Inbound := .Command (.Finish 1#u64)
noncomputable def comes : List cpu.rounds.Inbound := [go₀, .Batch toLeaf, go₁, .Batch toSpines, finish]

worker_call began := okay (cpu.rounds.open_worker heap timers ops 0#usize 1#usize lps) using [okay, lps]
worker_call least := cpu.rounds.least_pending heap timers ops began using [began]
noncomputable abbrev ready : cpu.rounds.Worker L L := { least.2 with counters := { least.2.counters with probes := 0#u64 } }

worker_call took₀ := cpu.rounds.take false true false heap timers ops wires ready go₀ solo
    ⟨[.Batch toLeaf, go₁, .Batch toSpines, finish], [go₀], [], []⟩
  using [least, go₀]

end DispatchProof.Accept.Adaptive.Whole
