import Proof.Wfq.Exact
import Proof.Wfq.Fluid

/-! The unedited 17,000 ns cut of configs/leanguard/wfq_pfc.toml,
switch node 14, queue 0. The initially busy packet is 199. On release
the smaller finish of 54 is blocked and 217 wins at position one.
Compare every rational as a numerator and denominator, including both
class arrays and every listed packet, through 217's completion. -/
namespace WfqWitness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open WfqProof LeanGuard.Days.Semantics alloc.vec

structure Capture where
  weights : List Nat
  before : List Nat
  initial : List (List Nat)
  rows : List (List Nat)
  listing : List (List Nat)
  paused : List Nat
  deriving Repr, DecidableEq

def captured : Capture where
  weights := [1, 3]
  before := [28000, 1, 16000, 48000, 1, 40000, 1, 3, 4]
  initial := [
    [199, 1, 1000, 0, 32000, 1],
    [54, 0, 1000, 3, 32000, 1],
    [217, 1, 1000, 0, 104000, 3],
    [235, 1, 1000, 0, 112000, 3],
    [72, 0, 1000, 3, 40000, 1],
    [253, 1, 1000, 0, 40000, 1],
    [90, 0, 1000, 3, 48000, 1]]
  rows := [
    [17000, 0, 7, 47, 0, 8000000000, 271, 1, 1000, 0, 40000, 1, 128000, 3, 30000, 1, 17000, 48000, 1, 128000, 3, 3, 5],
    [17000, 1, 14, 46, 1, 8000000000, 199, 1, 1000, 0, 0, 0, 0, 0, 30000, 1, 17000, 48000, 1, 128000, 3, 3, 4],
    [17000, 2, 14, 48, 2, 8000000000, 217, 1, 1000, 0, 0, 0, 104000, 3, 30000, 1, 17000, 48000, 1, 128000, 3, 3, 4],
    [18000, 1, 14, 49, 1, 8000000000, 217, 1, 1000, 0, 0, 0, 0, 0, 32000, 1, 18000, 48000, 1, 128000, 3, 3, 3]]
  listing := [
    [217, 1, 1000, 0, 104000, 3],
    [54, 0, 1000, 3, 32000, 1],
    [235, 1, 1000, 0, 112000, 3],
    [72, 0, 1000, 3, 40000, 1],
    [253, 1, 1000, 0, 40000, 1],
    [271, 1, 1000, 0, 128000, 3],
    [90, 0, 1000, 3, 48000, 1]]
  paused := [3]

def initialTags (id : Nat) : Option Q :=
  if id = 199 ∨ id = 54 then some ⟨32000,1⟩
  else if id = 217 then some ⟨104000,3⟩
  else if id = 235 then some ⟨112000,3⟩
  else if id = 72 ∨ id = 253 then some ⟨40000,1⟩
  else if id = 90 then some ⟨48000,1⟩
  else none

def waiting : List PayloadId := [54#u64,217#u64,235#u64,72#u64,253#u64,90#u64]

def initialState : State Entries where
  weights := Vec.from [1#u64,3#u64] (by change 2 ≤ Usize.max; scalar_tac)
  virtual_time := ⟨28000,1⟩
  last_updated_ns := 16000#u64
  finish_times := Vec.from [⟨48000,1⟩, ⟨40000,1⟩] (by change 2 ≤ Usize.max; scalar_tac)
  active_packets := Vec.from [3#u64,4#u64] (by change 2 ≤ Usize.max; scalar_tac)
  packet_finish_times := initialTags

def source : WfqSpec.Port :=
  ⟨[1,3], ⟨28000,16000,[48000,40000],[3,4]⟩, tags id initialTags,
    [54,217,235,72,253,90], some 199⟩

theorem source_eq : port id initialState waiting (some 199#u64) = source := by
  simp [source, port, initialState, weights, clock, waiting, rat]

def incoming : PacketDescriptor := ⟨271#u64,1#u64,1000#u64,false,.Data⟩
def rate : U64 := 8000000000#u64

def descriptor (payload : Nat) : Packet :=
  ⟨payload, if [54,72,90].contains payload then 0 else 1, 1000⟩

def priority (payload : Nat) : Nat := if (descriptor payload).flow = 0 then 3 else 0

def eligible (payload : Nat) : Bool := priority payload != 3

private def pair (q : Rat) := [q.num.toNat, q.den]

private def snapshot (s : Wfq.State) :=
  pair s.virtualTime ++ [s.lastUpdatedNs] ++ s.finishTimes.flatMap pair ++ s.activePackets

private def showListing (s : WfqSpec.Port) :=
  (WfqSpec.listing s.tags descriptor priority (s.serving.toList ++ s.waiting)).map fun v =>
    [v.packet.id, v.packet.flow, v.packet.sizeBytes, v.priority] ++ pair v.finish

private def row (key : List Nat) (kind : Nat) (p : Packet)
    (start finish : Option Rat) (s : WfqSpec.Port) :=
  key ++ [kind, rate.val, p.id, p.flow, p.sizeBytes, if kind = 0 then priority p.id else 0] ++
    (start.map pair).getD [0,0] ++ (finish.map pair).getD [0,0] ++ snapshot s.clock

/-- Event keys are inputs to the role. The two completed identities
and the selected packet come from the successive service slots. -/
def replay : Option Capture := do
  let (a, start, finish) ← (WfqSpec.enqueue source rate.val 17000 (packet incoming)).toOption
  let prior ← a.serving
  let b ← (WfqSpec.complete a rate.val 17000 (descriptor prior)).toOption
  let c := WfqSpec.select b eligible
  let picked ← c.serving
  let tag ← c.tags picked
  let d ← (WfqSpec.complete c rate.val 18000 (descriptor picked)).toOption
  return {
    weights := source.weights
    before := snapshot source.clock
    initial := showListing source
    rows := [
      row [17000,0,7,47] 0 (packet incoming) (some start) (some finish) a,
      row [17000,1,14,46] 1 (descriptor prior) none none b,
      row [17000,2,14,48] 2 (descriptor picked) none (some tag) c,
      row [18000,1,14,49] 1 (descriptor picked) none none d]
    listing := showListing c
    paused := [3]
  }

/-- Expose the ordinary merge sort equation for two classes so that
the kernel can compute the three clocks without native evaluation. -/
private def pairSort : List Class → List Class
  | [a,b] => if a.1 ≤ b.1 then [a,b] else [b,a]
  | xs => sorted xs

theorem pairSort_eq (xs : List Class) : sorted xs = pairSort xs := by
  unfold pairSort
  split
  · simp [sorted]
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem replay_matches : replay = some captured := by
  simp only [replay, WfqSpec.enqueue, WfqSpec.complete, Wfq.enqueue, Wfq.complete,
    reference_advance, pairSort_eq]
  decide +kernel

end WfqWitness
