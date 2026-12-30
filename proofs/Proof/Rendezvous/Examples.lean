import Proof.Rendezvous.Spec

/-!
# Worked cases of the clear-to-send rule

Each case is computed by hand from the source that `Spec.lean` names, and closed by `rfl` or
`decide`. Chunks are numbered from 0 over a connection. Most cases use slots of 1,000 bytes, so
that the numbers stay small.
-/

namespace RendezvousSpec.Examples

open RendezvousSpec

/-- Four slots of 1,000 bytes, emptied at once. -/
def four : Config := ⟨4, 1000, 64, none, 0⟩

/-- Two slots, emptied at once. -/
def two : Config := ⟨2, 1000, 64, none, 0⟩

/-- Two slots, each emptied in 50 ns. -/
def slow : Config := ⟨2, 1000, 64, none, 50⟩

/-! ## 1. Chunks -/

/-- 2,500,000 bytes over NCCL's 1 MiB slots: two full chunks and the rest. -/
example : chunks Config.default 2500000 = [1048576, 1048576, 402848] := by decide

/-- Boundary: an exact multiple has no empty chunk; one byte more has one more chunk. -/
example : chunks four 3000 = [1000, 1000, 1000] := by decide
example : chunks four 3001 = [1000, 1000, 1000, 1] := by decide
example : chunks four 1 = [1] := by decide

/-- Messages of 2,500 and 800 bytes on one connection: chunks 0–2 and chunk 3. -/
example : (List.range (total four [2500, 800])).map
    (fun i => (messageOf four [2500, 800] i, sizeOf four [2500, 800] i)) =
    [(0, 1000), (0, 1000), (0, 500), (1, 800)] := by decide

/-! ## 2. Receiver -/

/-- The rank enters with 6 chunks to come and four slots: four CTS messages leave at once. -/
example : Receiver.init.step four 6 .enter =
    (⟨true, 4, [], 0, false⟩, [.cts 0, .cts 1, .cts 2, .cts 3]) := by decide

/-- With two chunks to come it sends two. -/
example : Receiver.init.step four 2 .enter =
    (⟨true, 2, [], 0, false⟩, [.cts 0, .cts 1]) := by decide

/-- Chunk 0 is delivered: its slot is free, and chunk 4 gets it. -/
example : (⟨true, 4, [], 0, false⟩ : Receiver).step four 6 (.delivered 0) =
    (⟨true, 5, [], 1, false⟩, [.cts 4]) := by decide

/-- Chunk 1 is delivered before chunk 0 (a loss on the flow of chunk 0). No slot is reused until
chunk 0 is there; then two CTS messages leave at once. -/
example : (⟨true, 4, [], 0, false⟩ : Receiver).step four 6 (.delivered 1) =
    (⟨true, 4, [1], 0, false⟩, []) := by decide
example : (⟨true, 4, [1], 0, false⟩ : Receiver).step four 6 (.delivered 0) =
    (⟨true, 6, [], 2, false⟩, [.cts 4, .cts 5]) := by decide

/-- The last chunks need no further CTS. -/
example : (⟨true, 6, [], 2, false⟩ : Receiver).step four 6 (.delivered 2) =
    (⟨true, 6, [], 3, false⟩, []) := by decide

/-- A slow receiver. Chunk 0 is delivered and its slot is emptied for 50 ns. Chunk 1 is delivered
in this time and waits. After the 50 ns the CTS of chunk 2 leaves, and slot 1 is emptied. -/
example : (⟨true, 2, [], 0, false⟩ : Receiver).step slow 4 (.delivered 0) =
    (⟨true, 2, [0], 0, true⟩, [.copy 0 50]) := by decide
example : (⟨true, 2, [0], 0, true⟩ : Receiver).step slow 4 (.delivered 1) =
    (⟨true, 2, [1, 0], 0, true⟩, []) := by decide
example : (⟨true, 2, [1, 0], 0, true⟩ : Receiver).step slow 4 .copied =
    (⟨true, 3, [1], 1, true⟩, [.copy 1 50, .cts 2]) := by decide

/-! ## 3. Sender -/

/-- The data of three chunks is there, but no CTS: nothing leaves. -/
example : Sender.init.step four 6 (.data 3) = (⟨3, [], 0, [], 0⟩, []) := by decide

/-- The CTS of chunk 0 arrives: chunk 0 leaves, and only chunk 0. -/
example : (⟨3, [], 0, [], 0⟩ : Sender).step four 6 (.cts 0) =
    (⟨3, [], 1, [], 0⟩, [.send 0]) := by decide

/-- The CTS of chunk 0 is lost and sent again, so that of chunk 1 arrives first. Chunk 1 waits,
and both leave in order when the CTS of chunk 0 is there. -/
example : (⟨3, [], 0, [], 0⟩ : Sender).step four 6 (.cts 1) =
    (⟨3, [1], 0, [], 0⟩, []) := by decide
example : (⟨3, [1], 0, [], 0⟩ : Sender).step four 6 (.cts 0) =
    (⟨3, [], 2, [], 0⟩, [.send 0, .send 1]) := by decide

/-- The CTS messages came first: the data leaves as soon as it is there. -/
example : (⟨0, [1, 0], 0, [], 0⟩ : Sender).step four 6 (.data 3) =
    (⟨3, [], 2, [], 0⟩, [.send 0, .send 1]) := by decide

/-- Boundary: two slots, two chunks under way. The CTS of chunk 2 overtakes the acknowledgement
of chunk 0, so the sender has no slot yet. The acknowledgement frees it. -/
example : (⟨4, [], 2, [], 0⟩ : Sender).step two 4 (.cts 2) =
    (⟨4, [2], 2, [], 0⟩, []) := by decide
example : (⟨4, [2], 2, [], 0⟩ : Sender).step two 4 (.acked 0) =
    (⟨4, [], 3, [], 1⟩, [.send 2]) := by decide

/-- An acknowledgement of chunk 1 alone frees no slot: completions count in order. -/
example : (⟨4, [2], 2, [], 0⟩ : Sender).step two 4 (.acked 1) =
    (⟨4, [2], 2, [1], 0⟩, []) := by decide

/-- A tie: the CTS of chunk 2 and the acknowledgement of chunk 0 at the same instant start
chunk 2 in either order. -/
example : (((⟨4, [], 2, [], 0⟩ : Sender).step two 4 (.cts 2)).1.step two 4 (.acked 0)).1 =
    (((⟨4, [], 2, [], 0⟩ : Sender).step two 4 (.acked 0)).1.step two 4 (.cts 2)).1 := by decide

/-! ## 4. Predecessor lists -/

/-- Two messages of 3,000 bytes, four slots. Chunk 5 waits for the CTS messages of chunks 2–5,
for the acknowledgements of chunks 0 and 1, and for what messages 0 and 1 wait for. -/
example : needs four [3000, 3000] (.data 5) =
    { messages := [0, 1], granted := [2, 3, 4, 5], acked := [0, 1] } := by decide
example : needs four [3000, 3000] (.cts 5) = { delivered := [0, 1] } := by decide
example : needs four [3000, 3000] (.cts 3) = { enter := true } := by decide
example : needs four [3000, 3000] (.data 0) = { messages := [0], granted := [0] } := by decide

/-- A stage that waited for message 1 waits for its three chunks and the chunk before them. -/
example : deliveryNeeds four [3000, 3000] 1 = { delivered := [2, 3, 4, 5] } := by decide
example : completionNeeds four [3000, 3000] 0 = { acked := [0, 1, 2] } := by decide

/-- A slow receiver: a CTS waits for the end of one copy, a copy for its chunk and the copy
before it. -/
example : needs slow [4000] (.cts 2) = { copied := [0] } := by decide
example : needs slow [4000] (.copy 1) = { delivered := [1], copied := [0] } := by decide
example : deliveryNeeds slow [4000] 0 = { copied := [3] } := by decide

/-! ## 5. Whole connections in time

Every CTS takes `cts` ns to the sender, every chunk `data` ns to the receiver, and every
acknowledgement `ack` ns back, whatever else is on the way. A row gives the instants at which the
CTS leaves, the chunk starts and the chunk is delivered. `needs` alone decides them. -/

structure Delays where
  cts : Nat
  data : Nat
  ack : Nat

structure Row where
  posted : Nat
  started : Nat
  delivered : Nat
  copied : Nat
  deriving DecidableEq, Repr

def latest (rows : List Row) (at_ : Row → Nat) (is : List Nat) : Nat :=
  is.foldl (fun t i => max t ((rows[i]?.map at_).getD 0)) 0

/-- The row of the next chunk. `enter` is the instant at which the receiver enters and `ready m`
that at which the waits of message `m` are met. -/
def row (c : Config) (sizes : List Nat) (d : Delays) (enter : Nat) (ready : Nat → Nat)
    (rows : List Row) : Row :=
  let i := rows.length
  let p := needs c sizes (.cts i)
  let posted := max (if p.enter then enter else 0)
    (max (latest rows Row.delivered p.delivered) (latest rows Row.copied p.copied))
  let q := needs c sizes (.data i)
  let started := max (max (posted + d.cts) (q.messages.foldl (fun t m => max t (ready m)) 0))
    (max (latest rows (fun r => r.posted + d.cts) (q.granted.filter (· < i)))
      (latest rows (fun r => r.delivered + d.ack) q.acked))
  let k := needs c sizes (.copy i)
  ⟨posted, started, started + d.data,
    max (started + d.data) (latest rows Row.copied k.copied) + c.consumeNs⟩

def rows (c : Config) (sizes : List Nat) (d : Delays) (enter : Nat) (ready : Nat → Nat) :
    Nat → List Row
  | 0 => []
  | n + 1 =>
      let before := rows c sizes d enter ready n
      before ++ [row c sizes d enter ready before]

def timeline (c : Config) (sizes : List Nat) (d : Delays) (enter : Nat) (ready : Nat → Nat) :
    List (Nat × Nat × Nat) :=
  (rows c sizes d enter ready (total c sizes)).map fun r => (r.posted, r.started, r.delivered)

/-- Both ranks enter at 0. Two slots give two chunks for each round trip. -/
example : timeline two [4000] ⟨10, 100, 10⟩ 0 (fun _ => 0) =
    [(0, 10, 110), (0, 10, 110), (110, 120, 220), (110, 120, 220)] := by decide

/-- The receiver enters at 500: the sender waits for it. -/
example : timeline two [2000] ⟨10, 100, 10⟩ 500 (fun _ => 0) =
    [(500, 510, 610), (500, 510, 610)] := by decide

/-- The data is late, at 300: the CTS costs nothing. -/
example : timeline two [2000] ⟨10, 100, 10⟩ 0 (fun _ => 300) =
    [(0, 300, 400), (0, 300, 400)] := by decide

/-- A slot is emptied in 50 ns, one after the other: slot 0 at 160 and slot 1 at 210. -/
example : timeline slow [4000] ⟨10, 100, 10⟩ 0 (fun _ => 0) =
    [(0, 10, 110), (0, 10, 110), (160, 170, 270), (210, 220, 320)] := by decide

/-- One slot, and the acknowledgement takes 60 ns: it is the acknowledgement at 170, not the CTS
at 120, that lets chunk 1 start. -/
example : timeline ⟨1, 1000, 64, none, 0⟩ [2000] ⟨10, 100, 60⟩ 0 (fun _ => 0) =
    [(0, 10, 110), (110, 170, 270)] := by decide

/-- Two messages of one chunk on one connection, as in two steps of a ring. The second CTS leaves
at the entry too, so the second message starts at once when its data is there, at 400. -/
example : timeline two [1000, 1000] ⟨10, 100, 10⟩ 0 (fun m => 400 * m) =
    [(0, 10, 110), (0, 400, 500)] := by decide

/-! ## 6. A ring all-reduce over the network

Three ranks and 9,000 bytes: four steps of 3,000 bytes on each of three connections. -/

def ring : CollectiveSpec.Collective := ⟨.allReduce, 3, 9000, .equalRemainderLast, [], []⟩

def everywhere (_ _ : Nat) : Bool := true

example : connections everywhere (CollectiveSpec.stages ring) =
    [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩] := by decide

/-- Phase and step of the four messages from rank 0 to rank 1, with their bytes. -/
example : (messages (CollectiveSpec.stages ring) ⟨0, 0, 1⟩).map
    (fun s => (s.pos.phase, s.pos.step, s.bytes)) =
    [(.reduceScatter, 1, 3000), (.reduceScatter, 2, 3000),
     (.allGather, 1, 3000), (.allGather, 2, 3000)] := by decide

/-- 12 messages of three chunks, each with its CTS. -/
example : flowCount four everywhere (CollectiveSpec.stages ring) = 72 := by decide
example : admits four everywhere (CollectiveSpec.stages ring) = true := by decide

/-! ## 7. Refusals -/

/-- All ranks on one server: no message on the network. -/
example : admits four (fun _ _ => false) (CollectiveSpec.stages ring) = false := by decide
example : (⟨0, 1000, 64, none, 0⟩ : Config).valid = false := by decide
example : (⟨33, 1000, 64, none, 0⟩ : Config).valid = false := by decide
example : (⟨4, 0, 64, none, 0⟩ : Config).valid = false := by decide
example : (⟨4, 1000, 0, none, 0⟩ : Config).valid = false := by decide
example : (⟨4, 1000, 64, some 8, 0⟩ : Config).valid = false := by decide
example : (⟨32, 1000, 64, some 7, 0⟩ : Config).valid = true := by decide

/-! ## 8. Priority and ties -/

/-- Data in class 3. By default the CTS shares it; Meta's setting gives it a class of its own. -/
example : four.priority 3 = 3 := by decide
example : ({ four with ctsPriority := some 6 } : Config).priority 3 = 6 := by decide

/-- At one instant and one host: the CTS messages first, then data. In each group one chunk of
each connection in turn. Here connections 0 and 1 have two chunks each. -/
example : [Task.order 0 (.cts 0), Task.order 1 (.cts 0), Task.order 0 (.cts 1),
    Task.order 1 (.cts 1), Task.order 0 (.data 0)].Pairwise (· < ·) := by decide

end RendezvousSpec.Examples
