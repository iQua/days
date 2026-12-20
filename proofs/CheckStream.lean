import Lean
import Proof.Tcp.StreamWitness
import Proof.Tcp.MapModel

open Lean TcpStreamWitness Aeneas Aeneas.Std RustTime TcpStream TcpProof TcpProof.Merge
  TcpProof.Ledger

deriving instance FromJson for Capture

open TcpProof.MapModel in
/-- The witness replays through `MapModel.ops`, which `MapModel.contract` proves meets the
ordered-map contract of the ledger theorems. -/
abbrev Map := TcpProof.MapModel.Model

/-- Every field of a recorded TCP data segment, as numbers. -/
def fields (e : ℕ × D) : List ℕ :=
  let d := e.2
  let rest := match d.kind with
    | .TcpData h => [h.sequence.val, h.sent_time_ns.val, if h.retransmission then 1 else 0]
    | _ => [2 ^ 64]
  [e.1, d.id.val, d.flow.val, d.size_bytes.val, if d.ecn_marked then 1 else 0] ++ rest

def same (a b : List (ℕ × D)) : Bool := a.map fields == b.map fields

def view (l : Map) : List (ℕ × D) := TcpProof.MapModel.view l

def range (s e : ℕ) : image.TcpReceiveRange := { start := word64 s, «end» := word64 e }

def vec (xs : List image.TcpReceiveRange) : Except String (alloc.vec.Vec image.TcpReceiveRange) :=
  if h : xs.length ≤ Usize.max then .ok (Aeneas.Std.alloc.vec.Vec.from xs h) else .error "too many ranges"

/-- Replay one receiver row: the validation check, then the extracted receive merge, which must
give `Merge.merge` and a canonical receiver within the flow. -/
def receiver (r : List Nat) : Except String Unit := do
  let held := pairs (r.drop 4)
  let v ← vec (held.map fun p => range p.1 p.2)
  let rx : image.TcpReceiverState :=
    { flow := 0#u64, ack_size_bytes := 0#u64, next_expected_sequence := word64 r[1]!,
      out_of_order := v }
  match (validate.tcp.receive_ranges rx.next_expected_sequence v.slice (word64 r[0]!)).match with
  | .ok (.Ok ()) => pure ()
  | _ => throw s!"validation refuses receiver {r}"
  match (scalar.tcp_receive_range rx (word64 r[2]!) (word64 r[3]!)).match with
  | .ok rx' =>
      let out := (rx'.next_expected_sequence.val, heldOf rx'.out_of_order)
      unless out == merge r[1]! held r[2]! r[3]! do throw s!"receive merge differs at {r}"
      unless canonicalB out.1 out.2 && decide (lastEnd out.1 out.2 ≤ r[0]!) do
        throw s!"receive merge left the domain at {r}"
  | _ => throw s!"receive merge failed at {r}"

def record (l : Map) (p : ℕ × ℕ) : Except String Map :=
  match (tcp_ledger.record TcpProof.MapModel.ops l (seg p.1 p.2) (word64 p.1)).match with
  | .ok (.Ok (), l') => .ok l'
  | _ => .error s!"recording {p} failed"

def acknowledge (l : Map) (k : ℕ) : Except String Map :=
  match (tcp_ledger.acknowledge TcpProof.MapModel.ops l 0#u64 (word64 k)).match with
  | .ok (.Ok (), l') => .ok l'
  | _ => .error s!"acknowledging {k} failed"

/-- Replay one ledger row: seed every recorded segment with the extracted `record`, normalize at
the cumulative ACK with the extracted `acknowledge` (as checkpoint seeding does), run the
extracted cover check, then acknowledge the pending ACK and compare with the specification. -/
def ledger (r : List Nat) : Except String Unit := do
  let mut l := TcpProof.MapModel.empty
  for p in pairs (r.drop 3) do
    l ← record l p
  l ← acknowledge l r[0]!
  unless same (view l) (normalized r) do throw s!"normalized ledger differs at {r}"
  match (validate.tcp.ledger_cover TcpProof.MapModel.ops (some l) (word64 r[0]!) (word64 r[1]!)).match with
  | .ok (.Ok ()) => pure ()
  | _ => throw s!"validation refuses ledger {r}"
  let after ← acknowledge l r[2]!
  unless same (view after) (TcpStream.acknowledge size cut r[2]! (normalized r)) do
    throw s!"acknowledgment differs at {r}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a TCP stream witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    for r in actual.receivers do
      IO.ofExcept (receiver r)
    for r in actual.ledgers do
      IO.ofExcept (ledger r)
    IO.println s!"PASS {actual.receivers.length} TCP receivers, {actual.ledgers.length} TCP ledgers"
  else
    throw (IO.userError s!"TCP stream witness mismatch: {repr actual}")
