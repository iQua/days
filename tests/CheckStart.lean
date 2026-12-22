import Lean
import Proof.Dispatch.Started
import Proof.Dispatch.Owners

/-! Run the extracted `TransitionState::new` on a checkpoint of a real Scalar
run, apply `new_starts` to the result, and compare the packet table with the
one the test derives from the checkpoint. The extracted `unique_payloads` accepts the
checkpoint, and refuses it with an arrival of a packet that still waits. -/

open Lean Aeneas Aeneas.Std RustTime DispatchProof.Start

structure Port where
  queue : List Nat
  busy : Option Nat
  cursor : Nat
  deriving FromJson

structure Checkpoint where
  /-- `id, flow, bytes`, and the sequence number of a TCP segment. -/
  packets : List (List Nat)
  /-- `payload` of each arrival and of each other event. -/
  arrivals : List Nat
  others : List Nat
  hosts : List Port
  switches : List Port
  /-- `id, 1 for a switch, state slot`. -/
  nodes : List (List Nat)
  /-- The expected table: `id, transmissions in progress`. -/
  resident : List (Nat × Nat)
  deriving FromJson

def word (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

def vec {α : Type} (l : List α) : Except String (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then .ok (alloc.vec.Vec.from l (by scalar_tac)) else .error "too long"

def packet (p : List Nat) : image.PacketDescriptor :=
  { id := word p[0]!, flow := word p[1]!, size_bytes := word p[2]!, ecn_marked := false
    kind := match p[3]? with
      | some seq => .TcpData { sequence := word seq, sent_time_ns := word 0, retransmission := false }
      | none => .Data }

def event (kind : event.EventKind) (payload : Nat) : event.Event :=
  { key := { time_ns := word 0, phase := 0#u16, origin_node := word 0, origin_seq := word 0 }
    target := word 0, kind := kind, payload := word payload }

def host (p : Port) : image.HostState :=
  { egress_link := word 0, queue := ⟨p.queue.map word, 1⟩, in_service := p.busy.map word
    tx_ready_pending := false, generators := .new _, stages := .new _, tcp_receivers := .new _
    dcqcn_receivers := none, roce_receivers := none, roce_selective := none
    swift_receivers := none, pfc := none
    next_origin_seq := word p.cursor, next_payload_seq := word 0, sourced_packets := word 0
    departed_packets := word 0, received_packets := word 0 }

def switch (p : Port) : Except String image.SwitchState := do
  let queues ← vec [({ egress_link := none, scheduler := .Fifo, queue_capacity_packets := word 0
                       drop_mark := .TailDrop, pfc := none, queue := ⟨p.queue.map word, 1⟩
                       in_service := p.busy.map word, tx_ready_pending := false } :
                       image.SwitchQueueState)]
  return { physical_switch := word 0, queues := queues, next_origin_seq := word p.cursor
           arrived_packets := word 0, dropped_packets := word 0, departed_packets := word 0 }

def project (c : Checkpoint) : Except String Image := do
  return {
    stop_time_ns := word 0
    nodes := ← vec (c.nodes.map fun n =>
      { id := word n[0]!, kind := if n[1]! = 1 then .Switch else .Host
        state_slot := ⟨BitVec.ofNat _ n[2]!⟩ })
    host_states := ← vec (c.hosts.map host), switch_states := ← vec (← c.switches.mapM switch)
    flows := .new _, initial_packets := ← vec (c.packets.map packet), links := .new _
    channels := .new _
    initial_events := ← vec (c.arrivals.map (event .RemoteArrival) ++ c.others.map (event .TxComplete))
    seed := word 0, stage_joins := .new _, seeded_all_to_alls := .new _, stage_streams := .new _
    spray := none }

def owns (im : Image) :=
  (validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
    im.initial_events.deref).match

def checkOwners (c : Checkpoint) (im : Image) : Except String Unit := do
  match h : owns im with
  | .ok (.Ok ()) => have _ := DispatchProof.Owners.unique_payloads (Result.match.isOk.mp h)
  | _ => throw "the extracted ownership check refused the checkpoint"
  let some waiting := (c.hosts ++ c.switches).findSome? (·.queue.head?) | throw "nothing waits"
  match owns (← project { c with arrivals := waiting :: c.arrivals }) with
  | .ok (.Err _) => return
  | _ => throw "the extracted ownership check accepted a waiting packet in flight"

def check (c : Checkpoint) : Except String String := do
  let im ← project c
  checkOwners c im
  if small : im.initial_packets.val.length ≤ 2 ^ 30 then
    if wire : (placed im).length ≤ 2 ^ 30 then
      match h : (scalar.TransitionState.new im .Full).match with
      | .ok (.Ok x) =>
        have starts : Starts im .Full x := new_starts small wire (Result.match.isOk.mp h)
        let table := (c.packets.map (·[0]!)).filterMap fun p =>
          (DispatchProof.Start.packets x p).map fun e => (p, e.resident.transmitters)
        unless table == c.resident do throw s!"packet table {table}, expected {c.resident}"
        unless (imported im).map (·.id.val) == c.resident.map (·.1) do throw "imported packets differ"
        unless x.switch_states.val.map (·.next_origin_seq.val) == c.switches.map (·.cursor) do
          throw "switch cursors differ"
        let busy := (hostSends im.host_states.val ++ switchSends im.switch_states.val).length
        have _table := starts.table
        return s!"PASS start witness: {table.length} of {c.packets.length} packets, {busy} in transmission, {im.switch_states.val.length} switch and {im.host_states.val.length} host states"
      | _ => throw "the extracted constructor refused the checkpoint"
    else throw "too many placements"
  else throw "too many packets"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a Scalar checkpoint")
  let c ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Checkpoint))
  IO.println (← IO.ofExcept (check c))
