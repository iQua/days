import Lean
import Proof.Tcp.ReplayWitness
import Proof.Pfc.PhysicalQueue

open Lean Aeneas Aeneas.Std RustTime TcpProof Host Bank TcpHostWitness
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.TcpEventLog (stepRow)

deriving instance FromJson for Output
deriving instance FromJson for Capture

def get {α : Type} (label : String) (x : Result α) : Except String α :=
  match x.match with
  | .ok a => .ok a
  | _ => .error s!"extracted {label} failed"

def phase : tcp.TcpPhase → ℕ
  | .SlowStart => 0
  | .CongestionAvoidance => 1
  | .FastRecovery => 2

def controller : Controller → List ℕ
  | .Reno c => [c.mss_bytes.val,c.cwnd_bytes.val,c.ssthresh_bytes.val,phase c.phase,
      c.duplicate_acks.val,c.recovery_high_sequence.val,c.ca_credit.val,0,0,0,0,0]
  | .Cubic c => [c.mss_bytes.val,c.cwnd_scaled.val,c.ssthresh_scaled.val,phase c.phase,
      c.duplicate_acks.val,c.recovery_high_sequence.val,c.w_max_scaled.val,c.w_last_max_scaled.val,
      c.w_est_scaled.val,c.epoch_start_ns.val,c.srtt_ns.val,c.k_ns.val]
  -- DCTCP has a separate witness and cannot match either twelve-word capture.
  | .Dctcp .. => []

def tag : Controller → ℕ
  | .Reno _ => 0
  | .Cubic _ => 1
  | .Dctcp .. => 2

def status : Status → ℕ
  | .Scheduled => 0
  | .Blocked => 1
  | .Finished => 2
  | .Stopped => 3

def words (g : Gen) : List ℕ :=
  let e := g.next_emission
  let f := g.feedback
  match g.kind with
  | .Tcp s =>
    let timer := match s.active_timer with
      | none => []
      | some t => [t.attempt.val,t.sequence.val,t.deadline_ns.val,t.generation.val,t.rto_ns.val]
    [g.flow.val,g.packets_emitted.val,g.bytes_emitted.val,status e.status,e.departure_time_ns.val,
      e.payload.val,g.rng_state.val,f.arrivals.val,f.outstanding_bytes.val,f.unacknowledged_bytes.val,
      s.total_bytes.val,s.mss_bytes.val,s.ack_size_bytes.val,s.next_sequence.val,s.highest_ack.val,
      s.bytes_in_flight.val,s.duplicate_acks.val,s.recovery_high_sequence.val,s.last_attempt.val,
      s.timer_generation.val,s.srtt_ns.val,s.rtt_var_ns.val,s.rto_ns.val,tag s.control] ++
        controller s.control ++ timer
  | _ => []

def eventWords (e : event.Event) : List ℕ :=
  [e.key.time_ns.val,e.key.phase.val,e.key.origin_node.val,e.key.origin_seq.val,e.target.val,e.payload.val]

def dataWords (p : Packet) : List ℕ :=
  match p.kind with
  | .TcpData h => [p.id.val,p.flow.val,p.size_bytes.val,p.ecn_marked.toNat,
      h.sequence.val,h.sent_time_ns.val,h.retransmission.toNat]
  | _ => []

def sink : Sink (List Packet) where
  send _ ps _ _ p := .ok (.Ok (),ps ++ [p])

def plan (e : event.Event) (g : Gen) (l : Model.Table) (r : Request)
    (cursor sourced origin : U64) (prior : List Packet) (expect : Output) :
    Except String Model.Table := do
  let x := { source with now := e.key.time_ns }
  let .Ok retry ← get "select" (scalar.tcp.select Model.ops l g.flow r.retry)
    | throw "retry missing"
  let (.Ok result,g',c,n) ← get "prepare" (scalar.tcp.prepare x g cursor sourced retry r.fill r.reserved)
    | throw "preparation refused"
  let (.Ok (),l') ← get "record" (scalar.tcp.record_attempts Model.ops l result.packets.slice)
    | throw "ledger conflict"
  let (.Ok (),ps) ← get "publish" (scalar.tcp.publish false sink prior ⟨owner,.Host,0#u32⟩ x.now result.packets.slice)
    | throw "publication refused"
  let ids := ps.map image.PacketDescriptor.id
  let q ← if h : ids.length ≤ Usize.max then pure (Slice.from ids h) else throw "queue too long"
  let (ready,true) ← get "wake" (scalar.tcp.wake PfcControl.PhysicalQueue.ops q none false)
    | throw "idle transmitter was not claimed"
  let (.Ok (),_,children) ← get "issue" (scalar.tcp.issue owner e result.timer ready origin (Vec.new _))
    | throw "event emission refused"
  let [timer,wake] := children.val | throw "missing timer or wakeup"
  let .RetransmissionTimeout := timer.kind | throw "wrong timer tag"
  let .TxReady := wake.kind | throw "wrong wake tag"
  unless some wake.payload == ps.head?.map (·.id) && wake.key.time_ns == e.key.time_ns do
    throw "wrong transmitter wakeup"
  let actual : Output := ⟨words g',ps.map dataWords,eventWords timer,c.val,n.val⟩
  unless actual = expect do throw s!"host output differs: {repr actual}"
  return l'

/-- A host table whose one host owns `g`. The import reads only the generators. -/
def ownerOf (g : Gen) : Slice image.HostState :=
  Slice.from [{
    egress_link := 0#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false
    generators := alloc.vec.Vec.from [g] (by scalar_tac), stages := alloc.vec.Vec.new _
    tcp_receivers := Slice.from [] (by simp), dcqcn_receivers := none, roce_receivers := none
    roce_selective := none, swift_receivers := none, pfc := none, next_origin_seq := 0#u64, next_payload_seq := 0#u64
    sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }]
    (by scalar_tac)

def check (cc : Bool) (c : Capture) : Except String Unit := do
  let g := gen cc
  let s := sender cc
  unless c.nodes == source.nodes.val && c.stop == stop.val &&
      c.generator == words g && c.counters == [1,0,1] && c.start == eventWords parent &&
      c.reserved == dataWords packet && c.arrival == eventWords (arrival cc) &&
      c.header == [wireAck.acknowledgment.val,wireAck.acknowledged_bytes.val,
        wireAck.echoed_sent_time_ns.val] do throw "host input differs"
  let .Ok l ← get "seed" (tcp_ledger.seed Model.ops (Slice.from [packet] (by scalar_tac))
    (ownerOf g)) | throw "seed refused"
  let .Ok () ← get "sequences" (validate.tcp.sequences (Model.iterator Packet)
    s g.next_emission [packet]) | throw "bad sequences"
  let .Ok () ← get "cover" (validate.tcp.cover Model.ops l g.flow s) | throw "bad coverage"
  let (true,earliest) ← get "first" (validate.tcp.include_instant none parent.key.time_ns stop)
    | throw "scheduled packet past stop"
  let triggers ← get "triggers" (validate.tcp.triggers lookup stop earliest g ())
  unless triggers.map UScalar.val == some (c.stop+1) do throw "trigger count differs"
  let .Ok () ← get "capacity" (validate.tcp.capacity s g.next_emission stop triggers)
    | throw "timer capacity refused"
  let left ← get "remaining" (validate.tcp.remaining s.total_bytes s.next_sequence s.mss_bytes)
  let some bound ← get "bound" (validate.tcp.attempt_bound left triggers) | throw "attempt overflow"
  unless bound.val ≥ c.launch.data.length do throw "attempt count exceeded"
  let (.Ok (),g',n) ← get "initial" (scalar.tcp.initial owner 0#u64 packet header g 0#u64)
    | throw "initial send refused"
  let (.Ok (),l) ← get "seed segment" (tcp_ledger.seed_segment Model.ops l packet)
    | throw "segment conflict"
  let l ← plan parent g' l start 1#u64 n 1#u64 [packet] c.launch
  unless words (active cc) == c.launch.generator &&
      (book l).map (fun p => dataWords p.2) == c.launch.data do throw "pre-ACK state differs"
  let (.Ok note,g'') ← get "feedback" (scalar.tcp.feedback false owner (arrival cc).key
    g.flow acknowledgement false (active cc)) | throw "feedback refused"
  let (.Ok (),l,cs,rs) ← get "commit" (scalar.tcp.commit Model.ops l (Vec.new _) (Vec.new _)
    owner g.flow true note) | throw "acknowledgment refused"
  let [old] := cs.val | throw "wrong number of retired timers"
  unless old.target == owner && old.payload.val == c.launch.timer[5]! &&
      old.deadline_ns.val == c.launch.timer[0]! do throw "wrong timer retired"
  let [r] := rs.val | throw "missing record"
  let .NewAck b t f k := r.input | throw "wrong reaction"
  let row := [tag r.before,0,r.key.time_ns.val,b.val,t.val,f.val,k.val,0] ++
    controller r.before ++ controller r.after
  unless row == c.record && r.node == owner && r.flow == g.flow && r.mss_bytes == s.mss_bytes &&
      eventWords {arrival cc with key := r.key} == c.arrival do throw "transition differs"
  let _ ← stepRow {} (observed r 1)
  let some request := note.request | throw "missing response"
  let [cursor,count,origin] := c.preAck | throw "missing sender counters"
  let l ← plan (arrival cc) g'' l request (Ledger.word64 cursor) (Ledger.word64 count)
    (Ledger.word64 origin) [] c.progress
  unless (book l).map (fun p => dataWords p.2) == c.launch.data.tail ++ c.progress.data do
    throw "ACK did not retire exactly the first segment"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the TCP host witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := List Capture))
  if h : actual = [reno,cubic] then
    have _proof : Realized actual := h.symm ▸ applies
    IO.ofExcept (check false reno)
    IO.ofExcept (check true cubic)
    IO.println s!"PASS {actual.length} TCP host launches and ACKs"
  else
    throw (IO.userError s!"TCP host witness mismatch: {repr actual}")
