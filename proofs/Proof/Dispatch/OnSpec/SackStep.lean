import Proof.Sack.Witness
import Proof.Tcp.Arm
import Proof.Tcp.Receive
import Proof.PacketStore.Basic

/-! The SACK sender at the boundary of a host. This file stops before a
returned plan is installed in a queue or scheduled. -/

namespace DispatchProof.OnSpec.Sack

open Aeneas Aeneas.Std Result RustTime
open SackProof (Rep senderOf segmentOf)
open TcpProof (stepped)

abbrev Source := scalar.tcp.Source
abbrev Generator := image.FlowGeneratorState
abbrev Tcp := image.TcpGenerator
abbrev Packet := image.PacketDescriptor
abbrev Packets := alloc.vec.Vec Packet

/-- Sequence, size, resend bit and timestamp all belong to this attempt. -/
def Carries (src : Source) (id : ℕ) (s : SackSpec.Segment) (p : Packet) : Prop :=
  p.id.val = id ∧ p.flow = src.flow ∧ p.ecn_marked = false ∧ p.size_bytes.val = s.size ∧
  ∃ h, p.kind = .TcpData h ∧ h.sequence.val = s.start ∧ h.sent_time_ns = src.now ∧
    h.retransmission = s.again

def freshCount : List SackSpec.Segment → ℕ
  | [] => 0
  | s :: rest => (if s.again then 0 else 1) + freshCount rest

def freshBytes : List SackSpec.Segment → ℕ
  | [] => 0
  | s :: rest => (if s.again then 0 else s.size) + freshBytes rest

def lastAttempt (old : U64) (ps : List Packet) : U64 :=
  (ps.getLast?.map (·.id)).getD old

/-- Allocation advances for every segment. Only new data advances the
two counters. All other fields of both input rows are preserved. -/
structure Attempts (src : Source) (ss : List SackSpec.Segment) (gen : Generator)
    (tcp : Tcp) (cursor : U64) (ps : List Packet) (gen' : Generator) (tcp' : Tcp)
    (cursor' : U64) : Prop where
  length : ps.length = ss.length
  packet : ∀ i s, ss[i]? = some s →
    ∃ p, ps[i]? = some p ∧ Carries src (src.node.val + src.nodes.val * (cursor.val + i)) s p
  advance : cursor'.val = cursor.val + ss.length
  count : gen'.packets_emitted.val = gen.packets_emitted.val + freshCount ss
  bytes : gen'.bytes_emitted.val = gen.bytes_emitted.val + freshBytes ss
  generator : gen' = { gen with
    packets_emitted := gen'.packets_emitted
    bytes_emitted := gen'.bytes_emitted }
  transport : tcp' = { tcp with last_attempt := lastAttempt tcp.last_attempt ps }

section
open SackProof.Witness

/-- The recovery ACK sends a single retransmission. The two counters
stay fixed for any value of the surrounding generator. -/
theorem attempts_witness (gen : Generator) :
    Attempts ⟨1#u64, 16#u64, 1#u64, 150528#u64⟩ [captured.repair.segment]
      gen captured.before.gen 24#u64
      [⟨385#u64, 1#u64, 1000#u64, false, .TcpData ⟨10000#u64, 150528#u64, true⟩⟩]
      gen { captured.before.gen with last_attempt := 385#u64 } 25#u64 := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro i s read
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at read
    subst s
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
  | succ _ => simp at read

end

/-! Successful allocation already supplies the arithmetic bounds. -/

private theorem add_ok {node : event.NodeId} {a b value : U64}
    (run : scalar.tcp.add node a b = ok (.Ok value)) :
    value.val = a.val + b.val := by
  by_cases room : a.val + b.val ≤ TcpProof.Host.word
  · obtain ⟨v, add, sum⟩ := TcpProof.Host.add node a b room
    rw [run, ok.injEq, core.result.Result.Ok.injEq] at add
    exact add.symm ▸ sum
  · rw [TcpProof.Host.overflow node a b (Nat.lt_of_not_ge room), ok.injEq] at run
    contradiction

private theorem allocated {node : event.NodeId} {nodes cursor next id : U64}
    (run : scalar.tcp.allocate node nodes cursor = ok (.Ok id, next)) :
    id.val = node.val + nodes.val * cursor.val ∧ next.val = cursor.val + 1 := by
  have result := EventProof.from_node_sequence_refines node nodes cursor
  dsimp only at result
  split at result
  · rename_i h
    have space : TcpProof.Host.Space node nodes cursor (0 + 1) := by
      rw [show U64.max = TcpProof.Host.word by simp [U64.max_eq, TcpProof.Host.word, TcpStream.word]] at h
      refine ⟨h.1, ?_⟩
      intro i less
      have : i = 0 := by omega
      subst i
      exact h.2
    obtain ⟨v, c, call, eq, step, _⟩ := TcpProof.Host.allocate node nodes cursor space
    rw [run, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact ⟨eq, step⟩
  · simp [scalar.tcp.allocate, scalar.allocate_payload_id, result, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run

private theorem pushed {α : Type} {xs ys : alloc.vec.Vec α} {x : α}
    (run : alloc.vec.Vec.push xs x = ok ys) :
    ys.val = xs.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [ok.injEq] at run
    rw [← run, alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at run

private structure Charge (s : sack.Segment) (g mid : Generator) : Prop where
  count : mid.packets_emitted.val = g.packets_emitted.val + if s.again then 0 else 1
  bytes : mid.bytes_emitted.val = g.bytes_emitted.val + if s.again then 0 else s.size.val
  frame : mid = { g with packets_emitted := mid.packets_emitted, bytes_emitted := mid.bytes_emitted }

private theorem prepend {src : Source} {s : sack.Segment} {ss : List SackSpec.Segment}
    {g mid g' : Generator} {t t' : Tcp} {cursor next cursor' id : U64} {ps : List Packet}
    (value : id.val = src.node.val + src.nodes.val * cursor.val)
    (inc : next.val = cursor.val + 1) (charge : Charge s g mid)
    (tail : Attempts src ss mid {t with last_attempt := id} next ps g' t' cursor') :
    Attempts src (segmentOf s :: ss) g t cursor
      (TcpProof.Host.segment src id s.start s.size s.again :: ps) g' t' cursor' := by
  refine ⟨congrArg Nat.succ tail.length, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x selected
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst x
      exact ⟨_, rfl, value, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
    | succ i =>
      obtain ⟨p, at_i, match_i⟩ := tail.packet i x selected
      rw [inc, show cursor.val + 1 + i = cursor.val + i.succ by omega] at match_i
      exact ⟨p, at_i, match_i⟩
  · rw [tail.advance, inc, List.length_cons]; omega
  · rw [tail.count, charge.count, freshCount, Nat.add_assoc]; rfl
  · rw [tail.bytes, charge.bytes, freshBytes, Nat.add_assoc]; rfl
  · exact tail.generator.trans (congrArg (fun a : Generator =>
      { a with packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted }) charge.frame)
  · rw [tail.transport]
    cases ps <;> rfl

private theorem attempts_loop (src : Source) (out : Slice sack.Segment) (ps : Packets)
    (g' : Generator) (t' : Tcp) (cursor' : U64) :
    ∀ (n : ℕ) (i : Usize) (g : Generator) (t : Tcp) (cursor : U64) (acc : Packets),
      out.val.length - i.val = n →
      scalar.sack.attempts_loop src.node src.nodes src.flow src.now out g t cursor src.node acc i =
        ok (.Ok ps, g', t', cursor') →
      ∃ tail, ps.val = acc.val ++ tail ∧
        Attempts src ((out.val.drop i.val).map segmentOf) g t cursor tail g' t' cursor' := by
  intro n
  induction n with
  | zero =>
    intro i g t cursor acc remain run
    have done : ¬ i.val < out.val.length := by omega
    rw [scalar.sack.attempts_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, done, ↓reduceIte,
      ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]
    exact ⟨[], (List.append_nil _).symm, rfl, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro i g t cursor acc remain run
    have lt : i.val < out.val.length := by omega
    let s := out.val[i.val]
    have read : out.index_usize i = ok s := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt, s]
    obtain ⟨j, add, next_i⟩ := StoreProof.succ_usize i (by scalar_tac)
    rw [scalar.sack.attempts_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, lt, ↓reduceIte, read, bind_ok] at run
    obtain ⟨⟨res, next⟩, call, run⟩ := stepped run
    cases res with
    | Err err =>
      simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok id =>
      obtain ⟨value, inc⟩ := allocated call
      let p := TcpProof.Host.segment src id s.start s.size s.again
      have packet : src.data id s.start s.size s.again = ok p := rfl
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, packet, add] at run
      have charged : ∃ mid, Charge s g mid ∧
          (do
            let more ← alloc.vec.Vec.push acc p
            scalar.sack.attempts_loop src.node src.nodes src.flow src.now out mid
              { t with last_attempt := id } next src.node more j) = ok (.Ok ps, g', t', cursor') := by
        by_cases retry : s.again
        · rw [ite_eq_left retry] at run
          exact ⟨g, ⟨by rw [ite_eq_left retry, Nat.add_zero], by rw [ite_eq_left retry, Nat.add_zero], rfl⟩, run⟩
        rw [ite_eq_right retry] at run
        obtain ⟨count, countCall, run⟩ := stepped run
        cases count with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at run
        | Ok count =>
          simp only [bind_ok] at run
          obtain ⟨bytes, bytesCall, run⟩ := stepped run
          cases bytes with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at run
          | Ok bytes =>
            simp only [bind_ok] at run
            exact ⟨{ g with packets_emitted := count, bytes_emitted := bytes },
              ⟨by rw [ite_eq_right retry]; exact add_ok countCall,
               by rw [ite_eq_right retry]; exact add_ok bytesCall, rfl⟩, run⟩
      obtain ⟨mid, charge, rest⟩ := charged
      obtain ⟨more, push, loop⟩ := stepped rest
      obtain ⟨tail, eq, spec⟩ := ih j mid { t with last_attempt := id } next more (by omega) loop
      rw [next_i] at spec
      rw [List.drop_eq_getElem_cons lt, List.map_cons]
      exact ⟨p :: tail, by rw [eq, pushed push, List.append_assoc]; rfl,
        prepend value inc charge spec⟩

/-- A successful call returns the ordered data attempts and the exact
updated stream cursor, fresh counters and last attempt. -/
theorem attempts_spec {src : Source} {out : Slice sack.Segment} {gen gen' : Generator}
    {tcp tcp' : Tcp} {cursor cursor' : U64} {ps : Packets}
    (run : scalar.sack.attempts src out gen tcp cursor = ok (.Ok ps, gen', tcp', cursor')) :
    Attempts src (out.val.map segmentOf) gen tcp cursor ps.val gen' tcp' cursor' := by
  obtain ⟨tail, eq, spec⟩ := attempts_loop src out ps gen' tcp' cursor' out.val.length
    0#usize gen tcp cursor (alloc.vec.Vec.new _) (by simp) run
  have same : ps.val = tail := eq
  rw [same]
  simpa using spec

/-! ## Endpoint interface

The logical deadline is the one requested by the protocol. A reservation
can postpone installation of a new timer. The result gives both clocks. -/

open RustTime.image (HostState SackHost TcpTimerState TcpAckHeader GeneratorStatus)
open RustTime.scalar.sack (Step Input)
open SackProof (ackOf segmentsOf)
open TcpProof.Host (armed install clock)

abbrev Replies :=
  alloc.collections.btree.map.BTreeMap event.PayloadId image.SackReply alloc.alloc.Global

structure StepRows where
  gen : Generator
  tcp : Tcp
  board : sack.SackSender
  table : SackHost
  before : List (event.FlowId × sack.SackSender)
  after : List (event.FlowId × sack.SackSender)

def deadline (g : Tcp) : Option ℕ := g.active_timer.map (·.deadline_ns.val)

def reserved (g : Generator) : Bool := TcpProof.Admit.scheduled g.next_emission.status

structure StepInputs (src : Source) (host : HostState) (pos : Usize) (input : Input)
    (a : StepRows) (tm : Option ℕ) : Prop where
  /-- Dispatch's source position identifies the selected generator. -/
  position : host.generators.val[pos.val]? = some a.gen
  /-- The source index associates this position with the event flow. -/
  flow : a.gen.flow = src.flow
  /-- TCP dispatch selects the TCP variant of this generator. -/
  kind : a.gen.kind = .Tcp a.tcp
  /-- The host-side SACK check supplies the table. -/
  mode : host.tcp_receivers = .WithSack a.table
  /-- The endpoint lookup finds the board for the source flow. -/
  entries : a.table.senders.entries = a.before ++ (src.flow, a.board) :: a.after
  /-- Uniqueness of sender keys rules out an earlier match. -/
  first : ∀ row ∈ a.before, row.1 ≠ src.flow
  /-- The initial or previous sender invariant supplies the scoreboard relation. -/
  valid : Rep a.tcp a.board tm
  /-- Dispatch reads the clock from the selected TCP row. -/
  active : deadline a.tcp = tm
  /-- TCP initialization or the previous sender step accounts for the outstanding bytes. -/
  flight : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val
  /-- The validator bounds the ACK output by the flow's immutable total. -/
  capacity : 2 * a.tcp.total_bytes.val + 3 ≤ Usize.max
  /-- Dispatch starts before arming, routes either ACK form, or selects a live expiry. -/
  branch : match input with
    | .Start => tm = none
    | .Feedback p => p.flow = src.flow ∧
        ((∃ h, p.kind = .TcpAck h) ∨ ∃ h, p.kind = .TcpSackAck h)
    | .Expiry => tm = some src.now.val

/-- The new rows, ordered attempts and remaining live replies. -/
structure Output where
  gen : Generator
  tcp : Tcp
  board : sack.SackSender
  ss : List SackSpec.Segment
  live : Replies

def emptyBlocks : sack.SackBlocks :=
  ⟨0#usize, Array.repeat 4#usize ⟨0#u64, 0#u64⟩⟩

def readOption (live : Replies) (id : event.PayloadId) : Option image.SackReply :=
  (live.entries.find? fun item => item.1 == id).map Prod.snd

def consume (live : Replies) (id : event.PayloadId) : Replies :=
  ⟨live.entries.filter fun item => !(item.1 == id)⟩

/-- The triggering length is part of the completion header. The protocol
sees the edge, echo, CE bit and the first count ranges via `ackOf`. -/
def Decoded (p : Packet) (live live' : Replies) (header : TcpAckHeader)
    (ack : sack.SackAck) : Prop :=
  (p.kind = .TcpAck header ∧ live' = live ∧
    ack = ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, emptyBlocks⟩) ∨
  ∃ h row, p.kind = .TcpSackAck h ∧ readOption live p.id = some row ∧
    live' = consume live p.id ∧
    header = ⟨h.acknowledgment, row.acknowledged_bytes, h.echoed_sent_time_ns⟩ ∧
    ack.edge = h.acknowledgment ∧ ack.echoed_sent_time_ns = h.echoed_sent_time_ns ∧
    ack.ece = p.ecn_marked ∧ ack.blocks.count.val = h.block_count.val ∧
    ack.blocks.ranges = row.ranges

def ackAction (old new : Tcp) (ss : List SackSpec.Segment) : sack.TimerAction :=
  if new.next_sequence ≤ new.highest_ack then .Stop
  else if old.highest_ack < new.highest_ack then .Restart
  else if ss.any (fun s => s.start == new.highest_ack.val) then .Restart
  else .Keep

def retained (old : Option TcpTimerState) : sack.TimerAction → Option TcpTimerState
  | .Keep => old
  | .Stop | .Restart => none

def cancelled (src : Source) (old : Option TcpTimerState) :
    sack.TimerAction → Option scalar.SupersededTimer
  | .Keep => none
  | .Stop | .Restart => old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩

def completion (old new : Tcp) (h : TcpAckHeader) : Option TcpAckHeader :=
  if old.highest_ack < new.total_bytes then
    if new.highest_ack = new.total_bytes then some { h with acknowledgment := new.highest_ack }
    else none
  else none

def startResult (s : SackSpec.Sender) (now : ℕ) : SackSpec.Sender × List SackSpec.Segment :=
  (s.fill.1.setTimer now false s.fill.2, s.fill.2)

def Rule (src : Source) (a : StepRows) (tm : Option ℕ) (input : Input) (o : Output)
    (kept : Option TcpTimerState) (step : Step) (tm' : Option ℕ) : Prop :=
  let s := senderOf a.tcp a.board tm
  let result := (senderOf o.tcp o.board tm', o.ss)
  match input with
  | .Start =>
    startResult s src.now.val = result ∧ o.board = a.board ∧ o.live = a.table.live ∧
    kept = none ∧ step.superseded = none ∧ step.completed = none
  | .Expiry =>
    s.onTimeout src.now.val = result ∧ o.live = a.table.live ∧
    kept = none ∧ step.superseded = none ∧ step.completed = none
  | .Feedback p =>
    ∃ h ack, Decoded p a.table.live o.live h ack ∧
      s.onAck (ackOf ack) src.now.val = result ∧
      kept = retained a.tcp.active_timer (ackAction a.tcp o.tcp o.ss) ∧
      step.superseded = cancelled src a.tcp.active_timer (ackAction a.tcp o.tcp o.ss) ∧
      step.completed = completion a.tcp o.tcp h

def requested (src : Source) (g : Tcp) (kept : Option TcpTimerState) : Option ℕ :=
  (kept.map (·.deadline_ns.val)) <|>
    (if g.next_sequence.val ≤ g.highest_ack.val then none else some (src.now.val + g.rto_ns.val))

def beforeArm (old new : Tcp) (kept : Option TcpTimerState) : Tcp :=
  { new with timer_generation := old.timer_generation, active_timer := kept }

def finalStatus (gen : Generator) (g : Tcp) : GeneratorStatus :=
  if reserved gen then gen.next_emission.status
  else if g.highest_ack ≥ g.total_bytes then .Finished else .Blocked

def arrivals : Input → ℕ
  | .Feedback _ => 1
  | _ => 0

def storeRow (old : Generator) (g : Tcp) (packets bytes feedback : U64) : Generator :=
  { old with
    kind := .Tcp g
    next_emission.status := finalStatus old g
    packets_emitted := packets
    bytes_emitted := bytes
    feedback := ⟨feedback, g.bytes_in_flight, g.bytes_in_flight⟩ }

def writeRows (host : HostState) (pos : Usize) (a : StepRows) (o : Output)
    (cursor sourced : U64) : HostState :=
  { host with
    generators := host.generators.set pos o.gen
    tcp_receivers := .WithSack { a.table with
      senders := ⟨a.before ++ (a.gen.flow, o.board) :: a.after⟩
      live := o.live }
    next_payload_seq := cursor
    sourced_packets := sourced }

/-- The protocol result, the installation decision and the full host frame. -/
structure Written (src : Source) (host : HostState) (pos : Usize) (input : Input)
    (a : StepRows) (tm : Option ℕ) (step : Step) (host' : HostState) (o : Output)
    (kept : Option TcpTimerState) : Prop where
  rule : Rule src a tm input o kept step (requested src o.tcp kept)
  timer : step.plan.timer.map clock = install src (beforeArm a.tcp o.tcp kept) (reserved a.gen)
  armedRow : o.tcp = armed (beforeArm a.tcp o.tcp kept) step.plan.timer
  scheduled : reserved a.gen = true →
    step.plan.timer = none ∧ o.tcp.active_timer = kept ∧
    o.tcp.timer_generation = a.tcp.timer_generation
  released : reserved a.gen = false → deadline o.tcp = requested src o.tcp kept
  live : reserved a.gen = false →
    (deadline o.tcp = none ↔ o.tcp.next_sequence.val ≤ o.tcp.highest_ack.val)
  rep : Rep o.tcp o.board (deadline o.tcp)
  total : o.tcp.total_bytes = a.tcp.total_bytes
  mss : o.tcp.mss_bytes = a.tcp.mss_bytes
  ackSize : o.tcp.ack_size_bytes = a.tcp.ack_size_bytes
  flight : o.tcp.bytes_in_flight.val = o.tcp.next_sequence.val - o.tcp.highest_ack.val
  length : step.plan.packets.val.length = o.ss.length
  packet : ∀ i s, o.ss[i]? = some s → ∃ p, step.plan.packets.val[i]? = some p ∧
    Carries src (src.node.val + src.nodes.val * (host.next_payload_seq.val + i)) s p
  advance : host'.next_payload_seq.val = host.next_payload_seq.val + o.ss.length
  count : o.gen.packets_emitted.val = a.gen.packets_emitted.val + freshCount o.ss
  bytes : o.gen.bytes_emitted.val = a.gen.bytes_emitted.val + freshBytes o.ss
  last : o.tcp.last_attempt = lastAttempt a.tcp.last_attempt step.plan.packets.val
  sourced : host'.sourced_packets.val = host.sourced_packets.val + o.ss.length
  feedback : o.gen.feedback.arrivals.val = a.gen.feedback.arrivals.val + arrivals input
  generator : o.gen = storeRow a.gen o.tcp o.gen.packets_emitted o.gen.bytes_emitted
    o.gen.feedback.arrivals
  position : host'.generators.val[pos.val]? = some o.gen
  frame : host' = writeRows host pos a o host'.next_payload_seq host'.sourced_packets

/-! ## Checking the interface on the incast

Only the sender, live option and data rows were observed. The single-flow
source host below uses a symbolic frame and a symbolic feedback counter.
Its packet cursor follows from the observed attempt and stride 16. -/

section
open SackProof.Witness

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def sourceRows (flow : event.FlowId) (g : Tcp) (b : sack.SackSender) (packets n : U64)
    (live : Replies) : StepRows :=
  { gen := ⟨flow, packets, g.next_sequence, ⟨.Blocked, 0#u64, flow⟩, 0#u64,
      ⟨n, g.bytes_in_flight, g.bytes_in_flight⟩, .Tcp g⟩
    tcp := g, board := b, before := [], after := []
    table := ⟨Slice.from [] (by simp), ⟨[(flow, b)]⟩, ⟨[]⟩, live, none⟩ }

def sourceHost (frame : HostState) (a : StepRows) (cursor : U64) : HostState :=
  { frame with
    generators := alloc.vec.Vec.from [a.gen] (by change 1 ≤ Usize.max; scalar_tac)
    tcp_receivers := .WithSack a.table
    next_payload_seq := cursor
    sourced_packets := cursor }

def oneAttempt (packet : Packet) (g : Tcp) (cancel : Option scalar.SupersededTimer) : Step :=
  ⟨⟨alloc.vec.Vec.from [packet] (by change 1 ≤ Usize.max; scalar_tac), g.active_timer⟩, cancel, none⟩

private theorem recoveryAnswer :
    captured.before.sender.onAck (ackOf captured.reply.ack) captured.feedback =
      (captured.after.sender, [captured.repair.segment]) := by decide

/-- ACK 579 consumes its single option row and repairs 10000. It cancels
337 even though the last attempt before the ACK was 369. -/
theorem feedback_witness (frame : HostState) (n : U64) :
    let src : Source := ⟨1#u64, 16#u64, 1#u64, 150528#u64⟩
    let p : Packet := ⟨579#u64, 1#u64, 52#u64, false, .TcpSackAck ⟨10000#u64, 97320#u64, 1#u8⟩⟩
    let live : Replies := ⟨[(p.id, ⟨1000#u64, captured.reply.ack.blocks.ranges⟩)]⟩
    let a := sourceRows src.flow captured.before.gen captured.before.board 24#u64 n live
    let host := sourceHost frame a 24#u64
    let step := oneAttempt
      ⟨385#u64, 1#u64, 1000#u64, false, .TcpData ⟨10000#u64, 150528#u64, true⟩⟩
      captured.after.gen (some ⟨1#u64, 337#u64, 1000141480#u64⟩)
    StepInputs src host 0#usize (.Feedback p) a (some captured.before.deadline) ∧
    ∀ m : U64, m.val = n.val + 1 →
      let o : Output := ⟨storeRow a.gen captured.after.gen 24#u64 24000#u64 m,
        captured.after.gen, captured.after.board, [captured.repair.segment], ⟨[]⟩⟩
      Written src host 0#usize (.Feedback p) a (some captured.before.deadline) step
        (writeRows host 0#usize a o 25#u64 25#u64) o none := by
  have valid := (witnessed rfl).ackState
  have cap : 200003 ≤ Usize.max := by scalar_tac
  have f : captured.before.gen.bytes_in_flight.val = captured.before.gen.next_sequence.val -
      captured.before.gen.highest_ack.val := by decide
  have f' : captured.after.gen.bytes_in_flight.val = captured.after.gen.next_sequence.val -
      captured.after.gen.highest_ack.val := by decide
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [sourceRows], valid.1, rfl, f, cap,
    ⟨rfl, .inr ⟨_, rfl⟩⟩⟩, ?_⟩
  intro m inc
  have time : requested ⟨1#u64, 16#u64, 1#u64, 150528#u64⟩ captured.after.gen none =
      some captured.after.deadline := by decide
  have timer : captured.after.gen.active_timer.map clock =
      install ⟨1#u64, 16#u64, 1#u64, 150528#u64⟩
        (beforeArm captured.before.gen captured.after.gen none) false := by decide
  refine ⟨?_, timer, rfl, (by intro h; cases h), fun _ => time.symm, ?_, valid.2, rfl, rfl, rfl,
    f', rfl, ?_, rfl, rfl, rfl, rfl, rfl, inc, rfl, rfl, rfl⟩
  · refine ⟨⟨10000#u64, 1000#u64, 97320#u64⟩, captured.reply.ack,
      .inr ⟨_, ⟨1000#u64, captured.reply.ack.blocks.ranges⟩, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩,
      ?_, rfl, rfl, rfl⟩
    exact time.symm ▸ recoveryAnswer
  · intro _
    change (some 1000150528 : Option ℕ) = none ↔ 24000 ≤ 10000
    decide
  · intro i s read
    cases i <;> simp at read
    subst s
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩

private theorem timeoutAnswer :
    captured.live.sender.onTimeout captured.expiry =
      (captured.expired.sender, [captured.retry.segment]) := by decide

/-- The live event for payload 386 is spent. The retry has id 402 and
generation 14, with no superseded event or completion. -/
theorem expiry_witness (frame : HostState) (n : U64) :
    let src : Source := ⟨2#u64, 16#u64, 2#u64, 1000234880#u64⟩
    let a := sourceRows src.flow captured.live.gen captured.live.board 24#u64 n ⟨[]⟩
    let host := sourceHost frame a 25#u64
    let step := oneAttempt
      ⟨402#u64, 2#u64, 1000#u64, false, .TcpData ⟨11000#u64, 1000234880#u64, true⟩⟩
      captured.expired.gen none
    let o : Output := ⟨storeRow a.gen captured.expired.gen 24#u64 24000#u64 n,
      captured.expired.gen, captured.expired.board, [captured.retry.segment], ⟨[]⟩⟩
    StepInputs src host 0#usize .Expiry a (some captured.live.deadline) ∧
    Written src host 0#usize .Expiry a (some captured.live.deadline) step
      (writeRows host 0#usize a o 26#u64 26#u64) o none := by
  have valid := (witnessed rfl).timerState
  have cap : 200003 ≤ Usize.max := by scalar_tac
  have f : captured.live.gen.bytes_in_flight.val = captured.live.gen.next_sequence.val -
      captured.live.gen.highest_ack.val := by decide
  have f' : captured.expired.gen.bytes_in_flight.val = captured.expired.gen.next_sequence.val -
      captured.expired.gen.highest_ack.val := by decide
  have time : requested ⟨2#u64, 16#u64, 2#u64, 1000234880#u64⟩ captured.expired.gen none =
      some captured.expired.deadline := by decide
  have timer : captured.expired.gen.active_timer.map clock =
      install ⟨2#u64, 16#u64, 2#u64, 1000234880#u64⟩
        (beforeArm captured.live.gen captured.expired.gen none) false := by decide
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [sourceRows], valid.1, rfl, f, cap, rfl⟩,
    ⟨⟨?_, rfl, rfl, rfl, rfl⟩, timer, rfl, (by intro h; cases h), fun _ => time.symm, ?_,
      valid.2, rfl, rfl, rfl, f', rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact time.symm ▸ timeoutAnswer
  · intro _
    change (some 3000234880 : Option ℕ) = none ↔ 24000 ≤ 11000
    decide
  · intro i s read
    cases i <;> simp at read
    subst s
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩

/-- The normal initial-emission handler has sent byte range [0,1000)
on flow 1 when it calls `step Start`. No timer has yet been installed. -/
def firstTcp : Tcp :=
  { total_bytes := 100000#u64, mss_bytes := 1000#u64, ack_size_bytes := 40#u64
    next_sequence := 1000#u64, highest_ack := 0#u64, bytes_in_flight := 1000#u64
    duplicate_acks := 0#u64, recovery_high_sequence := 0#u64
    last_attempt := 1#u64, timer_generation := 0#u64, active_timer := none
    srtt_ns := 0#u64, rtt_var_ns := 0#u64, rto_ns := 1000000000#u64
    control := .Reno ⟨1000#u64, 2000#u64, 65535#u64, .SlowStart, 0#u64, 0#u64, 0#u64⟩ }

def firstBoard : sack.SackSender :=
  ⟨⟨alloc.vec.Vec.new _, 0#usize, 0#usize⟩, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

def secondTcp : Tcp :=
  { firstTcp with next_sequence := 2000#u64, bytes_in_flight := 2000#u64
                  last_attempt := 17#u64, timer_generation := 1#u64
                  active_timer := some ⟨17#u64, 0#u64, 1000000000#u64, 1#u64, 1000000000#u64⟩ }

private theorem firstValid : Rep firstTcp firstBoard none :=
  ⟨⟨.inr ⟨rfl, rfl⟩, le_rfl⟩, ⟨by decide, by decide, .nil _ _, by decide, by decide,
    by decide, by decide, by decide⟩, by change 0 < 1000; decide, rfl,
    by change 100005 ≤ Usize.max; scalar_tac, rfl⟩

private theorem secondValid : Rep secondTcp firstBoard (some 1000000000) :=
  ⟨⟨.inr ⟨rfl, rfl⟩, le_rfl⟩, ⟨by decide, by decide, .nil _ _, by decide, by decide,
    by decide, by decide, by decide⟩, by change 0 < 1000; decide, rfl,
    by change 100005 ≤ Usize.max; scalar_tac, rfl⟩

/-- Reconstruct start from the configuration. The initial emission and
the one packet returned by the plan together give `Sender.begin`. -/
theorem start_witness (frame : HostState) :
    let src : Source := ⟨1#u64, 16#u64, 1#u64, 0#u64⟩
    let a := sourceRows src.flow firstTcp firstBoard 1#u64 0#u64 ⟨[]⟩
    let host := sourceHost frame a 1#u64
    let step := oneAttempt
      ⟨17#u64, 1#u64, 1000#u64, false, .TcpData ⟨1000#u64, 0#u64, false⟩⟩ secondTcp none
    let o : Output := ⟨storeRow a.gen secondTcp 2#u64 2000#u64 0#u64,
      secondTcp, firstBoard, [⟨1000, 1000, false⟩], ⟨[]⟩⟩
    sack.SackSender.new = ok firstBoard ∧
    StepInputs src host 0#usize .Start a none ∧
    Written src host 0#usize .Start a none step (writeRows host 0#usize a o 2#u64 2#u64) o none ∧
    SackSpec.Sender.begin 100000 (SackProof.controlOf firstTcp.control) 0 =
      (senderOf o.tcp o.board (deadline o.tcp), ⟨0, 1000, false⟩ :: o.ss) := by
  have cap : 200003 ≤ Usize.max := by scalar_tac
  have timer : secondTcp.active_timer.map clock =
      install ⟨1#u64, 16#u64, 1#u64, 0#u64⟩ (beforeArm firstTcp secondTcp none) false := by decide
  have time : requested ⟨1#u64, 16#u64, 1#u64, 0#u64⟩ secondTcp none = some 1000000000 := by decide
  have fill : startResult (senderOf firstTcp firstBoard none) 0 =
      (senderOf secondTcp firstBoard (some 1000000000), [⟨1000, 1000, false⟩]) := by decide
  have init : sack.SackSender.new = ok firstBoard := by
    simp only [sack.SackSender.new, sack.ring.RangeRing.new, bind_ok]
    rfl
  refine ⟨init, ⟨rfl, rfl, rfl, rfl, rfl, by simp [sourceRows], firstValid, rfl, rfl, cap, rfl⟩,
    ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, timer, rfl, (by intro h; cases h), fun _ => time.symm,
      ?_, secondValid, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ?_⟩
  · exact time.symm ▸ fill
  · intro _
    change (some 1000000000 : Option ℕ) = none ↔ 2000 ≤ 0
    decide
  · intro i s read
    cases i <;> simp at read
    subst s
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
  · change SackSpec.Sender.begin 100000 (SackProof.controlOf firstTcp.control) 0 =
      (senderOf secondTcp firstBoard (some 1000000000), [⟨0, 1000, false⟩, ⟨1000, 1000, false⟩])
    decide

end

/-! ## Fields kept by the protocol

`senderOf` intentionally omits the attempt and physical timer. We need
their values before the host allocates ids, cancels a clock or arms one.
During packet selection the cumulative edge also stays fixed. -/

private def hostFields (g : Tcp) :=
  (g.total_bytes, g.mss_bytes, g.ack_size_bytes, g.last_attempt, g.timer_generation, g.active_timer)

private def sendFields (g : Tcp) := (g.highest_ack, hostFields g)

private theorem fill_fields {g g' : Tcp} {out out' : alloc.vec.Vec sack.Segment}
    (run : sack.fill g out = ok (g', out')) : sendFields g' = sendFields g := by
  rw [SackProof.fill_eq] at run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  rw [ok.injEq] at run
  exact congrArg (fun p => sendFields p.1) run.symm

private theorem new_fields {g g' : Tcp} {seg : Option sack.Segment}
    (run : sack.send_new g = ok (seg, g')) : sendFields g' = sendFields g := by
  simp only [sack.send_new, lift, bind_ok] at run
  split at run
  · rw [ok.injEq] at run
    exact congrArg (fun p => sendFields p.2) run.symm
  · obtain ⟨_, _, run⟩ := stepped run
    obtain ⟨_, _, run⟩ := stepped run
    rw [ok.injEq] at run
    exact congrArg (fun p => sendFields p.2) run.symm

private theorem choice_fields {g g' : Tcp} {seg seg' : Option sack.Segment}
    {b b' : sack.SackSender} (run : ok (seg, b, g) = ok (seg', b', g')) :
    sendFields g' = sendFields g := by
  rw [ok.injEq] at run
  exact congrArg (fun p => sendFields p.2.2) run.symm

private theorem turn_fields {g g' : Tcp} {b b' : sack.SackSender} {n : sack.Next}
    {recover : U64} {seg : Option sack.Segment}
    (run : SackProof.turn n b g recover = ok (b', g', seg)) :
    sendFields g' = sendFields g := by
  cases n <;> simp only [SackProof.turn] at run <;>
    obtain ⟨⟨o, board, mid⟩, call, run⟩ := stepped run <;>
    simp only [ok.injEq, Prod.mk.injEq] at run <;> obtain ⟨rfl, rfl, rfl⟩ := run
  case Recovery =>
    unfold sack.SackSender.next_in_recovery at call
    obtain ⟨hole, _, call⟩ := stepped call
    cases hole with
    | none =>
      obtain ⟨⟨x, t⟩, send, call⟩ := stepped call
      cases x with
      | none =>
        obtain ⟨_, _, call⟩ := stepped call
        exact (choice_fields call).trans (new_fields send)
      | some _ => exact (choice_fields call).trans (new_fields send)
    | some _ =>
      obtain ⟨_, _, call⟩ := stepped call
      split at call
      · obtain ⟨_, _, call⟩ := stepped call
        exact choice_fields call
      · obtain ⟨⟨x, t⟩, send, call⟩ := stepped call
        cases x with
        | none =>
          obtain ⟨_, _, call⟩ := stepped call
          exact (choice_fields call).trans (new_fields send)
        | some _ => exact (choice_fields call).trans (new_fields send)
  case AfterTimeout =>
    simp only [sack.SackSender.next_after_timeout, lift, bind_ok] at call
    obtain ⟨hole, _, call⟩ := stepped call
    cases hole with
    | none =>
      obtain ⟨_, send, call⟩ := stepped call
      exact (choice_fields call).trans (new_fields send)
    | some h =>
      by_cases lt : h.start < recover <;> simp only [lt, ↓reduceIte] at call
      · obtain ⟨_, _, call⟩ := stepped call
        exact choice_fields call
      · obtain ⟨_, send, call⟩ := stepped call
        exact (choice_fields call).trans (new_fields send)
  case Limited =>
    unfold sack.SackSender.next_limited at call
    obtain ⟨⟨x, t⟩, send, call⟩ := stepped call
    cases x with
    | none => exact (choice_fields call).trans (new_fields send)
    | some _ =>
      obtain ⟨_, _, call⟩ := stepped call
      exact (choice_fields call).trans (new_fields send)

/-- A successful loop iteration with a segment grows the vector. Using
its remaining capacity avoids any assumption about sequence or ring heads. -/
private theorem loop_fields {g' : Tcp} {b' : sack.SackSender} {n : sack.Next}
    {recover mss window : U64} {out' : alloc.vec.Vec sack.Segment} :
    ∀ (fuel : ℕ) {g : Tcp} {b : sack.SackSender} {out : alloc.vec.Vec sack.Segment}
      {pipe : U64}, Usize.max - out.val.length ≤ fuel →
      sack.SackSender.transmit_loop b g n recover out mss window pipe = ok (b', g', out') →
      sendFields g' = sendFields g := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro g b out pipe room run
    rw [SackProof.transmit_loop_eq] at run
    split at run
    case isFalse =>
      rw [ok.injEq] at run
      exact congrArg (fun p => sendFields p.2.1) run.symm
    obtain ⟨_, _, run⟩ := stepped run
    split at run
    case isFalse =>
      rw [ok.injEq] at run
      exact congrArg (fun p => sendFields p.2.1) run.symm
    obtain ⟨⟨board, mid, next⟩, turn, run⟩ := stepped run
    have fields := turn_fields turn
    cases next with
    | none =>
      rw [ok.injEq] at run
      exact (congrArg (fun p => sendFields p.2.1) run.symm).trans fields
    | some seg =>
      obtain ⟨_, _, run⟩ := stepped run
      obtain ⟨more, push, run⟩ := stepped run
      have bound : more.val.length ≤ Usize.max := more.property
      have len : more.val.length = out.val.length + 1 := by simp [pushed push]
      exact (ih (Usize.max - more.val.length) (by omega) le_rfl run).trans fields

private theorem transmit_fields {g g' : Tcp} {b b' : sack.SackSender} {n : sack.Next}
    {recover : U64} {out out' : alloc.vec.Vec sack.Segment}
    (run : sack.SackSender.transmit b g n recover out = ok (b', g', out')) :
    sendFields g' = sendFields g := by
  rw [SackProof.transmit_eq] at run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  exact loop_fields _ le_rfl run

private theorem enter_fields {g g' : Tcp} {b b' : sack.SackSender}
    {out out' : alloc.vec.Vec sack.Segment}
    (run : sack.SackSender.enter b g out = ok (b', g', out')) :
    sendFields g' = sendFields g := by
  rw [SackProof.enter_run] at run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  have eq := transmit_fields run
  exact eq

private theorem maybe_fill_fields {g g' : Tcp} {out out' : alloc.vec.Vec sack.Segment}
    {advanced : Bool}
    (run : (if advanced then sack.fill g out else ok (g, out)) = ok (g', out')) :
    sendFields g' = sendFields g := by
  split at run
  · exact fill_fields run
  · rw [ok.injEq] at run
    exact congrArg (fun p => sendFields p.1) run.symm

private theorem written_fields {α : Type} {x y : Tcp × α} (run : ok x = ok y) :
    sendFields y.1 = sendFields x.1 := by
  rw [ok.injEq] at run
  rw [run]

private theorem outside_fields {g g' : Tcp} {b b' : sack.SackSender}
    {advanced fresh : Bool} {out out' : alloc.vec.Vec sack.Segment}
    (run : sack.outside_a_recovery g b advanced fresh out = ok (g', b', out')) :
    sendFields g' = sendFields g := by
  unfold sack.outside_a_recovery at run
  obtain ⟨mid, count, run⟩ := stepped run
  have eq : sendFields mid = sendFields g := by
    split at count
    · obtain ⟨_, _, count⟩ := stepped count
      rw [ok.injEq] at count
      rw [← count]
      rfl
    · rw [ok.injEq] at count
      rw [count]
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨after, _, run⟩ := stepped run
  refine Eq.trans ?_ eq
  cases after with
  | true =>
    obtain ⟨⟨board, t, next⟩, tx, run⟩ := stepped run
    exact (written_fields run).trans (transmit_fields tx)
  | false =>
    cases fresh <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨⟨t, next⟩, send, run⟩ := stepped run
      exact (written_fields run).trans (maybe_fill_fields send)
    · obtain ⟨lost, _, run⟩ := stepped run
      cases lost with
      | true =>
        obtain ⟨⟨board, t, next⟩, enter, run⟩ := stepped run
        exact (written_fields run).trans (enter_fields enter)
      | false =>
        obtain ⟨⟨t, next⟩, fill, run⟩ := stepped run
        obtain ⟨⟨board, u, last⟩, tx, run⟩ := stepped run
        exact (written_fields run).trans
          ((transmit_fields tx).trans (maybe_fill_fields fill))

private theorem advance_fields {g g' : Tcp} {b b' : sack.SackSender}
    {mode : sack.Mode} {recover edge now : U64} {ack : sack.SackAck}
    (run : sack.advance g b mode recover ack edge now = ok (g', b')) :
    sendFields g' = (edge, hostFields g) := by
  simp only [sack.advance, lift, bind_ok] at run
  iterate 8 obtain ⟨_, _, run⟩ := stepped run
  split at run
  · split at run
    · obtain ⟨_, _, run⟩ := stepped run
      simp only [ok.injEq] at run
      exact congrArg (fun p => sendFields p.1) run.symm
    · simp only [ok.injEq] at run
      exact congrArg (fun p => sendFields p.1) run.symm
  · simp only [ok.injEq] at run
    exact congrArg (fun p => sendFields p.1) run.symm

private theorem settle_fields {g g' : Tcp} (run : sack.settle g = ok g') :
    sendFields g' = sendFields g ∧
    g'.bytes_in_flight.val = g'.next_sequence.val - g'.highest_ack.val := by
  unfold sack.settle at run
  obtain ⟨flight, sub, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  simp only [ok.injEq] at run
  subst g'
  have eq := UScalar.sub_equiv g.next_sequence g.highest_ack
  rw [sub] at eq
  have eq : _ ∧ g.next_sequence.val = flight.val + g.highest_ack.val ∧ _ := eq
  exact ⟨rfl, show flight.val = g.next_sequence.val - g.highest_ack.val by omega⟩

private theorem timeout_fields {g g' : Tcp} {b b' : sack.SackSender} {seg : sack.Segment}
    (run : sack.on_timeout g b = ok (seg, g', b')) :
    hostFields g' = hostFields g ∧
    g'.bytes_in_flight.val = g'.next_sequence.val - g'.highest_ack.val := by
  simp only [sack.on_timeout, lift, bind_ok] at run
  iterate 7 obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨mid, settle, run⟩ := stepped run
  simp only [ok.injEq, Prod.mk.injEq] at run
  rw [← run.2.1]
  obtain ⟨eq, flight⟩ := settle_fields settle
  exact ⟨congrArg Prod.snd eq, flight⟩

/-- The extracted action is determined even when a freshly calculated
deadline happens to equal the old one. -/
private theorem ack_fields {g g' : Tcp} {b b' : sack.SackSender} {ack : sack.SackAck}
    {now : U64} {action : sack.TimerAction} {out : alloc.vec.Vec sack.Segment}
    (run : sack.on_ack g b ack now (alloc.vec.Vec.new _) = ok (action, g', b', out)) :
    hostFields g' = hostFields g ∧
    g'.bytes_in_flight.val = g'.next_sequence.val - g'.highest_ack.val ∧
    action = ackAction g g' (segmentsOf out) := by
  unfold sack.on_ack at run
  obtain ⟨edge, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨recover, _, run⟩ := stepped run
  obtain ⟨⟨mid, board⟩, moved, run⟩ := stepped run
  have transfer : hostFields mid = hostFields g ∧
      (g.highest_ack < edge ↔ g.highest_ack < mid.highest_ack) := by
    split at moved
    · have eq := advance_fields moved
      have una : mid.highest_ack = edge := congrArg Prod.fst eq
      exact ⟨congrArg Prod.snd eq, by rw [una]⟩
    · rename_i h
      simp only [ok.injEq, Prod.mk.injEq] at moved
      rw [← moved.1]
      exact ⟨rfl, iff_of_false h (lt_irrefl _)⟩
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨_, _, run⟩ := stepped run
  obtain ⟨recovery, _, run⟩ := stepped run
  obtain ⟨⟨sent, finalBoard, packets⟩, send, run⟩ := stepped run
  have same : sendFields sent = sendFields mid := by
    cases recovery with
    | false => exact outside_fields send
    | true =>
      by_cases lt : mid.highest_ack < recover <;> simp only [lt, ↓reduceIte] at send
      · obtain ⟨⟨_, t, _⟩, tx, send⟩ := stepped send
        exact (written_fields send).trans (transmit_fields tx)
      · obtain ⟨⟨t, _⟩, fill, send⟩ := stepped send
        exact (written_fields send).trans (fill_fields fill)
  obtain ⟨t, settle, run⟩ := stepped run
  obtain ⟨set, flight⟩ := settle_fields settle
  have eq := set.trans same
  have una : t.highest_ack = mid.highest_ack := congrArg Prod.fst eq
  have sentTest : sack.sends (alloc.vec.Vec.deref packets)
      (alloc.vec.Vec.len (alloc.vec.Vec.new sack.Segment)) mid.highest_ack =
      ok ((segmentsOf packets).any fun x => x.start == mid.highest_ack.val) := by
    refine (SackProof.sends_spec _ _ _ _ le_rfl).trans ?_
    have len : (alloc.vec.Vec.len (alloc.vec.Vec.new sack.Segment)).val = 0 := by simp
    have val : (alloc.vec.Vec.deref packets).val = packets.val := by simp [alloc.vec.Vec.deref]
    rw [segmentsOf, List.any_map, len, val, List.drop_zero]
    rfl
  have result : ok (ackAction g t (segmentsOf packets), t, finalBoard, packets) =
      ok (action, g', b', out) := by
    unfold ackAction
    simp only [una, ← transfer.2]
    by_cases zero : t.next_sequence ≤ mid.highest_ack
    · simpa only [zero, ↓reduceIte] using run
    by_cases advanced : g.highest_ack < edge
    · simpa only [zero, advanced, ↓reduceIte] using run
    simp only [zero, advanced, ↓reduceIte, sentTest, bind_ok] at run ⊢
    by_cases retry : (segmentsOf packets).any (fun x => x.start == mid.highest_ack.val) = true <;>
      simpa only [retry, Bool.false_eq_true, ↓reduceIte] using run
  simp only [ok.injEq, Prod.mk.injEq] at result
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result
  exact ⟨(congrArg Prod.snd eq).trans transfer.1, flight, rfl⟩

/-! ## Applying the three protocol rules

The intermediate row has the post-protocol sender and the retained
physical clock. An attempt can change the last id. Arming can then
change the generation and the active timer. -/

private structure Prepared (src : Source) (a : StepRows) (tm : Option ℕ) (input : Input)
    (o : Output) (cancel : Option scalar.SupersededTimer) (done : Option TcpAckHeader) : Prop where
  rule : ∀ plan, Rule src a tm input o o.tcp.active_timer ⟨plan, cancel, done⟩
    (requested src o.tcp o.tcp.active_timer)
  rep : Rep o.tcp o.board (requested src o.tcp o.tcp.active_timer)
  idle : o.tcp.next_sequence.val ≤ o.tcp.highest_ack.val → o.tcp.active_timer = none
  flight : o.tcp.bytes_in_flight.val = o.tcp.next_sequence.val - o.tcp.highest_ack.val
  total : o.tcp.total_bytes = a.tcp.total_bytes
  mss : o.tcp.mss_bytes = a.tcp.mss_bytes
  ackSize : o.tcp.ack_size_bytes = a.tcp.ack_size_bytes
  last : o.tcp.last_attempt = a.tcp.last_attempt
  generation : o.tcp.timer_generation = a.tcp.timer_generation
  gen : o.gen = { a.gen with feedback.arrivals := o.gen.feedback.arrivals }
  feedback : o.gen.feedback.arrivals.val = a.gen.feedback.arrivals.val + arrivals input

private theorem start_prepared {src : Source} {host : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} (pre : StepInputs src host pos .Start a tm) :
    ∃ g out, sack.fill a.tcp (alloc.vec.Vec.new sack.Segment) = ok (g, out) ∧
      Prepared src a tm .Start ⟨a.gen, g, a.board, segmentsOf out, a.table.live⟩ none none := by
  have tm0 : tm = none := pre.branch
  subst tm
  have off : a.tcp.active_timer = none := by
    have h := pre.active
    simpa [deadline] using h
  have space : (alloc.vec.Vec.new sack.Segment).length +
      (senderOf a.tcp a.board none).left ≤ Usize.max := by
    have le : (senderOf a.tcp a.board none).left ≤ 2 * a.tcp.total_bytes.val + 1 :=
      SackProof.left_le _
    change 0 + (senderOf a.tcp a.board none).left ≤ Usize.max
    have := pre.capacity
    omega
  obtain ⟨g, out, run, did, _, flight⟩ :=
    SackProof.fill_spec pre.valid (alloc.vec.Vec.new _) space
  have eq := fill_fields run
  simp only [sendFields, hostFields, Prod.mk.injEq] at eq
  obtain ⟨_, total, mss, size, last, gen, active⟩ := eq
  have clear := active.trans off
  refine ⟨g, out, run, ?_, did.rep.timer _, fun _ => clear, flight, total, mss, size, last, gen,
    rfl, rfl⟩
  intro plan
  refine ⟨?_, rfl, rfl, clear, rfl, rfl⟩
  change startResult (senderOf a.tcp a.board none) src.now.val =
    (senderOf g a.board (requested src g g.active_timer), segmentsOf out)
  have filled : (senderOf a.tcp a.board none).fill =
      (senderOf g a.board none, segmentsOf out) := did.eq
  rw [startResult, filled, clear]
  simp [requested, SackSpec.Sender.setTimer, senderOf]

private theorem expiry_prepared {src : Source} {host : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} (pre : StepInputs src host pos .Expiry a tm) :
    ∃ seg g b, sack.on_timeout { a.tcp with active_timer := none } a.board = ok (seg, g, b) ∧
      Prepared src a tm .Expiry ⟨a.gen, g, b, [segmentOf seg], a.table.live⟩ none none := by
  have valid : Rep { a.tcp with active_timer := none } a.board tm :=
    ⟨pre.valid.good, pre.valid.sound, pre.valid.ready, pre.valid.mss,
      pre.valid.room, pre.valid.again⟩
  obtain ⟨seg, g, b, run, result, rep⟩ :=
    SackProof.on_timeout_refines valid src.now.val pre.branch
  obtain ⟨eq, flight⟩ := timeout_fields run
  simp only [hostFields, Prod.mk.injEq] at eq
  obtain ⟨total, mss, size, last, gen, clear⟩ := eq
  refine ⟨seg, g, b, run, ?_, rep.timer _, fun _ => clear, flight, total, mss, size, last, gen,
    rfl, rfl⟩
  intro plan
  refine ⟨?_, rfl, clear, rfl, rfl⟩
  change (senderOf a.tcp a.board tm).onTimeout src.now.val =
    (senderOf g b (requested src g g.active_timer), [segmentOf seg])
  rw [clear]
  exact result

private theorem action_time (src : Source) (old g : Tcp) (ss : List SackSpec.Segment) :
    requested src g (retained old.active_timer (ackAction old g ss)) =
      SackProof.timerAfter (ackAction old g ss) (src.now.val + g.rto_ns.val) (deadline old) := by
  unfold requested ackAction
  simp only [UScalar.le_equiv]
  split_ifs <;> rfl

private theorem feedback_prepared {src : Source} {host : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} {p : Packet} (pre : StepInputs src host pos (.Feedback p) a tm)
    {h : TcpAckHeader} {ack : sack.SackAck} {live : Replies}
    (read : Decoded p a.table.live live h ack) {mid : Generator}
    (updated : mid = { a.gen with feedback.arrivals := mid.feedback.arrivals })
    (count : mid.feedback.arrivals.val = a.gen.feedback.arrivals.val + 1) :
    ∃ action g b out,
      sack.on_ack a.tcp a.board ack src.now (alloc.vec.Vec.new _) = ok (action, g, b, out) ∧
      Prepared src a tm (.Feedback p)
        ⟨mid, { g with active_timer := retained g.active_timer action }, b, segmentsOf out, live⟩
        (cancelled src g.active_timer action) (completion a.tcp g h) := by
  have space : (alloc.vec.Vec.new sack.Segment).length + 2 * a.tcp.total_bytes.val + 3 ≤
      Usize.max := by
    change 0 + 2 * a.tcp.total_bytes.val + 3 ≤ Usize.max
    rw [Nat.zero_add]
    exact pre.capacity
  obtain ⟨action, g, b, out, run, did⟩ :=
    SackProof.on_ack_refines pre.valid ack src.now (alloc.vec.Vec.new _) space
  obtain ⟨fields, flight, decision⟩ := ack_fields run
  simp only [hostFields, Prod.mk.injEq] at fields
  obtain ⟨total, mss, size, last, gen, active⟩ := fields
  have time : requested src g (retained g.active_timer action) =
      SackProof.timerAfter action (src.now.val + g.rto_ns.val) tm := by
    rw [decision, active, ← pre.active]
    exact action_time _ _ _ _
  have post := did.rep.timer (requested src g (retained g.active_timer action))
  refine ⟨action, g, b, out, run, ?_, ?_, ?_, flight, total, mss, size, last, gen, updated, count⟩
  · intro plan
    refine ⟨h, ack, read, ?_, ?_, ?_, rfl⟩
    · change (senderOf a.tcp a.board tm).onAck (ackOf ack) src.now.val =
        (senderOf g b (requested src g (retained g.active_timer action)), segmentsOf out)
      rw [time]
      exact did.eq
    · change retained g.active_timer action =
        retained a.tcp.active_timer (ackAction a.tcp g (segmentsOf out))
      rw [decision, active]
    · change cancelled src g.active_timer action =
        cancelled src a.tcp.active_timer (ackAction a.tcp g (segmentsOf out))
      rw [decision, active]
  · exact ⟨post.good, post.sound, post.ready, post.mss, post.room, post.again⟩
  · intro idle
    have le : g.next_sequence ≤ g.highest_ack := idle
    change retained g.active_timer action = none
    rw [decision, ackAction, ite_eq_left le]
    rfl

/-! ## Arming and storing the plan

A successful arm supplies the two checked sums. It needs only the
computed flight, so there is no second controller admission test. -/

private theorem checked_sum {x y z : U64} (h : U64.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have eq := TcpProof.Admit.add_opt x y
  rw [h, Option.map_some] at eq
  split at eq
  · exact Option.some.inj eq
  · contradiction

private theorem arm_ran {src : Source} {g g' : Tcp} {r : Bool} {timer : Option TcpTimerState}
    (flight : g.bytes_in_flight.val = g.next_sequence.val - g.highest_ack.val)
    (run : scalar.tcp.arm src g r = ok (.Ok timer, g')) :
    g' = armed g timer ∧ timer.map clock = install src g r := by
  by_cases enabled : TcpProof.Host.CanArm g r
  · have nonzero : g.bytes_in_flight ≠ 0#u64 := by
      rw [ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 from rfl, flight]
      have := enabled.2.2
      omega
    simp only [scalar.tcp.arm, enabled.1, Bool.false_eq_true, ↓reduceIte, enabled.2.1,
      core.option.Option.is_some, Option.isSome, nonzero, lift, bind_ok] at run
    obtain ⟨count, add, run⟩ := stepped run
    cases count with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok gen =>
      have next : gen.val = g.timer_generation.val + 1 := add_ok add
      cases time : U64.checked_add src.now g.rto_ns with
      | none =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or, time,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | some t =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or, time,
          bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl⟩ := run
        refine ⟨rfl, ?_⟩
        rw [TcpProof.Host.install_eq _ _ _ enabled]
        simp only [Option.map_some, clock, checked_sum time, next]
  · have no : install src g r = none := by
      cases eq : install src g r with
      | none => rfl
      | some _ => exact absurd ((TcpProof.Host.installs_iff _ _ _).mp (by rw [eq]; rfl)) enabled
    have skip : scalar.tcp.arm src g r = ok (.Ok none, g) := by
      cases r with
      | true => rfl
      | false =>
        cases h : g.active_timer with
        | some _ =>
          simp only [scalar.tcp.arm, Bool.false_eq_true, ↓reduceIte, h,
            core.option.Option.is_some, Option.isSome]
        | none =>
          have zero : g.bytes_in_flight.val = 0 := by
            simp [TcpProof.Host.CanArm, h] at enabled
            omega
          simp only [scalar.tcp.arm, Bool.false_eq_true, ↓reduceIte, h,
            core.option.Option.is_some, Option.isSome, UScalar.eq_equiv, show (0#u64).val = 0 from rfl, zero]
    rw [skip, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, no.symm⟩

private theorem arm_deadline {src : Source} {g : Tcp} {timer : Option TcpTimerState}
    (installed : timer.map clock = install src g false) :
    deadline (armed g timer) = requested src g g.active_timer := by
  cases h : g.active_timer with
  | some old =>
    simp [install, TcpHost.installation, h] at installed
    subst timer
    simp [armed, deadline, requested, h]
  | none =>
    by_cases live : g.highest_ack.val < g.next_sequence.val
    · rw [TcpProof.Host.install_eq _ _ _ ⟨rfl, h, live⟩] at installed
      cases timer with
      | none => contradiction
      | some t =>
        have e : t.deadline_ns.val = src.now.val + g.rto_ns.val :=
          congrArg TcpHost.Timer.deadline (Option.some.inj installed)
        simp [armed, deadline, requested, e, not_le.mpr live]
    · simp [install, TcpHost.installation, h, live] at installed
      subst timer
      simp [armed, deadline, requested, h, le_of_not_gt live]

private def storedOut (o : Output) (gen : Generator) (g : Tcp) : Output :=
  { o with
    gen := storeRow gen g gen.packets_emitted gen.bytes_emitted gen.feedback.arrivals
    tcp := g }

/-- The host part shared by all three branches. -/
private theorem finish {src : Source} {host : HostState} {pos : Usize} {input : Input}
    {a : StepRows} {tm : Option ℕ} {o : Output} {cancel : Option scalar.SupersededTimer}
    {done : Option TcpAckHeader} {gen : Generator} {t g : Tcp} {ps : Packets}
    {timer : Option TcpTimerState} {cursor sourced : U64}
    (pre : StepInputs src host pos input a tm) (ready : Prepared src a tm input o cancel done)
    (sent : Attempts src o.ss o.gen o.tcp host.next_payload_seq ps.val gen t cursor)
    (arm : scalar.tcp.arm src t (reserved gen) = ok (.Ok timer, g))
    (count : scalar.tcp.add src.node host.sourced_packets (UScalar.cast .U64 ps.len) =
      ok (.Ok sourced)) :
    Written src host pos input a tm ⟨⟨ps, timer⟩, cancel, done⟩
      (writeRows host pos a (storedOut o gen g) cursor sourced)
      (storedOut o gen g) o.tcp.active_timer := by
  have fromGen := congrArg reserved ready.gen
  have reserve : reserved gen = reserved a.gen := (congrArg reserved sent.generator).trans fromGen
  rw [reserve] at arm
  have flight : t.bytes_in_flight.val = t.next_sequence.val - t.highest_ack.val := by
    rw [sent.transport]
    exact ready.flight
  obtain ⟨installed, clockEq⟩ := arm_ran flight arm
  have transport := sent.transport
  subst g t
  let t := { o.tcp with last_attempt := lastAttempt o.tcp.last_attempt ps.val }
  have restore : beforeArm a.tcp (armed t timer) o.tcp.active_timer = t := by
    cases timer <;> simp [beforeArm, armed, t, ready.generation]
  have release : reserved a.gen = false →
      deadline (armed t timer) = requested src (armed t timer) o.tcp.active_timer := by
    intro free
    rw [free] at clockEq
    have e := arm_deadline clockEq
    cases timer <;> exact e
  refine ⟨?_, ?_, ?_, ?_, release, ?_, ?_, ?_, ?_, ?_, ?_, sent.length, sent.packet, sent.advance,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · have rule := ready.rule ⟨ps, timer⟩
    cases input <;> cases timer <;> exact rule
  · change timer.map clock =
      install src (beforeArm a.tcp (armed t timer) o.tcp.active_timer) (reserved a.gen)
    rw [restore]
    exact clockEq
  · change armed t timer = armed (beforeArm a.tcp (armed t timer) o.tcp.active_timer) timer
    rw [restore]
  · intro held
    have off : timer = none := by
      simpa [install, TcpHost.installation, held] using clockEq
    subst timer
    exact ⟨rfl, rfl, ready.generation⟩
  · intro free
    change deadline (armed t timer) = none ↔
      (armed t timer).next_sequence.val ≤ (armed t timer).highest_ack.val
    rw [release free]
    have idle := ready.idle
    cases timer <;> change requested src o.tcp o.tcp.active_timer = none ↔
      o.tcp.next_sequence.val ≤ o.tcp.highest_ack.val
    all_goals
      by_cases le : o.tcp.next_sequence.val ≤ o.tcp.highest_ack.val
      · simp [requested, le, idle le]
      · cases h : o.tcp.active_timer <;> simp [requested, le]
  · have rep := ready.rep.timer (deadline (armed t timer))
    cases timer <;> exact ⟨rep.good, rep.sound, rep.ready, rep.mss, rep.room, rep.again⟩
  · cases timer <;> exact ready.total
  · cases timer <;> exact ready.mss
  · cases timer <;> exact ready.ackSize
  · cases timer <;> exact ready.flight
  · have eq : o.gen.packets_emitted = a.gen.packets_emitted :=
      congrArg (·.packets_emitted) ready.gen
    exact sent.count.trans (by rw [eq]; rfl)
  · have eq : o.gen.bytes_emitted = a.gen.bytes_emitted :=
      congrArg (·.bytes_emitted) ready.gen
    exact sent.bytes.trans (by rw [eq]; rfl)
  · cases timer <;> exact congrArg (fun old => lastAttempt old ps.val) ready.last
  · have len : (UScalar.cast .U64 ps.len).val = o.ss.length := by simpa using sent.length
    exact (add_ok count).trans (by rw [len]; rfl)
  · exact (congrArg (fun v => v.feedback.arrivals.val) sent.generator).trans ready.feedback
  · let row := fun x => storeRow x (armed t timer) gen.packets_emitted gen.bytes_emitted
      gen.feedback.arrivals
    have same := congrArg row ready.gen
    exact (congrArg row sent.generator).trans same
  · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp pre.position
    simp only [writeRows, alloc.vec.Vec.set_val_eq, List.getElem?_set_self lt]

/-! ## Reading the successful call

The translation repeats the same code after selecting the output
segments. Normalize its two tuple shapes and factor out that suffix. -/

private theorem status3 (s : GeneratorStatus) (cursor : U64) (t : Tcp) :
    (if TcpProof.Admit.scheduled s then ok (cursor, s, t) else do
      let status ← if t.highest_ack ≥ t.total_bytes then ok GeneratorStatus.Finished
        else ok GeneratorStatus.Blocked
      ok (cursor, status, t)) =
    ok (cursor, (if TcpProof.Admit.scheduled s then s
      else if t.highest_ack ≥ t.total_bytes then .Finished else .Blocked), t) := by
  split_ifs <;> simp

private theorem status4 (s : GeneratorStatus) (cursor : U64) (t : Tcp) (b : sack.SackSender) :
    (if TcpProof.Admit.scheduled s then ok (cursor, s, t, b) else do
      let status ← if t.highest_ack ≥ t.total_bytes then ok GeneratorStatus.Finished
        else ok GeneratorStatus.Blocked
      ok (cursor, status, t, b)) =
    ok (cursor, (if TcpProof.Admit.scheduled s then s
      else if t.highest_ack ≥ t.total_bytes then .Finished else .Blocked), t, b) := by
  split_ifs <;> simp

private def sendPlan (src : Source) (host : HostState) (pos : Usize) (a : StepRows)
    (o : Output) (out : alloc.vec.Vec sack.Segment) (cancel : Option scalar.SupersededTimer)
    (done : Option TcpAckHeader) :
    Result (core.result.Result Step scalar.ExecutionError × HostState) := do
  let (r, gen, t, cursor) ← scalar.sack.attempts src (alloc.vec.Vec.deref out) o.gen o.tcp
    host.next_payload_seq
  let tried ← core.result.Result.Insts.CoreOpsTry.branch r
  match tried with
  | .Continue ps =>
    let (r1, g) ← scalar.tcp.arm src t (reserved gen)
    let armedTimer ← core.result.Result.Insts.CoreOpsTry.branch r1
    match armedTimer with
    | .Continue timer =>
      let row := storedOut o gen g
      let r2 ← scalar.tcp.add src.node host.sourced_packets (UScalar.cast .U64 ps.len)
      let added ← core.result.Result.Insts.CoreOpsTry.branch r2
      match added with
      | .Continue sourced =>
        ok (.Ok ⟨⟨ps, timer⟩, cancel, done⟩, writeRows host pos a row cursor sourced)
      | .Break err =>
        let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step
          (core.convert.FromSame scalar.ExecutionError) err
        ok (fail, writeRows host pos a row cursor host.sourced_packets)
    | .Break err =>
      let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step
        (core.convert.FromSame scalar.ExecutionError) err
      ok (fail, writeRows host pos a { o with gen } cursor host.sourced_packets)
  | .Break err =>
    let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step
      (core.convert.FromSame scalar.ExecutionError) err
    ok (fail, writeRows host pos a { o with gen } cursor host.sourced_packets)

private theorem plan_ran {src : Source} {host host' : HostState} {pos : Usize} {input : Input}
    {a : StepRows} {tm : Option ℕ} {step : Step} {o : Output} {out : alloc.vec.Vec sack.Segment}
    {cancel : Option scalar.SupersededTimer} {done : Option TcpAckHeader}
    (pre : StepInputs src host pos input a tm) (ready : Prepared src a tm input o cancel done)
    (segs : segmentsOf out = o.ss)
    (run : sendPlan src host pos a o out cancel done = ok (.Ok step, host')) :
    ∃ next kept, Written src host pos input a tm step host' next kept := by
  unfold sendPlan at run
  obtain ⟨⟨result, gen, t, cursor⟩, call, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
    have attempts := attempts_spec call
    have same : (alloc.vec.Vec.deref out).val.map segmentOf = o.ss := by
      simpa [segmentsOf, alloc.vec.Vec.deref] using segs
    rw [same] at attempts
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨result, g⟩, arm, run⟩ := stepped run
    cases result with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok timer =>
      simp only [uncurry, bind_ok] at run
      obtain ⟨result, count, run⟩ := stepped run
      cases result with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok sourced =>
        simp only [bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl⟩ := run
        exact ⟨_, _, finish pre ready attempts arm count⟩

private theorem sender_slot {flow : event.FlowId} {board : sack.SackSender}
    {before after : List (event.FlowId × sack.SackSender)}
    (first : ∀ item ∈ before, item.1 ≠ flow) :
    Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp flow (before ++ (flow, board) :: after) =
      ok (some (before, flow, board, after)) := by
  induction before with
  | nil => simp [Entries.split, event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
  | cons item tail ih =>
    obtain ⟨k, v⟩ := item
    have h : k ≠ flow := first _ List.mem_cons_self
    specialize ih (fun item hi => first item (List.mem_cons_of_mem _ hi))
    have ne : core.cmp.impls.OrdU64.cmp flow k ≠ .eq := by
      simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
    simp only [List.cons_append, Entries.split, bind_ok, event.FlowId.Insts.CoreCmpOrd.cmp]
    cases cmp : core.cmp.impls.OrdU64.cmp flow k <;> simp only [ih, bind_ok]

private theorem load_generator {src : Source} {host : HostState} {pos : Usize} {input : Input}
    {a : StepRows} {tm : Option ℕ} (pre : StepInputs src host pos input a tm) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Generator)
      host.generators pos = ok (a.gen, host.generators.set pos) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pre.position
  rw [StoreProof.vindex_mut _ _ lt, eq]

private theorem load_board {src : Source} {host : HostState} {pos : Usize} {input : Input}
    {a : StepRows} {tm : Option ℕ} (pre : StepInputs src host pos input a tm) :
    Entries.split (core.borrow.Borrow.Blanket event.FlowId).borrow event.FlowId.Insts.CoreCmpOrd.cmp
      src.flow a.table.senders.entries = ok (some (a.before, a.gen.flow, a.board, a.after)) := by
  rw [pre.flow, pre.entries]
  exact sender_slot pre.first

theorem start_spec {src : Source} {host host' : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} {step : Step} (pre : StepInputs src host pos .Start a tm)
    (run : scalar.sack.step src host pos .Start = ok (.Ok step, host')) :
    ∃ o kept, Written src host pos .Start a tm step host' o kept := by
  obtain ⟨g, out, fill, ready⟩ := start_prepared pre
  refine plan_ran pre ready (out := out) rfl ?_
  simp only [scalar.sack.step, load_generator pre, bind_ok, uncurry, pre.kind, pre.mode,
    image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
    fill, TcpProof.Admit.scheduled_eq, status3, scalar.tcp.store, lift] at run
  exact run

theorem expiry_spec {src : Source} {host host' : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} {step : Step} (pre : StepInputs src host pos .Expiry a tm)
    (run : scalar.sack.step src host pos .Expiry = ok (.Ok step, host')) :
    ∃ o kept, Written src host pos .Expiry a tm step host' o kept := by
  obtain ⟨seg, g, b, timeout, ready⟩ := expiry_prepared pre
  obtain ⟨out, push, val⟩ := Protocols.success
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new _) seg (by simp; scalar_tac))
  have one : segmentsOf out = [segmentOf seg] := by simp [segmentsOf, val]
  refine plan_ran pre ready one ?_
  simp only [scalar.sack.step, load_generator pre, bind_ok, uncurry, pre.kind, pre.mode,
    image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
    timeout, push, TcpProof.Admit.scheduled_eq, status4, scalar.tcp.store, lift] at run
  exact run

/-! ## Decoding and consuming feedback -/

private theorem remove_entries (id : event.PayloadId)
    (rows : List (event.PayloadId × image.SackReply)) :
    Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp id rows =
      ok ((rows.find? fun item => item.1 == id).map Prod.snd) ∧
    Entries.others ok event.PayloadId.Insts.CoreCmpOrd.cmp id rows =
      ok (rows.filter fun item => !(item.1 == id)) := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons item tail ih =>
    obtain ⟨k, v⟩ := item
    obtain ⟨find, filter⟩ := ih
    by_cases h : k = id
    · subst k
      simp only [Entries.find, Entries.others, bind_ok, filter, List.find?_cons, List.filter_cons]
      simp [event.PayloadId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
    · have ne : core.cmp.impls.OrdU64.cmp id k ≠ .eq := by
        simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
      simp only [Entries.find, Entries.others, bind_ok, filter, List.find?_cons, List.filter_cons,
        event.PayloadId.Insts.CoreCmpOrd.cmp]
      have diff : (k == id) = false := beq_eq_false_iff_ne.mpr h
      cases cmp : core.cmp.impls.OrdU64.cmp id k <;> simp [find, diff]

private theorem remove_reply (live : Replies) (id : event.PayloadId) :
    alloc.collections.btree.map.BTreeMap.remove
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
      event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd live id =
      ok (readOption live id, consume live id) := by
  obtain ⟨find, filter⟩ := remove_entries id live.entries
  unfold alloc.collections.btree.map.BTreeMap.remove Entries.remove
  change (do
    let (o, rows) ← (do
      let o ← Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp id live.entries
      let rows ← Entries.others ok event.PayloadId.Insts.CoreCmpOrd.cmp id live.entries
      ok (o, rows))
    ok (o, (⟨rows⟩ : Replies))) = _
  simp [find, filter, readOption, consume]

/-- The reply just consumed is absent, and every other lookup is unchanged. -/
theorem consume_lookup (live : Replies) (id other : event.PayloadId) :
    readOption (consume live id) other =
      if other = id then none else readOption live other := by
  simp only [readOption, consume, List.find?_filter]
  by_cases same : other = id
  · subst other
    simp
  · have test : (fun x : event.PayloadId × image.SackReply =>
        decide ((!(x.1 == id)) = true ∧ (x.1 == other) = true)) =
        (fun x => x.1 == other) := by
      funext item
      by_cases hit : item.1 = other
      · rw [hit, beq_eq_false_iff_ne.mpr same, beq_self_eq_true]
        rfl
      · simp [beq_eq_false_iff_ne.mpr hit]
    rw [test, ite_eq_right same]

private theorem feedback_count {node : event.NodeId} {gen mid : Generator}
    (run : scalar.apply_generator_feedback gen node = ok (.Ok (), mid)) :
    mid = { gen with feedback.arrivals := mid.feedback.arrivals } ∧
    mid.feedback.arrivals.val = gen.feedback.arrivals.val + 1 := by
  cases added : U64.checked_add gen.feedback.arrivals 1#u64 with
  | none =>
    simp [scalar.apply_generator_feedback, added, core.option.Option.ok_or, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some n =>
    simp only [scalar.apply_generator_feedback, added, core.option.Option.ok_or, lift,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq, Prod.mk.injEq,
      true_and] at run
    subst mid
    exact ⟨rfl, checked_sum added⟩

private def keeping : sack.TimerAction → Bool
  | .Stop | .Restart => false
  | .Keep => true

private def keepFlag (action : sack.TimerAction) : Result Bool :=
  match action with
  | .Stop => ok false
  | .Restart => ok false
  | .Keep => ok true

private theorem keep_test (action : sack.TimerAction) : keepFlag action = ok (keeping action) := by
  cases action <;> rfl

private def splitTimer (src : Source) (g : Tcp) (keep : Bool) :
    Result (Tcp × Option scalar.SupersededTimer) := do
  if keep then ok (g, none) else
    let (old, kept) := core.option.Option.take g.active_timer
    let cancel ← match old with
      | none => ok none
      | some t => ok (some (⟨src.node, t.attempt, t.deadline_ns⟩ : scalar.SupersededTimer))
    ok ({ g with active_timer := kept }, cancel)

private theorem take_timer (src : Source) (g : Tcp) (action : sack.TimerAction) :
    splitTimer src g (keeping action) =
      ok ({ g with active_timer := retained g.active_timer action },
        cancelled src g.active_timer action) := by
  cases action with
  | Keep => rfl
  | Stop | Restart =>
    unfold splitTimer
    cases g.active_timer <;> simp [keeping, core.option.Option.take, retained, cancelled]

private theorem completed_header (before total now : U64) (header : TcpAckHeader) :
    (if before < total then
      if now = total then ok (some header) else ok none
    else ok none) =
      ok (if before < total then if now = total then some header else none else none) := by
  split_ifs <;> rfl

private def feedbackPlan (src : Source) (host : HostState) (pos : Usize) (a : StepRows)
    (h : TcpAckHeader) (ack : sack.SackAck) (live : Replies) :
    Result (core.result.Result Step scalar.ExecutionError × HostState) := do
  let (r, mid) ← scalar.apply_generator_feedback a.gen src.node
  let applied ← core.result.Result.Insts.CoreOpsTry.branch r
  match applied with
  | .Continue _ =>
    let (action, g, b, out) ← sack.on_ack a.tcp a.board ack src.now (alloc.vec.Vec.new _)
    let keep ← keepFlag action
    let (next, cancel) ← splitTimer src g keep
    sendPlan src host pos a ⟨mid, next, b, segmentsOf out, live⟩ out cancel
      (completion a.tcp next h)
  | .Break err =>
    let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step
      (core.convert.FromSame scalar.ExecutionError) err
    ok (fail, writeRows host pos a ⟨mid, a.tcp, a.board, [], live⟩ host.next_payload_seq
      host.sourced_packets)

private theorem feedback_ran {src : Source} {host host' : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} {step : Step} {p : Packet}
    {header : TcpAckHeader} {ack : sack.SackAck} {live : Replies}
    (pre : StepInputs src host pos (.Feedback p) a tm)
    (read : Decoded p a.table.live live header ack)
    (run : feedbackPlan src host pos a header ack live = ok (.Ok step, host')) :
    ∃ o kept, Written src host pos (.Feedback p) a tm step host' o kept := by
  unfold feedbackPlan at run
  obtain ⟨⟨result, mid⟩, add, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    cases u
    obtain ⟨updated, count⟩ := feedback_count add
    obtain ⟨action, g, b, out, call, ready⟩ := feedback_prepared pre read updated count
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, call, keep_test,
      take_timer] at run
    exact plan_ran pre ready (out := out) rfl run

private theorem plain_blocks : sack.SackBlocks.Insts.CoreDefaultDefault.default = ok emptyBlocks := by
  simp only [sack.SackBlocks.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    sack.Range.Insts.CoreDefaultDefault.default, bind_tc_ok]
  rw [bind_ok]
  rfl

private theorem count_cast (n : U8) : (UScalar.cast .Usize n).val = n.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

private theorem try_present (row : image.SackReply) :
    core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok row : core.result.Result image.SackReply scalar.ExecutionError) =
      ok (.Continue row) := rfl

theorem feedback_spec {src : Source} {host host' : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} {p : Packet} {step : Step}
    (pre : StepInputs src host pos (.Feedback p) a tm)
    (run : scalar.sack.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ o kept, Written src host pos (.Feedback p) a tm step host' o kept := by
  have casesOf : (∃ h, p.kind = .TcpAck h) ∨ ∃ h, p.kind = .TcpSackAck h := pre.branch.2
  rcases casesOf with ⟨h, kind⟩ | ⟨h, kind⟩
  · let ack : sack.SackAck := ⟨h.acknowledgment, h.echoed_sent_time_ns, p.ecn_marked, emptyBlocks⟩
    have read : Decoded p a.table.live a.table.live h ack := .inl ⟨kind, rfl, rfl⟩
    refine feedback_ran pre read ?_
    simp only [scalar.sack.step, load_generator pre, bind_ok, uncurry, pre.kind, pre.mode,
      image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
      kind, plain_blocks, completed_header,
      TcpProof.Admit.scheduled_eq, status3, scalar.tcp.store, lift] at run
    exact run
  · cases found : readOption a.table.live p.id with
    | none =>
      simp [scalar.sack.step, load_generator pre, pre.kind, pre.mode,
        image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
        kind, remove_reply, found, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some row =>
      let header : TcpAckHeader := ⟨h.acknowledgment, row.acknowledged_bytes, h.echoed_sent_time_ns⟩
      let ack : sack.SackAck := ⟨h.acknowledgment, h.echoed_sent_time_ns, p.ecn_marked,
        ⟨UScalar.cast .Usize h.block_count, row.ranges⟩⟩
      have read : Decoded p a.table.live (consume a.table.live p.id) header ack :=
        .inr ⟨h, row, kind, found, rfl, rfl, rfl, rfl, rfl, count_cast _, rfl⟩
      refine feedback_ran pre read ?_
      simp only [scalar.sack.step, load_generator pre, bind_ok, uncurry, pre.kind, pre.mode,
        image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
        kind, remove_reply, found, core.option.Option.ok_or, try_present, lift, completed_header,
        TcpProof.Admit.scheduled_eq, status3, scalar.tcp.store] at run
      exact run

/-- Every successful SACK endpoint step refines its protocol rule and
returns the corresponding host rows and unscheduled plan. -/
theorem step_spec {src : Source} {host host' : HostState} {pos : Usize} {input : Input}
    {a : StepRows} {tm : Option ℕ} {step : Step} (pre : StepInputs src host pos input a tm)
    (run : scalar.sack.step src host pos input = ok (.Ok step, host')) :
    ∃ o kept, Written src host pos input a tm step host' o kept := by
  cases input with
  | Start => exact start_spec pre run
  | Expiry => exact expiry_spec pre run
  | Feedback _ => exact feedback_spec pre run

/-- After release the TCP row itself carries the protocol clock. -/
theorem Written.released_rule {src : Source} {host host' : HostState} {pos : Usize}
    {input : Input} {a : StepRows} {tm : Option ℕ} {step : Step}
    {o : Output} {kept : Option TcpTimerState}
    (w : Written src host pos input a tm step host' o kept) (free : reserved a.gen = false) :
    Rule src a tm input o kept step (deadline o.tcp) := by
  rw [w.released free]
  exact w.rule

/-- For an initialized sender the entire start result is `Sender.begin`.
If a send is still reserved, `scheduled` describes the clock left in RAM. -/
theorem Written.begin {src : Source} {host host' : HostState} {pos : Usize}
    {a : StepRows} {tm : Option ℕ} {step : Step} {o : Output} {kept : Option TcpTimerState}
    (w : Written src host pos .Start a tm step host' o kept)
    (initial : senderOf a.tcp a.board tm =
      SackProof.fresh a.tcp.total_bytes.val (SackProof.controlOf a.tcp.control)) :
    let result := SackSpec.Sender.begin a.tcp.total_bytes.val
      (SackProof.controlOf a.tcp.control) src.now.val
    result = (senderOf o.tcp o.board (requested src o.tcp kept), o.ss) ∧
    (reserved a.gen = false → result = (senderOf o.tcp o.board (deadline o.tcp), o.ss)) := by
  have start : startResult (senderOf a.tcp a.board tm) src.now.val =
      (senderOf o.tcp o.board (requested src o.tcp kept), o.ss) := w.rule.1
  rw [initial] at start
  refine ⟨start, fun free => ?_⟩
  rw [w.released free]
  exact start

/-- The protocol uses the received edge, echo and CE bit. Completion
also uses the triggering length, recovered from the live row for SACK. -/
theorem Decoded.projection {p : Packet} {live live' : Replies} {h : TcpAckHeader}
    {ack : sack.SackAck} (read : Decoded p live live' h ack) :
    (ackOf ack).edge = h.acknowledgment.val ∧
    (ackOf ack).echo = h.echoed_sent_time_ns.val ∧
    (ackOf ack).ece = p.ecn_marked ∧
    ((p.kind = .TcpAck h ∧ (ackOf ack).blocks = [] ∧ live' = live) ∨
      ∃ header row, p.kind = .TcpSackAck header ∧ readOption live p.id = some row ∧
        h.acknowledged_bytes = row.acknowledged_bytes ∧
        (ackOf ack).blocks = (row.ranges.val.take header.block_count.val).map SackProof.pair ∧
        live' = consume live p.id) := by
  rcases read with ⟨kind, rfl, rfl⟩ |
    ⟨header, row, kind, found, rfl, rfl, edge, echo, ece, count, ranges⟩
  · exact ⟨rfl, rfl, rfl, .inl ⟨kind, rfl, rfl⟩⟩
  · refine ⟨congrArg UScalar.val edge, congrArg UScalar.val echo, ece,
      .inr ⟨header, row, kind, found, rfl, ?_, rfl⟩⟩
    simp only [ackOf, SackProof.blocksOf, count, ranges]

end DispatchProof.OnSpec.Sack
