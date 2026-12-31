import Proof.Falcon.Holds
import Proof.Falcon.Receive

/-!
# Falcon on captured runs

`tests/falcon_witness.rs` writes one line for each event of a pair: the event, the state of the end after it, the timers that it sets and
takes back, and the packet that it makes. This file runs the specification on these lines. After each event it evaluates the premises and
the conclusions of the theorems of this group: `Stands`, `Replaces`, the due time of the tick, `Arrives`, `ReplyIs`, `DataIs`, `Waits`, the
time of the ACK timer and what the reply says. `spoils` changes one word of one line. Each change must be refused.

If two events of one end come in one instant, only the last line shows the state. The answers of the first ones are then `owed`.
-/

namespace FalconProof.Witness

open FalconSpec LeanGuard.Days
open LeanGuard.Days.Turn (Pacer)

abbrev Check := Except String
def ask (label : String) (b : Bool) : Check Unit := if b then pure () else throw label
def num (s : String) : Nat := s.toNat!
def opt (s : String) : Option Nat := if s = "-" then none else some (num s)

instance : Inhabited Config := ⟨⟨⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, 1, 1, none, .distance, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩⟩
instance : Inhabited Sender := ⟨Sender.init default 0 0 true⟩

structure Track where
  c : Config
  stop : Nat
  seed : Nat
  key : Option Nat
  spray : Bool
  gated : Bool
  /-- A stage that has not started. -/
  dormant : Bool := false
  m : Sender
  T : Nat := 0
  at_ : Nat := 0
  R : Receiver := Receiver.init
  TR : Nat := 0
  arrivals : Nat := 0
  handled : Option Nat := none
  armed : Bool := false
  timers : List Nat := []
  /-- The data packets that have left: number, packet, end of the frame. -/
  data : List (String × DataPacket × Nat) := []
  /-- The replies that the receiver has made: number, reply, time, and when it left. -/
  replies : List (String × Reply × Nat × Option Nat × String) := []
  /-- Replies of this instant that no line has shown yet. -/
  owed : List Reply := []
  deriving Inhabited

def pacerWords (status armed departure : Nat) (exhausted : Bool) : Pacer :=
  if armed = 1 then .armed departure
  else match status with
    | 0 => .waiting
    | 3 => if exhausted then .resting else .stopped departure
    | _ => .resting

def statusWord : Turn.Status → Nat
  | .scheduled => 0 | .blocked => 1 | .finished => 2 | .stopped => 3

/-- `Stands`: the words of the generator, the handle and the sender against the sender of the specification. -/
def stands (t : Track) (w : List String) : Check Unit := do
  if w.length ≠ 33 then throw "words"
  let a := w.toArray
  let status_ := a[0]!
  let armed_ := a[1]!
  let departure_ := a[2]!
  let packets_ := a[3]!
  let bytes_ := a[4]!
  let out_ := a[5]!
  let unack_ := a[6]!
  let came_ := a[7]!
  let timer_ := a[8]!
  let base_ := a[9]!
  let next_ := a[10]!
  let unacked_ := a[11]!
  let lost_ := a[12]!
  let repeated_ := a[13]!
  let departures_ := a[14]!
  let failed_ := a[15]!
  let probed_ := a[16]!
  let rackXmit_ := a[17]!
  let tlp_ := a[18]!
  let lastActivity_ := a[19]!
  let lastSend_ := a[20]!
  let hasSent_ := a[21]!
  let fcwnd_ := a[22]!
  let ncwnd_ := a[23]!
  let fabric_ := a[24]!
  let nic_ := a[25]!
  let dir_ := a[26]!
  let gap_ := a[27]!
  let hasSample_ := a[28]!
  let srtt_ := a[29]!
  let sdelay_ := a[30]!
  let rto_ := a[31]!
  let probe_ := a[32]!
  let m := t.m
  let need_ := need t.c m
  let p := pacerWords (num status_) (num armed_) (num departure_) (need_ = .exhausted)
  ask "Stands.pacer" (p = m.pacer)
  ask "Stands.kept.status" (num status_ = statusWord (p.status need_))
  ask "Stands.kept.fits" (t.dormant || match p with | .armed _ => true | .waiting => need_ = .send | .resting => need_ ≠ .send | .stopped _ => need_ = .send ∨ need_ = .rest)
  ask "Stands.packets" (num packets_ = m.next)
  ask "Stands.bytes" (num bytes_ = bytesBelow t.c m.next)
  ask "Stands.outstanding" (num out_ = bytesBelow t.c m.next - bytesBelow t.c m.base)
  ask "Stands.unacknowledged" (out_ = unack_)
  ask "Stands.timer" (opt timer_ = pendingNs t.c t.stop t.T m)
  ask "arrivals" (num came_ = t.arrivals)
  ask "Sends.window" (num base_ = m.base && num next_ = m.next && num unacked_ = dorc m.packets && num repeated_ = dorrc m.packets &&
    num lost_ = m.packets.countP fun x => match x.place with | .waiting _ => true | _ => false)
  ask "Sends.probe" ((probe_ = "1") = (m.packets.any fun x => x.place = .waiting true))
  ask "Sends.counts" (num departures_ = m.departures && (failed_ = "1") = m.failed && (probed_ = "1") = m.probed)
  ask "Sends.times" (num rackXmit_ = m.rackXmitNs && num tlp_ = min m.tlpPtoNs never && num lastActivity_ = m.lastActivityNs &&
    num lastSend_ = m.lastSendNs && (hasSent_ = "1") = decide (m.departures ≠ 0))
  let k := m.control
  ask "Controls" (num fcwnd_ = k.fcwndQ16 && num ncwnd_ = k.ncwndQ16 && num fabric_ = k.fabricMarkerNs && num nic_ = k.nicMarkerNs &&
    SwiftProof.nicDirOf (if dir_ = "0" then 0#u8 else 1#u8) = k.ncwndDirection && num gap_ = k.gapNs && (hasSample_ = "1") = k.hasSample &&
    num srtt_ = k.smoothedRttNs && num sdelay_ = k.smoothedDelayNs && num rto_ = k.rtoNs)
  ask "Left" (m.departures ≤ t.at_)
  ask "few" (m.departures < 2 ^ 64 - 1)

/-- `Waits`: the words of the receiver against the receiver of the specification. -/
def waits (t : Track) (w : List String) : Check Unit := do
  let base :: w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: t1 :: t2 :: label :: own :: due :: armed :: used :: packetsEma :: bytesEma ::
    last :: held :: [] := w | throw "words"
  let R := t.R
  let bits := [w0, w1, w2, w3, w4, w5, w6, w7].map num
  ask "RecvIs.base" (num base = R.base && R.base ≤ t.c.packets)
  ask "RecvIs.arrived" ((List.range t.c.rxWindow).all fun n =>
    ((bits[(R.base + n) / 64 % 8]!).testBit ((R.base + n) % 64)) = R.bitmap.testBit n)
  -- `RingInv`: no bit outside the window. `inside`: no packet that the flow does not have. `hole`: the base has not arrived.
  ask "RecvIs.arrived.inv" ((List.range 512).all fun j => (j + 512 - R.base % 512) % 512 < t.c.rxWindow || !((bits[j / 64]!).testBit (j % 64)))
  ask "RecvIs.arrived.hole" (!R.bitmap.testBit 0)
  ask "RecvIs.inside" (R.bitmap < 2 ^ (t.c.packets - R.base))
  ask "RecvIs.count" (R.pool.held.length ≤ t.c.rxPackets && R.pool.held.length ≤ arrivedCount t.c R)
  ask "RecvIs.last" (num t1 = R.t1Ns && num t2 = R.t2Ns && num label = R.label && (own = "1") = R.own)
  ask "RecvIs.ackDue" (opt due = R.ackDueNs.map (min · never))
  ask "RecvIs.pool" (num used = R.pool.usedBytes && num packetsEma = R.pool.packetsEmaQ16 && num bytesEma = R.pool.bytesEmaQ16 &&
    num last = R.pool.lastFinishNs && num held = R.pool.held.length)
  ask "Waits.timer" (R.ackDueNs.all fun d => t.stop < d || armed = "1")
  ask "armed" ((armed = "1") = t.armed)
  ask "one timer" (t.timers.length = if t.armed then 1 else 0)
  ask "Got" (R.t2Ns ≤ t.TR && (R.t1Ns < R.t2Ns || R = Receiver.init))

/-- A step can also wake the card with the token of the event (`?`). That is no timer. -/
def timersOf : List String → List String
  | "?" :: _ :: rest => timersOf rest
  | k :: x :: rest => k :: x :: timersOf rest
  | l => l

/-- The times that a step of a sender sets and takes back, against `Replaces` and the pacer. -/
def asks (old new : Option Nat) (tick : Option Nat) (children cancels : List String) : Check Unit := do
  let (sup, set) := if new = old then (none, none) else (old, new)
  let wanted := (match tick with | some x => ["P", toString x] | none => []) ++ (match set with | some x => ["T", toString x] | none => [])
  ask "Replaces" (timersOf children = wanted && cancels = sup.toList.map toString)

def Track.common (t : Track) (now : Nat) : Check Unit := do
  ask "later" (t.T ≤ now)
  ask "order" (now ≤ t.stop)
  ask "early" (t.stop ≤ SwiftSpec.maxSwiftTimeNs)

/-- After a step of the sender. -/
def Track.stepped (t : Track) (m : Sender) (now : Nat) (old : Option Nat) (before : Pacer) (state children cancels : List String) : Check Track := do
  let t := { t with m, T := now }
  if state.isEmpty then return { t with handled := old }
  stands t state
  asks old (pendingNs t.c t.stop now m) (before.scheduled m.pacer) children cancels
  pure { t with handled := pendingNs t.c t.stop now m }

def replyWords (r : Reply) (kind ack meta_ size w0 w1 : String) (t1 : String) : Bool :=
  let detail := num ack / 2 ^ 32
  (match r.kind, kind with
    | .back, "0" => detail = 0
    | .eack bitmap own, "1" => bitmap = num w0 + 2 ^ 64 * num w1 && own = decide (detail ≠ 0)
    | .nack psn, "2" => detail = psn
    | _, _ => false) && r.base = num ack % 2 ^ 32 && r.t1Ns = num t1 && SwiftProof.ackMetaValidNat (num meta_) &&
    SwiftProof.ackMetaLevelNat (num meta_) = r.rxLevel && num size = r.wireBytes 62

/-- What the receiver answers. -/
def Track.answers (t : Track) (now : Nat) : List Reply → List String → Check Track
  | [], [] => pure t
  | r :: rest, id :: kind :: ack :: t1 :: meta_ :: size :: w0 :: w1 :: words => do
    ask "AnswerIs" (replyWords r kind ack meta_ size w0 w1 t1)
    ask "ReplyBuilt.waiting" (SwiftProof.ackMetaTimeNat (num meta_) = r.t2Ns && !SwiftProof.ackMetaDepartedNat (num meta_))
    ask "Made" (r.t1Ns < r.t2Ns && r.t2Ns ≤ now)
    { t with replies := (id, r, now, none, kind) :: t.replies }.answers now rest words
  | _, _ => throw "answers"

/-- After a step of the receiver. -/
def Track.heard (t : Track) (now : Nat) (r : Option Reply) (state last : List String) : Check Track := do
  let owed := t.owed ++ r.toList
  if state.isEmpty then return { t with owed }
  waits t state
  { t with owed := [] }.answers now owed last

/-- One event of the pair. -/
def Track.event (t : Track) (w state extra last : List String) : Check Track := do
  match w with
  | ["tick", _, now] =>
    let now := num now
    t.common now
    ask "Due" (t.m.pacer = .armed now)
    t.stepped (onTick t.c t.m t.stop now) now t.handled .resting state extra last
  | ["frame", _, now, id, end_, psn, bytes, t1, ar, er, label] =>
    let (now, end_) := (num now, num end_)
    t.common now
    ask "chosen" (t.m.pacer = .waiting)
    ask "free" (t.at_ ≤ now && now < end_)
    let pair : PlbSpec.Pair := ⟨0, 0, 0, 0, 0, 0⟩
    match onFrame t.c pair t.m t.stop now end_ with
    | .error _ => throw "refused frame"
    | .ok (m, d) =>
      -- `Pair.label` is `labelOf` with the seed and the key of the pair.
      let d := { d with label := match t.key with | some k => PlbSpec.labelOf t.seed k t.m.control.plb.moves | none => 0 }
      ask "FrameIs" (d.psn = num psn && d.bytes = num bytes && d.t1Ns = num t1 && d.ackRequest = (ar = "1") && d.eackRequest = (er = "1"))
      ask "label" (d.label = (opt label).getD 0 || t.key.isNone)
      ask "Sent" (d.psn < t.c.packets && d.bytes = t.c.bytesOf d.psn && d.t1Ns < end_)
      let t := { t with at_ := end_, data := (id, d, end_) :: t.data }
      t.stepped m now t.handled .resting state extra last
  | ["timeout", _, now] =>
    let now := num now
    t.common now
    ask "pending" (t.handled = some now)
    t.stepped (onTimer t.c t.m t.stop now) now none t.m.pacer state extra last
  | ["reply", _, now, id, kind, ack, t1, meta_] =>
    let now := num now
    t.common now
    let some (_, r, made, left, _) := t.replies.find? (·.1 = id) | throw "unknown reply"
    let some t3 := left | throw "a reply that has not left"
    ask "departs" (made ≤ t3)
    let detail := num ack / 2 ^ 32
    ask "ReplyIs" ((match r.kind, kind with | .back, "0" => true | .nack _, "2" => true | .eack _ own, "1" => own = decide (detail ≠ 0) | _, _ => false) &&
      r.base = num ack % 2 ^ 32 && r.t1Ns = num t1 && SwiftProof.ackMetaValidNat (num meta_) && SwiftProof.ackMetaDepartedNat (num meta_) &&
      SwiftProof.ackMetaTimeNat (num meta_) = t3 - r.t2Ns && SwiftProof.ackMetaLevelNat (num meta_) = r.rxLevel)
    ask "Arrives.trip" (r.t1Ns < now)
    ask "Arrives.arrived" (r.t1Ns ≤ r.t2Ns)
    ask "Arrives.waited" (r.t2Ns ≤ t3)
    ask "Arrives.returned" (t3 ≤ now)
    match onReply t.c t.m t.stop t3 now r with
    | .error _ => throw "refused reply"
    | .ok m => ({ t with arrivals := t.arrivals + 1 } : Track).stepped m now t.handled t.m.pacer state extra last
  | ["data", _, now, id, psn, bytes, t1, ar, er] =>
    let now := num now
    ask "later" (t.TR ≤ now); ask "order" (now ≤ t.stop); ask "early" (t.stop ≤ SwiftSpec.maxSwiftTimeNs)
    let some (_, d, end_) := t.data.find? (·.1 = id) | throw "unknown packet"
    ask "DataIs" (d.psn = num psn && d.bytes = num bytes && d.t1Ns = num t1 && d.ackRequest = (ar = "1") && d.eackRequest = (er = "1"))
    ask "arrives after its frame" (end_ ≤ now)
    match onData t.c (Receiver.before t.c now t.R) now d with
    | .error _ => throw "refused data"
    | .ok x =>
      let sets := !t.armed && x.receiver.ackDueNs.any (· ≤ t.stop)
      ask "ack timer" (state.isEmpty || extra = if sets then (x.receiver.ackDueNs.toList.map toString) else [])
      let t := { t with R := x.receiver, TR := now, armed := t.armed || sets, timers := (if sets then x.receiver.ackDueNs.toList else []) ++ t.timers }
      t.heard now x.reply state last
  | ["held", _, now] =>
    let now := num now
    ask "later" (t.TR ≤ now); ask "order" (now ≤ t.stop)
    ask "ackTimer" (t.armed && t.timers = [now])
    ask "ACK timer not late" (t.R.ackDueNs.all (now ≤ ·))
    let due := t.R.ackDueNs.any (· ≤ now)
    let (R, r) := if due then onAckTimer t.c (Receiver.before t.c now t.R) now else (t.R, none)
    let sets := R.ackDueNs.any (· ≤ t.stop)
    ask "ack timer" (extra = if sets then (R.ackDueNs.toList.map toString) else [])
    let t := { t with R, TR := if due then now else t.TR, armed := sets, timers := if sets then R.ackDueNs.toList else [] }
    t.heard now r state last
  | ["change", _, now] =>
    -- A later stage of a collective starts.
    let now := num now
    t.common now
    ask "Dormant" (t.dormant && t.m = Sender.init t.c 0 t.stop true)
    let t := { t with m := Sender.init t.c now t.stop false, T := now, dormant := false }
    stands t state
    pure t
  | ["sink", _, _] => waits t state; pure t
  | _ => throw s!"line {w}"

def start (w : List String) : Track :=
  let n := fun i => num (w[i]!)
  let plb := if w[34]! = "-" then none else some ⟨n 35, n 36, n 37⟩
  let c : Config := ⟨⟨n 3, n 4, n 5, n 6, n 7, n 8, n 9, n 10, n 11, n 12, n 13, n 14, n 15, n 16⟩, n 17, n 18, plb,
    if w[19]! = "1" then .rackTlp else .distance, n 20, n 21, n 22, n 23, n 24, n 25, n 26, n 27, n 28, n 29, n 30, n 31, n 32, n 33⟩
  { c, stop := n 39, seed := n 38, key := opt w[34]!, spray := w[40]! = "1", gated := w[41]! = "1", m := default }

/-- Wrong events: one word is changed. -/
def spoils (t : Track) (w state extra last : List String) : List (String × List String × List String × List String × List String) :=
  if state.isEmpty then [] else
  let set (l : List String) (i : Nat) (f : Nat → Nat) := l.set i (toString (f (num (l[i]!))))
  let state' (i : Nat) (f : Nat → Nat) := (w, set state i f, extra, last)
  let word (i : Nat) (f : Nat → Nat) := (set w i f, state, extra, last)
  match w.head! with
  | "tick" => [("tick: 1 ns late", word 2 (· + 1))]
  | "frame" => [("frame: before the card is free", word 2 (fun _ => t.at_ - 1)), ("frame: another PSN", word 5 (· + 1)),
      ("frame: the bit AR is wrong", word 8 (1 - ·)), ("frame: the bit ER is wrong", word 9 (1 - ·)),
      ("sender: one packet too many sent", state' 3 (· + 1)), ("sender: a byte too many outstanding", state' 5 (· + 1))] ++
      (if t.key.isSome then [("frame: the label of another path", word 10 (· + 1))] else []) ++
      (if state[8]! ≠ "-" then [("sender: the timeout 1 ns late", state' 8 (· + 1))] else [])
  | "reply" => [("reply: T1 is the time of arrival", word 6 (fun _ => num (w[2]!))), ("reply: T3 - T2 is one more", word 7 (· + 1)),
      ("reply: another base", word 5 (· + 1)), ("reply: it has not left", word 7 (fun x => x - 2 ^ 61)), ("sender: the window is one more", state' 22 (· + 1)),
      ("sender: the gap is one more", state' 27 (· + 1)), ("sender: one acknowledged packet more", state' 11 (· - 1))]
  | "timeout" => [("timeout: 1 ns late", word 2 (· + 1)), ("timeout: a repetition is missing", state' 12 (· + 1))]
  | "data" => [("data: another PSN", word 4 (· + 1)), ("data: another T1", word 6 (· + 1)), ("data: before it can have arrived", word 2 (fun _ => 0)),
      ("receiver: the base is one more", state' 0 (· + 1)), ("receiver: the bitmap has another bit", state' (1 + t.R.base / 64 % 8) (Nat.xor (2 ^ (t.R.base % 64)))),
      ("receiver: OWN is wrong", state' 12 (1 - ·)), ("receiver: a byte too many in the buffer", state' 15 (· + 1))] ++
      (if extra ≠ [] then [("receiver: the timer of the ACK 1 ns late", (w, state, set extra 0 (· + 1), last)), ("receiver: no timer for the ACK", (w, state, [], last))] else []) ++
      (if last.length = 8 then [("answer: another base", (w, state, extra, set last 2 (· + 1))), ("answer: another size", (w, state, extra, set last 5 (· + 1))),
        ("answer: T2 is one more", (w, state, extra, set last 4 (· + 1))), ("answer: none", (w, state, extra, []))] ++
        (if last[1]! = "1" then [("answer: another bitmap", (w, state, extra, set last 6 (Nat.xor 1)))] else []) else [])
  | "held" => [("ACK timer: 1 ns late", word 2 (· + 1)), ("ACK timer: still set", state' 14 (1 - ·))]
  | _ => []

def bump (l : List (String × Nat × Nat × List String)) (what : String) (why : Option String) : List (String × Nat × Nat × List String) :=
  match l with
  | [] => [(what, why.isSome.toNat, 1, why.toList)]
  | (n, r, a, w) :: rest =>
    if n = what then (n, r + why.isSome.toNat, a + 1, match why with | some x => if x ∈ w then w else x :: w | none => w) :: rest
    else (n, r, a, w) :: bump rest what why

def count (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  match l with
  | [] => [(k, 1)]
  | (n, a) :: rest => if n = k then (n, a + 1) :: rest else (n, a) :: count rest k

/-- What happened, for the list of what the runs contain. -/
def Track.notes (t t' : Track) (w last : List String) : List String :=
  let lost (cause : Packet → Nat) := t'.m.packets.map cause |>.sum
  match w.head! with
  | "timeout" => (if lost (·.timeouts) > lost' (·.timeouts) then ["found lost by a timeout"] else []) ++
      (if t'.m.probed ∧ ¬t.m.probed then ["probe"] else []) ++ (if t'.m.failed ∧ ¬t.m.failed then ["the connection fails"] else []) ++
      (if lost (·.early) > lost' (·.early) ∧ ¬(t'.m.probed ∧ ¬t.m.probed) then ["found lost by RACK at its timer"] else [])
  | "reply" => (if lost (·.early) > lost' (·.early) then [if t.c.recovery = .distance then "found lost by distance" else "found lost by RACK at an ACK"] else []) ++
      (if t'.m.control.plb.moves > t.m.control.plb.moves then ["PLB moves the flow"] else []) ++
      (if need t.c t.m = .rest ∧ !(t'.m.pacer matches .resting) then ["a sender starts again after a reply"] else [])
  | "data" => (match last with | _ :: "0" :: _ => ["ACK at once"] | _ :: "1" :: _ => ["extended ACK"] | _ :: "2" :: _ => ["NACK, the buffer is full"] | _ => ["no answer, the ACK waits"])
  | "held" => (match last with | _ :: "0" :: _ => ["ACK by its timer"] | _ :: "1" :: _ => ["extended ACK by its timer"] | _ => ["timer of an ACK that had left"])
  | _ => []
where
  lost' (cause : Packet → Nat) := t.m.packets.map cause |>.sum

end FalconProof.Witness
