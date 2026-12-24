import LeanGuard.Days.Turn

namespace LeanGuard.Days.Roce

/-!
Go-back-N reliability for a RoCE queue pair.

The sender paces at a fixed rate or uses the Mellanox-form DCQCN controller in
`LeanGuard.Days.Dcqcn`. The receiver sends no CNP. Each ACK or NACK echoes the CE mark of
the packet that triggered it. `LeanGuard.Days.Turn` says when the sender waits at the network card
of its host. The card then chooses it, and it builds one frame (`onFrame`).

A PSN is the byte offset of a packet's first byte. Packet `psn` is `min(mtu, total - psn)` bytes,
and every PSN the sender can name is a packet boundary.

Arithmetic uses natural numbers with explicit `u64` and `u128` bounds where the executor
uses fixed-width integers.
-/

def maxU64 : Nat := 2 ^ 64 - 1

def maxU128 : Nat := 2 ^ 128 - 1

/-! ## Receiver -/

structure ReceiverConfig where
  totalBytes : Nat
  ackEveryPackets : Nat
  nackIntervalNs : Nat
  duplicateAck : Bool
  ackSizeBytes : Nat
  deriving DecidableEq, Repr

/-- The rate-limit mark of the last NACK sent: its frontier and its time. -/
structure NackMark where
  expectedPsn : Nat
  timeNs : Nat
  deriving DecidableEq, Repr

structure ReceiverState where
  expectedPsn : Nat
  packetsSinceAck : Nat
  lastNack : Option NackMark
  deriving DecidableEq, Repr

/-- What the receiver answers one data arrival with (`RoceReceiverAction`). -/
inductive Action
  | ack
  | duplicateAck
  | nack
  | nackSuppressed
  | none
  deriving DecidableEq, Repr

def Action.sendsFeedback : Action → Bool
  | .ack | .duplicateAck | .nack => true
  | .nackSuppressed | .none => false

/-- One data arrival at the receiver. -/
structure DataArrival where
  psn : Nat
  bytes : Nat
  ce : Bool
  deriving DecidableEq, Repr

structure ReceiverResult where
  state : ReceiverState
  action : Action
  /-- The frontier an ACK or NACK carries, when one is sent. -/
  feedbackAcknowledgment : Option Nat
  /-- An ACK or NACK echoes the arriving packet's CE mark. -/
  feedbackCeEcho : Option Bool
  deriving DecidableEq, Repr

def validReceiverConfig (config : ReceiverConfig) : Bool :=
  config.totalBytes > 0 &&
    config.totalBytes ≤ maxU64 &&
    config.ackEveryPackets ≥ 1 &&
    config.ackEveryPackets ≤ maxU64 &&
    config.nackIntervalNs ≤ maxU64 &&
    config.ackSizeBytes ≥ 1 &&
    config.ackSizeBytes ≤ maxU64

/-- Bound the receive frontier and ACK counter. A recorded NACK cannot lead the frontier. -/
def validReceiverState (config : ReceiverConfig) (state : ReceiverState) : Bool :=
  state.expectedPsn ≤ config.totalBytes &&
    state.packetsSinceAck < config.ackEveryPackets &&
    state.lastNack.all (fun mark => mark.expectedPsn ≤ state.expectedPsn && mark.timeNs ≤ maxU64)

def initialReceiver : ReceiverState :=
  { expectedPsn := 0, packetsSinceAck := 0, lastNack := none }

/--
Suppress a repeated NACK for the same frontier until `nackIntervalNs` has elapsed.
A deadline beyond `maxU64` cannot be reached by a valid timestamp.
-/
def nackAdmitted (config : ReceiverConfig) (state : ReceiverState) (timeNs : Nat) : Bool :=
  match state.lastNack with
  | none => true
  | some mark =>
      mark.expectedPsn != state.expectedPsn || mark.timeNs + config.nackIntervalNs ≤ timeNs

/--
Handle a data packet according to its PSN relative to the receive frontier.

* In order, advance the frontier. Send an ACK every `ackEveryPackets` packets and at the last byte.
* Below the frontier, ACK the current frontier if `duplicateAck` is set. Otherwise drop silently.
* Above the frontier, drop the packet and NACK the frontier unless the rate limit suppresses it.

Sending feedback resets the ACK counter and echoes the packet's CE mark. A suppressed NACK
or a silently dropped duplicate leaves the receiver state unchanged.
-/
def onData (config : ReceiverConfig) (state : ReceiverState) (timeNs : Nat)
    (packet : DataArrival) : ReceiverResult :=
  let (reliable, action) :=
    if packet.psn = state.expectedPsn then
      let expected := state.expectedPsn + packet.bytes
      let count := state.packetsSinceAck + 1
      let next := { state with expectedPsn := expected, packetsSinceAck := count }
      if count ≥ config.ackEveryPackets || expected = config.totalBytes then
        (next, Action.ack)
      else
        (next, Action.none)
    else if packet.psn < state.expectedPsn then
      if config.duplicateAck then (state, Action.duplicateAck) else (state, Action.none)
    else if nackAdmitted config state timeNs then
      ({ state with
          lastNack := some { expectedPsn := state.expectedPsn, timeNs := timeNs } },
        Action.nack)
    else
      (state, Action.nackSuppressed)
  let final :=
    if action.sendsFeedback then { reliable with packetsSinceAck := 0 } else reliable
  { state := final
    action := action
    feedbackAcknowledgment := if action.sendsFeedback then some final.expectedPsn else none
    feedbackCeEcho := if action.sendsFeedback then some packet.ce else none }

/-! ## Sender -/

/-- A queue pair uses DCQCN or paces at a fixed rate. -/
inductive CongestionControl
  /-- The Mellanox-form DCQCN controller, joined from the DCQCN log. -/
  | dcqcn
  /-- A fixed-rate pair has no DCQCN log entry and ignores ECN echoes. -/
  | none
  deriving DecidableEq, Repr

structure SenderConfig where
  mtuBytes : Nat
  totalBytes : Nat
  /-- A zero retransmission timeout disables the timer. -/
  rtoNs : Nat
  /-- The send window in bytes. Zero disables the window limit. -/
  windowBytes : Nat
  /-- The window scales with the controller's rate (SimAI `m_var_win`). -/
  variableWindow : Bool
  /-- The controller's maximum rate, which scales a variable window. -/
  maximumRateBps : Nat
  /-- The pair uses its initial rate until the first DCQCN controller record. -/
  initialRateBps : Nat
  /-- Select DCQCN or fixed-rate pacing. -/
  congestionControl : CongestionControl
  deriving DecidableEq, Repr

/-- The state of a sender between two of its steps, without its rate controller. -/
structure SenderState where
  /-- The first byte of the next packet. -/
  nextPsn : Nat
  /-- The first byte that is not acknowledged. -/
  sndUna : Nat
  /-- The high-water mark: first transmissions only. -/
  bytesEmitted : Nat
  packetsEmitted : Nat
  /-- When the retransmission timeout is due. It is armed iff the timeout is on and data is outstanding. -/
  rtoDeadlineNs : Option Nat
  /-- The time of the last frame, or the start of the flow if it has sent none. -/
  lastFrameNs : Nat
  /-- Its tick, its place at the card, or neither. -/
  pacer : Turn.Pacer
  deriving DecidableEq, Repr

/-- The data packet that leaves with a frame. -/
structure Emission where
  psn : Nat
  bytes : Nat
  retransmission : Bool
  deriving DecidableEq, Repr

/-- Packet `psn` contains `min(mtu, total - psn)` bytes. -/
def packetSize (config : SenderConfig) (psn : Nat) : Nat :=
  min config.mtuBytes (config.totalBytes - psn)

/-- A sender PSN is a multiple of the MTU or the total byte count. -/
def boundary (config : SenderConfig) (psn : Nat) : Bool :=
  psn % config.mtuBytes = 0 || psn = config.totalBytes

def validSenderConfig (config : SenderConfig) : Bool :=
  config.mtuBytes > 0 &&
    config.mtuBytes < 2 ^ 32 && -- The ACK/NACK echoes the packet size in a u32.
    config.totalBytes > 0 &&
    config.totalBytes ≤ maxU64 &&
    config.rtoNs ≤ maxU64 &&
    config.windowBytes ≤ maxU64 &&
    config.initialRateBps > 0 &&
    config.maximumRateBps ≤ maxU64 &&
    (!config.variableWindow || (config.windowBytes > 0 && config.maximumRateBps > 0)) &&
    -- A fixed-rate pair has no variable window.
    (config.congestionControl = .dcqcn ||
      (config.initialRateBps = config.maximumRateBps && !config.variableWindow))

/-- Check packet boundaries, emission counts and timers. -/
def validSenderState (config : SenderConfig) (state : SenderState) : Bool :=
  state.sndUna ≤ state.nextPsn &&
    state.nextPsn ≤ state.bytesEmitted &&
    state.bytesEmitted ≤ config.totalBytes &&
    boundary config state.sndUna &&
    boundary config state.nextPsn &&
    boundary config state.bytesEmitted &&
    state.packetsEmitted = (state.bytesEmitted + config.mtuBytes - 1) / config.mtuBytes &&
    state.rtoDeadlineNs.isSome = (config.rtoNs != 0 && state.sndUna < state.bytesEmitted) &&
    state.rtoDeadlineNs.all (· ≤ maxU64) &&
    state.lastFrameNs ≤ maxU64

/--
SimAI's `GetWin` returns `windowBytes` for a fixed window. A variable window uses
`max(1, floor(windowBytes × rateBps / maximumRateBps))`. A zero setting disables the limit.
-/
def window (config : SenderConfig) (rateBps : Nat) : Option Nat :=
  if config.windowBytes = 0 then none
  else if config.variableWindow then
    some (max 1 (config.windowBytes * rateBps / config.maximumRateBps))
  else some config.windowBytes

/-- The window binds (SimAI `IsWinBound`): `next_psn - snd_una ≥ w`. -/
def windowBound (config : SenderConfig) (rateBps : Nat) (state : SenderState) : Bool :=
  (window config rateBps).any (fun w => state.nextPsn - state.sndUna ≥ w)

/-! ### When it sends -/

/-- What the sender could do if it were its turn, at the rate `rateBps`. -/
def need (config : SenderConfig) (rateBps : Nat) (state : SenderState) : Turn.Need :=
  if config.totalBytes ≤ state.sndUna then .finished
  else if config.totalBytes ≤ state.nextPsn || windowBound config rateBps state then .rest
  else .send

/-- Its next turn: the time of its last frame plus the time of a full frame at the rate `rateBps`. -/
def turnNs (config : SenderConfig) (rateBps : Nat) (state : SenderState) : Nat :=
  Turn.turnNs (state.bytesEmitted != 0) state.lastFrameNs (Turn.frameNs config.mtuBytes rateBps)

/-- **What comes next**, after each step: a tick, a place at the card, or neither. `rateBps` is the rate after the step.
`byNs` is the present, or the end of the frame that has just left. -/
def settle (config : SenderConfig) (rateBps byNs stopNs : Nat) (state : SenderState) : SenderState :=
  let turn := turnNs config rateBps state
  { state with pacer := state.pacer.next (need config rateBps state) turn turn byNs stopNs }

/-- The status that Days shows (`GeneratorStatus`). -/
def status (config : SenderConfig) (rateBps : Nat) (state : SenderState) : Turn.Status :=
  state.pacer.status (need config rateBps state)

/-- The sender of a flow that starts at `startNs`: its first turn. -/
def initialSender (startNs : Nat) : SenderState :=
  { nextPsn := 0
    sndUna := 0
    bytesEmitted := 0
    packetsEmitted := 0
    rtoDeadlineNs := none
    lastFrameNs := startNs
    pacer := .armed startNs }

/-! ### Its steps -/

/-- The tick at `timeNs`: the turn has come, and the sender waits at the card. If the rate has fallen since the tick was set,
the turn is still to come and there is another tick. If the window has closed in the meantime, the sender rests. -/
def onTick (config : SenderConfig) (rateBps timeNs stopNs : Nat) (state : SenderState) : SenderState :=
  settle config rateBps timeNs stopNs { state with pacer := .resting }

/-- The next packet leaves at `timeNs`. The timeout starts if nothing else is on its way. -/
def send (config : SenderConfig) (timeNs : Nat) (state : SenderState) : SenderState × Emission :=
  let size := packetSize config state.nextPsn
  let next := state.nextPsn + size
  let retransmission := decide (state.nextPsn < state.bytesEmitted)
  ({ state with
      nextPsn := next
      bytesEmitted := if retransmission then state.bytesEmitted else next
      packetsEmitted := if retransmission then state.packetsEmitted else state.packetsEmitted + 1
      rtoDeadlineNs :=
        if config.rtoNs != 0 && !(state.sndUna < state.bytesEmitted) then some (timeNs + config.rtoNs)
        else state.rtoDeadlineNs
      lastFrameNs := timeNs
      pacer := .resting },
    { psn := state.nextPsn, bytes := size, retransmission := retransmission })

/-- **The card has chosen the sender** at `timeNs`. It sends its next packet, and `endNs` is when that has left the card. If
its next turn comes before then, it stays at the card. -/
def onFrame (config : SenderConfig) (rateBps timeNs endNs stopNs : Nat) (state : SenderState) :
    SenderState × Emission :=
  let (sent, emission) := send config timeNs state
  (settle config rateBps endNs stopNs sent, emission)

/-- Whether a reply acknowledges new bytes, or asks for the first missing one. An ACK at `sndUna` is stale. A NACK at the
same byte still asks for it. -/
def fresh (state : SenderState) (acknowledgment : Nat) (nack : Bool) : Bool :=
  state.sndUna < acknowledgment || (nack && acknowledgment = state.sndUna)

/-- A fresh reply moves `sndUna`. An ACK can pass `nextPsn` after a rewind and then moves it too. A NACK rewinds it. The
timeout starts anew while data is outstanding. -/
def advance (config : SenderConfig) (timeNs acknowledgment : Nat) (nack : Bool) (state : SenderState) :
    SenderState :=
  let una := max state.sndUna acknowledgment
  { state with
    sndUna := una
    nextPsn := if nack then una else max state.nextPsn una
    rtoDeadlineNs :=
      if config.rtoNs != 0 && una < state.bytesEmitted then some (timeNs + config.rtoNs) else none }

/-- An ACK or a NACK at `timeNs`. `rateBps` is the rate after its CE echo. Also a stale reply can let a resting sender go,
because the rate may have changed the window. -/
def onFeedback (config : SenderConfig) (rateBps timeNs acknowledgment stopNs : Nat) (nack : Bool)
    (state : SenderState) : SenderState :=
  settle config rateBps timeNs stopNs
    (if fresh state acknowledgment nack then advance config timeNs acknowledgment nack state else state)

/-- The retransmission timeout at `timeNs`: go back to the first byte that is not acknowledged, and start the timeout anew. -/
def onTimeout (config : SenderConfig) (rateBps timeNs stopNs : Nat) (state : SenderState) : SenderState :=
  settle config rateBps timeNs stopNs
    { state with
      nextPsn := state.sndUna
      rtoDeadlineNs := some (timeNs + config.rtoNs) }

end LeanGuard.Days.Roce
