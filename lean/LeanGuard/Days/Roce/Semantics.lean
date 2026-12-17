import Std

namespace LeanGuard.Days.Roce

/-!
Go-back-N reliability for a RoCE queue pair.

The sender paces at a fixed rate or uses the Mellanox-form DCQCN controller in
`LeanGuard.Days.Dcqcn`. The receiver sends no CNP. Each ACK or NACK echoes the CE mark of
the packet that triggered it. The sender records its pacing grid so a restart after a window
stall can move the grid to the feedback instant.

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

/-- The pacer as the sender CSV names it. -/
inductive Pacer
  | armed
  | parked
  | stopped
  deriving DecidableEq, Repr

/-- `GeneratorStatus`. -/
inductive Status
  | scheduled
  | blocked
  | finished
  | stopped
  deriving DecidableEq, Repr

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
  pacingIntervalNs : Nat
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

/--
The sender state exactly as one record views it (`RoceSenderView`).

* `rtoDeadlineNs` is present iff a timeout is armed: the timeout is on and data is outstanding.
* `nextTickNs` is present iff the pacer is not parked: the pending tick while armed, the
  beyond-stop tick while stopped. A parked pacer's last departure is never read again (a restart
  overwrites it), so the view is the complete state of the reliability layer.
* `gridAnchorNs` starts at the configured first tick. Feedback that restarts the pacer after
  its window floor moves the anchor to the feedback instant. The sender CSV records the anchor
  in `first_pacing_time_ns` before the transition and `after_grid_anchor_ns` after it.
-/
structure SenderState where
  nextPsn : Nat
  sndUna : Nat
  /-- The high-water mark: first transmissions only. -/
  bytesEmitted : Nat
  packetsEmitted : Nat
  creditQuanta : Nat
  rtoDeadlineNs : Option Nat
  pacer : Pacer
  nextTickNs : Option Nat
  status : Status
  gridAnchorNs : Nat
  deriving DecidableEq, Repr

/-- The data packet a pacing tick sends. -/
structure Emission where
  psn : Nat
  bytes : Nat
  retransmission : Bool
  deriving DecidableEq, Repr

def creditScale : Nat := 8 * 1_000_000_000

/-- Packet `psn` contains `min(mtu, total - psn)` bytes. -/
def packetSize (config : SenderConfig) (psn : Nat) : Nat :=
  min config.mtuBytes (config.totalBytes - psn)

/-- A packet costs `size * 8 * 10^9` credit quanta. The rate denominator is always one. -/
def packetCost (sizeBytes : Nat) : Nat :=
  sizeBytes * creditScale

/-- One tick credits `current_rate_bps * pacing_interval_ns` quanta. -/
def tickCredit (config : SenderConfig) (rateBps : Nat) : Nat :=
  rateBps * config.pacingIntervalNs

/-- A sender PSN is a multiple of the MTU or the total byte count. -/
def boundary (config : SenderConfig) (psn : Nat) : Bool :=
  psn % config.mtuBytes = 0 || psn = config.totalBytes

/-- Check that `timeNs` lies on the grid starting at `anchorNs`. -/
def onGrid (config : SenderConfig) (anchorNs timeNs : Nat) : Bool :=
  anchorNs ≤ timeNs && (timeNs - anchorNs) % config.pacingIntervalNs = 0

/-- Fixed-rate pacing uses `ceil(8 * MTU * 10^9 / rate)` nanoseconds per tick. -/
def noccPacingIntervalNs (mtuBytes rateBps : Nat) : Nat :=
  (mtuBytes * creditScale + rateBps - 1) / rateBps

/-- Fixed-rate pairs require at least 3 bit/s and the interval derived from that rate. -/
def validNoccInterval (config : SenderConfig) : Bool :=
  config.congestionControl = .dcqcn ||
    (config.initialRateBps ≥ 3 &&
      config.pacingIntervalNs = noccPacingIntervalNs config.mtuBytes config.initialRateBps)

def validSenderConfig (config : SenderConfig) : Bool :=
  config.mtuBytes > 0 &&
    config.mtuBytes < 2 ^ 32 && -- The ACK/NACK echoes the packet size in a u32.
    config.totalBytes > 0 &&
    config.totalBytes ≤ maxU64 &&
    config.pacingIntervalNs > 0 &&
    config.pacingIntervalNs ≤ maxU64 &&
    config.rtoNs ≤ maxU64 &&
    config.windowBytes ≤ maxU64 &&
    config.maximumRateBps ≤ maxU64 &&
    (!config.variableWindow || (config.windowBytes > 0 && config.maximumRateBps > 0)) &&
    -- A fixed-rate pair has no variable window.
    (config.congestionControl = .dcqcn ||
      (config.initialRateBps = config.maximumRateBps && !config.variableWindow))

/-- Check packet boundaries, emission counts, credit bounds, timers and pacer status. -/
def validSenderState (config : SenderConfig) (state : SenderState) : Bool :=
  state.sndUna ≤ state.nextPsn &&
    state.nextPsn ≤ state.bytesEmitted &&
    state.bytesEmitted ≤ config.totalBytes &&
    boundary config state.sndUna &&
    boundary config state.nextPsn &&
    boundary config state.bytesEmitted &&
    state.packetsEmitted = (state.bytesEmitted + config.mtuBytes - 1) / config.mtuBytes &&
    state.creditQuanta ≤ maxU128 &&
    state.rtoDeadlineNs.isSome = (config.rtoNs != 0 && state.sndUna < state.bytesEmitted) &&
    state.rtoDeadlineNs.all (· ≤ maxU64) &&
    state.gridAnchorNs ≤ maxU64 &&
    state.nextTickNs.isSome = (state.pacer != .parked) &&
    state.nextTickNs.all (fun tick => tick ≤ maxU64 && onGrid config state.gridAnchorNs tick) &&
    (state.pacer = .stopped) == (state.status = .stopped) &&
    (state.status = .finished) == (state.sndUna = config.totalBytes) &&
    (state.pacer != .parked || state.status = .blocked || state.status = .finished)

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

/--
The status an armed pacer's pending tick predicts (`roce::armed_status`): `scheduled` when the
window, if any, is open and one more tick of credit at the controller's current rate covers the
next packet, else `blocked`. The executor adds in `u128`; a sum beyond it predicts `blocked`. A
pending tick with nothing left to send is `blocked`.
-/
def armedStatus (config : SenderConfig) (rateBps : Nat) (state : SenderState) : Status :=
  if state.nextPsn ≥ config.totalBytes || windowBound config rateBps state then
    .blocked
  else
    let credit := state.creditQuanta + tickCredit config rateBps
    if credit ≤ maxU128 && packetCost (packetSize config state.nextPsn) ≤ credit then
      .scheduled
    else
      .blocked

/--
Recompute status at the transition's current rate, as in `roce::settled_status`.
Acknowledging all bytes takes precedence. Otherwise use the armed tick's prediction
or the supplied status for an unarmed pacer.
-/
def settle (config : SenderConfig) (rateBps : Nat) (state : SenderState)
    (parkedStatus : Status) : SenderState :=
  let status :=
    if state.sndUna ≥ config.totalBytes then .finished
    else if state.pacer = .armed then armedStatus config rateBps state
    else parkedStatus
  -- The CSV names a pacer that is not armed `stopped` exactly when its status is `stopped`;
  -- `finished` therefore turns a stopped pacer into a parked one, with no tick shown.
  let pacer :=
    if state.pacer = .armed then Pacer.armed
    else if status = .stopped then .stopped
    else .parked
  { state with
    status := status
    pacer := pacer
    nextTickNs := if pacer = .parked then none else state.nextTickNs }

/--
Find the minimum rate that makes the next armed tick `scheduled` while a packet remains.
The credit condition is `credit + rate × interval ≥ cost`. The log checker uses this threshold
only while the rate is unknown and credit is zero, so `rate × interval < 2^128` and the
credit sum cannot overflow.

With no outstanding bytes, even the minimum one-byte window is open. For positive outstanding
bytes and a variable window of size `W`, the window opens when
`floor(W × rate / maximum) ≥ outstanding + 1`. Take the larger of the credit threshold and
`ceil((outstanding + 1) × maximum / W)`. A binding fixed window blocks every rate. In that
case, or without an armed tick and a packet to send, `none` tells the checker to compare
status exactly.
-/
def statusThreshold (config : SenderConfig) (state : SenderState) : Option Nat :=
  if state.pacer = .armed && state.sndUna < config.totalBytes &&
      state.nextPsn < config.totalBytes then
    let cost := packetCost (packetSize config state.nextPsn)
    let credit :=
      if cost ≤ state.creditQuanta then 0
      else (cost - state.creditQuanta + config.pacingIntervalNs - 1) / config.pacingIntervalNs
    let outstanding := state.nextPsn - state.sndUna
    if config.windowBytes = 0 || outstanding = 0 then some credit
    else if config.variableWindow then
      some (max credit
        (((outstanding + 1) * config.maximumRateBps + config.windowBytes - 1) / config.windowBytes))
    else if outstanding ≥ config.windowBytes then none
    else some credit
  else
    none

/-- The configured first tick `firstPacingTimeNs` anchors the grid. Start with zero credit. -/
def initialSender (config : SenderConfig) (firstPacingTimeNs rateBps : Nat) : SenderState :=
  let state : SenderState :=
    { nextPsn := 0
      sndUna := 0
      bytesEmitted := 0
      packetsEmitted := 0
      creditQuanta := 0
      rtoDeadlineNs := none
      pacer := .armed
      nextTickNs := some firstPacingTimeNs
      status := .blocked
      gridAnchorNs := firstPacingTimeNs }
  { state with status := armedStatus config rateBps state }

/-- Return the first point on the grid anchored at `anchorNs` strictly after `timeNs`. -/
def restartTime (config : SenderConfig) (anchorNs timeNs : Nat) : Nat :=
  if timeNs < anchorNs then
    anchorNs
  else
    anchorNs + ((timeNs - anchorNs) / config.pacingIntervalNs + 1) * config.pacingIntervalNs

/--
The result of a sender transition. `stopQuery` is the one tick time the transition compared with
the scenario's stop time, if any; the transition took `withinStop` as that comparison's answer.
-/
structure SenderResult where
  state : SenderState
  emission : Option Emission
  stopQuery : Option Nat
  deriving DecidableEq, Repr

/--
Restart only an unarmed pacer with data left to send. Normally the next tick falls strictly
after `timeNs` on the existing grid. Feedback after a window stall's floor sets `ackClocked`
and restarts the grid at `timeNs` itself. At a shared instant the feedback arrival runs before
the pacing timer. A tick beyond the stop time remains visible with status `stopped`.
-/
def restart (config : SenderConfig) (timeNs : Nat) (withinStop : Bool) (ackClocked : Bool)
    (state : SenderState) : SenderState × Option Nat :=
  if state.pacer = .armed || state.nextPsn ≥ config.totalBytes ||
      state.sndUna ≥ config.totalBytes then
    (state, none)
  else
    let anchor := if ackClocked then timeNs else state.gridAnchorNs
    let tick := if ackClocked then timeNs else restartTime config anchor timeNs
    let state := { state with gridAnchorNs := anchor }
    if withinStop then
      ({ state with pacer := .armed, nextTickNs := some tick }, some tick)
    else
      ({ state with pacer := .stopped, nextTickNs := some tick, status := .stopped }, some tick)

/-- The timeout deadline as the view shows it: armed iff the timeout is on and data is outstanding. -/
def withDeadline (config : SenderConfig) (state : SenderState) (deadline : Option Nat) :
    SenderState :=
  { state with
    rtoDeadlineNs :=
      if config.rtoNs != 0 && state.sndUna < state.bytesEmitted then deadline else none }

/--
Process an armed tick after the pause and window checks. Add credit at `rateBps` when a packet
remains. Predict the next status at `rateAfterBytes`, which the log checker sets to the same
rate. `controllerDueNs` is the earliest pending rate change, or `maxU64` if none is armed.

If a send closes the window with data left and `tick = timeNs + pacingIntervalNs` within
the stop time, park immediately. The checker records `tick` as the earliest time feedback
can restart the pacer (the floor). Keep the tick armed instead if a variable window's
controller can change the rate by `tick` or the retransmission deadline equals `tick`.
-/
def onTick (config : SenderConfig) (rateBps rateAfterBytes timeNs controllerDueNs : Nat)
    (withinStop : Bool) (state : SenderState) : SenderResult :=
  let total := config.totalBytes
  let (sent, emission) :=
    if state.nextPsn < total then
      let credited := state.creditQuanta + tickCredit config rateBps
      let psn := state.nextPsn
      let size := packetSize config psn
      let cost := packetCost size
      if cost ≤ credited then
        let retransmission := psn < state.bytesEmitted
        let outstandingBefore := state.sndUna < state.bytesEmitted
        let next := psn + size
        let fresh : SenderState :=
          { state with
            creditQuanta := credited - cost
            nextPsn := next
            bytesEmitted := if retransmission then state.bytesEmitted else next
            packetsEmitted := if retransmission then state.packetsEmitted else state.packetsEmitted + 1 }
        let deadline :=
          if config.rtoNs != 0 && !outstandingBefore then some (timeNs + config.rtoNs)
          else state.rtoDeadlineNs
        (withDeadline config fresh deadline,
          some { psn := psn, bytes := size, retransmission := retransmission })
      else
        ({ state with creditQuanta := credited }, none)
    else
      (state, none)
  let (scheduled, query, parkedStatus) :=
    if sent.nextPsn < total then
      let tick := timeNs + config.pacingIntervalNs
      if withinStop then
        let closePark :=
          emission.isSome &&
            windowBound config rateAfterBytes sent &&
            !(config.variableWindow && controllerDueNs ≤ tick) &&
            sent.rtoDeadlineNs != some tick
        if closePark then
          ({ sent with pacer := Pacer.parked, nextTickNs := none }, some tick, Status.blocked)
        else
          ({ sent with pacer := Pacer.armed, nextTickNs := some tick }, some tick, Status.blocked)
      else
        ({ sent with pacer := Pacer.stopped, nextTickNs := some tick }, some tick, Status.stopped)
    else
      ({ sent with pacer := Pacer.parked, nextTickNs := none }, none, Status.blocked)
  { state := settle config rateAfterBytes scheduled parkedStatus
    emission := emission
    stopQuery := query }

/--
At a pacing tick the caller checks the host egress class for a PFC pause before testing
the window. A paused tick parks without sending or adding credit. If a send already parked
the pacer by closing the window, no further tick is pending to check for a pause.
-/
def onPausedTick (config : SenderConfig) (rateBps : Nat) (state : SenderState) : SenderResult :=
  { state := settle config rateBps { state with pacer := .parked, nextTickNs := none } .blocked
    emission := none
    stopQuery := none }

/--
When the caller finds the window closed, park without sending or adding credit. The tick time
becomes the restart floor. Feedback follows `onFeedback` and a timeout uses the existing grid.
A host PFC RESUME cannot restart a pacer parked by its window.
-/
def onWindowBlockedTick (config : SenderConfig) (rateBps : Nat) (state : SenderState) :
    SenderResult :=
  { state := settle config rateBps { state with pacer := .parked, nextTickNs := none } .blocked
    emission := none
    stopQuery := none }

/--
A PFC RESUME restarts a pause-parked pacer on the first grid point strictly after `timeNs`.
Beyond the stop time the pacer stays `stopped`. The caller checks the cause of the park and
requires a restart attempt (`stopQuery`).
-/
def onResume (config : SenderConfig) (rateBps timeNs : Nat) (withinStop : Bool)
    (state : SenderState) : SenderResult :=
  let (restarted, query) := restart config timeNs withinStop false state
  { state := settle config rateBps restarted restarted.status
    emission := none
    stopQuery := query }

/--
Process feedback at `timeNs` using the controller's next rate-change time `controllerDueNs`.

An ACK is stale at or below `sndUna`. A NACK is stale only below it. Stale feedback preserves
the send position and timeout but still settles status. An incomplete DCQCN pair parked by
a variable window can rearm at its floor if stale feedback echoes CE and both the arrival
and the next controller change fall at or before the floor.

For non-stale feedback, set `sndUna` to the acknowledgment. An ACK raises `nextPsn` if necessary.
A NACK rewinds it to `sndUna`, even when `sndUna` did not advance. Restart the configured
timeout while data remains outstanding and disarm it otherwise.

When that feedback finds an unarmed pacer with packets left, apply the following rules.
Record any proposed tick beyond the stop time with status `stopped`.

* At or before a window floor `f`, stay parked if the window still binds and no variable-window
  rate change is due by `f`. Otherwise use `f` and keep the existing anchor.
* After `f`, restart at `timeNs` and anchor the grid there.
* Without a window floor, use the first point on the existing grid strictly after `timeNs`.
-/
def onFeedback (config : SenderConfig) (rateBps timeNs acknowledgment controllerDueNs : Nat)
    (nack : Bool) (ceEcho : Option Bool) (withinStop : Bool) (windowParkFloor : Option Nat)
    (state : SenderState) : SenderResult :=
  let stale := if nack then acknowledgment < state.sndUna else acknowledgment ≤ state.sndUna
  let echoesToDcqcn := ceEcho = some true && config.congestionControl = .dcqcn
  if stale then
    match windowParkFloor with
    | some floor =>
        if echoesToDcqcn && state.sndUna < config.totalBytes && config.variableWindow &&
            timeNs ≤ floor && controllerDueNs ≤ floor then
          let restarted :=
            if withinStop then
              { state with pacer := .armed, nextTickNs := some floor }
            else
              { state with pacer := .stopped, nextTickNs := some floor, status := .stopped }
          { state := settle config rateBps restarted restarted.status
            emission := none
            stopQuery := some floor }
        else
          { state := settle config rateBps state state.status, emission := none, stopQuery := none }
    | none =>
        { state := settle config rateBps state state.status, emission := none, stopQuery := none }
  else
    let sndUna := max state.sndUna acknowledgment
    let nextPsn := if nack then sndUna else max state.nextPsn sndUna
    let advanced := { state with sndUna := sndUna, nextPsn := nextPsn }
    let timed := withDeadline config advanced (some (timeNs + config.rtoNs))
    let (restarted, query) :=
      if timed.pacer = .armed || timed.nextPsn ≥ config.totalBytes ||
          timed.sndUna ≥ config.totalBytes then
        (timed, none)
      else
        match windowParkFloor with
        | some floor =>
            if timeNs ≤ floor then
              let dueRearm := config.variableWindow && controllerDueNs ≤ floor
              if windowBound config rateBps timed && !dueRearm then
                (timed, none)
              else if withinStop then
                ({ timed with pacer := .armed, nextTickNs := some floor }, some floor)
              else
                ({ timed with pacer := .stopped, nextTickNs := some floor, status := .stopped },
                  some floor)
            else
              restart config timeNs withinStop true timed
        | none =>
            restart config timeNs withinStop false timed
    { state := settle config rateBps restarted restarted.status
      emission := none
      stopQuery := query }

/--
The caller checks that the timeout is due at `timeNs`. Rewind to `sndUna`, set the next
deadline one timeout interval later and restart an unarmed pacer on its existing grid.
-/
def onTimeout (config : SenderConfig) (rateBps timeNs : Nat) (withinStop : Bool)
    (state : SenderState) : SenderResult :=
  let rewound := withDeadline config { state with nextPsn := state.sndUna }
    (some (timeNs + config.rtoNs))
  let (restarted, query) := restart config timeNs withinStop false rewound
  { state := settle config rateBps restarted restarted.status
    emission := none
    stopQuery := query }

end LeanGuard.Days.Roce
