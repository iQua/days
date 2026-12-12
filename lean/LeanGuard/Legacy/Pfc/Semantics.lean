import Std

import LeanGuard.Shared.Check
import LeanGuard.Legacy.Wfq.LegacyClock
import LeanGuard.Shared.Key

namespace LeanGuard.Legacy.Pfc.Semantics

open LeanGuard.Shared

inductive Kind
  | pfcSent
  | pfcRecv
deriving DecidableEq, Repr

structure Event where
  timeNs : Nat
  eventId : Nat
  kind : Kind
  senderId : Nat
  receiverId : Nat
  priority : Nat
  pfcFrameId : Nat
  classEnable : Nat
  pauseQuanta : Nat
  queueOccupancyBytes : Option Nat
  xoffThresholdBytes : Option Nat
  xonThresholdBytes : Option Nat
  bufferCapacityBytes : Option Nat
  refreshIntervalNs : Option Nat
  drainIntervalNs : Option Nat
  srcLine : Nat
deriving Repr

def key (e : Event) : Nat × Nat :=
  (e.timeNs, e.eventId)

def oneHot (prio : Nat) : Nat :=
  Nat.shiftLeft 1 prio

structure PendingInfo where
  sentTimeNs : Nat
  sentEventId : Nat
  sentLine : Nat
  senderId : Nat
  receiverId : Nat
  priority : Nat
  classEnable : Nat
  pauseQuanta : Nat
deriving Repr

structure PortConfig where
  receiverId : Nat
  refreshIntervalNs : Option Nat
  drainIntervalNs : Option Nat
deriving DecidableEq, Repr

/-- Callbacks sharing a deadline may run on either side of a tied RESUME.
Only sends below XOFF must be callbacks. At other occupancies a packet
arrival can produce the same frame. -/
structure Refresh where
  loggedNs : Nat := 0
  required : Nat := 0
  possible : Nat := 0
  sends : Nat := 0
  belowXoff : Nat := 0
deriving Repr

abbrev Timers := Std.TreeMap Nat Refresh

structure PriorityState where
  xoff : Nat
  xon : Nat
  capacity : Nat
  quanta : Nat
  interval : Option Float
  quantumNs : Nat
  active : Bool := false
  -- RESUME clears the scheduling marker, but does not cancel callbacks
  -- already in the event queue. A quick reassertion can leave several due.
  timers : Timers := ∅
deriving Repr

/-- The PFC CSV logs frame time, not cx.time(). Independent evidence can
supply the launch clock and the exact f64 values lost in the CSV. -/
structure Launch where
  cxNs : Nat
  frameSeconds : Option Float
deriving Repr

structure Clock where
  quantumNs : Nat := 0
  refreshSeconds : Option Float := none
  launches : Std.HashMap Nat Launch := ∅
  -- Resolved once before replay. Retain these after the launch is consumed
  -- so a matching receive can still identify the same simulator instant.
  frameClocks : Std.HashMap Nat Nat := ∅
deriving Repr

structure Global where
  clock : Clock := {}
  pending : Std.HashMap (Nat × Nat) PendingInfo := ∅
  ports : Std.HashMap Nat PortConfig := ∅
  priorities : Std.HashMap (Nat × Nat) PriorityState := ∅
deriving Repr

/-- Rust Duration::from_secs_f64 rounds the binary value to the nearest
nanosecond, ties to even. Multiplying in f64 first could erase a half-tick
residue. For normal numbers the exponent bias plus fraction width is 1075. -/
private def durationNs (delay : Float) : Nat :=
  let bits := delay.toBits.toNat
  let exp := bits >>> 52
  if exp < 1023 - 31 then 0 else
    let mantissa := (bits % 2^52) + 2^52
    let n := (mantissa * 1_000_000_000) <<< (exp - 1075)
    let d := 1 <<< (1075 - exp)
    let whole := n / d
    let twiceRem := 2 * (n % d)
    if twiceRem > d || (twiceRem = d && whole % 2 = 1) then whole + 1 else whole

-- Half-nanosecond ties in Duration go to even, unlike the CSV writer.
#guard durationNs (1.0 / 1024.0) == 976562 && durationNs (3.0 / 1024.0) == 2929688

/-- refresh uses cx.time().duration_since(EPOCH).as_secs_f64(), then
quantize_time. The initial assertion takes its time from the frame. -/
private def callbackSeconds (quantumNs ns : Nat) : Float :=
  let t := Float.ofNat (ns / 1_000_000_000) + Float.ofNat (ns % 1_000_000_000) / 1.0e9
  LegacyClock.quantizeAfter quantumNs t 0.0

/-- schedule_refresh computes a relative delay from the frame timestamp,
but cx.schedule_event applies it to the simulator clock. Subsequent
callbacks start from their own clock, with no repeated frame offset. -/
private def scheduleRefresh (lineNo quantumNs : Nat) (interval : Float) (launch : Launch)
    (timers : Timers) (required possible : Nat) : Except String Timers := do
  let now := launch.frameSeconds.getD (callbackSeconds quantumNs launch.cxNs)
  let refreshAt := LegacyClock.quantizeAfter quantumNs now interval
  let delta := max 0.0 (refreshAt - now)
  require lineNo (delta < Float.ofNat UInt64.size) "refresh delay exceeds Rust Duration"
  let delay := durationNs delta
  require lineNo (delay > 0) "refresh_interval_ns must be positive"
  -- Nexosim rounds the integer event time up to its grid before refresh
  -- reads cx.time(). Keep that clock separate from its rounded CSV key.
  let cxNs := LegacyClock.quantize quantumNs (launch.cxNs + delay)
  let loggedNs := LegacyClock.toNs (callbackSeconds quantumNs cxNs)
  let due := timers.getD cxNs { loggedNs }
  pure (timers.insert cxNs { due with
    required := due.required + required, possible := due.possible + possible })

/-- Account for callbacks strictly before the observation on the simulator
clock. For an unpinned callback the CSV may round its integer deadline to a
different timestamp. A supplied launch always has its own clock. -/
def advanceTimers (lineNo : Nat) (s : PriorityState) (timeNs : Nat) (cxNs : Option Nat) :
    Except String (Nat × Timers) := do
  let now := cxNs.getD timeNs
  let mut timers := s.timers
  if let some interval := s.interval then
    -- Settle tied sends together. Only the last observed instant can add
    -- a successor here, so at most one extra deadline may need retiring.
    for _ in [:timers.size + 1] do
      let some (t, due) := timers.minEntry? | break
      if cxNs.isNone && due.loggedNs = timeNs then return (t, timers)
      if t ≥ now then break
      timers := timers.erase t
      if s.active then
        require lineNo (due.required ≤ due.sends) s!"missing PAUSE refresh at {t} ns"
      if due.sends > 0 then
        timers ← scheduleRefresh lineNo s.quantumNs interval ⟨t, none⟩ timers
          (max due.required due.belowXoff) (min due.possible due.sends)
  pure (now, timers)

private def stepSend (lineNo : Nat) (s : PriorityState) (e : Event) (occ : Nat)
    (launch : Option Launch) (cxNs : Option Nat) :
    Except String PriorityState := do
  let pause := e.pauseQuanta != 0
  if pause then
    require lineNo (e.pauseQuanta = s.quanta) "pause_quanta changed"
  else
    require lineNo s.active "resume sent while not paused"
    require lineNo (occ ≤ s.xon) s!"resume requires occupancy ≤ xon: occ={occ} xon={s.xon}"

  let (now, initial) ← advanceTimers lineNo s e.timeNs cxNs
  let mut timers := initial
  if launch.isSome then
    require lineNo (!s.active && pause && s.interval.isSome)
      "launch clock must identify a new timed PAUSE"
  if let some interval := s.interval then
    -- A callback while idle is silent. A fresh assertion always starts
    -- another timer, but a repeated threshold send never postpones one.
    if !s.active && pause then
      require lineNo (LegacyClock.quantize s.quantumNs now = now)
        "PAUSE launch clock is off the configured grid"
      let frame := (launch.bind (·.frameSeconds)).getD (callbackSeconds s.quantumNs e.timeNs)
      require lineNo (LegacyClock.toNs frame = e.timeNs &&
        (s.quantumNs = 0 || frame == LegacyClock.seconds e.timeNs))
        "launch frame time does not match logged PAUSE"
      timers ← scheduleRefresh lineNo s.quantumNs interval ⟨now, some frame⟩ timers 1 1

  let due := timers.getD now {}
  if !s.active || !pause then
    if pause then require lineNo (occ ≥ s.xoff) "pause assert requires occupancy ≥ xoff"
    if due.possible > 0 then
      timers := timers.insert now { due with required := 0 }
  else
    let below := due.belowXoff + (if occ < s.xoff then 1 else 0)
    require lineNo (below ≤ due.possible) "PAUSE below XOFF without a due refresh timer"
    if due.possible > 0 then
      timers := timers.insert now { due with sends := due.sends + 1, belowXoff := below }
  pure { s with active := pause, timers }

def step (lineNo : Nat) (g : Global) (e : Event) : Except String Global := do
  require lineNo (e.priority < 8) s!"invalid priority (expected 0..7): {e.priority}"
  require lineNo (e.pauseQuanta ≤ 65535) s!"pause_quanta out of range: {e.pauseQuanta}"
  require lineNo (e.classEnable = oneHot e.priority)
    s!"class_enable must be 1<<priority: got {e.classEnable}, expected {oneHot e.priority}"

  let pendingKey := (e.pfcFrameId, e.priority)

  match e.kind with
  | Kind.pfcSent => do
      let occ ← requireSome lineNo "queue_occupancy_bytes" e.queueOccupancyBytes
      let xoff ← requireSome lineNo "xoff_threshold_bytes" e.xoffThresholdBytes
      let xon ← requireSome lineNo "xon_threshold_bytes" e.xonThresholdBytes
      let cap ← requireSome lineNo "buffer_capacity_bytes" e.bufferCapacityBytes

      require lineNo (xon ≤ xoff) s!"threshold ordering violated: xon={xon} > xoff={xoff}"
      if cap > 0 then
        require lineNo (occ ≤ cap) s!"occupancy exceeds buffer capacity: occ={occ} cap={cap}"

      require lineNo ((g.pending.get? pendingKey).isNone)
        s!"duplicate pending PFC frame: (pfc_frame_id={e.pfcFrameId}, priority={e.priority})"

      let port : PortConfig := ⟨e.receiverId, e.refreshIntervalNs, e.drainIntervalNs⟩
      let ports ← match g.ports.get? e.senderId with
        | none => pure (g.ports.insert e.senderId port)
        | some prev => do
            require lineNo (prev = port) "PFC peer or timer intervals changed"
            pure g.ports
      let k := (e.senderId, e.priority)
      require lineNo (LegacyClock.quantize g.clock.quantumNs e.timeNs = e.timeNs)
        "PFC send is off the configured clock grid"
      if let some interval := g.clock.refreshSeconds then
        require lineNo (e.refreshIntervalNs = some (LegacyClock.toNs interval))
          "configured refresh interval does not match refresh_interval_ns"
      let s := g.priorities.getD k {
        xoff, xon, capacity := cap, quanta := e.pauseQuanta
        quantumNs := g.clock.quantumNs
        interval := g.clock.refreshSeconds <|> e.refreshIntervalNs.map (Float.ofNat · / 1.0e9) }
      require lineNo (s.xoff = xoff && s.xon = xon && s.capacity = cap)
        "PFC thresholds or capacity changed"
      let launch := g.clock.launches.get? e.pfcFrameId
      let cxNs := launch.map (·.cxNs) <|> g.clock.frameClocks.get? e.pfcFrameId
      let next ← stepSend lineNo s e occ launch cxNs
      let clock := if launch.isNone then g.clock else
        { g.clock with launches := g.clock.launches.erase e.pfcFrameId }

      pure
        { g with
          clock
          ports
          priorities := g.priorities.insert k next
          pending :=
            g.pending.insert pendingKey
              { sentTimeNs := e.timeNs
                sentEventId := e.eventId
                sentLine := e.srcLine
                senderId := e.senderId
                receiverId := e.receiverId
                priority := e.priority
                classEnable := e.classEnable
                pauseQuanta := e.pauseQuanta } }

  | Kind.pfcRecv => do
      let pinfo ←
        match g.pending.get? pendingKey with
        | none => throw s!"line {lineNo}: pfc_recv without prior pfc_sent"
        | some p => pure p

      require lineNo (keyLt (pinfo.sentTimeNs, pinfo.sentEventId) (e.timeNs, e.eventId))
        s!"pfc_recv precedes pfc_sent (sent at line {pinfo.sentLine})"

      require lineNo (e.senderId = pinfo.senderId) "sender_id mismatch"
      require lineNo (e.receiverId = pinfo.receiverId) "receiver_id mismatch"
      require lineNo (e.classEnable = pinfo.classEnable) "class_enable mismatch"
      require lineNo (e.pauseQuanta = pinfo.pauseQuanta) "pause_quanta mismatch"

      pure { g with pending := g.pending.erase pendingKey }

end LeanGuard.Legacy.Pfc.Semantics

