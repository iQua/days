import Std

import LeanGuard.Shared.Check
import LeanGuard.Wfq.LegacyClock
import LeanGuard.Shared.Key

namespace LeanGuard.Pfc.Semantics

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
  required : Nat := 0
  possible : Nat := 0
  sends : Nat := 0
  belowXoff : Nat := 0
deriving Repr

abbrev Timers := Std.TreeMap Nat Refresh

private def schedule (timers : Timers) (t required possible : Nat) : Timers :=
  let due := timers.getD t {}
  timers.insert t { due with
    required := due.required + required, possible := due.possible + possible }

structure PriorityState where
  xoff : Nat
  xon : Nat
  capacity : Nat
  quanta : Nat
  interval : Option Nat
  active : Bool := false
  -- RESUME clears the scheduling marker, but does not cancel callbacks
  -- already in the event queue. A quick reassertion can leave several due.
  timers : Timers := ∅
deriving Repr

structure Global where
  quantumNs : Nat := 0
  pending : Std.HashMap (Nat × Nat) PendingInfo := ∅
  ports : Std.HashMap Nat PortConfig := ∅
  priorities : Std.HashMap (Nat × Nat) PriorityState := ∅
deriving Repr

/-- Account for callbacks strictly before the next observation. The trace
may end between sends at the same timestamp. -/
def advanceTimers (lineNo : Nat) (s : PriorityState) (now : Nat) : Except String Timers := do
  let mut timers := s.timers
  if let some interval := s.interval then
    require lineNo (interval > 0) "refresh_interval_ns must be positive"
    -- Settle tied sends together. Only the last observed instant can add
    -- a successor here, so at most one extra deadline may need retiring.
    for _ in [:timers.size + 1] do
      let some (t, due) := timers.minEntry? | break
      if t ≥ now then break
      timers := timers.erase t
      if s.active then
        require lineNo (due.required ≤ due.sends) s!"missing PAUSE refresh at {t} ns"
      if due.sends > 0 then
        timers := schedule timers (t + interval)
          (max due.required due.belowXoff) (min due.possible due.sends)
  pure timers

private def stepSend (lineNo : Nat) (s : PriorityState) (e : Event) (occ : Nat) :
    Except String PriorityState := do
  let now := e.timeNs
  let pause := e.pauseQuanta != 0
  if pause then
    require lineNo (e.pauseQuanta = s.quanta) "pause_quanta changed"
  else
    require lineNo s.active "resume sent while not paused"
    require lineNo (occ ≤ s.xon) s!"resume requires occupancy ≤ xon: occ={occ} xon={s.xon}"

  let mut timers ← advanceTimers lineNo s now
  if let some interval := s.interval then
    -- A callback while idle is silent. A fresh assertion always starts
    -- another timer, but a repeated threshold send never postpones one.
    if !s.active && pause then
      timers := schedule timers (now + interval) 1 1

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
      require lineNo (LegacyClock.quantize g.quantumNs e.timeNs = e.timeNs)
        "PFC send is off the configured clock grid"
      let s := g.priorities.getD k {
        xoff, xon, capacity := cap, quanta := e.pauseQuanta
        interval := e.refreshIntervalNs.map (LegacyClock.quantize g.quantumNs) }
      require lineNo (s.xoff = xoff && s.xon = xon && s.capacity = cap)
        "PFC thresholds or capacity changed"
      let next ← stepSend lineNo s e occ

      pure
        { g with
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

end LeanGuard.Pfc.Semantics

