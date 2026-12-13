import Std

import DaysExecutor.Image
import LeanGuard.Shared.Check

namespace LeanGuard.Days.Sp.Semantics

open LeanGuard.Shared

/-- Executor SP certificate transitions, and the starting state of a run resumed from a checkpoint:
a packet waiting (`initialQueued`, in queue order) or in service (`initialInService`, with the time
its transmission completes). -/
inductive Kind
    | enqueue
    | schedule
    | depart
    | initialQueued
    | initialInService
    | initialPause
    | pause
    | resume
deriving DecidableEq, Repr

def Kind.isInitial : Kind → Bool
    | .initialQueued | .initialInService | .initialPause => true
    | _ => false

/-- One fully observed executor SP transition. -/
structure Event where
    key : DaysExecutor.EventKey
    kind : Kind
    schedulerId : Nat
    classCount : Nat
    packetId : Nat
    flowId : Nat
    classId : Nat
    priority : Nat
    sizeBytes : Nat
    departureTimeNs : Option Nat
    pfcPriority : Nat
    rate : Option Nat
deriving Repr

def packetKey (flowId packetId : Nat) : Nat × Nat :=
    (flowId, packetId)

/-- The queue is in canonical enqueue order, so equal priorities keep FIFO order. -/
structure QueuedPacket where
    key : Nat × Nat
    classId : Nat
    priority : Nat
    sizeBytes : Nat
    pfcPriority : Nat
deriving Repr

structure PendingPacket where
    key : Nat × Nat
    classId : Nat
    priority : Nat
    sizeBytes : Nat
    pfcPriority : Nat
    departureTimeNs : Nat
    scheduleLine : Nat
deriving Repr

structure SchedulerState where
    classCount : Nat := 0
    paused : List Nat := []
    observed : Option Nat := none
    rate : Option Nat := none
    priorities : Std.HashMap Nat Nat := ∅
    queue : List QueuedPacket := []
    pending : Option PendingPacket := none
deriving Repr

/-- Same-time pause or resume can change the head before phase 2. No eligible
packet may stay idle past that instant. -/
def SchedulerState.idleWithWork (st : SchedulerState) : Bool :=
    st.pending.isNone && st.queue.any (fun p => !st.paused.contains p.pfcPriority)

structure Global where
    schedulers : Std.HashMap Nat SchedulerState := ∅
deriving Repr

def expectedPhase : Kind → Nat
    | .enqueue => 0
    | .depart => 1
    | .schedule => 2
    | .initialQueued => 0
    | .initialInService | .initialPause | .pause | .resume => 0

def ensureClassConfig (lineNo : Nat) (st : SchedulerState) (e : Event) :
    Except String SchedulerState := do
    require lineNo (e.classCount > 0) "class_count must be > 0"
    require lineNo (e.classId < e.classCount)
        s!"class_id {e.classId} is outside class_count {e.classCount}"
    require lineNo (e.classId = e.flowId % e.classCount)
        s!"class_id mismatch: got {e.classId}, expected flow_id % class_count = {e.flowId % e.classCount}"
    let st ←
        if st.classCount = 0 then
            pure { st with classCount := e.classCount }
        else do
            require lineNo (st.classCount = e.classCount)
                s!"class_count changed: got {e.classCount}, expected {st.classCount}"
            pure st
    match st.priorities.get? e.classId with
    | none => pure { st with priorities := st.priorities.insert e.classId e.priority }
    | some priority => do
        require lineNo (priority = e.priority)
            s!"priority changed for class {e.classId}: got {e.priority}, expected {priority}"
        pure st

def queueContains (key : Nat × Nat) : List QueuedPacket → Bool
    | [] => false
    | packet :: rest => packet.key = key || queueContains key rest

def eraseQueued (key : Nat × Nat) : List QueuedPacket → List QueuedPacket
    | [] => []
    | packet :: rest =>
        if packet.key = key then rest else packet :: eraseQueued key rest

/--
Select the greatest integer priority. Equal priorities retain the first enqueue in canonical order.
-/
def bestQueued (lineNo : Nat) : List QueuedPacket → Except String QueuedPacket
    | [] => throw s!"line {lineNo}: schedule on empty queue"
    | first :: rest =>
        let rec go (best : QueuedPacket) : List QueuedPacket → QueuedPacket
            | [] => best
            | packet :: tail =>
                let best' := if best.priority < packet.priority then packet else best
                go best' tail
        pure (go first rest)

def stepEnqueue (lineNo : Nat) (st : SchedulerState) (e : Event) :
    Except String SchedulerState := do
    require lineNo (e.sizeBytes > 0) "size_bytes must be > 0"
    require lineNo (e.departureTimeNs.isNone) "departure_time_ns must be empty for enqueue"
    let key := packetKey e.flowId e.packetId
    require lineNo (!queueContains key st.queue) "duplicate packet enqueue"
    match st.pending with
    | none => pure ()
    | some pending => require lineNo (pending.key != key) "packet already pending"
    let packet : QueuedPacket :=
        { key
          classId := e.classId
          priority := e.priority
          sizeBytes := e.sizeBytes
          pfcPriority := e.pfcPriority }
    pure { st with queue := st.queue ++ [packet] }

def stepSchedule (lineNo : Nat) (st : SchedulerState) (e : Event) :
    Except String SchedulerState := do
    let departure ← requireSome lineNo "departure_time_ns" e.departureTimeNs
    require lineNo (e.key.timeNs < departure) "SP serialization must take positive time"
    if let some rate := e.rate then
        require lineNo (departure = e.key.timeNs + DaysExecutor.serializationTimeNs e.sizeBytes rate)
            "SP serialization deadline mismatch"
    match st.pending with
    | some _ => throw s!"line {lineNo}: schedule while another packet is pending"
    | none => pure ()
    let eligible := if st.paused.isEmpty then st.queue
        else st.queue.filter fun packet => !st.paused.contains packet.pfcPriority
    let expected ← bestQueued lineNo eligible
    let key := packetKey e.flowId e.packetId
    require lineNo (expected.key = key)
        s!"scheduled packet violates SP order: got flow {e.flowId}/packet {e.packetId}, expected flow {expected.key.1}/packet {expected.key.2}"
    require lineNo (expected.classId = e.classId) "class_id mismatch"
    require lineNo (expected.priority = e.priority) "priority mismatch"
    require lineNo (expected.pfcPriority = e.pfcPriority) "PFC priority mismatch"
    require lineNo (expected.sizeBytes = e.sizeBytes) "size_bytes mismatch"
    let pending : PendingPacket :=
        { key
          classId := e.classId
          priority := e.priority
          sizeBytes := e.sizeBytes
          pfcPriority := e.pfcPriority
          departureTimeNs := departure
          scheduleLine := lineNo }
    pure { st with queue := eraseQueued key st.queue, pending := some pending }

def stepDepart (lineNo : Nat) (st : SchedulerState) (e : Event) :
    Except String SchedulerState := do
    let departure ← requireSome lineNo "departure_time_ns" e.departureTimeNs
    require lineNo (departure = e.key.timeNs)
        "departure_time_ns must equal time_ns on depart"
    let pending ←
        match st.pending with
        | none => throw s!"line {lineNo}: depart without pending schedule"
        | some packet => pure packet
    let key := packetKey e.flowId e.packetId
    require lineNo (pending.key = key)
        s!"depart packet mismatch (scheduled at line {pending.scheduleLine})"
    require lineNo (pending.classId = e.classId) "class_id mismatch"
    require lineNo (pending.priority = e.priority) "priority mismatch"
    require lineNo (pending.pfcPriority = e.pfcPriority) "PFC priority mismatch"
    require lineNo (pending.sizeBytes = e.sizeBytes) "size_bytes mismatch"
    require lineNo (pending.departureTimeNs = departure)
        s!"departure_time_ns mismatch (scheduled at line {pending.scheduleLine})"
    pure { st with pending := none }

/-- The starting in-service packet: pending until its transmission completes. -/
def stepInitialInService (lineNo : Nat) (st : SchedulerState) (e : Event) :
    Except String SchedulerState := do
    let departure ← requireSome lineNo "departure_time_ns" e.departureTimeNs
    match st.pending with
    | some _ => throw s!"line {lineNo}: two initial in-service packets"
    | none => pure ()
    let key := packetKey e.flowId e.packetId
    require lineNo (!queueContains key st.queue) "initial in-service packet is also queued"
    pure
        { st with
          pending :=
            some
                { key
                  classId := e.classId
                  priority := e.priority
                  sizeBytes := e.sizeBytes
                  pfcPriority := e.pfcPriority
                  departureTimeNs := departure
                  scheduleLine := lineNo } }

def step (lineNo : Nat) (g : Global) (e : Event) : Except String Global := do
    require lineNo (e.kind.isInitial || e.key.phase = expectedPhase e.kind)
        s!"event_phase mismatch: got {e.key.phase}, expected {expectedPhase e.kind}"
    let st := g.schedulers.getD e.schedulerId { rate := e.rate }
    require lineNo (st.rate = e.rate) "SP rate changed"
    if st.observed.any (· < e.key.timeNs) then
        require lineNo (!st.idleWithWork) "missed SP service with eligible backlog"
    let next ← match e.kind with
        | .pause | .resume | .initialPause => do
            -- Aggregate edges only. A second controller holding the same priority
            -- prevents a resume by the first from unblocking it.
            let resume := e.kind == .resume
            require lineNo (st.paused.contains e.pfcPriority == resume) "invalid SP pause transition"
            let paused := if resume then st.paused.erase e.pfcPriority else e.pfcPriority :: st.paused
            pure { st with paused }
        | .enqueue | .initialQueued => stepEnqueue lineNo (← ensureClassConfig lineNo st e) e
        | .schedule => stepSchedule lineNo (← ensureClassConfig lineNo st e) e
        | .depart => stepDepart lineNo (← ensureClassConfig lineNo st e) e
        | .initialInService => stepInitialInService lineNo (← ensureClassConfig lineNo st e) e
    let next := if e.kind.isInitial then next else { next with observed := some e.key.timeNs }
    pure { schedulers := g.schedulers.insert e.schedulerId next }

end LeanGuard.Days.Sp.Semantics
