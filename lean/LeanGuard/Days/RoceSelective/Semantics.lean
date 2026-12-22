import LeanGuard.Days.Roce.Semantics

/-!
Executable selective-recovery RoCE queue-pair semantics (R25, UE 1.0.2 RUD)
used by `LeanGuard.Days.RoceSelectiveEventLog`.

`Proof.Selective.Guard` proves exact step-for-step equality between these
replay definitions and the independently committed Tier-1 specification
`Proof.Selective.Spec` (`SelectiveSpec`).
-/

namespace LeanGuard.Days.RoceSelective

open LeanGuard.Days.Roce

def maxReorderPackets : Nat := 32640
def minAckSizeBytes : Nat := 32
def maxU32 : Nat := 2 ^ 32 - 1

def mem (x : Nat) (s : List Nat) : Bool := s.any (· == x)

def insertOrd (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertOrd x ys

def eraseOrd (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys =>
      if x < y then y :: ys
      else if x = y then ys
      else y :: eraseOrd x ys

def unionOrd : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs =>
      if a < b then a :: unionOrd as (b :: bs)
      else if a = b then a :: unionOrd as bs
      else b :: unionOrd (a :: as) bs

def diffOrd : List Nat → List Nat → List Nat
  | [], _ => []
  | as, [] => as
  | a :: as, b :: bs =>
      if a < b then a :: diffOrd as (b :: bs)
      else if a = b then diffOrd as bs
      else diffOrd (a :: as) bs

def filterGe (base : Nat) (s : List Nat) : List Nat :=
  s.filter (fun x => decide (base ≤ x))

def rangeOrd (lo hi : Nat) : List Nat :=
  if lo < hi then (List.range (hi - lo)).map (fun k => lo + k) else []

def closePrefixAux : Nat → Nat → List Nat → Nat × List Nat
  | 0, base, s => (base, s)
  | fuel + 1, base, s =>
      if mem base s then closePrefixAux fuel (base + 1) (eraseOrd base s)
      else (base, s)

def closePrefix (base limit : Nat) (s : List Nat) : Nat × List Nat :=
  closePrefixAux (limit - base) base (filterGe base s)

def encodeSackBits (s : List Nat) (sackBase limit : Nat) : Nat :=
  (List.range 64).foldl
    (fun acc k =>
      let ord := sackBase + k
      if ord < limit && mem ord s then acc + 2 ^ k else acc)
    0

def decodeSackBits (sackBase sackBitmap : Nat) : List Nat :=
  (List.range 64).foldl
    (fun acc k =>
      if (sackBitmap / 2 ^ k) % 2 = 1 then insertOrd (sackBase + k) acc else acc)
    []

structure Config where
  sender : SenderConfig
  ackSizeBytes : Nat
  reorderPackets : Nat
  retryLimit : Nat
  deriving DecidableEq, Repr

def totalPackets (mtuBytes totalBytes : Nat) : Nat :=
  (totalBytes + mtuBytes - 1) / mtuBytes

def psnOfOrd (mtuBytes ord : Nat) : Nat :=
  ord * mtuBytes

def sizeOfOrd (mtuBytes totalBytes ord : Nat) : Nat :=
  min mtuBytes (totalBytes - ord * mtuBytes)

def frontierBytes (mtuBytes totalBytes ord : Nat) : Nat :=
  min (ord * mtuBytes) totalBytes

def ordOfFrontier (mtuBytes totalBytes psn : Nat) : Nat :=
  if psn = totalBytes then totalPackets mtuBytes totalBytes else psn / mtuBytes

def validConfig (c : Config) : Bool :=
  validSenderConfig c.sender &&
    validNoccInterval c.sender &&
    c.sender.rtoNs > 0 &&
    c.ackSizeBytes ≥ minAckSizeBytes &&
    c.ackSizeBytes ≤ maxU64 &&
    c.reorderPackets ≥ 1 &&
    c.reorderPackets ≤ maxReorderPackets &&
    c.retryLimit ≥ 1 &&
    c.retryLimit ≤ maxU32

def validDataPacket (mtuBytes totalBytes psn bytes : Nat) : Bool :=
  mtuBytes > 0 &&
    psn < totalBytes &&
    psn % mtuBytes = 0 &&
    bytes = sizeOfOrd mtuBytes totalBytes (psn / mtuBytes)

def sackAnchor (cackOrd triggerOrd : Nat) : Nat :=
  max cackOrd (triggerOrd - 63)

structure SelectiveAck where
  cackOrd : Nat
  cackPsn : Nat
  triggerOrd : Nat
  sackBaseOrd : Nat
  sackBitmap : Nat
  ceEcho : Bool
  deriving DecidableEq, Repr

structure SelectiveNack where
  targetOrd : Nat
  targetPsn : Nat
  ceEcho : Bool
  deriving DecidableEq, Repr

def legalAckAnchor (cackOrd triggerOrd sackBaseOrd highLimit reorderPackets : Nat) : Bool :=
  cackOrd ≤ highLimit &&
    triggerOrd < highLimit &&
    cackOrd ≤ sackBaseOrd &&
    sackBaseOrd < cackOrd + reorderPackets &&
    cackOrd ≤ triggerOrd + reorderPackets &&
    triggerOrd < cackOrd + reorderPackets

inductive ReceiverAction
  | ack
  | outOfOrderAck
  | duplicateAck
  | outOfWindowDrop
  | oldDuplicateDrop
  deriving DecidableEq, Repr

def ReceiverAction.sendsAck : ReceiverAction → Bool
  | .ack | .outOfOrderAck | .duplicateAck => true
  | .outOfWindowDrop | .oldDuplicateDrop => false

structure ReceiverState where
  expectedOrd : Nat
  highOrd : Nat
  received : List Nat
  deriving DecidableEq, Repr

structure ReceiverResult where
  state : ReceiverState
  action : ReceiverAction
  frontierAdvance : Nat
  reply : Option SelectiveAck
  deriving DecidableEq, Repr

def initialReceiver : ReceiverState :=
  { expectedOrd := 0, highOrd := 0, received := [] }

def onData (mtu total reorderPackets : Nat) (r : ReceiverState) (packet : DataArrival) :
    Option ReceiverResult :=
  let totalPkts := totalPackets mtu total
  if !validDataPacket mtu total packet.psn packet.bytes then
    none
  else
    let ord := packet.psn / mtu
    if ord ≥ r.expectedOrd + reorderPackets then
      some { state := r, action := .outOfWindowDrop, frontierAdvance := 0, reply := none }
    else if ord + reorderPackets < r.expectedOrd then
      some { state := r, action := .oldDuplicateDrop, frontierAdvance := 0, reply := none }
    else if ord < r.expectedOrd then
      let winEnd := min (r.expectedOrd + reorderPackets) totalPkts
      let sackBase := sackAnchor r.expectedOrd ord
      let ack : SelectiveAck :=
        { cackOrd := r.expectedOrd
          cackPsn := frontierBytes mtu total r.expectedOrd
          triggerOrd := ord
          sackBaseOrd := sackBase
          sackBitmap := encodeSackBits r.received sackBase winEnd
          ceEcho := packet.ce }
      some { state := r, action := .duplicateAck, frontierAdvance := 0, reply := some ack }
    else if mem ord r.received then
      let winEnd := min (r.expectedOrd + reorderPackets) totalPkts
      let sackBase := sackAnchor r.expectedOrd ord
      let ack : SelectiveAck :=
        { cackOrd := r.expectedOrd
          cackPsn := frontierBytes mtu total r.expectedOrd
          triggerOrd := ord
          sackBaseOrd := sackBase
          sackBitmap := encodeSackBits r.received sackBase winEnd
          ceEcho := packet.ce }
      some { state := r, action := .duplicateAck, frontierAdvance := 0, reply := some ack }
    else
      let high' := max r.highOrd (ord + 1)
      let inserted := insertOrd ord r.received
      let (expected', received') :=
        if ord = r.expectedOrd then closePrefix r.expectedOrd high' inserted
        else (r.expectedOrd, inserted)
      let advance := frontierBytes mtu total expected' - frontierBytes mtu total r.expectedOrd
      let winEnd := min (expected' + reorderPackets) totalPkts
      let sackBase := sackAnchor expected' ord
      let action := if ord = r.expectedOrd then ReceiverAction.ack else ReceiverAction.outOfOrderAck
      let state' : ReceiverState :=
        { expectedOrd := expected', highOrd := high', received := received' }
      let ack : SelectiveAck :=
        { cackOrd := expected'
          cackPsn := frontierBytes mtu total expected'
          triggerOrd := ord
          sackBaseOrd := sackBase
          sackBitmap := encodeSackBits received' sackBase winEnd
          ceEcho := packet.ce }
      some { state := state', action := action, frontierAdvance := advance, reply := some ack }

structure ActiveTimer where
  deadlineNs : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure SelectiveSenderState where
  unaOrd : Nat
  highOrd : Nat
  acked : List Nat
  pendingRepairs : List Nat
  timerGeneration : Nat
  activeTimer : Option ActiveTimer
  retryCount : Nat
  exhausted : Bool
  creditQuanta : Nat
  pacer : Pacer
  nextTickNs : Option Nat
  status : Status
  gridAnchorNs : Nat
  firstSendTimeNs : Option Nat
  deriving DecidableEq, Repr

def isComplete (c : Config) (s : SelectiveSenderState) : Bool :=
  s.unaOrd ≥ totalPackets c.sender.mtuBytes c.sender.totalBytes

def hasSendWork (c : Config) (s : SelectiveSenderState) : Bool :=
  !s.exhausted && !isComplete c s &&
    (!s.pendingRepairs.isEmpty || s.highOrd < totalPackets c.sender.mtuBytes c.sender.totalBytes)

def nextOrdinal (c : Config) (s : SelectiveSenderState) : Option Nat :=
  if s.exhausted || isComplete c s then none
  else
    match s.pendingRepairs with
    | r :: _ => some r
    | [] =>
        if s.highOrd < totalPackets c.sender.mtuBytes c.sender.totalBytes then some s.highOrd
        else none

def freshWindowBound (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Bool :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  s.highOrd ≥ s.unaOrd + c.reorderPackets ||
    (window c.sender rateBps).any (fun w =>
      frontierBytes mtu total s.highOrd - frontierBytes mtu total s.unaOrd ≥ w)

def selectiveWindowBound (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Bool :=
  s.pendingRepairs.isEmpty &&
    s.highOrd < totalPackets c.sender.mtuBytes c.sender.totalBytes &&
    freshWindowBound c rateBps s

def selectiveArmedStatus (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Status :=
  match nextOrdinal c s with
  | none => .blocked
  | some ord =>
      if selectiveWindowBound c rateBps s then .blocked
      else
        let credit := s.creditQuanta + tickCredit c.sender rateBps
        let size := sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord
        if credit ≤ maxU128 && packetCost size ≤ credit then .scheduled else .blocked

def settleSelective (c : Config) (rateBps : Nat) (s : SelectiveSenderState)
    (parkedStatus : Status) : SelectiveSenderState :=
  let status :=
    if isComplete c s then .finished
    else if s.pacer = .armed then selectiveArmedStatus c rateBps s
    else if s.exhausted then .stopped
    else parkedStatus
  let pacer :=
    if s.pacer = .armed then Pacer.armed
    else if s.exhausted then .parked
    else if status = .stopped then .stopped
    else .parked
  { s with
    status := status
    pacer := pacer
    nextTickNs := if pacer = .parked then none else s.nextTickNs }

def initialSender (c : Config) (startNs : Nat) (gated : Bool) : SelectiveSenderState :=
  let base : SelectiveSenderState :=
    { unaOrd := 0
      highOrd := 0
      acked := []
      pendingRepairs := []
      timerGeneration := 0
      activeTimer := none
      retryCount := 0
      exhausted := false
      creditQuanta := 0
      pacer := if gated then .parked else .armed
      nextTickNs := if gated then none else some startNs
      status := .blocked
      gridAnchorNs := if gated then 0 else startNs
      firstSendTimeNs := none }
  if gated then base
  else { base with status := selectiveArmedStatus c c.sender.initialRateBps base }

structure TimerChange where
  cancelledDeadlineNs : Option Nat
  armedDeadlineNs : Option Nat
  deriving DecidableEq, Repr

structure SelectiveSenderResult where
  state : SelectiveSenderState
  emission : Option Emission
  timerChange : TimerChange
  stopQuery : Option Nat
  deriving DecidableEq, Repr

def restartSelective (c : Config) (nowNs : Nat) (withinStop ackClocked : Bool)
    (s : SelectiveSenderState) : SelectiveSenderState × Option Nat :=
  if s.pacer = .armed || !hasSendWork c s then
    (s, none)
  else
    let anchor := if ackClocked then nowNs else s.gridAnchorNs
    let tick := if ackClocked then nowNs else restartTime c.sender anchor nowNs
    let s := { s with gridAnchorNs := anchor }
    if withinStop then
      ({ s with pacer := .armed, nextTickNs := some tick }, some tick)
    else
      ({ s with pacer := .stopped, nextTickNs := some tick, status := .stopped }, some tick)

def exhaustSender (c : Config) (rateBps : Nat) (cancelActive : Bool) (s : SelectiveSenderState) :
    SelectiveSenderResult :=
  let cancelled := if cancelActive then s.activeTimer.map (·.deadlineNs) else none
  let nextGen := s.timerGeneration + 1
  let stopped : SelectiveSenderState :=
    { s with
      pendingRepairs := []
      timerGeneration := nextGen
      activeTimer := none
      exhausted := true }
  { state := settleSelective c rateBps stopped .stopped
    emission := none
    timerChange := ⟨cancelled, none⟩
    stopQuery := none }

def onTick (c : Config) (rateBps nowNs controllerDueNs : Nat) (withinStop : Bool)
    (s : SelectiveSenderState) : SelectiveSenderResult :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  if isComplete c s || s.exhausted then
    let parked := { s with pacer := .parked, nextTickNs := none }
    { state := settleSelective c rateBps parked (if s.exhausted then .stopped else .blocked)
      emission := none
      timerChange := ⟨none, none⟩
      stopQuery := none }
  else if selectiveWindowBound c rateBps s then
    let parked := { s with pacer := .parked, nextTickNs := none }
    { state := settleSelective c rateBps parked .blocked
      emission := none
      timerChange := ⟨none, none⟩
      stopQuery := none }
  else
    let (sent, emission, armedTimer) :=
      match nextOrdinal c s with
      | none => (s, none, none)
      | some ord =>
          let credited := s.creditQuanta + tickCredit c.sender rateBps
          let size := sizeOfOrd mtu total ord
          let cost := packetCost size
          if cost ≤ credited then
            let isRepair := !s.pendingRepairs.isEmpty
            let psn := psnOfOrd mtu ord
            let emitted : Emission := { psn := psn, bytes := size, retransmission := isRepair }
            if isRepair then
              let s' :=
                { s with
                  creditQuanta := credited - cost
                  pendingRepairs := eraseOrd ord s.pendingRepairs }
              (s', some emitted, none)
            else
              let hadOutstanding := s.unaOrd < s.highOrd
              let (gen', timer', armed) :=
                if !hadOutstanding then
                  let g := s.timerGeneration + 1
                  let d := nowNs + c.sender.rtoNs
                  (g, some (ActiveTimer.mk d g), some d)
                else
                  (s.timerGeneration, s.activeTimer, none)
              let s' :=
                { s with
                  creditQuanta := credited - cost
                  highOrd := s.highOrd + 1
                  timerGeneration := gen'
                  activeTimer := timer'
                  firstSendTimeNs := s.firstSendTimeNs.orElse (fun () => some nowNs) }
              (s', some emitted, armed)
          else
            ({ s with creditQuanta := credited }, none, none)
    let (scheduled, query, parkedStatus) :=
      if hasSendWork c sent then
        let tick := nowNs + c.sender.pacingIntervalNs
        if withinStop then
          let closePark :=
            emission.isSome &&
              selectiveWindowBound c rateBps sent &&
              !(c.sender.variableWindow && controllerDueNs ≤ tick) &&
              (sent.activeTimer.map ActiveTimer.deadlineNs != some tick)
          if closePark then
            ({ sent with pacer := .parked, nextTickNs := none }, some tick, Status.blocked)
          else
            ({ sent with pacer := .armed, nextTickNs := some tick }, some tick, Status.blocked)
        else
          ({ sent with pacer := .stopped, nextTickNs := some tick }, some tick, Status.stopped)
      else
        ({ sent with pacer := .parked, nextTickNs := none }, none, Status.blocked)
    { state := settleSelective c rateBps scheduled parkedStatus
      emission := emission
      timerChange := ⟨none, armedTimer⟩
      stopQuery := query }

def onAck (c : Config) (rateBps nowNs controllerDueNs : Nat) (ack : SelectiveAck)
    (withinStop : Bool) (windowParkFloor : Option Nat) (s : SelectiveSenderState) :
    Option SelectiveSenderResult :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  if ack.cackPsn != frontierBytes mtu total ack.cackOrd ||
      !legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets then
    none
  else if s.exhausted then
    some
      { state := settleSelective c rateBps s s.status
        emission := none
        timerChange := ⟨none, none⟩
        stopQuery := none }
  else
    let oldUna := s.unaOrd
    let baseUna := max oldUna ack.cackOrd
    let rawEvidence := insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)
    let inFlightEvidence := rawEvidence.filter (fun x => decide (baseUna ≤ x ∧ x < s.highOrd))
    let ackedMerged := unionOrd (filterGe baseUna s.acked) inFlightEvidence
    let (una', acked') := closePrefix baseUna s.highOrd ackedMerged
    let repairs' := diffOrd (filterGe una' s.pendingRepairs) acked'
    let unaAdvanced := una' > oldUna
    let retry' := if unaAdvanced then 0 else s.retryCount
    let (gen', timer', timerChange) :=
      if unaAdvanced then
        let cancelled := s.activeTimer.map (·.deadlineNs)
        let g := s.timerGeneration + 1
        if una' < s.highOrd then
          let d := nowNs + c.sender.rtoNs
          (g, some (ActiveTimer.mk d g), TimerChange.mk cancelled (some d))
        else
          (g, none, TimerChange.mk cancelled none)
      else
        (s.timerGeneration, s.activeTimer, TimerChange.mk none none)
    let updated : SelectiveSenderState :=
      { s with
        unaOrd := una'
        acked := acked'
        pendingRepairs := repairs'
        timerGeneration := gen'
        activeTimer := timer'
        retryCount := retry' }
    let echoesToDcqcn := ack.ceEcho && c.sender.congestionControl = .dcqcn
    let (restarted, query) :=
      if unaAdvanced then
        if updated.pacer = .armed || !hasSendWork c updated then
          (updated, none)
        else
          match windowParkFloor with
          | some floor =>
              if nowNs ≤ floor then
                let dueRearm := c.sender.variableWindow && controllerDueNs ≤ floor
                if selectiveWindowBound c rateBps updated && !dueRearm then
                  (updated, none)
                else if withinStop then
                  ({ updated with pacer := .armed, nextTickNs := some floor }, some floor)
                else
                  ({ updated with pacer := .stopped, nextTickNs := some floor, status := .stopped },
                    some floor)
              else
                restartSelective c nowNs withinStop true updated
          | none =>
              restartSelective c nowNs withinStop false updated
      else
        match windowParkFloor with
        | some floor =>
            if echoesToDcqcn && !isComplete c updated && c.sender.variableWindow &&
                nowNs ≤ floor && controllerDueNs ≤ floor then
              if withinStop then
                ({ updated with pacer := .armed, nextTickNs := some floor }, some floor)
              else
                ({ updated with pacer := .stopped, nextTickNs := some floor, status := .stopped },
                  some floor)
            else
              (updated, none)
        | none => (updated, none)
    some
      { state := settleSelective c rateBps restarted restarted.status
        emission := none
        timerChange := timerChange
        stopQuery := query }

def onNack (c : Config) (rateBps nowNs controllerDueNs : Nat) (nack : SelectiveNack)
    (withinStop : Bool) (windowParkFloor : Option Nat) (s : SelectiveSenderState) :
    Option SelectiveSenderResult :=
  let mtu := c.sender.mtuBytes
  if nack.targetOrd ≥ s.highOrd || nack.targetPsn != psnOfOrd mtu nack.targetOrd then
    none
  else if s.exhausted || isComplete c s then
    some
      { state := settleSelective c rateBps s s.status
        emission := none
        timerChange := ⟨none, none⟩
        stopQuery := none }
  else if nack.targetOrd < s.unaOrd || mem nack.targetOrd s.acked ||
      mem nack.targetOrd s.pendingRepairs then
    let echoesToDcqcn := nack.ceEcho && c.sender.congestionControl = .dcqcn
    let (restarted, query) :=
      match windowParkFloor with
      | some floor =>
          if echoesToDcqcn && c.sender.variableWindow && nowNs ≤ floor &&
              controllerDueNs ≤ floor then
            if withinStop then
              ({ s with pacer := .armed, nextTickNs := some floor }, some floor)
            else
              ({ s with pacer := .stopped, nextTickNs := some floor, status := .stopped },
                some floor)
          else
            (s, none)
      | none => (s, none)
    some
      { state := settleSelective c rateBps restarted restarted.status
        emission := none
        timerChange := ⟨none, none⟩
        stopQuery := query }
  else if nack.targetOrd = s.unaOrd && s.retryCount ≥ c.retryLimit then
    some (exhaustSender c rateBps true s)
  else
    let retry' := if nack.targetOrd = s.unaOrd then s.retryCount + 1 else s.retryCount
    let repairs' := insertOrd nack.targetOrd s.pendingRepairs
    let cancelled := s.activeTimer.map (·.deadlineNs)
    let g := s.timerGeneration + 1
    let d := nowNs + c.sender.rtoNs
    let updated : SelectiveSenderState :=
      { s with
        pendingRepairs := repairs'
        timerGeneration := g
        activeTimer := some (ActiveTimer.mk d g)
        retryCount := retry' }
    let (restarted, query) :=
      if updated.pacer = .armed then (updated, none)
      else
        match windowParkFloor with
        | some floor =>
            if nowNs ≤ floor then
              if withinStop then
                ({ updated with pacer := .armed, nextTickNs := some floor }, some floor)
              else
                ({ updated with pacer := .stopped, nextTickNs := some floor, status := .stopped },
                  some floor)
            else
              restartSelective c nowNs withinStop true updated
        | none =>
            restartSelective c nowNs withinStop false updated
    some
      { state := settleSelective c rateBps restarted restarted.status
        emission := none
        timerChange := ⟨cancelled, some d⟩
        stopQuery := query }

def liveTimeout (s : SelectiveSenderState) (nowNs generation : Nat) : Bool :=
  !s.exhausted &&
    s.unaOrd < s.highOrd &&
    s.activeTimer = some { deadlineNs := nowNs, generation := generation } &&
    generation = s.timerGeneration

def onTimeout (c : Config) (rateBps nowNs generation : Nat) (withinStop : Bool)
    (s : SelectiveSenderState) : SelectiveSenderResult :=
  if !liveTimeout s nowNs generation then
    { state := s
      emission := none
      timerChange := ⟨none, none⟩
      stopQuery := none }
  else if s.retryCount ≥ c.retryLimit then
    exhaustSender c rateBps false s
  else
    let allUnacked := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
    let g := s.timerGeneration + 1
    let d := nowNs + c.sender.rtoNs
    let updated : SelectiveSenderState :=
      { s with
        pendingRepairs := allUnacked
        timerGeneration := g
        activeTimer := some (ActiveTimer.mk d g)
        retryCount := s.retryCount + 1 }
    let (restarted, query) := restartSelective c nowNs withinStop false updated
    { state := settleSelective c rateBps restarted restarted.status
      emission := none
      timerChange := ⟨none, some d⟩
      stopQuery := query }

def onResume (c : Config) (rateBps nowNs : Nat) (withinStop : Bool)
    (s : SelectiveSenderState) : SelectiveSenderResult :=
  let (restarted, query) := restartSelective c nowNs withinStop false s
  { state := settleSelective c rateBps restarted restarted.status
    emission := none
    timerChange := ⟨none, none⟩
    stopQuery := query }

end LeanGuard.Days.RoceSelective
