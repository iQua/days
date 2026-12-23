import LeanGuard.Days.Roce.Semantics

/-!
# Selective recovery and out-of-order placement for RoCE queue pairs (R25)

## Normative standard (Tier 1)

Ultra Ethernet Consortium, *Ultra Ethernet Specification*, version 1.0.2
(January 2026), Packet Delivery Sublayer (PDS):

* **§3.5.7.1 (Reliable Unordered Delivery, RUD):** guarantees each packet is
  delivered once and only once, permits out-of-order direct data placement,
  uses selective retransmission, and relies on sequence numbering to identify
  lost and duplicate packets.
* **§3.5.10.6 (Table 3-36, `ACK_CC` Header Format):** defines the 32-byte
  ACK header with `cack_psn`, signed `ack_psn_offset`, `mpr`,
  `sack_psn_offset`, and 64-bit `sack_bitmap`.
* **§3.5.11.4.5–3.5.11.4.7 (Table 3-43):** defines `CACK_PSN`, `ACK_PSN`
  (carried via signed `ack_psn_offset` relative to `CACK_PSN`), and
  `SACK_PSN` (carried via `sack_psn_offset` relative to `CACK_PSN`).
* **§3.5.11.13 (Table 3-50, `pds.mpr` / `MP_RANGE`):** bounds the maximum
  outstanding packet range (`MP_RANGE = pds.mpr * 128`, maximum 32,640
  packets). The source MUST NOT transmit new packets beyond
  `CACK_PSN + MP_RANGE`, while retransmissions remain permitted.
* **§3.5.11.14 (`pds.sack_bitmap`):** defines the 64-bit selective ACK
  bitmap. A set bit is positive evidence of receipt; a clear bit (`0`) MUST
  NOT be interpreted as unreceived or lost. Incoming SACK bitmaps update
  sender state via bitwise `OR`. An all-zero bitmap is valid.
* **§3.5.12.3 & §3.5.12.3.1 (ACK per Packet & SACK bitmap):** every accepted
  packet elicits an ACK whose 64-bit `sack_bitmap` is anchored using the
  triggering packet's PSN, with `sack_psn_offset` computed relative to
  `CACK_PSN`, providing redundant receipt evidence if an earlier ACK is lost.
* **§3.5.12.5–3.5.12.6 (Cumulative ACK & Valid ACK Window):** all packets
  below the cumulative frontier are received. Packets outside the valid PSN
  window (`[CACK - MP_RANGE, CACK + MP_RANGE]`) are dropped with no ACK and
  no NACK. In-window duplicates elicit an ACK without re-delivering data.
* **§3.5.12.7 (Tables 3-56, 3-57, PDS Negative Acknowledgements &
  `Max_RTO_Retx_Cnt`):** a targeted NACK signals loss of its specific packet
  and schedules retransmission of only that packet; out-of-window arrivals
  MUST NOT generate a NACK; exceeding `Max_RTO_Retx_Cnt` declares failure.
* **§3.5.15.1–3.5.15.3 (Table 3-60, Loss Detection and Recovery):** NACK loss
  detection marks only the named PSN as lost and restarts `RTO_TIMER` without
  backoff; `RTO_TIMER` expiry schedules all currently unacknowledged packets
  for retransmission, bounded by `Max_RTO_Retx_Cnt`.
* **§3.5.20.3 (§§3.5.20.3.1–2, Figures 3-82 to 3-84):** specifies single-packet
  NACK retry and exhaustion, dropped request recovery by RTO, and dropped ACK
  recovery (duplicate retransmit in window elicits an ACK without re-delivery;
  subsequent SACK bitmaps carry redundant evidence).

## Differences from the standard

* **Unidirectional Days queue pair without UET session machinery:** borrows
  UE RUD reliability for a single unidirectional Days RoCE queue pair
  (`roce.recovery = "selective"`). No PDC establishment/teardown, `SYN`,
  `PDCID`, `Probe CP`, `Clear CP`, `CLEAR_PSN`, guaranteed-delivery SES
  responses, or return-direction PSN space.
* **Byte PSNs mapped to 0-based packet ordinals:** Days preserves
  nonwrapping 64-bit byte offsets (`psn = ord * mtu_bytes`, final packet size
  `min(mtu_bytes, total_bytes - psn)`). Packet ordinals `0 .. totalPackets - 1`
  correspond bijectively to aligned data packets. The cumulative frontier
  `cackOrd` is exclusive (the first unreceived ordinal, matching Days'
  `expected_psn` and `snd_una`) rather than UE's inclusive `CACK_PSN`.
* **Contiguous byte frontier publication (S1 contract):** although packets
  are placed immediately out of order, Days publishes only the non-negative
  delta of the contiguous byte frontier `frontierBytes expectedOrd` to
  collective stage dependents (including any short final packet). In arrival
  order `0, 2, 2, 1`, the second copy of `2` publishes `0` bytes and `1`
  publishes the bytes of both `1` and `2`.
* **Static reorder window:** `reorder_packets` is a fixed positive integer
  in `1 ..= 32640` (UE Table 3-50 maximum `MP_RANGE`). Dynamic `pds.mpr`
  updates are omitted.
* **ACK-per-packet and SACK anchor:** selective recovery always uses
  ACK-per-packet (`ack_every_packets = 1`, `duplicate_ack = true`); coalesced
  ACK mode (§3.5.12.4) is excluded. The 64-bit SACK bitmap is anchored at
  `sackBase = max(cackOrd, triggerOrd - 63)` (natural subtraction saturating
  at 0), without §3.5.12.4.3's 8-bit coalesced alignment, so `cackOrd ≤ sackBase`
  always holds and every out-of-order trigger is covered alongside up to 63
  preceding ordinals. Minimum feedback wire size is 32 bytes (Table 3-36
  `ACK_CC` header).
* **Single generation-tagged QP timer with fixed RTO:** one generation-tagged
  QP timer per pair with fixed positive `retransmit_timeout_ns` (no
  exponential backoff, no per-packet timer table, no `NACK_Retx_Time` delay,
  and no OOO early loss detection §3.5.15.4). Cumulative advance resets the
  timer; pure SACK progress without cumulative advance leaves the timer
  running so the missing frontier cannot starve.
* **Retry limit and exhaustion:** `retry_limit` (at least 1) counts
  consecutive RTO expirations and targeted NACKs against `unaOrd`, resetting
  to 0 whenever `unaOrd` advances. Exceeding `retry_limit` transitions the
  queue pair cleanly to a terminal `exhausted` / `stopped` state (clearing
  pending repairs, disarming the timer, and freezing DCQCN) rather than
  aborting unrelated flows.
* **Pacing, congestion control, and NACK origination:** retransmissions are
  charged to Days' existing DCQCN or fixed-rate pacer and obey PFC/credit
  gates (`onBlockedTick`), while bypassing the reorder and byte windows (UE §3.5.12.6). Feedback
  echoes the triggering packet's CE bit instead of carrying `ack_cc_state`.
  Switch trimming (§3.5.15.1) and receiver buffer-drop NACK origination belong
  to R31 and R28; R25 defines the complete targeted-NACK sender reaction and
  admits in-flight targeted NACKs across checkpoints.
* **Time, rounding, and event order:** time is integral in nanoseconds with
  inclusive `stop_time_ns`. Arrivals (phase 0) precede timers (phase 1) at
  equal timestamps; pacing child emission precedes timeout child emission.
-/

namespace SelectiveSpec

open LeanGuard.Days.Roce

/-- Maximum reorder window in packets (UE 1.0.2 Table 3-50: `255 * 128`). -/
def maxReorderPackets : Nat := 32640

/-- Minimum wire size of a SACK-carrying feedback frame (UE 1.0.2 Table 3-36 `ACK_CC`). -/
def minAckSizeBytes : Nat := 32

/-- Maximum `u32` value. -/
def maxU32 : Nat := 2 ^ 32 - 1

/-- Number of 64-bit bitmap words required for `reorderPackets`. -/
def bitmapWords (reorderPackets : Nat) : Nat := (reorderPackets + 63) / 64

/-! ## Finite ordinal sets (canonical ascending duplicate-free lists) -/

/-- Membership in a finite ordinal set. -/
def mem (x : Nat) (s : List Nat) : Bool := s.any (· == x)

/-- Canonical insertion into a strictly ascending list. -/
def insertOrd (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertOrd x ys

/-- Removal from a strictly ascending list. -/
def eraseOrd (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys =>
      if x < y then y :: ys
      else if x = y then ys
      else y :: eraseOrd x ys

/-- Set union (`OR`) of two strictly ascending lists. -/
def unionOrd : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs =>
      if a < b then a :: unionOrd as (b :: bs)
      else if a = b then a :: unionOrd as bs
      else b :: unionOrd (a :: as) bs

/-- Set difference `a \ b` of two strictly ascending lists. -/
def diffOrd : List Nat → List Nat → List Nat
  | [], _ => []
  | as, [] => as
  | a :: as, b :: bs =>
      if a < b then a :: diffOrd as (b :: bs)
      else if a = b then diffOrd as bs
      else diffOrd (a :: as) bs

/-- Drop every ordinal strictly below `base`. -/
def filterGe (base : Nat) (s : List Nat) : List Nat :=
  s.filter (fun x => decide (base ≤ x))

/-- Strictly ascending list `[lo, hi)`. -/
def rangeOrd (lo hi : Nat) : List Nat :=
  if lo < hi then (List.range (hi - lo)).map (fun k => lo + k) else []

/-- Advance `base` past every contiguous ordinal present in `s`, returning the new
frontier and the remaining higher ordinals. -/
def closePrefixAux : Nat → Nat → List Nat → Nat × List Nat
  | 0, base, s => (base, s)
  | fuel + 1, base, s =>
      if mem base s then closePrefixAux fuel (base + 1) (eraseOrd base s)
      else (base, s)

/-- Close the contiguous received or acknowledged prefix starting at `base` up to `limit`. -/
def closePrefix (base limit : Nat) (s : List Nat) : Nat × List Nat :=
  closePrefixAux (limit - base) base (filterGe base s)

/-- Encode 64 bits of `s` starting at `sackBase`, clipped strictly below `limit`. -/
def encodeSackBits (s : List Nat) (sackBase limit : Nat) : Nat :=
  (List.range 64).foldl
    (fun acc k =>
      let ord := sackBase + k
      if ord < limit && mem ord s then acc + 2 ^ k else acc)
    0

/-- Decode all ordinals with set bits in a 64-bit `sackBitmap` anchored at `sackBase`. -/
def decodeSackBits (sackBase sackBitmap : Nat) : List Nat :=
  (List.range 64).foldl
    (fun acc k =>
      if (sackBitmap / 2 ^ k) % 2 = 1 then insertOrd (sackBase + k) acc else acc)
    []

/-! ## Configuration and packet-ordinal arithmetic -/

structure Config where
  sender : SenderConfig
  ackSizeBytes : Nat
  reorderPackets : Nat
  retryLimit : Nat
  deriving DecidableEq, Repr

/-- Number of packets covering `totalBytes` at `mtuBytes` (`ceil(total / mtu)`). -/
def totalPackets (mtuBytes totalBytes : Nat) : Nat :=
  (totalBytes + mtuBytes - 1) / mtuBytes

/-- Starting byte PSN of packet ordinal `ord`. -/
def psnOfOrd (mtuBytes ord : Nat) : Nat :=
  ord * mtuBytes

/-- Wire byte size of packet ordinal `ord` (`ord < totalPackets`). -/
def sizeOfOrd (mtuBytes totalBytes ord : Nat) : Nat :=
  min mtuBytes (totalBytes - ord * mtuBytes)

/-- Cumulative byte frontier corresponding to cumulative ordinal `ord ≤ totalPackets`. -/
def frontierBytes (mtuBytes totalBytes ord : Nat) : Nat :=
  min (ord * mtuBytes) totalBytes

/-- Map an aligned byte frontier (`psn = totalBytes ∨ psn % mtuBytes = 0`) to its ordinal. -/
def ordOfFrontier (mtuBytes totalBytes psn : Nat) : Nat :=
  if psn = totalBytes then totalPackets mtuBytes totalBytes else psn / mtuBytes

/-- Valid selective-recovery configuration (all admission refusals). -/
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

/-- Valid data packet alignment and size for `(mtuBytes, totalBytes)`. -/
def validDataPacket (mtuBytes totalBytes psn bytes : Nat) : Bool :=
  mtuBytes > 0 &&
    psn < totalBytes &&
    psn % mtuBytes = 0 &&
    bytes = sizeOfOrd mtuBytes totalBytes (psn / mtuBytes)

/-- Trigger-relative SACK anchor (UE 1.0.2 §3.5.12.3.1): always at least `cackOrd`,
and when `triggerOrd ≥ cackOrd`, includes `triggerOrd` plus up to 63 preceding ordinals. -/
def sackAnchor (cackOrd triggerOrd : Nat) : Nat :=
  max cackOrd (triggerOrd - 63)

/-! ## Feedback headers -/

/-- Selective ACK carried on the wire (UE 1.0.2 §§3.5.10.6, 3.5.11.4.5–7, 3.5.11.14). -/
structure SelectiveAck where
  cackOrd : Nat
  cackPsn : Nat
  triggerOrd : Nat
  sackBaseOrd : Nat
  sackBitmap : Nat
  ceEcho : Bool
  deriving DecidableEq, Repr

/-- Targeted selective NACK naming one packet ordinal (UE 1.0.2 §§3.5.12.7, 3.5.15.2). -/
structure SelectiveNack where
  targetOrd : Nat
  targetPsn : Nat
  ceEcho : Bool
  deriving DecidableEq, Repr

/-- Legal ACK anchor and trigger range for a receiver/sender with reorder window `W`. -/
def legalAckAnchor (cackOrd triggerOrd sackBaseOrd highLimit reorderPackets : Nat) : Bool :=
  cackOrd ≤ highLimit &&
    triggerOrd < highLimit &&
    cackOrd ≤ sackBaseOrd &&
    sackBaseOrd < cackOrd + reorderPackets &&
    cackOrd ≤ triggerOrd + reorderPackets &&
    triggerOrd < cackOrd + reorderPackets

/-! ## Selective receiver (UE 1.0.2 §§3.5.7.1, 3.5.12.3.1, 3.5.12.6, 3.5.20.3.2) -/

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
  /-- Change in the contiguous byte frontier published to S1 dependents. -/
  frontierAdvance : Nat
  reply : Option SelectiveAck
  deriving DecidableEq, Repr

def initialReceiver : ReceiverState :=
  { expectedOrd := 0, highOrd := 0, received := [] }

/-- Strictly ascending list predicate. -/
def isSortedNodup : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && isSortedNodup (b :: rest)

/-- Receiver state invariant (including imported checkpoints). -/
def validReceiverState (c : Config) (r : ReceiverState) : Bool :=
  let totalPkts := totalPackets c.sender.mtuBytes c.sender.totalBytes
  let winEnd := min (r.expectedOrd + c.reorderPackets) totalPkts
  r.expectedOrd ≤ r.highOrd &&
    r.highOrd ≤ winEnd &&
    isSortedNodup r.received &&
    r.received.all (fun x => r.expectedOrd < x && x < r.highOrd) &&
    (r.expectedOrd = r.highOrd || mem (r.highOrd - 1) r.received)

/-- Selective receiver transition for one valid aligned data packet. -/
def onData (c : Config) (r : ReceiverState) (packet : DataArrival) : Option ReceiverResult :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  let totalPkts := totalPackets mtu total
  if !validDataPacket mtu total packet.psn packet.bytes then
    none
  else
    let ord := packet.psn / mtu
    if ord ≥ r.expectedOrd + c.reorderPackets then
      -- UE §3.5.12.6 / Table 3-56: above valid window -> drop silently, no ACK/NACK.
      some { state := r, action := .outOfWindowDrop, frontierAdvance := 0, reply := none }
    else if ord + c.reorderPackets < r.expectedOrd then
      -- UE §3.5.12.6: older than CACK - MP_RANGE -> drop silently, no ACK.
      some { state := r, action := .oldDuplicateDrop, frontierAdvance := 0, reply := none }
    else if ord < r.expectedOrd then
      -- UE §3.5.20.3.2: in-window duplicate below frontier -> re-ACK, 0 frontier credit.
      let winEnd := min (r.expectedOrd + c.reorderPackets) totalPkts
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
      -- UE §3.5.20.3.2: duplicate OOO packet already buffered -> re-ACK, 0 frontier credit.
      let winEnd := min (r.expectedOrd + c.reorderPackets) totalPkts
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
      -- UE §3.5.7.1: fresh in-window packet accepted and placed immediately.
      let high' := max r.highOrd (ord + 1)
      let inserted := insertOrd ord r.received
      let (expected', received') :=
        if ord = r.expectedOrd then closePrefix r.expectedOrd high' inserted
        else (r.expectedOrd, inserted)
      let advance := frontierBytes mtu total expected' - frontierBytes mtu total r.expectedOrd
      let winEnd := min (expected' + c.reorderPackets) totalPkts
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

/-! ## Selective sender (UE 1.0.2 §§3.5.11.13–14, 3.5.12.7, 3.5.15.2–3, 3.5.20.3) -/

/-- Single generation-tagged QP timer identity. -/
structure ActiveTimer where
  deadlineNs : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure SelectiveSenderState where
  unaOrd : Nat
  highOrd : Nat
  /-- Selectively acknowledged ordinals strictly above `unaOrd` and below `highOrd`. -/
  acked : List Nat
  /-- Outstanding ordinals queued for selective retransmission, strictly ascending. -/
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

/-- Whether the sender has finished acknowledging all bytes. -/
def isComplete (c : Config) (s : SelectiveSenderState) : Bool :=
  s.unaOrd ≥ totalPackets c.sender.mtuBytes c.sender.totalBytes

/-- Whether the sender currently has an ordinal to transmit (a repair or a fresh packet). -/
def hasSendWork (c : Config) (s : SelectiveSenderState) : Bool :=
  !s.exhausted && !isComplete c s &&
    (!s.pendingRepairs.isEmpty || s.highOrd < totalPackets c.sender.mtuBytes c.sender.totalBytes)

/-- Next ordinal to transmit: smallest pending repair first (increasing order), else `highOrd`. -/
def nextOrdinal (c : Config) (s : SelectiveSenderState) : Option Nat :=
  if s.exhausted || isComplete c s then none
  else
    match s.pendingRepairs with
    | r :: _ => some r
    | [] =>
        if s.highOrd < totalPackets c.sender.mtuBytes c.sender.totalBytes then some s.highOrd
        else none

/-- Whether sending a fresh packet `highOrd` is blocked by `reorderPackets` (`MP_RANGE`)
or by the configured byte window. Retransmissions are never window-blocked (UE §3.5.12.6). -/
def freshWindowBound (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Bool :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  s.highOrd ≥ s.unaOrd + c.reorderPackets ||
    (window c.sender rateBps).any (fun w =>
      frontierBytes mtu total s.highOrd - frontierBytes mtu total s.unaOrd ≥ w)

/-- Whether the next send candidate is blocked by a window (only fresh sends can be blocked). -/
def selectiveWindowBound (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Bool :=
  s.pendingRepairs.isEmpty &&
    s.highOrd < totalPackets c.sender.mtuBytes c.sender.totalBytes &&
    freshWindowBound c rateBps s

/-- Predicted status of an armed pacing tick. -/
def selectiveArmedStatus (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Status :=
  match nextOrdinal c s with
  | none => .blocked
  | some ord =>
      if selectiveWindowBound c rateBps s then .blocked
      else
        let credit := s.creditQuanta + tickCredit c.sender rateBps
        let size := sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord
        if credit ≤ maxU128 && packetCost size ≤ credit then .scheduled else .blocked

/-- Settle status after a selective sender transition. -/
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

/-- Sender state invariant (including imported checkpoints). -/
def validSenderState (c : Config) (s : SelectiveSenderState) : Bool :=
  let totalPkts := totalPackets c.sender.mtuBytes c.sender.totalBytes
  s.unaOrd ≤ s.highOrd &&
    s.highOrd ≤ totalPkts &&
    s.highOrd - s.unaOrd ≤ c.reorderPackets &&
    isSortedNodup s.acked &&
    s.acked.all (fun x => s.unaOrd < x && x < s.highOrd) &&
    isSortedNodup s.pendingRepairs &&
    s.pendingRepairs.all (fun x => s.unaOrd ≤ x && x < s.highOrd && !mem x s.acked) &&
    s.retryCount ≤ c.retryLimit &&
    (!s.exhausted || (s.pendingRepairs.isEmpty && s.activeTimer.isNone && s.unaOrd < totalPkts)) &&
    (s.activeTimer.isSome == (!s.exhausted && s.unaOrd < s.highOrd)) &&
    s.activeTimer.all (fun t =>
      t.deadlineNs ≤ maxU64 && t.generation > 0 && t.generation = s.timerGeneration) &&
    s.timerGeneration ≤ maxU64 &&
    s.creditQuanta ≤ maxU128 &&
    s.gridAnchorNs ≤ maxU64 &&
    s.nextTickNs.isSome == (s.pacer != .parked) &&
    s.nextTickNs.all (fun tick => tick ≤ maxU64 && onGrid c.sender s.gridAnchorNs tick) &&
    ((s.status = .finished) == (s.unaOrd = totalPkts)) &&
    (s.firstSendTimeNs.isSome == (s.highOrd > 0))

/-- Initial selective sender state (ungated or gated collective stage). -/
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

/-- Timer mutation emitted by one selective sender transition. -/
structure TimerChange where
  cancelledDeadlineNs : Option Nat
  armedDeadlineNs : Option Nat
  deriving DecidableEq, Repr

/-- Output of one selective sender transition. -/
structure SelectiveSenderResult where
  state : SelectiveSenderState
  emission : Option Emission
  timerChange : TimerChange
  stopQuery : Option Nat
  deriving DecidableEq, Repr

/-- Restart an unarmed pacer when work remains. -/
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

/-- Transition into terminal retry exhaustion: clear repairs, disarm timer, park/stop pacer. -/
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

/-- Selective pacing tick (after PFC/credit gate and phase-1 DCQCN advance). -/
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

/-- A pacing tick that a pause of the data class or a missing credit stops. It sends nothing and
earns no credit, the pacer parks without a next tick, and the status is blocked (stopped after
exhaustion). The step does not read whether a pause or a credit was the reason.

Source: a paused priority does not start a transmission (IEEE Std 802.1Qbb-2011, §36), and a
sender does not start a packet without the credits for it (the credit rule of `CreditSpec`).
The form is the class-paused tick of LeanGuard (`RoceSelective.replaySenderStep`). -/
def onBlockedTick (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : SelectiveSenderResult :=
  { state := settleSelective c rateBps { s with pacer := .parked, nextTickNs := none }
      (if s.exhausted then .stopped else .blocked)
    emission := none
    timerChange := ⟨none, none⟩
    stopQuery := none }

/-- Selective ACK arrival at sender (UE 1.0.2 §§3.5.11.14, 3.5.12.3.1, 3.5.12.5).
ORs positive evidence from `cackOrd`, `triggerOrd`, and `sackBitmap`; never infers
loss from a clear bit; cancels newly acknowledged queued repairs; resets `retryCount`
and the single generation timer only on cumulative advance. -/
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
    -- Positive evidence set in `[baseUna, highOrd)` from trigger and SACK bits (OR only).
    let rawEvidence := insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)
    let inFlightEvidence := rawEvidence.filter (fun x => decide (baseUna ≤ x ∧ x < s.highOrd))
    let ackedMerged := unionOrd (filterGe baseUna s.acked) inFlightEvidence
    let (una', acked') := closePrefix baseUna s.highOrd ackedMerged
    -- Cancel any queued repair covered by cumulative advance or positive SACK evidence.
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

/-- Targeted selective NACK arrival at sender (UE 1.0.2 §§3.5.12.7, 3.5.15.2, 3.5.20.3.1).
Schedules ONLY the named outstanding ordinal (ignoring already-acked ordinals), resets the
RTO timer without exponential backoff, and checks retry exhaustion when targeting `unaOrd`. -/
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
    -- Stale or already queued: never undo positive ACK evidence.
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

/-- Generation-tagged QP timer liveness predicate. -/
def liveTimeout (s : SelectiveSenderState) (nowNs generation : Nat) : Bool :=
  !s.exhausted &&
    s.unaOrd < s.highOrd &&
    s.activeTimer = some { deadlineNs := nowNs, generation := generation } &&
    generation = s.timerGeneration

/-- Single QP RTO timeout expiry (UE 1.0.2 §3.5.15.3).
A stale generation or mismatched deadline is suppressed with zero state change.
A live timeout either exhausts (`retryCount ≥ retryLimit`) or queues all still-unacknowledged
ordinals `[unaOrd, highOrd) \ acked` in strictly increasing order and re-arms the timer. -/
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

/-- Host PFC RESUME or credit return wake on a pause-parked selective sender. -/
def onResume (c : Config) (rateBps nowNs : Nat) (withinStop : Bool)
    (s : SelectiveSenderState) : SelectiveSenderResult :=
  let (restarted, query) := restartSelective c nowNs withinStop false s
  { state := settleSelective c rateBps restarted restarted.status
    emission := none
    timerChange := ⟨none, none⟩
    stopQuery := query }

end SelectiveSpec
