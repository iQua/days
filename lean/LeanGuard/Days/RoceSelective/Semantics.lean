import LeanGuard.Days.Roce.Semantics

/-!
# Selective recovery and out-of-order placement for RoCE queue pairs (R25)

The checker of the event log (`LeanGuard.Days.RoceSelectiveEventLog`) and the proofs about the Rust code use this file.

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
* **§3.5.12.7 (Backoff):** "Each time a packet is retransmitted because of an
  RTO, the RTO time period is exponentially increased as follows: RTO_TIMER =
  RTO_INIT_TIME * 2^retry_count", "Where retry_count is the number of times a
  packet has been retransmitted due to RTO". The example of the source: 30 µs,
  then 60, then 120. UE 1.1 has this list under "MUST be supported".
* **§3.5.15.1–3.5.15.3 (Table 3-60, Loss Detection and Recovery):** NACK loss
  detection marks only the named PSN as lost and restarts `RTO_TIMER` "without
  exponential increase", in the words of UE 1.1 "to its last value without
  exponential increase"; `RTO_TIMER` expiry schedules all currently
  unacknowledged packets for retransmission, bounded by `Max_RTO_Retx_Cnt`.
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
* **Single generation-tagged QP timer:** one generation-tagged QP timer per
  pair with positive `retransmit_timeout_ns` (no per-packet timer table, no
  `NACK_Retx_Time` delay, and no OOO early loss detection §3.5.15.4).
  Cumulative advance resets the timer; pure SACK progress without cumulative
  advance leaves the timer running so the missing frontier cannot starve.
* **The timeout doubles at each expiry in a row** (`timeoutNs`): after the
  `n`-th it is `retransmit_timeout_ns * 2^n`. UE counts for each packet, Days
  for the pair, because it has one timer. So `n` goes back to 0 when the first
  missing packet advances, and the ACK that does this starts the timer with
  the first value. A NACK starts it again with its present value. A new packet
  that leaves after an expiry waits for the longer timeout too.
* **No largest timeout.** UE names none, and none is needed: `n` expiries in a
  row take `(2^n - 1) * retransmit_timeout_ns`, so a deadline is at most twice
  the present time plus one first timeout, whatever `retry_limit` is.
* **The timer starts again at the timeout and not when the packet is sent again.** In UE (§3.5.15.3) the timer is set
  when the packet is transmitted. So after a timeout the next one comes earlier in Days, by the time that the repeated
  packet waits: for the turn of its sender, for the other senders at the card, and for a paused link. If it waits longer
  than the timeout, a timeout is counted before the packet has left. Without other senders and pauses, this needs a rate
  at which one packet takes longer than the timeout.
* **Retry limit and exhaustion:** `retry_limit` (at least 1) is UE's
  `Max_RTO_Retx_Cnt`. It counts consecutive RTO expirations, resetting to 0
  whenever `unaOrd` advances. Days treats 15 as a finite limit. UE uses 15 for unlimited retries.
  Without a NACK or cumulative progress, a pair gives up
  `(2^(retry_limit + 1) - 1) * retransmit_timeout_ns` after its timer started.
  Exceeding `retry_limit` transitions the queue pair cleanly to a terminal
  `exhausted` / `stopped` state (clearing pending repairs, disarming the
  timer, and freezing DCQCN) rather than aborting unrelated flows.
* **A NACK is no retry.** Days behaves like UE with the optional
  `Max_NACK_Retx_Cnt` at its largest value: "Maximum setting indicates
  infinite retry", and `Max_RTO_Retx_Cnt` then "only counts RTO
  retransmissions" (Table 3-57). So a packet that is answered by a NACK every
  time never makes the pair give up.
* **Byte window.** UE §3.5.12.6 defines the reorder range. For new packets the optional byte
  window follows the sequence distance in IRN §3.2. It spans the first missing byte through the
  highest byte sent. Selectively acknowledged packets still occupy that distance. A single gap
  can therefore stop new sends until the timer fires and the repair arrives. UE §§3.6 and
  3.6.12.3 remove newly acknowledged packets from the congestion controller's count of bytes in flight.
* **Pacing, congestion control, and NACK origination:** a retransmission waits
  for its turn like a new packet (`LeanGuard.Days.Turn`), at the DCQCN or the fixed rate, and it
  bypasses the reorder and byte windows. Feedback echoes the triggering packet's CE bit instead of carrying `ack_cc_state`.
  Switch trimming (§3.5.15.1) and receiver buffer-drop NACK origination belong
  to R31 and R28; R25 defines the complete targeted-NACK sender reaction and
  admits in-flight targeted NACKs across checkpoints.
* **Time, rounding, and event order:** time is integral in nanoseconds with
  inclusive `stop_time_ns`. Arrivals (phase 0) precede timers (phase 1) at
  equal timestamps. The card of a host takes its next frame after both (phase 2).
-/

namespace LeanGuard.Days.RoceSelective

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
def onData (mtu total reorderPackets : Nat) (r : ReceiverState) (packet : DataArrival) :
    Option ReceiverResult :=
  let totalPkts := totalPackets mtu total
  if !validDataPacket mtu total packet.psn packet.bytes then
    none
  else
    let ord := packet.psn / mtu
    if ord ≥ r.expectedOrd + reorderPackets then
      -- UE §3.5.12.6 / Table 3-56: above valid window -> drop silently, no ACK/NACK.
      some { state := r, action := .outOfWindowDrop, frontierAdvance := 0, reply := none }
    else if ord + reorderPackets < r.expectedOrd then
      -- UE §3.5.12.6: older than CACK - MP_RANGE -> drop silently, no ACK.
      some { state := r, action := .oldDuplicateDrop, frontierAdvance := 0, reply := none }
    else if ord < r.expectedOrd then
      -- UE §3.5.20.3.2: in-window duplicate below frontier -> re-ACK, 0 frontier credit.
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
      -- UE §3.5.20.3.2: duplicate OOO packet already buffered -> re-ACK, 0 frontier credit.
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
      -- UE §3.5.7.1: fresh in-window packet accepted and placed immediately.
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
  /-- Timeouts in a row since the first missing packet last advanced. -/
  retryCount : Nat
  exhausted : Bool
  /-- The time of the last frame, or the start of the flow if it has sent none. -/
  lastFrameNs : Nat
  /-- Its tick, its place at the card, or neither. -/
  pacer : Turn.Pacer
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
or by the optional byte window. Only the reorder range comes from UE §3.5.12.6. Neither window blocks repairs. -/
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

/-! ### When it sends -/

/-- What the sender could do if it were its turn, at the rate `rateBps`. -/
def need (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Turn.Need :=
  if isComplete c s then .finished
  else if s.exhausted then .exhausted
  else if !hasSendWork c s || selectiveWindowBound c rateBps s then .rest
  else .send

/-- Its next turn: the time of its last frame plus the time of a full frame at the rate `rateBps`. -/
def turnNs (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Nat :=
  Turn.turnNs (s.highOrd != 0) s.lastFrameNs (Turn.frameNs c.sender.mtuBytes rateBps)

/-- **What comes next**, after each step: a tick, a place at the card, or neither. `rateBps` is the rate after the step.
`byNs` is the present, or the end of the frame that has just left. -/
def settle (c : Config) (rateBps byNs stopNs : Nat) (s : SelectiveSenderState) : SelectiveSenderState :=
  let turn := turnNs c rateBps s
  { s with pacer := s.pacer.next (need c rateBps s) turn turn byNs stopNs }

/-- The status that Days shows (`GeneratorStatus`). -/
def status (c : Config) (rateBps : Nat) (s : SelectiveSenderState) : Turn.Status :=
  s.pacer.status (need c rateBps s)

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
    s.lastFrameNs ≤ maxU64 &&
    (s.firstSendTimeNs.isSome == (s.highOrd > 0))

/-- The sender of a flow that starts at `startNs`: its first turn. The sender of a later stage of a collective has none
until the stage starts it. -/
def initialSender (startNs : Nat) (gated : Bool) : SelectiveSenderState :=
  { unaOrd := 0
    highOrd := 0
    acked := []
    pendingRepairs := []
    timerGeneration := 0
    activeTimer := none
    retryCount := 0
    exhausted := false
    lastFrameNs := if gated then 0 else startNs
    pacer := if gated then .resting else .armed startNs
    firstSendTimeNs := none }

/-! ### Its steps -/

/-- The retransmission timeout that a step cancels and the one that it starts. -/
structure TimerChange where
  cancelledDeadlineNs : Option Nat
  armedDeadlineNs : Option Nat
  deriving DecidableEq, Repr

/-- The tick at `nowNs`: the turn has come, and the sender waits at the card. If the rate has fallen since the tick was set,
the turn is still to come and there is another tick. If there is nothing to send any more, the sender rests. -/
def onTick (c : Config) (rateBps nowNs stopNs : Nat) (s : SelectiveSenderState) : SelectiveSenderState :=
  settle c rateBps nowNs stopNs { s with pacer := .resting }

/-- The next packet leaves at `nowNs`: the smallest repair, or else a new one. A new packet starts the timeout if nothing else
is on its way. The result has the deadline of a timeout that it starts. -/
def send (c : Config) (nowNs : Nat) (s : SelectiveSenderState) :
    Option (SelectiveSenderState × Emission × Option Nat) :=
  (nextOrdinal c s).map fun ord =>
    let isRepair := !s.pendingRepairs.isEmpty
    let emitted : Emission :=
      { psn := psnOfOrd c.sender.mtuBytes ord
        bytes := sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord
        retransmission := isRepair }
    let left := { s with lastFrameNs := nowNs, pacer := .resting }
    if isRepair then
      ({ left with pendingRepairs := eraseOrd ord s.pendingRepairs }, emitted, none)
    else
      let fresh := { left with
        highOrd := s.highOrd + 1
        firstSendTimeNs := s.firstSendTimeNs.orElse (fun () => some nowNs) }
      if s.unaOrd < s.highOrd then (fresh, emitted, none)
      else
        let g := s.timerGeneration + 1
        let d := nowNs + c.sender.rtoNs
        ({ fresh with timerGeneration := g, activeTimer := some ⟨d, g⟩ }, emitted, some d)

/-- **The card has chosen the sender** at `nowNs`. It sends its next packet, and `endNs` is when that has left the card. If
its next turn comes before then, it stays at the card. A sender that waits at the card always has a packet. -/
def onFrame (c : Config) (rateBps nowNs endNs stopNs : Nat) (s : SelectiveSenderState) :
    Option (SelectiveSenderState × Emission × Option Nat) :=
  (send c nowNs s).map fun (sent, emitted, timer) => (settle c rateBps endNs stopNs sent, emitted, timer)

/-- The timeout after `n` expiries in a row (UE 1.0.2 §3.5.12.7: `RTO_TIMER = RTO_INIT_TIME * 2^retry_count`). -/
def timeoutNs (c : Config) (n : Nat) : Nat := c.sender.rtoNs * 2 ^ n

/-- The retries are used up: the sender gives up. -/
def exhaust (s : SelectiveSenderState) : SelectiveSenderState × TimerChange :=
  ({ s with
      pendingRepairs := []
      timerGeneration := s.timerGeneration + 1
      activeTimer := none
      exhausted := true },
    ⟨none, none⟩)

/-- What a selective ACK says (UE 1.0.2 §§3.5.11.14, 3.5.12.3.1, 3.5.12.5).
ORs positive evidence from `cackOrd`, `triggerOrd`, and `sackBitmap`; never infers
loss from a clear bit; cancels newly acknowledged queued repairs; resets `retryCount`
and the single generation timer only on cumulative advance. No result for an ACK that is refused. -/
def applyAck (c : Config) (nowNs : Nat) (ack : SelectiveAck) (s : SelectiveSenderState) :
    Option (SelectiveSenderState × TimerChange) :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  if ack.cackPsn != frontierBytes mtu total ack.cackOrd ||
      !legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets then
    none
  else if s.exhausted then
    some (s, ⟨none, none⟩)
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
    some
      ({ s with
          unaOrd := una'
          acked := acked'
          pendingRepairs := repairs'
          timerGeneration := gen'
          activeTimer := timer'
          retryCount := retry' },
        timerChange)

/-- What a targeted selective NACK asks for (UE 1.0.2 §§3.5.12.7, 3.5.15.2, 3.5.20.3.1).
Schedules ONLY the named outstanding ordinal (ignoring already-acked ordinals) and restarts the
RTO timer with its present value, "without exponential increase". It is no retry: the count stays. -/
def applyNack (c : Config) (nowNs : Nat) (nack : SelectiveNack) (s : SelectiveSenderState) :
    Option (SelectiveSenderState × TimerChange) :=
  let mtu := c.sender.mtuBytes
  if nack.targetOrd ≥ s.highOrd || nack.targetPsn != psnOfOrd mtu nack.targetOrd then
    none
  else if s.exhausted || isComplete c s || nack.targetOrd < s.unaOrd || mem nack.targetOrd s.acked ||
      mem nack.targetOrd s.pendingRepairs then
    -- Stale or already queued: never undo positive ACK evidence.
    some (s, ⟨none, none⟩)
  else
    let g := s.timerGeneration + 1
    let d := nowNs + timeoutNs c s.retryCount
    some
      ({ s with
          pendingRepairs := insertOrd nack.targetOrd s.pendingRepairs
          timerGeneration := g
          activeTimer := some (ActiveTimer.mk d g) },
        ⟨s.activeTimer.map (·.deadlineNs), some d⟩)

/-- Generation-tagged QP timer liveness predicate. -/
def liveTimeout (s : SelectiveSenderState) (nowNs generation : Nat) : Bool :=
  !s.exhausted &&
    s.unaOrd < s.highOrd &&
    s.activeTimer = some { deadlineNs := nowNs, generation := generation } &&
    generation = s.timerGeneration

/-- A live RTO expiry (UE 1.0.2 §§3.5.12.7, 3.5.15.3) either exhausts (`retryCount ≥ retryLimit`) or queues all
still-unacknowledged ordinals `[unaOrd, highOrd) \ acked` in strictly increasing order and re-arms the timer with twice
the value that has just expired. -/
def applyTimeout (c : Config) (nowNs : Nat) (s : SelectiveSenderState) :
    SelectiveSenderState × TimerChange :=
  if s.retryCount ≥ c.retryLimit then exhaust s
  else
    let g := s.timerGeneration + 1
    let d := nowNs + timeoutNs c (s.retryCount + 1)
    ({ s with
        pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
        timerGeneration := g
        activeTimer := some (ActiveTimer.mk d g)
        retryCount := s.retryCount + 1 },
      ⟨none, some d⟩)

/-- A selective ACK at `nowNs`. `rateBps` is the rate after its CE echo. -/
def onAck (c : Config) (rateBps nowNs stopNs : Nat) (ack : SelectiveAck) (s : SelectiveSenderState) :
    Option (SelectiveSenderState × TimerChange) :=
  (applyAck c nowNs ack s).map fun (updated, timers) => (settle c rateBps nowNs stopNs updated, timers)

/-- A targeted NACK at `nowNs`. `rateBps` is the rate after its CE echo. -/
def onNack (c : Config) (rateBps nowNs stopNs : Nat) (nack : SelectiveNack) (s : SelectiveSenderState) :
    Option (SelectiveSenderState × TimerChange) :=
  (applyNack c nowNs nack s).map fun (updated, timers) => (settle c rateBps nowNs stopNs updated, timers)

/-- The timeout at `nowNs`. A stale generation or mismatched deadline is suppressed with zero state change. -/
def onTimeout (c : Config) (rateBps nowNs stopNs generation : Nat) (s : SelectiveSenderState) :
    SelectiveSenderState × TimerChange :=
  if liveTimeout s nowNs generation then
    let (updated, timers) := applyTimeout c nowNs s
    (settle c rateBps nowNs stopNs updated, timers)
  else (s, ⟨none, none⟩)

end LeanGuard.Days.RoceSelective
