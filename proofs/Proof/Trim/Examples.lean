import Proof.Trim.Spec

/-!
# Worked cases of packet trimming

Computed by hand from the source (UE 1.1) and the numbered differences in `Spec.lean`. Sizes are bytes, times nanoseconds. They are
test vectors for Days and ns.py.

Unless a case says otherwise: a trimmed packet has 64 bytes, the class `high` holds 200 bytes with a trimmed packet and 264 with a
control packet, and the data queue holds 2 waiting packets.
-/

namespace TrimSpec.Examples

open SelectiveSpec (SelectiveSenderState ReceiverState)

def cfg : Config := { sizeBytes := 64, trimmedCapacityBytes := 200, controlCapacityBytes := 264 }

def limit2 : QueueSpec.Policy := .tailDrop 2

/-- Data of a pair with selective recovery. -/
def data (payload bytes : Nat) (ce : Bool := false) : Packet := ⟨payload, bytes, .data true, ce⟩
/-- Any other data. -/
def other (payload bytes : Nat) : Packet := ⟨payload, bytes, .data false, false⟩
def header (payload : Nat) (bytes : Nat := 64) (lastHop : Bool := false) (ce : Bool := false) : Packet :=
  ⟨payload, bytes, .trimmed lastHop, ce⟩
def ack (payload : Nat) : Packet := ⟨payload, 64, .control, false⟩

/-- A port with these waiting packets, and packet 0 in service. -/
def port (low high : List Packet) : Port := { Port.empty with data := low, high := high, busy := some (data 0 4096) }

/-! ## The switch -/

/-- 1. There is room for one more packet: it stays as it is. (Pseudocode, `enqueue(pkt,queue_trimmable)`.) -/
example : arrive cfg limit2 false 0 (port [data 1 4096] []) (data 2 4096) =
    some (port [data 1 4096, data 2 4096] [], .queued) := by decide

/-- 2. Two packets wait, so the third fails: it is trimmed to 64 bytes, keeps its mark, and waits in `high`. The packets that
wait are not touched. -/
example : arrive cfg limit2 false 0 (port [data 1 4096, data 2 4096] []) (data 3 4096 true) =
    some ({ port [data 1 4096, data 2 4096] [header 3 64 false true] with trimmed := 1 }, .trimmed) := by decide

/-- 3. The same at a port to a host: `DSCP_TRIMMED_LASTHOP`. -/
example : arrive cfg limit2 true 0 (port [data 1 4096, data 2 4096] []) (data 3 4096) =
    some ({ port [data 1 4096, data 2 4096] [header 3 64 true] with trimmed := 1 }, .trimmed) := by decide

/-- 4. The class `high` is full: 3 × 64 = 192, and 192 + 64 = 256 > 200. The trimmed packet is dropped. The port counts one drop
and no trim. -/
example : arrive cfg limit2 false 0 (port [data 1 4096, data 2 4096] [header 5, header 6, header 7]) (data 3 4096) =
    some ({ port [data 1 4096, data 2 4096] [header 5, header 6, header 7] with dropped := 1 }, .dropped) := by decide

/-- 5. The boundary of `high`: 136 + 64 = 200 is kept, and 137 + 64 = 201 is dropped. -/
example : (arrive cfg limit2 false 0 (port [] [header 5, header 6, header 7 8]) (header 8)).map (·.2) = some .queued ∧
    (arrive cfg limit2 false 0 (port [] [header 5, header 6, header 7 9]) (header 8)).map (·.2) = some .dropped := by
  decide

/-- 6. A control packet has its own limit: 192 + 64 = 256 ≤ 264, where a trimmed packet was dropped in case 4. It waits in the order
of arrival. Data that waits is no obstacle. -/
example : arrive cfg limit2 false 0 (port [data 1 4096, data 2 4096] [header 5, header 6, header 7]) (ack 8) =
    some (port [data 1 4096, data 2 4096] [header 5, header 6, header 7, ack 8], .queued) := by decide

/-- 7. A trimmed packet at the next switch, whose data queue is full and whose link ends at a host: it is neither trimmed nor
marked, and keeps the kind that the first switch gave it. -/
example : arrive cfg limit2 true 0 (port [data 1 4096, data 2 4096] []) (header 9) =
    some (port [data 1 4096, data 2 4096] [header 9], .queued) := by decide

/-- 8. Data that is not trimmable is dropped at a full queue, though `high` is empty (`DSCP_NO_TRIM`). -/
example : arrive cfg limit2 false 0 (port [data 1 4096, data 2 4096] []) (other 3 1000) =
    some ({ port [data 1 4096, data 2 4096] [] with dropped := 1 }, .dropped) := by decide

/-- 9. A last packet of 40 bytes is not larger than a trimmed packet: it is treated as trimmed and keeps its 40 bytes. -/
example : arrive cfg limit2 false 0 (port [data 1 4096, data 2 4096] []) (data 3 40) =
    some ({ port [data 1 4096, data 2 4096] [header 3 40] with trimmed := 1 }, .trimmed) := by decide

/-- A step ramp: a mark from 5,000 bytes on, and room for 8,192 bytes of data. -/
def ramp : QueueSpec.Policy := .ramp { capacity := 8192, kmin := 5000, kmax := 5000, num := 1, den := 1 }

/-- 10. With a ramp. One packet waits: 4,096 + 4,096 = 8,192 is at the limit and above the step, so the packet is kept and marked.
With one byte more it is trimmed, and a trimmed packet gets no new mark. The bytes in `high` do not count: with 192 of them, the
first packet is still kept. -/
example :
    arrive cfg ramp false 0 (port [data 1 4096] [header 5, header 6, header 7]) (data 2 4096) =
      some (port [data 1 4096, data 2 4096 true] [header 5, header 6, header 7], .marked) ∧
    arrive cfg ramp false 0 (port [data 1 4097] []) (data 2 4096) =
      some ({ port [data 1 4097] [header 2] with trimmed := 1 }, .trimmed) := by
  constructor <;> decide +kernel

/-- 11. Service. The trimmed packet that came last leaves first. Then the data in its order. A busy port cannot begin, so the packet in
service is not interrupted. -/
example :
    serve fifo { port [data 1 4096, data 2 4096] [header 3] with busy := none } =
      some ({ port [data 1 4096, data 2 4096] [] with busy := some (header 3) }, some (header 3)) ∧
    serve fifo { port [data 1 4096, data 2 4096] [] with busy := none } =
      some ({ port [data 2 4096] [] with busy := some (data 1 4096) }, some (data 1 4096)) ∧
    serve fifo (port [data 1 4096] [header 3]) = none ∧
    serve fifo Port.empty = some (Port.empty, none) := by decide

/-- 12. Times at 100 Gb/s with 500 ns of propagation, from time 1,000: a packet of 4,096 bytes takes ⌈327.68⌉ = 328 ns, a trimmed one of
64 bytes ⌈5.12⌉ = 6 ns. -/
example : QueueSpec.serviceTimes 1000 4096 100000000000 500 = (1328, 1828) ∧
    QueueSpec.serviceTimes 1000 64 100000000000 500 = (1006, 1506) := by decide

/-! ## The receiver

A transfer of 40,000 bytes in packets of 4,000, so packets 0 to 9, and a window of 4 packets. -/

/-- Packets 0, 1 and 3 have arrived. Packet 2 is missing. -/
def receiver : ReceiverState := { expectedOrd := 2, highOrd := 4, received := [3] }

def arrival (psn : Nat) : TrimmedArrival :=
  { psn, ce := false, retransmission := false, lastHop := false, choice := some 5 }

def nackFor (ord psn : Nat) : Nack :=
  { target := ⟨ord, psn, false⟩, reason := .trimmed, retransmission := false, choice := some 5 }

/-- 13. Packet 2 arrives trimmed: a NACK for it with code 0x01 and its entropy value 5. Nothing is delivered, no state changes. -/
example : onTrimmed 4000 40000 4 receiver (arrival 8000) = some ⟨receiver, 0, some (nackFor 2 8000)⟩ ∧
    Reason.trimmed.code = 1 := by decide

/-- 14. The same packet, sent again, marked, and trimmed at the last hop: the NACK repeats all three, with code 0x02. -/
example : onTrimmed 4000 40000 4 receiver { arrival 8000 with ce := true, retransmission := true, lastHop := true } =
      some ⟨receiver, 0, some { target := ⟨2, 8000, true⟩, reason := .trimmedLastHop, retransmission := true, choice := some 5 }⟩ ∧
    Reason.trimmedLastHop.code = 2 := by decide

/-- 15. Packet 3 is there already, packet 0 is delivered: a trimmed copy still gets a NACK. The sender decides (case 19). -/
example : onTrimmed 4000 40000 4 receiver (arrival 12000) = some ⟨receiver, 0, some (nackFor 3 12000)⟩ ∧
    onTrimmed 4000 40000 4 receiver (arrival 0) = some ⟨receiver, 0, some (nackFor 0 0)⟩ := by decide

/-- 16. The window. The first missing packet is 2, so packet 5 is the last one inside, and packet 6 gets no NACK. When packet 6 is the
first missing one, packet 2 is the oldest one inside, and packet 1 gets no NACK. -/
example :
    (onTrimmed 4000 40000 4 receiver (arrival 20000)).map (·.reply) = some (some (nackFor 5 20000)) ∧
    (onTrimmed 4000 40000 4 receiver (arrival 24000)).map (·.reply) = some none ∧
    (onTrimmed 4000 40000 4 ⟨6, 6, []⟩ (arrival 8000)).map (·.reply) = some (some (nackFor 2 8000)) ∧
    (onTrimmed 4000 40000 4 ⟨6, 6, []⟩ (arrival 4000)).map (·.reply) = some none := by decide

/-! ## The sender

The same transfer at a fixed 100 Gb/s, a timeout of 50,000 ns and `retry_limit = 2`. The run ends at 1,000,000 ns. -/

def pair : SelectiveSpec.Config :=
  { sender :=
      { mtuBytes := 4000, totalBytes := 40000, rtoNs := 50000, windowBytes := 0, variableWindow := false
        maximumRateBps := 100000000000, initialRateBps := 100000000000, congestionControl := .none }
    ackSizeBytes := 64
    reorderPackets := 4
    retryLimit := 2 }

/-- Packets 0 to 5 are sent, 0 and 1 are acknowledged, and so is 3. The window is full (2 + 4 = 6), so the pair rests. -/
def sender : SelectiveSenderState :=
  { unaOrd := 2, highOrd := 6, acked := [3], pendingRepairs := [], timerGeneration := 4, activeTimer := some ⟨60000, 4⟩
    retryCount := 0, exhausted := false, lastFrameNs := 9000, pacer := .resting, firstSendTimeNs := some 0 }

def rate : Nat := 100000000000

/-- 17. At 20,000 a NACK for packet 4. It is queued, and the pair waits for the card of its host at once: a repair
does not wait for the window, and the turn of the pair came at 9,000 + 320 = 9,320. The timer starts again with the same length,
70,000 for 60,000. The count of retries stays: a NACK is no retry. -/
example : onNack pair rate 20000 1000000 (nackFor 4 16000) sender =
    some ({ sender with pendingRepairs := [4], timerGeneration := 5, activeTimer := some ⟨70000, 5⟩, pacer := .waiting },
      ⟨some 60000, some 70000⟩) := by decide

/-- 18. Then the pair sends exactly packet 4 again, with its 4,000 bytes. -/
example : ((onNack pair rate 20000 1000000 (nackFor 4 16000) sender).bind fun (s, _) =>
      SelectiveSpec.send pair 20000 s).map (·.2.1) =
    some { psn := 16000, bytes := 4000, retransmission := true } := by decide

/-- 19. A NACK for packet 3 or 1, both acknowledged: nothing changes, and no entropy value is blocked. -/
example : onNack pair rate 20000 1000000 (nackFor 3 12000) sender = some (sender, ⟨none, none⟩) ∧
    onNack pair rate 20000 1000000 (nackFor 1 4000) sender = some (sender, ⟨none, none⟩) ∧
    penalized sender (nackFor 3 12000) = none ∧ penalized sender (nackFor 1 4000) = none := by decide

/-- 20. An ACK for packet 4 comes before its repair has left: the repair is taken back. The ACK says: 2 is the first missing packet,
and 3 and 4 are there (bits 1 and 2 of the map from 2 on, so 6). -/
example : ((SelectiveSpec.applyAck pair 21000
      { cackOrd := 2, cackPsn := 8000, triggerOrd := 4, sackBaseOrd := 2, sackBitmap := 6, ceEcho := false }
      { sender with pendingRepairs := [4] }).map fun (s, _) => (s.acked, s.pendingRepairs)) = some ([3, 4], []) := by
  open LeanGuard.Days.RoceSelective in
  have bits : decodeSackBits 2 6 = [3, 4] := by decide
  simp [applyAck, pair, sender, bits, legalAckAnchor, frontierBytes, insertOrd, filterGe, unionOrd, diffOrd, closePrefix,
    closePrefixAux, mem]

/-- 21. **NACKs are no retries.** Packet 2 is the first missing one, and `retry_limit = 2`. Without a timeout, its NACK sends it
again and the timer runs for 50,000 ns. After two timeouts in a row no retry is left, but the NACK still sends it again. The timer
runs for its present value, 4 · 50,000 = 200,000 ns, until 240,000, and the count stays 2. -/
example :
    (onNack pair rate 20000 1000000 (nackFor 2 8000) sender).map
      (fun (s, _) => (s.pendingRepairs, s.retryCount, s.activeTimer.map (·.deadlineNs), s.exhausted)) =
        some ([2], 0, some 70000, false) ∧
    (onNack pair rate 40000 1000000 (nackFor 2 8000) { sender with retryCount := 2 }).map
      (fun (s, _) => (s.pendingRepairs, s.retryCount, s.activeTimer.map (·.deadlineNs), s.exhausted)) =
        some ([2], 2, some 240000, false) := by decide

/-! ## The choice of paths -/

/-- A NACK for packet 4 with entropy value 5. -/
def nack4 (reason : Reason) (ce : Bool) : Nack := { nackFor 4 16000 with reason, target := ⟨4, 16000, ce⟩ }

/-- 22. The four cases of `OnNACK`: a trim before the last hop always reports its value, one at the last hop only with a mark. Without
spraying there is no value. -/
example :
    penalized sender (nack4 .trimmed false) = some 5 ∧ penalized sender (nack4 .trimmed true) = some 5 ∧
    penalized sender (nack4 .trimmedLastHop true) = some 5 ∧ penalized sender (nack4 .trimmedLastHop false) = none ∧
    penalized sender { nack4 .trimmed false with choice := none } = none := by decide

/-- 23. The feedback mode with 8 values and `hold_ns = 1000`: after a trim at 20,000, value 5 is blocked until 21,000, the others are
free. After a trim at the last hop without a mark, all are free. -/
example :
    (onPathFeedback 8 1000 20000 sender (nack4 .trimmed false) .init).map (fun st => (st.blockedUntil 5, st.blockedUntil 4)) =
      some (21000, 0) ∧
    (onPathFeedback 8 1000 20000 sender (nack4 .trimmedLastHop false) .init).map (·.blockedUntil 5) = some 0 := by decide

/-! ## The checks of a scenario -/

def scenario : Scenario :=
  { lossless := false, weightedFair := false, dcqcn := false, data := .tailDrop 2, trimmableMtus := [4096]
    largestData := 4096, largestControl := 64 }

/-- 24. The settings of these cases are accepted, and each refusal has its cause. A trimmed packet of 64 bytes and a pair with packets of
64 bytes do not go together; 65 do. -/
example :
    refusal scenario cfg = none ∧
    refusal { scenario with lossless := true } cfg = some .losslessLinks ∧
    refusal { scenario with weightedFair := true } cfg = some .weightedFairQueue ∧
    refusal { scenario with trimmableMtus := [] } cfg = some .noSelectivePair ∧
    refusal { scenario with dcqcn := true } cfg = some .dcqcnPair ∧
    refusal scenario { cfg with sizeBytes := 63 } = some .sizeTooSmall ∧
    refusal { scenario with trimmableMtus := [4096, 64] } cfg = some .sizeNotSmaller ∧
    refusal { scenario with trimmableMtus := [4096, 65] } cfg = none ∧
    refusal { scenario with data := .tailDrop 0 } cfg = some .unlimitedData ∧
    refusal { scenario with data := ramp, largestData := 8193 } cfg = some .dataNeverFits ∧
    refusal scenario { cfg with trimmedCapacityBytes := 63 } = some .trimmedNeverFits ∧
    refusal scenario { cfg with controlCapacityBytes := 199 } = some .controlTooSmall ∧
    refusal { scenario with largestControl := 265 } cfg = some .controlTooSmall ∧
    refusal scenario { cfg with controlCapacityBytes := 2 ^ 64 } = some .tooLarge := by decide

/-! ## With the mark at departure

`QueueSpec.MarkPoint.departure`, `Proof/Queue/MarkAtDeparture.lean`. -/

/-- 25. The ramp of case 10, a mark from 5,000 bytes on. Data packet 1 leaves 4,096 bytes of data behind: no mark. With a packet of 904
bytes more it leaves 5,000: mark. A trimmed packet that waits leaves first, unmarked, and `leave` is not called for it. If 192 bytes come
into `high` when packet 1 leaves, they do not count: 4,096 stays below 5,000, and so does 4,900, though 4,900 + 192 does not. -/
example :
    let mark (low high : List Packet) := (serve fifo { port low high with busy := none }).bind fun (p, x) =>
      x.map fun x => (x.payload, match x.kind with
        | .data _ => (QueueSpec.MarkPoint.departure.leave ramp (bytesOf p.data) x.asData 0).1.ce
        | _ => x.ce)
    mark [data 1 4096, data 2 4096] [] = some (1, false) ∧
    mark [data 1 4096, data 2 4096, data 3 904] [] = some (1, true) ∧
    mark [data 1 4096, data 2 4096, data 3 904] [header 5] = some (5, false) ∧
    (QueueSpec.MarkPoint.departure.leave ramp (bytesOf (port [data 2 4900] [header 5, header 6, header 7]).data)
      (data 1 4096).asData 0).1.ce = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The thresholds of p. 514 for a bandwidth-delay product of 100,000 bytes, and room for 110,000. -/
def ramp514 : QueueSpec.Policy := .ramp { capacity := 110000, kmin := 20000, kmax := 80000, num := 1, den := 1 }

/-- The next `n` packets of the data queue as they go on the wire: number and mark. -/
def wire (m : QueueSpec.MarkPoint) (u : Nat) : Nat → Port → List (Nat × Bool)
  | 0, _ => []
  | n + 1, p =>
    match serve fifo { p with busy := none } with
    | some (p', some x) => (x.payload, (m.leave ramp514 (bytesOf p'.data) x.asData u).1.ce) :: wire m u n p'
    | _ => []

/-- 26. From the arrival to the wire. 80,000 bytes wait: packet 1 and 19 others (number 2) of 4,000 bytes each. Packet 3 of 4,096 bytes
arrives. The variate is the largest, so only certain marks count. With the mark at arrival, packet 3 sees 84,096 bytes and is
marked. With the option it joins unmarked. Packet 1 then leaves 19 × 4,000 + 4,096 = 80,096 bytes behind and is marked, the next one
76,096 and is not. Packet 3 leaves nothing behind: no mark. -/
example :
    let p := port (data 1 4000 :: List.replicate 19 (data 2 4000)) []
    let run (m : QueueSpec.MarkPoint) := (arrive cfg ramp514 true (2 ^ 64 - 1) p (data 3 4096) m).map fun (p, o) =>
      (o, wire m (2 ^ 64 - 1) 21 p)
    run .arrival = some (.marked, (1, false) :: List.replicate 19 (2, false) ++ [(3, true)]) ∧
    run .departure = some (.queued, (1, true) :: List.replicate 19 (2, false) ++ [(3, false)]) := by
  constructor <;> decide +kernel

end TrimSpec.Examples
