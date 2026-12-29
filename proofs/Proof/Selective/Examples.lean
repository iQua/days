import Proof.Selective.Spec

/-!
# Worked cases of the retransmission timeout of selective recovery

UE 1.0.2 §3.5.12.7: `RTO_TIMER = RTO_INIT_TIME * 2^retry_count`, and §3.5.15.3: a NACK starts the timer again "without exponential
increase". Worked out by hand. They are test vectors for Days and ns.py.

The first timeout is the one of UE's own example, 30 µs. A pair sends 10 packets of 4,000 bytes at 100 Gb/s. Packets 0 to 3 have
left, packet 0 at time 0, and no ACK has come. So the timer runs until 30,000 ns.
-/

namespace SelectiveSpec.Examples

open LeanGuard.Days.Roce

def rate : Nat := 100000000000
def stop : Nat := 10 ^ 18

def pair (limit : Nat) : Config :=
  { sender :=
      { mtuBytes := 4000, totalBytes := 40000, rtoNs := 30000, windowBytes := 0, variableWindow := false
        maximumRateBps := rate, initialRateBps := rate, congestionControl := .none }
    ackSizeBytes := 64
    reorderPackets := 4
    retryLimit := limit }

/-- The reorder window is full (0 + 4), so the pair rests. -/
def sender : SelectiveSenderState :=
  { initialSender 0 false with
    highOrd := 4, timerGeneration := 1, activeTimer := some ⟨30000, 1⟩, lastFrameNs := 960, pacer := .resting
    firstSendTimeNs := some 0 }

/-- The timer expires at its deadline. -/
def expire (limit : Nat) (s : SelectiveSenderState) : SelectiveSenderState :=
  match s.activeTimer with
  | some t => (onTimeout (pair limit) rate t.deadlineNs stop t.generation s).1
  | none => s

/-- The same `n` times in a row. -/
def expiries (limit : Nat) : Nat → SelectiveSenderState → SelectiveSenderState
  | 0, s => s
  | n + 1, s => expiries limit n (expire limit s)

/-- The timeouts in a row, the deadline, and whether the pair has given up. -/
def shows (s : SelectiveSenderState) : Nat × Option Nat × Bool :=
  (s.retryCount, s.activeTimer.map (·.deadlineNs), s.exhausted)

def nackAt (limit now target : Nat) (s : SelectiveSenderState) : Option SelectiveSenderState :=
  (onNack (pair limit) rate now stop { targetOrd := target, targetPsn := 4000 * target, ceEcho := false } s).map (·.1)

/-! ## Expiries in a row -/

/-- 1. Three expiries, at 30, 90 and 210 µs. The timer runs for 60, 120 and 240 µs after them. -/
example : shows sender = (0, some 30000, false) ∧ shows (expiries 8 1 sender) = (1, some 90000, false) ∧
    shows (expiries 8 2 sender) = (2, some 210000, false) ∧ shows (expiries 8 3 sender) = (3, some 450000, false) := by
  decide +kernel

/-- 2. `retry_limit = 8`. The eighth expiry is at 255 × 30 = 7,650 µs and sends everything again. The ninth is at 511 × 30 =
15,330 µs: the pair gives up. -/
example : shows (expiries 8 7 sender) = (7, some 7650000, false) ∧ shows (expiries 8 8 sender) = (8, some 15330000, false) ∧
    shows (expiries 8 9 sender) = (8, none, true) ∧ (expiries 8 9 sender).pendingRepairs = [] := by decide +kernel

example : (expiries 8 1 sender).pendingRepairs = [0, 1, 2, 3] := by
  change LeanGuard.Days.RoceSelective.diffOrd [0, 1, 2, 3] [] = _
  simp [LeanGuard.Days.RoceSelective.diffOrd]

/-- 3. `retry_limit = 100,000`. The pair is not refused. After 40 expiries, 381 days have passed and the next deadline is at
`(2^41 - 1) × 30` µs, about two years. The state is valid: every number has room in 64 bits. The largest limit is valid too. -/
example : validConfig (pair 100000) = true ∧ validConfig (pair (2 ^ 32 - 1)) = true ∧
    shows (expiries 100000 40 sender) = (40, some ((2 ^ 41 - 1) * 30000), false) ∧
    (2 ^ 41 - 1) * 30000 = 65970697666530000 ∧
    validSenderState (pair 100000) { expiries 100000 40 sender with pendingRepairs := [] } = true := by decide +kernel

/-! ## An ACK in between -/

/-- The pair after two expiries, when the four packets have left again. -/
def twice : SelectiveSenderState := { expiries 8 2 sender with pendingRepairs := [] }

example : shows twice = (2, some 210000, false) ∧ twice.unaOrd = 0 ∧ twice.highOrd = 4 ∧ twice.acked = [] := by decide +kernel

/-- An ACK: `first` is the first missing packet, `trigger` the packet that it answers. It has no other evidence. -/
def ackOf (first trigger : Nat) : SelectiveAck :=
  { cackOrd := first, cackPsn := 4000 * first, triggerOrd := trigger, sackBaseOrd := first, sackBitmap := 0, ceEcho := false }

open LeanGuard.Days.RoceSelective in
/-- What the three ACKs of the cases below do at 100 µs, before the sender looks at its turn. -/
theorem acks :
    SelectiveSpec.applyAck (pair 8) 100000 (ackOf 1 0) twice =
      some ({ twice with unaOrd := 1, timerGeneration := 4, activeTimer := some ⟨130000, 4⟩, retryCount := 0 },
        ⟨some 210000, some 130000⟩) ∧
    SelectiveSpec.applyAck (pair 8) 100000 (ackOf 0 2) twice = some ({ twice with acked := [2] }, ⟨none, none⟩) ∧
    SelectiveSpec.applyAck (pair 8) 100000 (ackOf 4 3) twice =
      some ({ twice with unaOrd := 4, timerGeneration := 4, activeTimer := none, retryCount := 0 }, ⟨some 210000, none⟩) := by
  have state : twice = { sender with
      timerGeneration := 3, activeTimer := some ⟨210000, 3⟩, retryCount := 2, pacer := twice.pacer } := by rfl
  have bits : ∀ base, decodeSackBits base 0 = [] := by intro base; simp [decodeSackBits]; rfl
  rw [state]
  simp [applyAck, ackOf, pair, sender, initialSender, bits, legalAckAnchor, frontierBytes, insertOrd, filterGe, unionOrd,
    diffOrd, closePrefix, closePrefixAux, mem]

/-- The sender after an ACK at 100 µs. -/
def ackAt (first trigger : Nat) : Option SelectiveSenderState :=
  (onAck (pair 8) rate 100000 stop (ackOf first trigger) twice).map (·.1)

/-- 4. After two expiries, the ACK of packet 0 comes at 100 µs. Packet 1 is now the first missing one: no expiry counts any more,
and the timer runs for the first value, until 130 µs. When it expires, it runs for 60 µs, until 190 µs. -/
example : (ackAt 1 0).map shows = some (0, some 130000, false) ∧
    (ackAt 1 0).map (fun s => shows (expire 8 s)) = some (1, some 190000, false) := by
  simp only [ackAt, onAck, acks.1]; decide +kernel

/-- 5. After two expiries, the ACK of packet 2 comes at 100 µs. Packet 0 is still missing: the count and the timer stay. -/
example : (ackAt 0 2).map shows = some (2, some 210000, false) := by
  simp only [ackAt, onAck, acks.2.1]; decide +kernel

/-- 6. After two expiries, an ACK at 100 µs says that packets 0 to 3 are all there. The timer stops. Packet 4 leaves at 101 µs and
starts it with the first value, until 131 µs. -/
example : (ackAt 4 3).map shows = some (0, none, false) ∧
    ((ackAt 4 3).bind (send (pair 8) 101000)).map (fun (s, e, d) => (shows s, e.psn, d)) =
      some ((0, some 131000, false), 16000, some 131000) := by
  simp only [ackAt, onAck, acks.2.2]; decide +kernel

/-! ## A NACK in between -/

/-- 7. After two expiries, a NACK for packet 0, the first missing one, comes at 100 µs. The present value is 120 µs, so the timer
runs until 220 µs. The count stays 2, and the next expiry doubles as if no NACK had come: 220 + 240 = 460 µs. -/
example : (nackAt 8 100000 0 twice).map shows = some (2, some 220000, false) ∧
    (nackAt 8 100000 0 twice).map (fun s => shows (expire 8 s)) =
      some (3, some 460000, false) := by decide +kernel

/-- 8. The same for a NACK for packet 2, which is not the first missing one. Only packet 2 is sent again. -/
example : (nackAt 8 100000 2 twice).map shows = some (2, some 220000, false) ∧
    (nackAt 8 100000 2 twice).map (·.pendingRepairs) = some [2] := by decide +kernel

/-- 9. **NACKs are no retries.** With `retry_limit = 1`, five NACKs for packet 0 come at 10, 11, 12, 13 and 14 µs, each for its
last copy. The pair goes on, with the first value of the timer: 14 + 30 = 44 µs. The first expiry is at 44 µs, and the second,
at 104 µs, ends the pair. -/
example :
    let after := [10000, 11000, 12000, 13000, 14000].foldl
      (fun s now => s.bind fun s => nackAt 1 now 0 { s with pendingRepairs := [] }) (some sender)
    after.map shows = some (0, some 44000, false) ∧
    after.map (fun s => shows (expiries 1 1 s)) = some (1, some 104000, false) ∧
    after.map (fun s => shows (expiries 1 2 s)) = some (1, none, true) := by decide +kernel

/-- 10. The NACK of case 7 replaces the timer. The old one, with the deadline 210 µs and generation 3, does nothing. -/
example : (nackAt 8 100000 0 twice).map
    (fun s => shows (onTimeout (pair 8) rate 210000 stop 3 s).1) = some (2, some 220000, false) := by decide +kernel

end SelectiveSpec.Examples
