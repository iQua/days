import Proof.Tcp.Dctcp

/-! # Losses in Reno, CUBIC and DCTCP

SMSS is 1000 bytes unless stated otherwise. `check` takes the flight and
SND.NXT in bytes, the expected Reno and DCTCP threshold in bytes, the CUBIC
threshold in nanosegments and its prior window in segments. It checks the
entire timeout reset, including DCTCP's unchanged observation. -/

namespace TcpSpec.TimeoutExamples

private def check (r : Reno) (c : Cubic) (d : Dctcp.State)
    (flight high bytes scaled prior : ℕ) : Bool :=
  let reno := { Reno.initial 1000 with cwnd := 1000, ssthresh := bytes, recover := high }
  let cubic := { Cubic.initial 1000 with
    ssthresh := scaled, recover := high, prior := prior * seg, srtt := c.srtt }
  r.timeout flight high == reno && c.timeout flight high == cubic &&
    Dctcp.expiry d flight high == { d with reno }

private def dctcp (r : Reno) : Dctcp.State :=
  { reno := r, window := { alpha := 32768, stop := 20000, acked := 0, marked := 0 } }

-- Third duplicate after recovery. Reno has 434 segments outstanding
-- but covers only 32.5. Half of 32.5 is 16.25, plus 3 for the duplicates.
example :
    let s := { Reno.initial 1000 with
      phase := .avoidance, cwnd := 32500, ssthresh := 32500, dupacks := 2 }
    let (r, fast) := s.dupAck 434000 534000
    fast ∧ r.ssthresh = 16250 ∧ r.cwnd = 19250 ∧ r.recover = 534000 := by decide +kernel

-- CUBIC covers 46.2 of 129 segments. The cut gives 46.2 × 0.7 = 32.34.
-- Fast convergence sets W_max to 46.2 × 0.85 = 39.27.
example :
    let s := { Cubic.initial 1000 with
      phase := .avoidance, cwnd := 46200000000, ssthresh := 46200000000,
      wmax := 66870000000, dupacks := 2 }
    let (c, fast) := s.dupAck 129000 229000
    fast ∧ c.ssthresh = 32340000000 ∧ c.cwnd = 35340000000 ∧
      c.prior = 46200000000 ∧ c.wmax = 39270000000 ∧ c.recover = 229000 := by decide +kernel

-- A fractional byte cannot count towards either cut. The 6.9993-segment
-- window covers 6999 bytes, but the prior window retains the fraction.
example :
    let s := { Cubic.initial 1000 with
      phase := .avoidance, cwnd := 6999300000, ssthresh := 6999300000, dupacks := 2 }
    let c := (s.dupAck 7000 27000).1
    let t := s.timeout 7000 27000
    c.ssthresh = 4899300000 ∧ t.ssthresh = 4899300000 ∧
      c.prior = 6999300000 ∧ t.prior = 6999300000 := by decide +kernel

-- A flight below or exactly at cwnd counts in full on either loss signal.
private def covered (flight bytes scaled : ℕ) : Bool :=
  let r := { Reno.initial 1000 with cwnd := 10000, dupacks := 2 }
  let c := { Cubic.initial 1000 with cwnd := 10 * seg, dupacks := 2 }
  let d := { Dctcp.initial 1000 with reno := r }
  (r.dupAck flight flight).1.ssthresh == bytes &&
    (c.dupAck flight flight).1.ssthresh == scaled &&
    (Dctcp.duplicate d flight flight).1.reno.ssthresh == bytes &&
    check r c d flight flight bytes scaled 10

example : covered 7000 3500 4900000000 := by decide +kernel
example : covered 10000 5000 7000000000 := by decide +kernel

-- A fully marked observation keeps alpha at 1. ACK 1000 cuts 20000 to
-- 10000 with 19000 outstanding. A loss then halves 10000 to 5000.
example :
    let r := { Reno.initial 1000 with cwnd := 20000 }
    let s := Dctcp.progress { Dctcp.initial 1000 with reno := r } 1000 1000 20000 true
    let a := (Dctcp.duplicate s 19000 20000).1
    let b := (Dctcp.duplicate a 19000 20000).1
    let (d, fast) := Dctcp.duplicate b 19000 20000
    let t := Dctcp.expiry s 19000 20000
    s.window.alpha = 65536 ∧ s.reno.cwnd = 10000 ∧ s.reno.ssthresh = 10000 ∧
      fast ∧ d.reno.ssthresh = 5000 ∧ d.reno.cwnd = 8000 ∧
      t.reno.ssthresh = 5000 ∧ t.reno.cwnd = 1000 := by decide +kernel

-- The two-segment floor can still put the epoch above W_max.
-- Fast convergence gives 2 × 0.85 = 1.7, so K is zero at the full ACK.
example :
    let s := { Cubic.initial 1000 with
      phase := .avoidance, cwnd := 2 * seg, ssthresh := 2 * seg, wmax := 3 * seg, dupacks := 2 }
    let c := (s.dupAck 4000 4000).1.newAck 4000 1 1 4000
    c.cwnd = 2 * seg ∧ c.wmax = 1700000000 ∧ c.k = 0 := by decide +kernel

-- Fast retransmit at a flight of 20000 cuts the window to 10 or 14
-- segments. The third duplicate adds three segments and each later one adds one.
private def reno (duplicates : ℕ) : Reno :=
  { Reno.initial 1000 with
    phase := .recovery, recover := 20000, dupacks := duplicates,
    cwnd := 10000 + duplicates * 1000, ssthresh := 10000 }

private def cubic (duplicates : ℕ) : Cubic :=
  { Cubic.initial 1000 with
    phase := .recovery, recover := 20000, dupacks := duplicates,
    cwnd := (14 + duplicates) * seg, ssthresh := 14 * seg, wmax := 20 * seg, prior := 20 * seg }

-- 1. The retransmission is lost. At duplicate 3 and after sending 40000
-- more bytes the same cuts apply, 10000 / 2 and 14 × 0.7.
example : check (reno 3) (cubic 3) (dctcp (reno 3)) 20000 20000 5000 9800000000 14 := by decide +kernel
example : check (reno 50) (cubic 50) (dctcp (reno 50)) 60000 60000 5000 9800000000 14 := by decide +kernel

-- A partial ACK of 15000 leaves 5000 in flight and keeps fast recovery.
-- Reno deflates to one SMSS, CUBIC to three. Both use the smaller flight.
example :
    let r := (reno 3).newAck 15000 15000
    let c := (cubic 3).newAck 15000 1 1 15000
    let d := Dctcp.progress (dctcp (reno 3)) 15000 15000 20000 true
    r.cwnd = 1000 ∧ c.cwnd = 3 * seg ∧ check r c d 5000 20000 2500 3500000000 14 := by decide +kernel

-- CUBIC bounds the flight in whole bytes. 6.9993 segments give 6999
-- bytes, so the second cut gives 4.8993 segments.
example :
    let s := { Cubic.initial 1000 with cwnd := 10 * seg, dupacks := 2 }
    let c := (s.dupAck 9999 9999).1
    c.ssthresh = 6999300000 ∧ (c.timeout 9999 9999).ssthresh = 4899300000 := by decide +kernel

private def rtoReno := (reno 50).timeout 60000 60000
private def rtoCubic := (cubic 50).timeout 60000 60000
private def rtoDctcp := Dctcp.expiry (dctcp (reno 50)) 60000 60000

-- 2. ACK 1000 after the timeout changes the missing segment. The window
-- is now two segments, so both cuts hit the floor even with 59000 outstanding.
example :
    let r := rtoReno.newAck 1000 1000
    let c := rtoCubic.newAck 1000 1 1 1000
    let d := Dctcp.progress rtoDctcp 1000 1000 60000 true
    check r c d 59000 60000 2000 2000000000 2 := by decide +kernel

-- With 15000 outstanding, cwnd 6000 gives 3000 or 4200 bytes.
example :
    let r := { Reno.initial 1000 with cwnd := 6000, ssthresh := 9000, recover := 20000 }
    let c := { Cubic.initial 1000 with cwnd := 6 * seg, ssthresh := 9 * seg, recover := 20000 }
    check r c (dctcp r) 15000 20000 3000 4200000000 6 := by decide +kernel

-- SND.UNA = 19000 is below recover even though SND.NXT has passed it.
-- The 8000 bytes in flight would give 4000 or 5600. Both stay at 3000.
example :
    let r := { Reno.initial 1000 with
      phase := .avoidance, cwnd := 8000, ssthresh := 3000, recover := 20000 }
    let c := { Cubic.initial 1000 with
      phase := .avoidance, cwnd := 8 * seg, ssthresh := 3 * seg, recover := 20000 }
    check r c (dctcp r) 8000 27000 3000 3000000000 8 := by decide +kernel

-- 3. Two expiries of the same segment hold 5000 and 9.8 segments,
-- even if a duplicate intervenes.
example : check rtoReno rtoCubic rtoDctcp 60000 60000 5000 9800000000 14 := by decide +kernel
example :
    check (rtoReno.dupAck 60000 60000).1 (rtoCubic.dupAck 60000 60000).1
      (Dctcp.duplicate rtoDctcp 60000 60000).1 60000 60000 5000 9800000000 14 := by decide +kernel

-- CUBIC sent 20 segments before recovery. After 1000 duplicate ACKs
-- cwnd is 1014 segments. Both expiries remember 14 and hold the cut at 9.8.
example :
    let s := cubic 1000
    let first := s.timeout 1014000 1014000
    let second := first.timeout 1014000 1014000
    s.cwnd = 1014 * seg ∧ first.prior = 14 * seg ∧ second.prior = 14 * seg ∧
      first.ssthresh = 9800000000 ∧ second.ssthresh = 9800000000 := by decide +kernel

-- 4. An ordinary expiry with 1490 segments outstanding cuts from 63.
-- Reno halves it to 31.5, CUBIC takes 70% to get 44.1 and remembers 63.
example :
    let r := { Reno.initial 1000 with phase := .avoidance, cwnd := 63000, ssthresh := 63000 }
    let c := { Cubic.initial 1000 with phase := .avoidance, cwnd := 63 * seg, ssthresh := 63 * seg }
    check r c (dctcp r) 1490000 1490000 31500 44100000000 63 := by decide +kernel

-- At SND.UNA = recover an ordinary cut from 10 may exceed the old
-- threshold of 3. Treating equality as below recover would keep 3.
example :
    let r := { Reno.initial 1000 with
      phase := .avoidance, cwnd := 10000, ssthresh := 3000, recover := 20000 }
    let c := { Cubic.initial 1000 with
      phase := .avoidance, cwnd := 10 * seg, ssthresh := 3 * seg, recover := 20000 }
    check r c (dctcp r) 10000 30000 5000 7000000000 10 := by decide +kernel

-- CUBIC's initial one-segment window does not identify a repeat.
example : check (Reno.initial 1000) (Cubic.initial 1000) (Dctcp.initial 1000)
    1000 1000 2000 2000000000 1 := by decide +kernel

-- The full ACK leaves recover = SND.UNA = 20000. Of the 40000 remaining
-- bytes the deflated windows cover only 10000 and 14000 respectively.
example :
    let r := (reno 50).newAck 20000 20000
    let c := (cubic 50).newAck 20000 1 1 20000
    let d := Dctcp.progress (dctcp (reno 50)) 20000 20000 60000 false
    r.recover = 20000 ∧ c.recover = 20000 ∧ d.reno.recover = 20000 ∧
      check r c d 40000 60000 5000 9800000000 14 := by decide +kernel

-- An imported one-byte segment before ten full segments can defeat the
-- history inference. At this SMSS, ACK 1 adds zero nanosegments. The
-- controller is identical to one that first timed out at SND.UNA = 1.
example :
    let c := { Cubic.initial 2000000000 with cwnd := 11 * seg, srtt := 1 }
    let advanced := (c.timeout 20000000001 20000000001).newAck 1 1 1 1
    let repeated := c.timeout 20000000000 20000000001
    advanced = repeated ∧ advanced.cwnd = seg ∧ advanced.ssthresh = 7 * seg := by decide +kernel

end TcpSpec.TimeoutExamples
