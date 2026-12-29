import Proof.Tcp.Host
import Proof.Queue.Spec

/-!
# Data Center TCP over the Days TCP byte stream

* Bensley et al., [RFC 8257](https://www.rfc-editor.org/rfc/rfc8257)
  (October 2017), §3.1 and §3.2 Figure 1 specify the marking and echo
  endpoints. Section 3.3 steps 1–9 define the byte counters, strict window
  boundary, EWMA and multiplicative response. Sections 3.4–3.5 retain
  conventional growth and loss handling. Sections 4.1–4.2 describe explicit
  configuration and the scaled calculation with gain 1/16.
* [RFC 3168](https://www.rfc-editor.org/rfc/rfc3168) (September 2001),
  §§5, 6.1.1–6.1.5 define CE, ECN negotiation, ECE, CWR and pure ACKs.
  DCTCP replaces the persistent ECE of §6.1.3 with Figure 1.
* RFC 5681 §§3.1–3.2, 4.3 and RFC 6582 §3.2 supply the Reno and NewReno
  transitions in `Spec.lean`. `Host.lean` supplies ACK classification,
  segment selection, timers, ordering and errors. `Stream.lean` supplies the
  received set and the outstanding byte interval.

## Differences from the standard

* A flow selects both endpoints together. There is no handshake, negotiation
  failure, SYN, FIN, RST or CWR packet field. Every data attempt, including a
  retransmission, is markable. Pure ACKs stay Not-ECT. They carry only the
  ECE of the triggering attempt, even at a gap or duplicate. With one immediate
  cumulative ACK per arrival, no delayed ACK survives a CE transition.
* The port uses the existing Q1 step with Kmin = Kmax = K and Pmax = 1.
  It marks at equality in bytes waiting after admission, excluding service.
  Overflow drops first. A sender also accepts paths that never mark.
* Offsets and windows are bytes, starting at zero without wrap. At a given
  nanosecond the ordinary event key orders ACKs before expiry. Only positive
  progress after clipping to SND.NXT contributes, including all bytes of a
  crossing ACK. An ACK exactly at WindowEnd leaves the observation open.
  A final open observation is retained. Sending new bytes follows feedback.
* The integer scale is 65536. All divisions round down at the written point.
  Use the §4.2 reset below 16 and clamp after the update. At a marked close
  the updated estimate reduces the pre-ACK window, in place of growth, to
  at least one MSS. Set ssthresh to that window and restart avoidance with
  zero credit. A nonzero NewReno recovery point or active recovery gives loss
  precedence for that observation. A timeout always uses the loss window.
  Loss leaves the estimate and observation intact.
* Outside loss recovery, with no recovery point pending, the sender cuts
  once when a marked observation closes (RFC 8257 §3.3 steps 4–9).
  Before the close an advancing ACK with ECE leaves the window unchanged
  and one without ECE grows it. After a timeout, until the recovery point
  is passed, an advancing ACK with ECE can grow the window by one MSS.
  Linux and ns-3 cut at the first ACK with ECE and resume growth after the
  data sent before that cut is acknowledged.
* With a one-segment window, RFC 3168 §6.1.2 calls for a wait until the
  retransmission timer expires after an ACK with ECE. Days uses the
  DCTCP response in RFC 8257 §3.3. The sender can send the next segment
  immediately, as in Linux and ns-3.
* A loss after a cut for marks can cause a second cut in the same window
  of data. RFC 8257 §3.5 calls for one reduction across all signals and
  RFC 3168 §6.1.2 says the sender should reduce once. Days TCP v1 keeps
  Reno's loss response because it does not track SND.NXT at the last cut
  for marks. Linux, INET and GeDES also cut twice in this case. The Days
  TCP specification with SACK tracks that boundary and cuts once.
  RFC 8257 §3.5 also requires conventional TCP's response to loss. As
  in Reno, the loss cut uses the smaller of the flight and the window
  without inflation. With SMSS 1000 and alpha 1, a marked ACK of 1000
  bytes cuts cwnd from 20000 to 10000 with 19000 still outstanding.
  A third duplicate or a timeout then sets ssthresh to 5000 (half of
  10000). Halving the outstanding bytes alone would have given 9500.
* The host and stream profiles, including checked capacity, timer errors and
  stale-event rules, apply unchanged. An imported observation must satisfy
  `Window.Valid`. On a valid advance, no word saturates and
  the denominator is positive. For totality outside that domain, additions
  and the scaled fraction saturate and the denominator is at least one.
* The canonical TCP ordering is Reno, CUBIC, DCTCP. The DCTCP route seed
  word is the eight ASCII bytes `TPC_DCTC`, in network order, following
  the Days tag convention in `Proof.FatTree.Spec`.
-/

namespace TcpSpec.Dctcp

/-- Switch configuration. Q1 handles overflow, marking and the persistent CE write. -/
def stepPort (capacity k : ℕ) : QueueSpec.Ramp := ⟨capacity, k, k, 1, 1⟩

/-- Figure 1. A toggle forces an immediate ACK. On a self-loop the ordinary
ACK policy applies. Initially the receiver is in the clear state. -/
def receiver (previous ce ordinaryAck : Bool) : Bool × Option Bool :=
  (ce, if previous != ce || ordinaryAck then some ce else none)

/-- One immediate ACK, with ECE distinct from the IP codepoint of the ACK. -/
def reply (id size frontier : ℕ) (segment : TcpHost.Data) (ce : Bool) : TcpHost.Ack × Bool :=
  (TcpHost.reply id size frontier segment, ce)

def scale : ℕ := 65536

structure Window where
  alpha : ℕ
  stop : ℕ
  acked : ℕ
  marked : ℕ
deriving DecidableEq, Repr

def Window.initial : Window := ⟨scale, 0, 0, 0⟩

def Window.Valid (w : Window) (una nxt : ℕ) : Prop :=
  w.alpha ≤ scale ∧ w.marked ≤ w.acked ∧ w.acked ≤ una ∧ una ≤ w.stop ∧ w.stop ≤ nxt

/-- RFC 8257 §4.2, SCF = 2^16, SHF = 4. -/
def estimate (alpha marked acked : ℕ) : ℕ :=
  let a := if alpha < 16 then 0 else alpha
  let fraction := sat (scale * marked / max 1 acked)
  min scale (a - a / 16 + fraction / 16)

/-- Steps 1–8. The second output requests a response exactly on the close
of a window that contained positively acknowledged ECE bytes. -/
def observe (w : Window) (bytes ack nxt : ℕ) (ece : Bool) : Window × Bool :=
  let total := sat (w.acked + bytes)
  let marked := sat (w.marked + if ece then bytes else 0)
  if w.stop < ack then
    (⟨estimate w.alpha marked total, nxt, 0, 0⟩, decide (0 < marked))
  else ({ w with acked := total, marked }, false)

def reduced (cwnd smss alpha : ℕ) : ℕ :=
  max smss (cwnd * (2 * scale - alpha) / (2 * scale))

structure State where
  reno : Reno
  window : Window
deriving DecidableEq, Repr

def initial (smss : ℕ) : State := ⟨Reno.initial smss, Window.initial⟩

/-- §3.3 step 9 and §§3.4–3.5. A pending recovery point suppresses a cut for marks.

An ACK with ECE never grows the window outside loss recovery. RFC 3168 §6.1.2: "The sending TCP SHOULD NOT increase the
congestion window in response to the receipt of an ECN-Echo ACK packet." RFC 8257 replaces the size of the cut, not this
rule. Such an ACK still ends a series of duplicate ACKs, as each ACK of new data does. -/
def progress (s : State) (bytes ack nxt : ℕ) (ece : Bool) : State :=
  let (w, congested) := observe s.window bytes ack nxt ece
  let r := s.reno
  if congested ∧ r.recover = 0 ∧ r.phase ≠ .recovery then
    let c := reduced r.cwnd r.smss w.alpha
    ⟨{ r with cwnd := c, ssthresh := c, phase := .avoidance, dupacks := 0, counted := 0 }, w⟩
  else if ece ∧ r.recover = 0 ∧ r.phase ≠ .recovery then ⟨{ r with dupacks := 0 }, w⟩
  else ⟨r.newAck bytes ack, w⟩

def duplicate (s : State) (flight high : ℕ) : State × Bool :=
  let (r, fast) := s.reno.dupAck flight high
  (⟨r, s.window⟩, fast)

def expiry (s : State) (flight high : ℕ) : State := ⟨s.reno.timeout flight high, s.window⟩

/-- Every ACK, including stale and clipped ACKs. The flag is the host's
fast retransmit decision. The host uses the resulting window for its fill. -/
def feedback (s : State) (una nxt ack now echo : ℕ) (ece : Bool) : State × Bool :=
  match TcpHost.feedback una nxt ack now echo ece with
  | some (.progress n _ _ edge bit) => (progress s n edge nxt bit, false)
  | some (.duplicate flight high) => duplicate s flight high
  | _ => (s, false)

end TcpSpec.Dctcp
