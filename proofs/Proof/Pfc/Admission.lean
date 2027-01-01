import DaysExecutor.Image
import LeanGuard.Days.LinkState

/-!
# Admission of a Days PFC ingress monitor

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§36.1.3 and 36.2.1, describes the per-priority pause request and its
initiator. Informative Annex O, §§O.1–O.2, explains why the initiator
needs space for traffic arriving while its peer reacts. The precise
buffer calculation depends on the implementation.

## Differences from the standard

* Days checks one monitor per controlled input link and downstream egress.
  It counts only packets still waiting there. Bytes already in service
  have left the monitor.
* Days uses edge-triggered XOFF and XON, with a dedicated reverse lane
  for each monitor's 64-byte control frames. There are no pause timers,
  refreshes or quanta on the wire. Zero XOFF disables a priority. A zero
  pause-quanta configuration entry also disables it at lowering.
* Days reserves for one crossing frame, line-rate delivery during forward
  propagation and the reverse control delay, and one final nonpreemptive
  frame. An enabled priority with a zero frame bound needs no reserve.
  Provisioning a monitor does not guarantee space in the shared queue.

## Days sources and scope

* `docs/content/docs/network/pfc.mdx`, “Step by step” and “Keys”, defines the
  eight priorities, waiting bytes, thresholds and headroom inequality.
* days-gpu `evidence/P10c/pfc-design.md`, “Threshold and occupancy
  transitions” and “Headroom derivation”, defines the disabled state,
  hysteresis, link-wide frame bound across branches and checked 128-bit
  reaction calculation. `LeanGuard.Days.LinkState`, “invalid PFC monitor
  state”, specifies the replay cut on each side of the hysteresis band.

The reverse delay includes serialization and propagation. The inventory
contains just the waiting frames received over this link, with their
resolved data or feedback priorities. The reachable bound is supplied
per priority for this link. It can be lower than the configured frame
bound of an imported checkpoint. Link selection, packet lookup and the
derivation of the reachable bounds are separate inputs to this verdict.
-/

namespace PfcControl.Admission

open LeanGuard.Days.LinkReplay

structure Reaction where
  rateBps : Nat
  propagationNs : Nat
  reverseDelayNs : Nat
  deriving DecidableEq, Repr

def Reaction.numerator (r : Reaction) : Nat :=
  r.rateBps * (r.propagationNs + r.reverseDelayNs)

def Reaction.lineBytes (r : Reaction) : Nat :=
  DaysExecutor.ceilDiv r.numerator 8000000000

/-- A monitor has a single checked reaction budget for all eight priorities.
The numerator must fit together with the rounding allowance. -/
def Reaction.fits (r : Reaction) : Bool :=
  decide (r.numerator + 7999999999 < 2 ^ 128)

structure Frame where
  priority : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def waitingBytes (waiting : List Frame) (p : Nat) : Nat :=
  ((waiting.filter fun f => f.priority == p).map Frame.bytes).sum

/-- Worst-case bytes above XOFF. At least one byte of the crossing frame
is needed to reach the threshold itself. -/
def reserve (frame wire : Nat) : Nat :=
  if frame = 0 then 0 else frame - 1 + wire + frame

/-- The two legal histories overlap strictly between XON and XOFF. -/
def validPriority (m : Monitor) (waiting reachable wire : Nat) : Bool :=
  if m.xoff = 0 then
    decide (m.xon = 0 ∧ m.capacity = 0 ∧ m.frame = 0 ∧ m.occupancy = 0 ∧ m.asserted = false)
  else
    decide (m.occupancy = waiting ∧ m.occupancy ≤ m.capacity ∧
      m.xon < m.xoff ∧ m.xoff + reserve m.frame wire ≤ m.capacity ∧
      reachable ≤ m.frame ∧
      (if m.asserted then m.xon < m.occupancy else m.occupancy < m.xoff))

def accepts (r : Reaction) (monitors : Nat → Monitor) (reachable : Nat → Nat)
    (waiting : List Frame) : Bool :=
  r.fits && (List.range 8).all fun p =>
    validPriority (monitors p) (waitingBytes waiting p) (reachable p) r.lineBytes

end PfcControl.Admission
