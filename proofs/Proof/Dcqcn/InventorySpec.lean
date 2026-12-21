import Proof.Dcqcn.CoverageSpec

/-!
# Unreliable DCQCN obligations at a checkpoint

Zhu et al., “Congestion Control for Large-Scale RDMA Deployments”,
SIGCOMM 2015 §3.1, notification point algorithm. A marked data arrival
can trigger one CNP. RFC 3168 §5 describes the CE indication in transit.
The sender budget uses the grid and bucket of CoverageSpec, including
its independent RemainingTicks, Packets and Allocations relations.

## Differences from the standard

* Days counts explicit reverse packets. The notification interval and
  drops can suppress replies. The allocation upper bound charges every
  issued data occurrence once, even if it has already passed the last
  marking opportunity. A timer's unissued descriptor is still a send
  opportunity, so it cannot also count as data in transit.
* A marked resident or a remaining marking opportunity keeps the reverse
  route live, even when the source has stopped. A queue that the packet
  has already entered cannot make a new marking decision for it.
* Hosts share a sequence space across their receivers. Existing CNPs
  consume delivery capacity but already have payload identities.
-/

namespace DcqcnHostSpec

/-- The in-flight occurrences of one flow, identified by payload.
Distinct delivery is a premise on the execution, not a set conversion. -/
structure Cut where
  data : List ℕ
  feedback : List ℕ

/-- A single receiver's contribution to fresh host allocations. -/
def Cut.replies (cut : Cut) (sends : ℕ) : ℕ :=
  (DataBudget.mk cut.data.length sends).capacity

/-- All reverse traffic that may still arrive, including prior replies. -/
def Cut.reverse (cut : Cut) (sends : ℕ) : ℕ :=
  cut.feedback.length + cut.replies sends

/-- Sum the independent per-receiver obligations in the host's sequence space. -/
def hostBudget (other : ℕ) (receivers : List ℕ) (replies : ℕ → ℕ) : ℕ :=
  other + (receivers.map replies).sum

end DcqcnHostSpec
