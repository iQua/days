import Std

/-!
# Packet obligations at a checkpoint

Days counts every issued data occurrence in a flow. Each resident data packet and
each possible new packet can elicit one reply. This is an upper bound because of
drops and the ACK policy. Feedback in flight already has a payload ID and still
needs reverse delivery capacity.
-/

namespace DcqcnHostSpec

/-- The in-flight occurrences of one flow, identified by payload.
Distinct delivery is a premise on the execution, not a set conversion. -/
structure Cut where
  data : List Nat
  feedback : List Nat

/-- A single receiver's contribution to fresh host allocations. -/
def Cut.replies (cut : Cut) (sends : Nat) : Nat :=
  cut.data.length + sends

/-- All reverse traffic that may still arrive, including prior replies. -/
def Cut.reverse (cut : Cut) (sends : Nat) : Nat :=
  cut.feedback.length + cut.replies sends

end DcqcnHostSpec
