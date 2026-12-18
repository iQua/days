import Proof.EcmpRoute.Tables
import Proof.EcmpRoute.Priority

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute.scenario.ids RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.hostLp ExpectedHop materializeHops checkPriorities
  from LeanGuard.Days.EcmpEventLog

def reversed (s : Slice U32) : Slice U32 :=
  Slice.from s.val.reverse (by rw [List.length_reverse]; exact s.property)

theorem checked_reverse (src dst : U64) (s : Slice U32) (ids : StableIds) (f : VerifiedFabric)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max)
    (unique : UniqueKeys ids) (source : HostEntry ids f src)
    (entries : LinkEntries ids f (pathEdges dst src s.val.reverse)) :
    ∃ route hops, image_route dst src (reversed s) ids = ok route ∧
      materializeHops f dst.val src.val (switchIds s.val).reverse = .ok hops ∧
      route.val.map UScalar.val = routeIds hops := by
  have h : (reversed s).val = s.val.reverse := by simp [reversed]
  have switched : switchIds (reversed s).val = (switchIds s.val).reverse := by
    simp [h, switchIds]
  rw [← switched]
  exact checked_path dst src (reversed s) ids f (by simpa [h] using nonempty)
    (by simpa [h] using room) unique source (by rwa [h])

/-- The routed-flow row conditions in checkRoutes. This is the join after
    computing the switch path, before any packet service checks. -/
def rowChecks (f : VerifiedFabric) (decl : FlowDecl) (id : Nat) (row : RunFlow)
    (forward backward : _root_.Array ExpectedHop) : Prop :=
  (id == decl.flowId && (VerifiedFabric.hostLp f).get? decl.srcHost == some row.source &&
    (VerifiedFabric.hostLp f).get? decl.dstHost == some row.target) = true ∧
  checkPriorities decl row = .ok () ∧
  (row.route == routeIds forward && row.reverse == routeIds backward) = true

/-- Fix the nonempty switch path chosen upstream. The actual image helpers
    then produce precisely the six fields checked for a routed fat-tree row.
    The declared key supplies the data priority when it carries one. -/
theorem routed_row_iff (src dst : U64) (s : Slice U32) (ids : StableIds) (f : VerifiedFabric)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max) (unique : UniqueKeys ids)
    (source : HostEntry ids f src) (target : HostEntry ids f dst)
    (forward : LinkEntries ids f (pathEdges src dst s.val))
    (backward : LinkEntries ids f (pathEdges dst src s.val.reverse))
    (t : TrafficKey) (p : U8) (rs : Slice RoceTrafficKey)
    (decl : FlowDecl) (id : Nat) (row : RunFlow) (k : TrafficKindInputs)
    (srcHost : decl.srcHost = src.val) (dstHost : decl.dstHost = dst.val)
    (selected : trafficKind rs t.kind = some k)
    (kind : decl.traffic.map TrafficInputs.kind = some k)
    (data : declared decl.key row.priority = p.val) :
    ∃ a b q out back outgoing incoming,
      ids.node (.Host src) = ok a ∧ ids.node (.Host dst) = ok b ∧
      TrafficKey.feedback_priority t p rs = ok q ∧
      image_route src dst s ids = ok out ∧ image_route dst src (reversed s) ids = ok back ∧
      materializeHops f decl.srcHost decl.dstHost (switchIds s.val) = .ok outgoing ∧
      materializeHops f decl.dstHost decl.srcHost (switchIds s.val).reverse = .ok incoming ∧
      (rowChecks f decl id row outgoing incoming ↔
        id = decl.flowId ∧ p.val < 8 ∧ row = ⟨a.val, b.val, p.val, q.val,
          out.val.map UScalar.val, back.val.map UScalar.val⟩) := by
  obtain ⟨a, sa, ha⟩ := host_entry ids f src unique source
  obtain ⟨b, sb, hb⟩ := host_entry ids f dst unique target
  obtain ⟨q, fb, priority⟩ := priorities_iff t p rs decl row k selected kind data
  obtain ⟨out, hops, send, left, fwd⟩ := checked_path src dst s ids f nonempty room unique target forward
  obtain ⟨back, rev, recv, right, revIds⟩ := checked_reverse src dst s ids f nonempty room unique source backward
  rw [srcHost, dstHost]
  refine ⟨a, b, q, out, back, hops, rev, sa, sb, fb, send, recv, left, right, ?_⟩
  unfold rowChecks
  rw [priority, srcHost, dstHost, ha, hb, fwd, revIds]
  cases row
  simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, RunFlow.mk.injEq]
  grind

end EcmpRouteProof
