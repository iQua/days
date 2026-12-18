import Proof.Event.Key
import Proof.Words
import DaysExecutor.Transition

namespace EventProof

open Aeneas Aeneas.Std Result RustEvent.event RustEvent.model RustEvent.scalar

def role : NodeKind → DaysExecutor.NodeKind
  | .Host => .host
  | .Switch => .switch

/-- Recover the abstract role and event from the concrete selected body. -/
def handler : TransitionHandler → DaysExecutor.NodeKind × DaysExecutor.EventKind
  | .HostPacketArrival => (.host, .packetArrival)
  | .HostTxReady => (.host, .txReady)
  | .HostTxComplete => (.host, .txComplete)
  | .HostRemoteArrival => (.host, .remoteArrival)
  | .HostRetransmissionTimeout => (.host, .retransmissionTimeout)
  | .HostPacingTimer => (.host, .pacingTimer)
  | .SwitchTxReady => (.switch, .txReady)
  | .SwitchTxComplete => (.switch, .txComplete)
  | .SwitchRemoteArrival => (.switch, .remoteArrival)

theorem handler_iff (n : NodeKind) (k : EventKind) (h : TransitionHandler) :
    resolve_transition n k = ok (some h) ↔ handler h = (role n, kind k) := by
  cases n <;> cases k <;> cases h <;>
    simp [resolve_transition, handler, role, kind]

theorem supported_iff (n : NodeKind) (k : EventKind) :
    (∃ h, resolve_transition n k = ok (some h)) ↔ DaysExecutor.roleSupports (role n) (kind k) := by
  cases n <;> cases k <;>
    simp [resolve_transition, role, kind, DaysExecutor.roleSupports]

theorem unsupported_iff (n : NodeKind) (k : EventKind) :
    resolve_transition n k = ok none ↔ ¬ DaysExecutor.roleSupports (role n) (kind k) := by
  cases n <;> cases k <;>
    simp [resolve_transition, role, kind, DaysExecutor.roleSupports]

/-- The three named branches followed by the host-only branch at
    LinkReplay.lean:361–410, on the actual event writer's vocabulary. -/
def replayAllows (host : Bool) (label : String) : Bool :=
  label == "tx_complete" || label == "tx_ready" || label == "remote_arrival" || host

theorem replay_dispatch_iff (n : NodeKind) (k : EventKind) :
    ∃ h, RustEvent.certificate_capture.witnesses.event_kind k = ok (toStr (witnessKind k) h) ∧
      (replayAllows (decide (role n = .host)) (witnessKind k) = true ↔
        ∃ b, resolve_transition n k = ok (some b)) := by
  obtain ⟨h, label⟩ := witness_kind_refines k
  refine ⟨h, label, ?_⟩
  rw [supported_iff]
  cases n <;> cases k <;> simp [replayAllows, role, kind, witnessKind, DaysExecutor.roleSupports]

abbrev Children := alloc.vec.Vec Event

open private LeanGuard.Days.LinkReplay.earlier from LeanGuard.Days.LinkReplay

theorem child_order (a b : EventKey) :
    core.cmp.PartialOrd.le.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey a b =
      ok (!LeanGuard.Days.LinkReplay.earlier (witnessKey b) (witnessKey a)) := by
  change _ = ok (!decide (key b < key a))
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp,
    cmp_refines, bind_tc_ok, bind_ok]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  split_ifs <;> simp [lt, DaysExecutor.EventKey.lexLT, key] at * <;> omega

/-- Characterize the exact successful mutation, including the order of
    the key check and vector guard. -/
theorem insert_child_refines (parent child : Event) (before : Children) :
    if key parent.key < key child.key then
      if before.val.length < Usize.max then
        ∃ out, TransitionState.insert_child parent child before = ok (.Ok (), out) ∧
          out.val = before.val ++ [child]
      else TransitionState.insert_child parent child before = fail .maximumSizeExceeded
    else TransitionState.insert_child parent child before =
      ok (.Err (.NonMonotoneChild parent.key child.key), before) := by
  have le : core.cmp.PartialOrd.le.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey
      child.key parent.key = ok (!decide (key parent.key < key child.key)) :=
    child_order child.key parent.key
  simp only [TransitionState.insert_child, le, bind_ok, Bool.not_eq_true',
    decide_eq_false_iff_not]
  split
  next =>
    split
    next room =>
      obtain ⟨out, run, val⟩ := Protocols.success (alloc.vec.Vec.push_spec before child room)
      exact ⟨out, by simp [run], val⟩
    next full =>
      have h32 : U32.max ≤ Usize.max := by scalar_tac
      have push : before.push child = fail .maximumSizeExceeded := by
        unfold alloc.vec.Vec.push
        simp [Nat.not_le.mpr (show U32.max < before.val.length + 1 from by omega),
          Nat.not_le.mpr (show Usize.max < before.val.length + 1 from by omega)]
      simp [push]
  next => simp

end EventProof
