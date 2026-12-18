import Proof.TcpTimer.Funs
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.TcpWitness

namespace TcpTimerProof
open Aeneas Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar
open private LeanGuard.Days.Transport.phase LeanGuard.Days.Transport.keyLt
  from LeanGuard.Days.Transport

def key (k : EventKey) : DaysExecutor.EventKey :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

def witnessKey (k : EventKey) : LeanGuard.Shared.Witness.Key :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

def label : EventKind → String
  | .PacketArrival => "packet_arrival"
  | .TxReady => "tx_ready"
  | .TxComplete => "tx_complete"
  | .RemoteArrival => "remote_arrival"
  | .RetransmissionTimeout => "timeout"
  | .PacingTimer => "pacing_timer"

def view (e : Event) : LeanGuard.Shared.Witness.Event :=
  ⟨witnessKey e.key, label e.kind, e.target.val, e.payload.val, none⟩

abbrev Entry := EventKey × Event

def Ordered (xs : List Entry) : Prop :=
  xs.Pairwise fun x y => key x.1 < key y.1

theorem label_refines (k : EventKind) :
    ∃ h, RustTcpTimer.certificate_capture.witnesses.event_kind k = ok (toStr (label k) h) := by
  cases k <;> exact ⟨by rw [U32.max_eq]; decide +kernel, rfl⟩

theorem phase_refines (k : EventKind) :
    ∃ p, event_phase k = ok p ∧ LeanGuard.Days.Transport.phase (label k) = .ok p.val := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem cmp_refines (a b : EventKey) :
    EventKey.Insts.CoreCmpOrd.cmp a b =
      ok (if key a < key b then .lt else if key a = key b then .eq else .gt) := by
  simp only [EventKey.Insts.CoreCmpOrd.cmp, NodeId.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU16.cmp, Nat.compare_eq_ite_lt a.origin_seq.val]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  repeat' split
  all_goals
    simp only [lt, key, DaysExecutor.EventKey.lexLT, DaysExecutor.EventKey.mk.injEq,
      Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_gt] at *
  all_goals omega

theorem order_refines (a b : EventKey) :
    LeanGuard.Days.Transport.keyLt (witnessKey a) (witnessKey b) = decide (key a < key b) := by
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  simp [LeanGuard.Days.Transport.keyLt, witnessKey, List.cons_lt_cons_iff, lt, key,
    DaysExecutor.EventKey.lexLT]

def lower (t : SupersededTimer) : EventKey := ⟨t.deadline_ns, 1#u16, t.target, 0#u64⟩
def upper (t : SupersededTimer) : EventKey := ⟨t.deadline_ns, 1#u16, t.target, core.num.U64.MAX⟩

def window (t : SupersededTimer) (k : EventKey) : Bool :=
  decide (k.time_ns.val = t.deadline_ns.val ∧ k.phase.val = 1 ∧ k.origin_node.val = t.target.val)

def candidate (t : SupersededTimer) (e : Event) : Bool :=
  label e.kind == "timeout" && e.target.val == t.target.val && e.payload.val == t.payload.val

def eligible (t : SupersededTimer) (x : Entry) : Bool := window t x.1 && candidate t x.2

theorem key_bounds_refines (t : SupersededTimer) :
    SupersededTimer.key_bounds t = ok (lower t, upper t) ∧ key (lower t) < key (upper t) := by
  refine ⟨by simp [SupersededTimer.key_bounds, event_phase, lower, upper], ?_⟩
  change DaysExecutor.EventKey.lexLT (key (lower t)) (key (upper t))
  simp [DaysExecutor.EventKey.lexLT, key, lower, upper,
    show (0#u64).val = 0 from rfl, show core.num.U64.MAX.val = 18446744073709551615 from rfl]

theorem window_iff (t : SupersededTimer) (k : EventKey) :
    window t k = true ↔ key (lower t) ≤ key k ∧ key k ≤ key (upper t) := by
  have le (x y : DaysExecutor.EventKey) : x ≤ y ↔ x.lexLE y := Iff.rfl
  have h := k.origin_seq.le_max
  simp only [window, decide_eq_true_eq, le, key, DaysExecutor.EventKey.lexLE, lower, upper,
    show (1#u16).val = 1 from rfl, show (0#u64).val = 0 from rfl,
    show core.num.U64.MAX.val = 18446744073709551615 from rfl]
  omega

theorem matches_refines (t : SupersededTimer) (e : Event) :
    SupersededTimer.matches t e = ok (candidate t e) := by
  have h (k : EventKind) : EventKind.Insts.CoreCmpPartialEqEventKind.eq k .RetransmissionTimeout =
      ok (label k == "timeout") := by cases k <;> rfl
  simp only [SupersededTimer.matches, candidate, h, bind_ok, NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]
  split_ifs <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp

end TcpTimerProof
