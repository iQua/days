import Proof.Tcp.HostBase
import Proof.Tcp.Bridge

/-! The host's three decisions on a cumulative ACK. Both advancing records
carry the pre-update flight and actually credited prefix, even when the
wire ACK claims more. Only DCTCP records ECE. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost TcpSpec

set_option maxHeartbeats 900000

abbrev Action := scalar.tcp.Action
abbrev AckHeader := scalar.tcp.Ack
abbrev Controller := tcp.TcpCongestionControl

def input : scalar.TcpTransitionInput → Input
  | .NewAck b r f k => .progress b.val r.val f.val k.val false
  | .DctcpAck b r f k ece => .progress b.val r.val f.val k.val ece
  | .DuplicateAck f k => .duplicate f.val k.val
  | .Timeout f k => .expiry f.val k.val

/-- An unmarked DCTCP ACK and an ordinary ACK have distinct trace constructors. -/
def AckShape (dctcp : Bool) : Option scalar.TcpTransitionInput → Prop
  | some (.NewAck ..) => dctcp = false
  | some (.DctcpAck ..) => dctcp = true
  | _ => True

def estimator (s : Sender) : Estimator := ⟨s.srtt_ns.val, s.rtt_var_ns.val⟩

def duplicates : Control → ℕ
  | .reno s => s.dupacks
  | .cubic s => s.dupacks
  | .dctcp s => s.reno.dupacks

def update (s : Sender) (now : ℕ) : Option Input → Control × Bool
  | none => (controlOf s.control, false)
  | some i => reaction (controlOf s.control) now i

def response (s : Sender) (now : ℕ) (i : Option Input) : Response :=
  let (c, entered) := update s now i
  respond s.highest_ack.val s.total_bytes.val entered c.phase c.recover i

def onAck (s : Sender) (h : AckHeader) (now : U64) : Option Input :=
  TcpHost.feedback s.highest_ack.val s.next_sequence.val h.acknowledgment.val
    now.val h.echoed_sent_time_ns.val (mode s.control && h.ece)

/-- Fields untouched by controller feedback. -/
structure Frame (s t : Sender) : Prop where
  total : t.total_bytes = s.total_bytes
  mss : t.mss_bytes = s.mss_bytes
  ackSize : t.ack_size_bytes = s.ack_size_bytes
  next : t.next_sequence = s.next_sequence
  last : t.last_attempt = s.last_attempt
  generation : t.timer_generation = s.timer_generation

def History (s t : Sender) : Option Input → Prop
  | none => t = s
  | some (.progress _ sample _ ack _) =>
    t.highest_ack.val = ack ∧ t.duplicate_acks.val = 0 ∧
    t.recovery_high_sequence.val = (controlOf t.control).recover ∧
    estimator t = (estimator s).sample sample ∧ t.rto_ns.val = (estimator t).rto
  | some (.duplicate ..) =>
    t.highest_ack = s.highest_ack ∧ t.duplicate_acks.val = duplicates (controlOf t.control) ∧
    estimator t = estimator s ∧ t.rto_ns = s.rto_ns
  | some (.expiry ..) => False

structure ActionResult (s t : Sender) (a : Action) (now : ℕ) (i : Option Input) : Prop where
  state : Valid t
  frame : Frame s t
  ctrl : controlOf t.control = (update s now i).1
  detail : History s t i
  high : i = some (.duplicate s.bytes_in_flight.val s.next_sequence.val) →
    t.recovery_high_sequence =
      (if (update s now i).2 then s.next_sequence else s.recovery_high_sequence)
  row : a.input.map input = i
  retry : a.retry.map UScalar.val = (response s now i).retry
  fill : a.fill = (response s now i).fill
  cancel : a.superseded = (if (response s now i).cancel then s.active_timer else none)
  timer : t.active_timer = (if (response s now i).cancel then none else s.active_timer)
  selected : AckShape (mode s.control) a.input

theorem phase_get (c : Controller) :
    ∃ p, c.phase = ok p ∧ phaseOf p = (controlOf c).phase := by
  cases c with
  | Reno s => exact ⟨s.phase, rfl, rfl⟩
  | Cubic s => exact ⟨s.phase, rfl, rfl⟩
  | Dctcp s _ => exact ⟨s.phase, rfl, rfl⟩

theorem high_get (c : Controller) :
    ∃ k, c.recovery_high_sequence = ok k ∧ k.val = (controlOf c).recover := by
  cases c with
  | Reno s => exact ⟨s.recovery_high_sequence, rfl, rfl⟩
  | Cubic s => exact ⟨s.recovery_high_sequence, rfl, rfl⟩
  | Dctcp s _ => exact ⟨s.recovery_high_sequence, rfl, rfl⟩

theorem dup_get (c : Controller) :
    ∃ d, c.duplicate_acks = ok d ∧ d.val = duplicates (controlOf c) := by
  cases c with
  | Reno s => exact ⟨s.duplicate_acks, rfl, rfl⟩
  | Cubic s => exact ⟨s.duplicate_acks, rfl, rfl⟩
  | Dctcp s _ => exact ⟨s.duplicate_acks, rfl, rfl⟩

theorem set_preserves (c r : Controller) (hi : U64) (h : c.set_recovery_high_sequence hi = ok r) :
    duplicates (controlOf c) = duplicates (controlOf r) := by
  cases c <;> simp only [tcp.TcpCongestionControl.set_recovery_high_sequence, ok.injEq] at h <;>
    subst r <;> rfl

theorem then_some (b : Bool) (n : U64) :
    core.bool.Bool.then_some b n = ok (if b then some n else none) := by cases b <;> rfl

def credit (s : Sender) (ack now echo : U64) (ece : Bool) : Input :=
  .progress (ack.val - s.highest_ack.val) (max (now.val - echo.val) 1)
    (s.next_sequence.val - s.highest_ack.val) ack.val (mode s.control && ece)

theorem progress (s : Sender) (ack now echo : U64) (ece : Bool) (v : Valid s)
    (lo : s.highest_ack.val < ack.val) (hi : ack.val ≤ s.next_sequence.val) :
    ∃ a t, scalar.tcp.progress (mode s.control) s ack now echo ece = ok (a,t) ∧
      ActionResult s t a now.val (some (credit s ack now echo ece)) := by
  let sample := core.cmp.impls.OrdU64.max (core.num.U64.saturating_sub now echo) 1#u64
  have sv : sample.val = max (now.val - echo.val) 1 := by
    unfold sample; rw [core.cmp.impls.OrdU64.max_val, sat_sub_val]; rfl
  obtain ⟨bytes, sub, bv, _⟩ := Protocols.success
    (U64.sub_spec (x := ack) (y := s.highest_ack) (le_of_lt lo))
  obtain ⟨rto, srtt, variance, updateRTT, est, rv⟩ := rto_refines s.srtt_ns s.rtt_var_ns sample
  obtain ⟨ctrl, run, ctl⟩ :=
    new_ack_mode_refines s.control bytes now sample s.bytes_in_flight ack ece v.control.1
  obtain ⟨k, high, kv⟩ := high_get ctrl
  have vc := Control.newAck_valid v.control bytes.val now.val sample.val s.bytes_in_flight.val ack.val ece
  rw [← ctl] at vc
  have mask (c : Controller) :
      (controlOf c).newAck bytes.val now.val sample.val s.bytes_in_flight.val ack.val ece =
      (controlOf c).newAck bytes.val now.val sample.val s.bytes_in_flight.val ack.val
        (mode c && ece) := by cases c <;> rfl
  rw [mask] at ctl
  have flight :
      (core.num.U64.saturating_sub s.bytes_in_flight bytes).val = s.next_sequence.val - ack.val := by
    rw [sat_sub_val, bv, v.flight]; omega
  simp only [scalar.tcp.progress, sub, lift, bind_ok]
  rewrite [updateRTT]
  dsimp only [sample] at run
  simp only [bind_ok, uncurry, run, high, core.option.Option.take]
  have choose (m : Bool) (x y : scalar.TcpTransitionInput) :
      (if m then ok x else ok y) = ok (if m then x else y) := by cases m <;> rfl
  simp only [bind_ok, then_some, decide_eq_true_eq, choose]
  refine ⟨_, _, rfl, ?_⟩
  refine ⟨⟨hi, v.sent, flight, v.mss, vc⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ?_, ?_, by simp [credit], ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [credit, update, reaction, ← bv, ← sv, ← v.flight, ctl]
  · simp only [credit, History, estimator, ← sv, zero_val, kv, est, rv, and_self]
  · unfold sample at sv
    simp only [credit]
    cases mode s.control <;> simp [input, bv, sv, v.flight]
  · simp only [credit, response, update, reaction, respond, again, ← bv, ← sv, ← v.flight, ← ctl, kv, UScalar.lt_equiv]
    split_ifs <;> rfl
  · simp only [credit, response, respond, UScalar.lt_equiv]
  · cases mode s.control <;> rfl

def repeatInput (s : Sender) : Input :=
  .duplicate (s.next_sequence.val - s.highest_ack.val) s.next_sequence.val

theorem duplicate (s : Sender) (now : U64) (v : Valid s) :
    ∃ a t, scalar.tcp.duplicate s now = ok (a,t) ∧
      ActionResult s t a now.val (some (repeatInput s)) := by
  obtain ⟨b, c, c', run, reset, eq⟩ :=
    dup_ack_refines s.control s.bytes_in_flight now s.next_sequence v.control.1
  obtain ⟨d, get, dv⟩ := dup_get c
  have valid := Control.dupAck_valid v.control s.bytes_in_flight.val s.next_sequence.val (le_refl _)
  rw [← eq] at valid
  have inputEq : repeatInput s = .duplicate s.bytes_in_flight.val s.next_sequence.val := by
    rw [v.flight]; rfl
  have result : update s now.val (some (repeatInput s)) = (controlOf c', b) := by
    rw [inputEq]; exact eq.symm
  simp only [scalar.tcp.duplicate, run, bind_ok, uncurry, get, then_some]
  cases b with
  | true =>
    simp only [↓reduceIte] at reset ⊢
    simp only [reset, bind_ok, uncurry, core.option.Option.take]
    refine ⟨_, _, rfl, ?_⟩
    refine ⟨⟨v.ack, v.sent, v.flight, v.mss, valid⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by rw [result], ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact ⟨rfl, dv.trans (set_preserves c c' _ reset), rfl, rfl⟩
    · simp only [result, ↓reduceIte, implies_true]
    · exact congrArg some inputEq.symm
    all_goals
      simp only [response, result]
      simp only [repeatInput, respond, again, Bool.not_true, Bool.false_and, ↓reduceIte, Option.map_some]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at reset
    subst c'
    obtain ⟨p, phase, pv⟩ := phase_get c
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry, phase, phase_eq_ok]
    refine ⟨_, _, rfl, ?_⟩
    refine ⟨⟨v.ack, v.sent, v.flight, v.mss, valid⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by rw [result], ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact ⟨rfl, dv, rfl, rfl⟩
    · simp only [result, Bool.false_eq_true, ↓reduceIte, implies_true]
    · exact congrArg some inputEq.symm
    all_goals
      simp only [response, result]
      simp only [repeatInput, respond, again, Bool.false_eq_true, ↓reduceIte, Option.map_none, Bool.not_false,
        Bool.true_and, pv, show phaseOf .FastRecovery = .recovery by rfl]
    cases (controlOf c).phase <;> rfl

theorem acknowledge (s : Sender) (h : AckHeader) (now : U64) (v : Valid s) :
    ∃ a t, scalar.tcp.acknowledge (mode s.control) s h now = ok (a,t) ∧
      ActionResult s t a now.val (onAck s h now) := by
  let k := core.cmp.impls.OrdU64.min h.acknowledgment s.next_sequence
  have kv : k.val = min h.acknowledgment.val s.next_sequence.val :=
    core.cmp.impls.OrdU64.min_val _ _
  have hi : k.val ≤ s.next_sequence.val := by rw [kv]; exact min_le_right _ _
  have sent := v.sent
  have ack := v.ack
  have flight := v.flight
  simp only [scalar.tcp.acknowledge, lift, bind_ok, onAck, TcpHost.feedback, gt_iff_lt,
    UScalar.lt_equiv, UScalar.eq_equiv, bne_iff_ne, ne_eq, zero_val, core.cmp.impls.OrdU64.min_val]
  by_cases lo : s.highest_ack.val < k.val
  · have adv := progress s k now h.echoed_sent_time_ns h.ece v lo hi
    rw [kv] at lo
    simp only [lo, ↓reduceIte]
    simpa only [credit, kv] using adv
  · rw [kv] at lo
    by_cases dup : min h.acknowledgment.val s.next_sequence.val = s.highest_ack.val ∧ s.highest_ack.val < s.next_sequence.val
    · have lt : s.highest_ack.val < s.total_bytes.val := by omega
      have ne : s.bytes_in_flight.val ≠ 0 := by omega
      simp only [dup.1, dup.2, lt, ne, and_self, not_false_eq_true, lt_self_iff_false, ↓reduceIte]
      exact duplicate s now v
    · have ignore : ActionResult s s ⟨none, none, false, none⟩ now.val none :=
        ⟨v, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, trivial⟩
      refine ⟨⟨none, none, false, none⟩, s, ?_, ?_⟩
      · split_ifs <;> first | rfl | omega
      · simp only [lo, dup, ↓reduceIte]
        exact ignore

/-- An ACK of new data that was sent is progress up to its number. -/
theorem onAck_new {s : Sender} {h : AckHeader} {now : U64} (new : s.highest_ack.val < h.acknowledgment.val)
    (sent : h.acknowledgment.val ≤ s.next_sequence.val) :
    ∃ bytes sample flight ece, onAck s h now = some (.progress bytes sample flight h.acknowledgment.val ece) := by
  refine ⟨h.acknowledgment.val - s.highest_ack.val, max (now.val - h.echoed_sent_time_ns.val) 1,
    s.next_sequence.val - s.highest_ack.val, mode s.control && h.ece, ?_⟩
  unfold onAck feedback
  simp only [min_eq_left sent, ite_eq_left new]

/-- **An ACK of new data below the recovery point asks for the segment at its number**, in every
phase, so after a timeout too. -/
theorem hole_asked {s : Sender} {h : AckHeader} {now : U64} (v : Valid s) (new : s.highest_ack.val < h.acknowledgment.val)
    (below : h.acknowledgment.val < (controlOf s.control).recover) :
    (response s now.val (onAck s h now)).retry = some h.acknowledgment.val := by
  obtain ⟨_, _, _, _, input⟩ := onAck_new (now := now) new (below.le.trans v.control.2.2)
  have keep : passed (controlOf s.control).recover h.acknowledgment.val = (controlOf s.control).recover := by
    unfold passed; split <;> omega
  simp only [input, response, update, reaction, respond, again, Control.newAck_recover, keep, ite_eq_left below]

end TcpProof.Host
