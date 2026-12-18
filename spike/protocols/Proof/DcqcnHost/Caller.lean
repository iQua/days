import Proof.DcqcnHost.Join
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open LeanGuard.Days.Dcqcn LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)

private theorem bind_success {α β : Type} {e : Except String α} {f : α → Except String β}
    {out : β} (h : (e >>= f) = .ok out) : ∃ x, e = .ok x ∧ f x = .ok out := by
  cases e with
  | error => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private theorem guard_success {α : Type} {role : String} {line : Nat} {c : Bool} {msg : String}
    {k : Unit → Except String α} {out : α}
    (h : (requireAt role line c msg >>= k) = .ok out) : c ∧ k () = .ok out := by
  cases c
  · contradiction
  · exact ⟨rfl, h⟩

private theorem phase_of_shape (w : SenderRow) (ok : checkSenderShape w = .ok ()) :
    w.key.phase ≤ 1 ∧ (echo w → w.key.phase = 0) := by
  unfold checkSenderShape at ok
  iterate 6 obtain ⟨_, ok⟩ := guard_success ok
  cases tag : w.kind <;> rw [tag] at ok <;>
    obtain ⟨phase, _⟩ := guard_success ok <;>
    simp [echo, tag, of_decide_eq_true phase]

open LeanGuard.Days.Roce in
private theorem feedback_mono (config : SenderConfig) (rate time ack dueNs : Nat) (nack : Bool)
    (ce : Option Bool) (withinStop : Bool) (floor : Option Nat) (s : SenderState) :
    s.sndUna ≤ (onFeedback config rate time ack dueNs nack ce withinStop floor s).state.sndUna := by
  have settled (u : SenderState) (k : Status) :
      (settle config rate u k).sndUna = u.sndUna := rfl
  have restarted (u : SenderState) (clock : Bool) :
      (restart config time withinStop clock u).1.sndUna = u.sndUna := by
    unfold restart
    split_ifs <;> rfl
  have timed (u : SenderState) (d : Option Nat) : (withDeadline config u d).sndUna = u.sndUna :=
    rfl
  cases floor <;> cases nack <;> cases withinStop <;>
    simp only [LeanGuard.Days.Roce.onFeedback, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | exact Nat.le_refl _
    | exact Nat.le_max_left _ _
    | simp only [settled, restarted, timed]
    | split

open LeanGuard.Days.Roce in
private theorem tick_neutral (c : SenderConfig) (rate post time dueTime : Nat)
    (inside : Bool) (s : SenderState) :
    (onTick c rate post time dueTime inside s).state.sndUna = s.sndUna := by
  have settled (u : SenderState) (k : Status) :
      (settle c post u k).sndUna = u.sndUna := rfl
  simp only [onTick, settled]
  repeat' first
    | rfl
    | simp only
    | split

open LeanGuard.Days.Roce in
private theorem resume_neutral (c : SenderConfig) (rate time : Nat)
    (inside : Bool) (s : SenderState) :
    (onResume c rate time inside s).state.sndUna = s.sndUna := by
  unfold onResume restart
  split_ifs <;> rfl

open LeanGuard.Days.Roce in
private theorem timeout_neutral (c : SenderConfig) (rate time : Nat)
    (inside : Bool) (s : SenderState) :
    (onTimeout c rate time inside s).state.sndUna = s.sndUna := by
  have restarted (u : SenderState) :
      (restart c time inside false u).1.sndUna = u.sndUna := by
    unfold restart
    split_ifs <;> rfl
  have settled (u : SenderState) (k : Status) :
      (settle c rate u k).sndUna = u.sndUna := rfl
  simp only [onTimeout, settled, restarted]
  rfl

def priorState (p : SenderTrack) (w : SenderRow) : Option State :=
  (p.flows.get? (w.nodeId, w.flowId)).bind (·.controller)

/-- Necessary checks in the actual sender caller and its saved controller state. -/
theorem sender_step (stop : Option Nat) (p : SenderTrack) (w : SenderRow)
    (d : Option Row) (q : SenderTrack) (ok : checkSenderItem stop p w d = .ok q) :
    checkSenderShape w = .ok () ∧ (echo w → complete w = false) ∧
    (w.kind ≠ .ack → w.kind ≠ .nack → w.after.sndUna = w.before.sndUna) ∧
    (∀ z : SenderRow, (w.nodeId, w.flowId) ≠ (z.nodeId, z.flowId) →
      priorState q z = priorState p z) ∧
    ∃ known low high updated,
      checkControllerJoin w d (priorState p w) known low high = .ok (updated, priorState q w) ∧
      w.controllerDueNs = nextDue (priorState q w) := by
  unfold checkSenderItem at ok
  -- The elaborated do block shares continuations between several cases.
  -- Extract the success argument at each join point, retaining the actual
  -- checker call, its input bounds, and its insertion into the flow table.
  extract_lets _ source prior _ _ _ _ _ _ _ _ _ first at ok
  have prepared : ∃ args, first args = .ok q := by
    clear_value first prior
    split at ok
    all_goals repeat' first
      | exact ⟨_, ok⟩
      | contradiction
      | obtain ⟨_, _, ok⟩ := bind_success ok
      | split at ok
  clear ok
  obtain ⟨⟨known, low, high⟩, run⟩ := prepared
  unfold first at run
  obtain ⟨⟨⟩, shape, run⟩ := bind_success run
  extract_lets joined verified at run
  have reached : joined () = .ok q := by
    clear_value joined prior
    unfold verified at run
    repeat' first
      | exact run
      | obtain ⟨⟨⟩, _, run⟩ := bind_success run
      | split at run
  clear run verified first
  unfold joined at reached
  obtain ⟨⟨updated, next⟩, call, tail⟩ := bind_success reached
  obtain ⟨bound, tail⟩ := guard_success tail
  extract_lets resumed at tail
  have ready : ∃ rate, resumed rate = .ok q := by
    clear_value resumed
    repeat' first
      | exact ⟨_, tail⟩
      | obtain ⟨_, _, tail⟩ := bind_success tail
      | split at tail
  clear tail joined
  obtain ⟨rate, cont⟩ := ready
  unfold resumed at cont
  extract_lets _ expected write _ validate _ verify at cont
  have checked : validate () = .ok q := by
    clear_value validate
    unfold verify at cont
    repeat' first
      | exact cont
      | obtain ⟨⟨⟩, _, cont⟩ := bind_success cont
      | split at cont
  clear cont resumed verify
  unfold validate at checked
  iterate 4 obtain ⟨_, checked⟩ := guard_success checked
  -- Before a rate is known the status may vary, but sndUna cannot.
  have post : w.after.sndUna = expected.state.sndUna ∧ ∃ bounds, write bounds = .ok q := by
    clear_value write
    split at checked
    · obtain ⟨_, checked⟩ := guard_success checked
      obtain ⟨same, checked⟩ := guard_success checked
      obtain ⟨bounds, _, finish⟩ := bind_success checked
      have event := congrArg LeanGuard.Days.Roce.SenderState.sndUna (of_decide_eq_true same).symm
      exact ⟨event, bounds, finish⟩
    · obtain ⟨same, checked⟩ := guard_success checked
      obtain ⟨bounds, _, finish⟩ := bind_success checked
      exact ⟨congrArg LeanGuard.Days.Roce.SenderState.sndUna (of_decide_eq_true same),
        bounds, finish⟩
  obtain ⟨snd, finish⟩ := post
  have live : echo w → complete w = false := by
    intro ec
    simp only [echo, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ec
    have mono : w.before.sndUna ≤ expected.state.sndUna := by
      unfold expected
      rcases ec.1.1 with tag | tag <;> rw [tag] <;> cases w.inputAcknowledgment <;>
        first | exact Nat.le_refl _ | apply feedback_mono
    simp only [complete, decide_eq_false_iff_not]
    omega
  have passive : w.kind ≠ .ack → w.kind ≠ .nack → w.after.sndUna = w.before.sndUna := by
    intro ack nack
    rw [snd]
    unfold expected
    cases tag : w.kind with
    | tick =>
      cases w.classPaused <;> cases w.windowBlocked <;>
        first | rfl | apply tick_neutral
    | resume => apply resume_neutral
    | timeout => apply timeout_neutral
    | ack => contradiction
    | nack => contradiction
  clear checked validate
  obtain ⟨⟨lastLow, lastHigh⟩, finish⟩ := finish
  unfold write at finish
  obtain ⟨endCheck, _, finishing⟩ := bind_success finish
  extract_lets save at finishing
  have saved : ∃ payloads, save payloads = .ok q := by
    clear_value save
    repeat' first
      | exact ⟨_, finishing⟩
      | obtain ⟨_, _, finishing⟩ := bind_success finishing
      | split at finishing
  obtain ⟨payloads, result⟩ := saved
  unfold save at result
  cases result
  refine ⟨shape, live, passive, ?_, known, low, high, updated, ?_, ?_⟩
  · intro z other
    simp [priorState, source, Std.HashMap.getElem?_insert, other]
  · simpa [priorState, prior, source] using call
  · cases next <;> simpa [priorState, source, nextDue] using (of_decide_eq_true bound)

open private DcqcnHostProof.word DcqcnHostProof.phase from Proof.DcqcnHost.Decode
open private DcqcnHostProof.advance_track from Proof.DcqcnHost.Join

/-- Widths for the independent metadata of a sender event. A timer uses
    a saturating successor for the exclusive bound. -/
def senderWidths (w : SenderRow) : Prop :=
  w.key.timeNs ≤ maxU64 ∧ w.key.originNode ≤ maxU64 ∧
    w.key.originSeq ≤ maxU64 ∧ w.nodeId ≤ maxU64 ∧ w.flowId ≤ maxU64

theorem sender_event (w : SenderRow) (previous : Option State) (shape : checkSenderShape w = .ok ())
    (live : echo w → complete w = false)
    (passive : w.kind ≠ .ack → w.kind ≠ .nack → w.after.sndUna = w.before.sndUna)
    (width : senderWidths w)
    (fits : requested w previous → w.key.timeNs + w.key.phase ≤ maxU64) :
    ∃ x, AtSender w x previous := by
  obtain ⟨phaseBound, arrival⟩ := phase_of_shape w shape
  obtain ⟨time, origin, seq, node, flow⟩ := width
  let k : RustDcqcnHost.event.EventKey :=
    ⟨DcqcnHostProof.word w.key.timeNs time, DcqcnHostProof.phase w.key.phase phaseBound,
      DcqcnHostProof.word w.key.originNode origin, DcqcnHostProof.word w.key.originSeq seq⟩
  refine ⟨⟨k, DcqcnHostProof.word w.nodeId node, DcqcnHostProof.word w.flowId flow,
    DcqcnHostProof.word (later w.key.timeNs w.key.phase) (Nat.min_le_left _ _)⟩, ?_⟩
  exact ⟨rfl, rfl, rfl, phaseBound, rfl, fits, (fun e => ⟨live e, arrival e⟩), passive⟩

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn in
theorem sender_dispatch (stop : Option Nat) (p : SenderTrack) (w : SenderRow)
    (d : Option Row) (q : SenderTrack) (checked : checkSenderItem stop p w d = .ok q)
    (s : DcqcnController) (h : tracks (priorState p w) s) (other : companion w s d)
    (width : senderWidths w) (record : ∀ row, d = some row → row.boundNs ≤ maxU64) :
    ∃ x r t n known low high updated,
      AtSender w x (priorState p w) ∧
      checkControllerJoin w d (priorState p w) known low high = .ok (updated, priorState q w) ∧
      dispatch w x s = ok (r, t) ∧
      observable w s (priorState p w) known low high r t d (updated, priorState q w) ∧
      t.due_ns = ok n ∧ w.controllerDueNs = n.val ∧ tracks (priorState q w) t := by
  obtain ⟨shape, live, passive, _, known, low, high, updated, joined, column⟩ :=
    sender_step stop p w d q checked
  have fits := requested_width joined (by
    rintro row rfl
    exact ⟨other.1, other.2.2.2.2, record row rfl⟩)
  obtain ⟨x, atSender⟩ := sender_event w _ shape live passive width fits
  obtain ⟨r, t, n, run, seen, dueCall, dueValue⟩ :=
    (join_due_iff w x s _ atSender h known low high d _).mp ⟨⟨joined, other⟩, column⟩
  exact ⟨x, r, t, n, known, low, high, updated, atSender, joined, run, seen, dueCall, dueValue,
    DcqcnHostProof.advance_track w x s _ atSender h known low high d _ r t run seen⟩

end DcqcnHostProof
