import Proof.DcqcnHost.Dispatch
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost RustDcqcnHost.dcqcn
open LeanGuard.Days.Dcqcn LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row checkRow expected)
open private DcqcnHostProof.checked_fields from Proof.DcqcnHost.Decode

/-- Information supplied separately by the event-key/flow merge and the
    controller log. The join itself checks the node, mode, tag and freeze. -/
def companion (w : SenderRow) (s : DcqcnController) : Option Row → Prop
  | none => True
  | some d => d.key = w.key ∧ d.flowId = w.flowId ∧
      d.config = cfg s.config ∧ d.before = state s ∧ checkRow d = .ok ()

def reveals (w : SenderRow) (s : DcqcnController)
    (known : Option Nat) (low : Nat) (high : Option Nat) : Prop :=
  s.config.maximum_rate_bps.val = w.config.maximumRateBps ∧
  s.config.initial_rate_bps.val = w.config.initialRateBps ∧
  rateFits s.current_rate_bps.val known low high

def observable (w : SenderRow) (s : DcqcnController) (previous : Option State)
    (known : Option Nat) (low : Nat) (high : Option Nat)
    (record : Option DcqcnTransitionRecord) (t : DcqcnController)
    (d : Option Row) (out : Option Nat × Option State) : Prop :=
  match record, d with
  | none, none => (known, previous) = out
  | some r, some row => view r row.srcLine = row ∧ reveals w s known low high ∧
      (some t.current_rate_bps.val, some (state t)) = out
  | _, _ => False

private theorem deterministic (a b : Row) (ha : checkRow a = .ok ()) (hb : checkRow b = .ok ())
    (k : a.key = b.key) (n : a.nodeId = b.nodeId) (f : a.flowId = b.flowId)
    (tag : a.kind = b.kind) (frozen : a.frozen = b.frozen)
    (c : a.config = b.config) (s : a.before = b.before) (line : a.srcLine = b.srcLine) :
    a = b := by
  obtain ⟨_, _, _, ba, oa⟩ := DcqcnHostProof.checked_fields a ha
  obtain ⟨_, _, _, bb, ob⟩ := DcqcnHostProof.checked_fields b hb
  have bound : a.boundNs = b.boundNs := by rw [ba, bb, k]
  have same : expected a = expected b := by
    simp only [expected, k, tag, frozen, bound, c, s]
  obtain ⟨after, diag⟩ := Prod.mk.inj (oa.trans (same.trans ob.symm))
  cases a; cases b
  exact Row.mk.injEq .. |>.mpr ⟨k, n, f, tag, bound, frozen, diag, c, s, after, line⟩

private theorem selected (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (previous : Option State) (aligned : AtSender w x previous) (h : tracks previous s)
    (known : Option Nat) (low : Nat) (high : Option Nat)
    (r : DcqcnTransitionRecord) (t : DcqcnController) (d : Row)
    (out : Option Nat × Option State) (result : dispatchResult w previous x s (some r) t) :
    checkControllerJoin w (some d) previous known low high = .ok out ∧ companion w s (some d) ↔
      observable w s previous known low high (some r) t (some d) out := by
  obtain ⟨request, rk, rn, rf, rt, rz, rb, ra, good⟩ := result
  let v := view r d.srcLine
  have checked : checkRow v = .ok () := ((check_record_iff _ _).mpr good).1
  have vk : v.key = w.key := by simp only [v, view, rk, aligned.sameKey]
  have vn : v.nodeId = w.nodeId := by simp only [v, view, rn, aligned.owner]
  have vf : v.flowId = w.flowId := by simp only [v, view, rf, aligned.flow]
  have vt : v.kind = (if echo w then .feedback else .advance) := by
    cases he : echo w <;> simp [v, view, rt, he, kind]
  have vc : v.config = cfg s.config := by simp only [v, view, rb]
  have vb : v.before = state s := by simp only [v, view, rb]
  have va : v.after = state t := by simp only [v, view, ra]
  rw [present_iff, companion, observable]
  constructor
  · rintro ⟨⟨dn, _, dt, dz, mx, init, _, fits, result⟩, dk, df, dc, db, ok⟩
    have equal : v = d := deterministic v d checked ok (vk.trans dk.symm)
      (vn.trans dn.symm) (vf.trans df.symm) (vt.trans dt.symm)
      (rz.trans dz.symm) (vc.trans dc.symm) (vb.trans db.symm) rfl
    rw [dc] at mx init
    rw [db] at fits
    rw [← equal, va] at result
    exact ⟨equal, ⟨mx, init, fits⟩, result⟩
  · rintro ⟨equal, ⟨mx, init, fits⟩, result⟩
    change v = d at equal
    rw [← equal, vc, vb, va]
    exact ⟨⟨vn, request, vt, rz, mx, init, (tracks_invariants _ _ h).2.1, fits, result⟩,
      vk, vf, rfl, rfl, checked⟩

/-- Equivalence for an arbitrary optional DCQCN row and claimed join
    output. Only the event and pre-state are assumed. The controller row
    must also pass its own checker and agree with its separate log. -/
theorem join_iff (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (previous : Option State) (aligned : AtSender w x previous) (h : tracks previous s)
    (known : Option Nat) (low : Nat) (high : Option Nat) (d : Option Row)
    (out : Option Nat × Option State) :
    checkControllerJoin w d previous known low high = .ok out ∧ companion w s d ↔
      ∃ r t, dispatch w x s = ok (r, t) ∧ observable w s previous known low high r t d out := by
  obtain ⟨r, t, run, result, _⟩ := dispatch_refines w x s previous aligned h
  have unique :
      (∃ raw u, dispatch w x s = ok (raw, u) ∧
        observable w s previous known low high raw u d out) ↔
      observable w s previous known low high r t d out := by
    constructor
    · rintro ⟨raw, u, call, obs⟩
      rw [run, ok.injEq, Prod.mk.injEq] at call
      obtain ⟨rfl, rfl⟩ := call
      exact obs
    · exact fun obs => ⟨r, t, run, obs⟩
  rw [unique]
  cases r with
  | none =>
    obtain ⟨absent, _⟩ := result
    cases d with
    | none => simp [missing_iff, companion, observable, absent]
    | some => simp [present_iff, observable, absent]
  | some r =>
    cases d with
    | none =>
      have present := result.1
      simp [missing_iff, observable, present]
    | some d => exact selected w x s previous aligned h known low high r t d out result

/-- Column 48, the next potential rate change after this event. -/
def nextDue : Option State → Nat
  | none => LeanGuard.Days.Roce.maxU64
  | some c => min (increaseDue c) (decreaseDue c)

private theorem advance_track (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (previous : Option State) (aligned : AtSender w x previous) (h : tracks previous s)
    (known : Option Nat) (low : Nat) (high : Option Nat) (d : Option Row)
    (out : Option Nat × Option State) (r : Option DcqcnTransitionRecord)
    (t : DcqcnController) (run : dispatch w x s = ok (r, t))
    (seen : observable w s previous known low high r t d out) :
    tracks out.2 t := by
  obtain ⟨raw, u, call, result, final⟩ := dispatch_refines w x s previous aligned h
  rw [run, ok.injEq, Prod.mk.injEq] at call
  obtain ⟨rfl, rfl⟩ := call
  cases r <;> cases d <;> simp only [observable] at seen
  · rw [← seen, result.2]
    exact h
  · rw [← seen.2.2]
    exact ⟨rfl, final⟩

theorem next_due (previous : Option State) (s : DcqcnController) (h : tracks previous s) :
    ∃ n, s.due_ns = ok n ∧ n.val = nextDue previous := by
  obtain ⟨n, run, eq⟩ := due_ns_refines s
  change n.val = due s at eq
  refine ⟨n, run, eq.trans ?_⟩
  obtain ⟨_, observed, unseen⟩ := tracks_invariants previous s h
  cases previous with
  | none => exact unseen rfl
  | some p => simp only [nextDue, due, observed p rfl]

theorem join_due_iff (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (previous : Option State) (aligned : AtSender w x previous) (h : tracks previous s)
    (known : Option Nat) (low : Nat) (high : Option Nat) (d : Option Row)
    (out : Option Nat × Option State) :
    (checkControllerJoin w d previous known low high = .ok out ∧ companion w s d) ∧
      w.controllerDueNs = nextDue out.2 ↔
      ∃ r t n, dispatch w x s = ok (r, t) ∧
        observable w s previous known low high r t d out ∧
        t.due_ns = ok n ∧ w.controllerDueNs = n.val := by
  rw [join_iff w x s previous aligned h]
  constructor
  · rintro ⟨⟨r, t, run, seen⟩, column⟩
    have link := advance_track w x s previous aligned h known low high d out r t run seen
    obtain ⟨n, call, eq⟩ := next_due _ _ link
    exact ⟨r, t, n, run, seen, call, column.trans eq.symm⟩
  · rintro ⟨r, t, n, run, seen, call, column⟩
    have link := advance_track w x s previous aligned h known low high d out r t run seen
    obtain ⟨m, runDue, eq⟩ := next_due _ _ link
    rw [call, ok.injEq] at runDue
    exact ⟨⟨r, t, run, seen⟩, by rw [column, runDue, eq]⟩

/-- An actual joined row supplies the bound whose existence the dispatcher
    requires on its emitting path. At silent events this imposes no limit. -/
theorem requested_width {w : SenderRow} {d : Option Row} {previous : Option State}
    {known : Option Nat} {low : Nat} {high : Option Nat} {out : Option Nat × Option State}
    (joined : checkControllerJoin w d previous known low high = .ok out)
    (rows : ∀ r, d = some r → r.key = w.key ∧ checkRow r = .ok () ∧ r.boundNs ≤ maxU64) :
    requested w previous → w.key.timeNs + w.key.phase ≤ maxU64 := by
  intro request
  cases d with
  | none => exact False.elim (((missing_iff _ _ _ _ _ _).mp joined).1 request)
  | some r =>
    obtain ⟨key, checked, bound⟩ := rows r rfl
    obtain ⟨_, _, _, eq, _⟩ := DcqcnHostProof.checked_fields r checked
    rw [eq, key] at bound
    exact bound

end DcqcnHostProof
