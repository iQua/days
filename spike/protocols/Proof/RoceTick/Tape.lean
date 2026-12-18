import Proof.RoceTick.End
import Batteries.Tactic.OpenPrivate

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days
open private RoceTickProof.except_ok_bind from Proof.RoceTick.Checker

/-- No host pause or controller rows. The checker still runs its actual
    expectation, warrant and pending-event tests at every boundary. -/
inductive Replay (stop : Nat) : SenderTrack → List SenderRow → SenderTrack → Prop
  | done (p) : Replay stop p [] p
  | next {p q z w ws} (tag : w.kind = .tick)
      (clear : p.expectation = none)
      (checked : checkSenderItem (some stop) p w none = .ok q)
      (warrant : checkWarrant q w = .ok q)
      (tail : Replay stop q ws z) : Replay stop p (w :: ws) z

structure Envelope (stop : Nat) (horizon : Option Nat) (owner : Nat → Nat) (rows : List SenderRow) : Prop where
  ordered : rows.IsChain fun a b => a.key < b.key
  ticks : ∀ w ∈ rows, w.kind = .tick
  owners : ∀ w ∈ rows, w.nodeId = owner w.flowId
  times : ∀ w ∈ rows, w.key.timeNs ≤ stop
  early : ∀ t, horizon = some t → ∀ w ∈ rows, w.key.timeNs < t

theorem key_order_iff (rows : List SenderRow)
    (ticks : ∀ w ∈ rows, w.kind = .tick) :
    checkSenderKeyOrder rows = .ok () ↔ rows.IsChain (fun a b => a.key < b.key) := by
  induction rows with
  | nil => exact iff_of_true rfl .nil
  | cons w ws ih =>
    cases ws with
    | nil => exact iff_of_true rfl (.singleton _)
    | cons x xs =>
      obtain ⟨u, rest⟩ := List.forall_mem_cons.mp ticks
      have v := (List.forall_mem_cons.mp rest).1
      simp only [checkSenderKeyOrder, u, v, reduceCtorEq, decide_false, Bool.or_self,
        Bool.and_false, Bool.false_eq_true, ite_false, require_at_iff, decide_eq_true_eq,
        List.isChain_cons_cons, ih rest]

private theorem owners_loop {β : Type} (owner : Nat → Nat) (rows : List SenderRow)
    (p : Std.HashMap Nat Nat) (f : SenderRow → Std.HashMap Nat Nat →
      Except String (ForInStep (Std.HashMap Nat Nat)))
    (k : Std.HashMap Nat Nat → Except String β) (out : Except String β)
    (own : ∀ w ∈ rows, w.nodeId = owner w.flowId)
    (same : ∀ i, p.getD i (owner i) = owner i)
    (step : ∀ w m, m.getD w.flowId w.nodeId = w.nodeId →
      f w m = .ok (.yield (m.insert w.flowId w.nodeId)))
    (rest : ∀ q, k q = out) : (forIn rows p f >>= k) = out := by
  induction rows generalizing p with
  | nil => exact rest p
  | cons w ws ih =>
    obtain ⟨this, rest⟩ := List.forall_mem_cons.mp own
    rw [List.forIn_cons, step _ _ (by rw [this]; exact same _)]
    apply ih _ rest
    intro i
    by_cases eq : w.flowId = i
    · subst i; simp [this]
    · simp [Std.HashMap.getD_insert, eq, same]

private theorem merged (rows : List SenderRow) :
    mergePfc [] (mergeLogs rows [] []) [] = rows.map (fun w => SenderItem.sender w none) := by
  have left (acc : List SenderItem) :
      mergeLogs rows [] acc = acc.reverse ++ rows.map (fun w => SenderItem.sender w none) := by
    induction rows generalizing acc with
    | nil => simp [mergeLogs]
    | cons w ws ih => simp [mergeLogs, ih]
  have right (xs acc : List SenderItem) :
      mergePfc [] xs acc = acc.reverse ++ xs := by
    induction xs generalizing acc with
    | nil => simp [mergePfc]
    | cons w ws ih => simp [mergePfc, ih]
  simp [left, right]

private theorem replay_loop {β : Type} {stop : Nat} {p z : SenderTrack} {rows : List SenderRow}
    (track : Replay stop p rows z)
    (f : SenderItem → SenderTrack → Except String (ForInStep SenderTrack))
    (k : SenderTrack → Except String β) (out : Except String β)
    (next : ∀ w s t, w.kind = .tick → s.expectation = none →
      checkSenderItem (some stop) s w none = .ok t → checkWarrant t w = .ok t →
      f (.sender w none) s = .ok (.yield t))
    (rest : k z = out) :
    (forIn (rows.map (fun w => SenderItem.sender w none)) p f >>= k) = out := by
  induction track with
  | done => exact rest
  | next tag clear checked warrant _ ih =>
    rw [List.map_cons, List.forIn_cons, next _ _ _ tag clear checked warrant]
    exact ih rest

theorem replay_result {stop latest : Nat} {owner : Nat → Nat} {horizon : Option Nat}
    {rows : List SenderRow} {p : SenderTrack} (envlp : Envelope stop horizon owner rows)
    (track : Replay stop {} rows p) (given : p.stop = {}) (clear : p.expectation = none) :
    checkSenderRows (some stop) horizon rows [] (some []) latest =
      checkPendingAtEnd (some stop) horizon (rows.foldl (fun n r => max n r.key.timeNs) latest) p := by
  let out := checkPendingAtEnd (some stop) horizon (rows.foldl (fun n r => max n r.key.timeNs) latest) p
  unfold checkSenderRows
  rw [(key_order_iff _ envlp.ticks).mpr envlp.ordered]
  extract_lets empty _ _ _ start read
  have inputs : start [] = out := by
    unfold start
    apply owners_loop owner
    · exact envlp.owners
    · simp [empty]
    · intro w m eq
      simp [requireAt, eq]
      rfl
    · intro table
      extract_lets _ pairRows _ host loop bounded
      have finished : loop () = out := by
        unfold loop
        have hosts : host = [] := rfl
        have pairs : pairRows = [] := rfl
        rw [hosts, pairs, merged]
        apply replay_loop track
        · intro w s t tag clear checked warrant
          have settle : settleExpectation s (some w.key) = .ok s := by
            simp [settleExpectation, clear]
            rfl
          simp only [tag, show (SenderKind.tick != .resume) = true from rfl,
            ite_true, settle, checked, warrant, RoceTickProof.except_ok_bind]
          rfl
        · have settle : settleExpectation p none = .ok p := by
            simp [settleExpectation, clear]
            rfl
          simp only [settle, RoceTickProof.except_ok_bind, given]
          rfl
      have within : bounded () = out := by
        unfold bounded
        split
        · rename_i _ t
          apply loop_same
          · intro w hw
            simp [requireAt, envlp.early t rfl w hw]
            rfl
          · exact finished
        · exact finished
      apply loop_same
      · intro w hw
        simp [requireAt, envlp.times w hw]
        rfl
      · exact within
  exact inputs

theorem replay_sender {stop latest : Nat} {owner : Nat → Nat} {horizon : Option Nat}
    {rows : List SenderRow} {p : SenderTrack} (envlp : Envelope stop horizon owner rows)
    (track : Replay stop {} rows p) (ending : Closed stop horizon p) :
    checkSenderRows (some stop) horizon rows [] (some []) latest = .ok () := by
  rw [replay_result envlp track ending.stopKnown ending.settled]
  exact closed_end _ _ _ _ ending

private theorem loop_any {α β γ : Type} (rows : List α) (p : β)
    (f : α → β → Except String (ForInStep β))
    (k : β → Except String γ) (out : Except String γ)
    (step : ∀ w s, ∃ t, f w s = .ok (.yield t))
    (rest : ∀ q, k q = out) :
    (forIn rows p f >>= k) = out := by
  induction rows generalizing p with
  | nil => exact rest p
  | cons w ws ih =>
    obtain ⟨t, ht⟩ := step w p
    rw [List.forIn_cons, ht]
    exact ih t

private theorem ticks_only (rows : List SenderRow) (h : ∀ w ∈ rows, w.kind = .tick) :
    checkCrossRole rows [] = .ok () := by
  have empty : rows.filter (fun w => w.kind = .ack || w.kind = .nack) = [] :=
    List.filter_eq_nil_iff.mpr fun w hw => by simp [h _ hw]
  unfold checkCrossRole
  rw [empty]
  apply loop_any
  · exact fun _ _ => ⟨_, rfl⟩
  intro _
  apply loop_any
  · intro w s
    cases he : w.emission <;> simp only <;> exact ⟨_, rfl⟩
  intro _
  simp [mergeByTime]
  rfl

theorem replay_trace {stop : Nat} {owner : Nat → Nat} {horizon : Option Nat} {rows : List SenderRow}
    {p : SenderTrack} (envlp : Envelope stop horizon owner rows)
    (track : Replay stop {} rows p) (ending : Closed stop horizon p) :
    checkTrace (some stop) horizon rows [] [] (some []) = .ok () := by
  unfold checkTrace
  cases horizon <;> simp only [replay_sender envlp track ending, RoceTickProof.except_ok_bind] <;>
    exact ticks_only rows envlp.ticks

end RoceTickProof
