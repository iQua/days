import DaysExecutor.Event

namespace DaysExecutor

/-- The sender owns a TCP attempt or a permanent RoCE queue-pair token.
The two use the same timeout queue (`commit` in `executor/src/scalar/tcp.rs`, `supersede` in
`executor/src/scalar/host.rs`). -/
inductive TimerToken where
  | tcp (attempt : PayloadId)
  | roce (pacingToken : PayloadId)
  deriving DecidableEq, Repr

def TimerToken.payload : TimerToken → PayloadId
  | .tcp attempt => attempt
  | .roce token => token

/-- The host is implicit in the sender state. The queue owner resolves the sequence
number, which the sender does not store (`SupersededTimer` in `executor/src/scalar.rs`). -/
structure ArmedTimer where
  token : TimerToken
  deadlineNs : Nat
  deriving DecidableEq, Repr

/-- A TCP re-arm may name a new attempt. A RoCE re-arm retains its pacing token
(`prepare` in `executor/src/scalar/tcp.rs`, `timers` in `executor/src/scalar/qp.rs`). -/
def TimerToken.canRearm : TimerToken → TimerToken → Bool
  | .tcp _, .tcp _ => true
  | .roce old, .roce next => old == next
  | _, _ => false

/-- Matching includes the key range as well as the event fields. An unrelated timeout
or pacing tick on the same token is ineligible (`SupersededTimer::key_bounds` and
`SupersededTimer::matches` in `executor/src/scalar.rs`). -/
def ArmedTimer.carries (timer : ArmedTimer) (host : NodeId) (event : Event) : Prop :=
  event.target = host ∧ event.key.originNode = host ∧
    event.kind = .retransmissionTimeout ∧
    event.key.phase = eventPhase .retransmissionTimeout ∧
    event.payload = timer.token.payload ∧ event.key.timeNs = timer.deadlineNs

instance (timer : ArmedTimer) (host : NodeId) (event : Event) :
    Decidable (timer.carries host event) := by
  unfold ArmedTimer.carries
  infer_instance

/-- The first match in the canonical future list owns this identity. A successful
dispatch must find its requested timer. Imported duplicates behind it remain schedulable
(`remove_superseded_timer` in `executor/src/scalar.rs`). -/
def cancelledTimer (parent : Event) (request : Option ArmedTimer)
    (pending : List Event) : Option Event :=
  request.bind fun timer =>
    pending.find? fun candidate => decide (timer.carries parent.target candidate)

/-- Queue owners pop the processed event, retire a superseded timeout, then insert
children. The lookup can use the original queue because only a reply, frame start or
departure tick can retire a different event
(`drive` in `executor/src/scalar.rs`, `drain_lp_inner` in `executor/src/safe_horizon.rs`,
`run_process` in `executor/src/cpu/rounds.rs`). -/
def eraseDispatched (parent : Event) (cancelled : Option Event)
    (pending : List Event) : List Event :=
  match cancelled with
  | none => pending.erase parent
  | some stale => (pending.erase parent).erase stale

def dispatchResidue (parent : Event) (request : Option ArmedTimer)
    (pending : List Event) : List Event :=
  eraseDispatched parent (cancelledTimer parent request pending) pending

@[simp] theorem dispatchResidue_none (parent : Event) (pending : List Event) :
    dispatchResidue parent none pending = pending.erase parent := rfl

theorem cancelledTimer_spec {parent stale : Event} {request : Option ArmedTimer}
    {pending : List Event} (h : cancelledTimer parent request pending = some stale) :
    stale ∈ pending ∧ ∃ timer, request = some timer ∧ timer.carries parent.target stale := by
  cases request with
  | none => contradiction
  | some timer =>
      change pending.find? (fun e => decide (timer.carries parent.target e)) = some stale at h
      have hmatch := List.find?_some h
      exact ⟨List.mem_of_find?_eq_some h, timer, rfl, of_decide_eq_true hmatch⟩

theorem cancelledTimer_least {parent stale : Event} {timer : ArmedTimer}
    {pending : List Event} (hordered : pending.Pairwise (fun a b => a.key < b.key))
    (h : cancelledTimer parent (some timer) pending = some stale)
    {other : Event} (hmem : other ∈ pending) (hmatch : timer.carries parent.target other) :
    stale.key ≤ other.key := by
  let selected := pending.filter fun e => decide (timer.carries parent.target e)
  have hhead : selected.head? = some stale := by
    unfold selected
    rw [List.head?_filter]
    exact h
  have hpairs : selected.Pairwise (fun a b => a.key < b.key) := hordered.filter _
  have hother : other ∈ selected := List.mem_filter.mpr ⟨hmem, decide_eq_true hmatch⟩
  obtain ⟨tail, heq⟩ := List.head?_eq_some_iff.mp hhead
  rw [heq] at hpairs hother
  rcases List.mem_cons.mp hother with rfl | htail
  · exact EventKey.le_refl _
  · exact EventKey.lt_implies_le ((List.pairwise_cons.mp hpairs).1 other htail)

theorem eraseDispatched_perm (parent : Event) (cancelled : Option Event)
    {left right : List Event} (h : left.Perm right) :
    (eraseDispatched parent cancelled left).Perm (eraseDispatched parent cancelled right) := by
  cases cancelled with
  | none => exact h.erase parent
  | some stale => exact (h.erase parent).erase stale

/-- Popping a local event and retiring a local timer leave the whole outbox intact. -/
theorem eraseDispatched_append {parent : Event} {request : Option ArmedTimer}
    {pending : List Event} (outbox : List Event)
    (hn : pending.Nodup) (hm : parent ∈ pending)
    (hahead : ∀ stale ∈ (cancelledTimer parent request pending).toList, parent.key < stale.key) :
    eraseDispatched parent (cancelledTimer parent request pending) (pending ++ outbox) =
      dispatchResidue parent request pending ++ outbox := by
  unfold dispatchResidue
  cases hc : cancelledTimer parent request pending with
  | none => exact List.erase_append_left _ hm
  | some stale =>
    have hlt := hahead stale (by simp [hc])
    have hne : stale ≠ parent := fun heq =>
      EventKey.lt_irrefl _ (by rw [heq] at hlt; exact hlt)
    have hmem := hn.mem_erase_iff.mpr ⟨hne, (cancelledTimer_spec hc).1⟩
    simp only [eraseDispatched, List.erase_append_left _ hm, List.erase_append_left _ hmem]

theorem eraseDispatched_sublist (parent : Event) (cancelled : Option Event)
    (pending : List Event) :
    (eraseDispatched parent cancelled pending).Sublist (pending.erase parent) := by
  cases cancelled with
  | none => exact List.Sublist.refl _
  | some _ => exact List.erase_sublist

theorem dispatchResidue_sublist (parent : Event) (request : Option ArmedTimer)
    (pending : List Event) :
    (dispatchResidue parent request pending).Sublist (pending.erase parent) :=
  eraseDispatched_sublist _ _ _

theorem mem_erase_of_mem_dispatchResidue {parent candidate : Event} {request : Option ArmedTimer}
    {pending : List Event} (h : candidate ∈ dispatchResidue parent request pending) :
    candidate ∈ pending.erase parent :=
  (dispatchResidue_sublist _ _ _).subset h

theorem mem_of_mem_dispatchResidue {parent candidate : Event} {request : Option ArmedTimer}
    {pending : List Event} (h : candidate ∈ dispatchResidue parent request pending) :
    candidate ∈ pending :=
  List.mem_of_mem_erase (mem_erase_of_mem_dispatchResidue h)

theorem mem_dispatchResidue_iff {parent candidate : Event} {request : Option ArmedTimer}
    {pending : List Event} (h : pending.Nodup) :
    candidate ∈ dispatchResidue parent request pending ↔
      candidate ≠ parent ∧ cancelledTimer parent request pending ≠ some candidate ∧
        candidate ∈ pending := by
  unfold dispatchResidue
  cases cancelledTimer parent request pending with
  | none => simp [eraseDispatched, h.mem_erase_iff]
  | some stale =>
      simp only [eraseDispatched, (h.erase parent).mem_erase_iff, h.mem_erase_iff,
        ne_eq, Option.some.injEq]
      grind

/-- An LP can only retire its own timeout. In particular, an earlier remote message
and a pacing tick using the same payload survive unchanged. -/
theorem mem_dispatchResidue_of_other_target {parent candidate : Event}
    {request : Option ArmedTimer} {pending : List Event}
    (h : pending.Nodup) (hne : candidate.target ≠ parent.target) :
    candidate ∈ dispatchResidue parent request pending ↔ candidate ∈ pending := by
  rw [mem_dispatchResidue_iff h]
  refine ⟨fun hmem => hmem.2.2, fun hmem => ⟨?_, ?_, hmem⟩⟩
  · exact fun heq => hne (congrArg Event.target heq)
  · intro hcancel
    obtain ⟨_, _, _, hmatch⟩ := cancelledTimer_spec hcancel
    exact hne hmatch.1

end DaysExecutor
