import Proof.Roce.HiddenRate

/-! Follow a successful call to the sender event-log checker all the
way to the stored result. At a disclosed rate every state field is
compared. A hidden rate may defer only the predicted armed status. -/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

private theorem accepted {α β : Type} {m : Except String α} {k : α → Except String β}
    {y : β} (h : (m >>= k) = .ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m with
  | ok x => exact ⟨x, rfl, h⟩
  | error => contradiction

def compared (r : SenderRow) (known : Option Nat) (s : SenderState)
    (lo : Nat) (hi : Option Nat) (bounds : Nat × Option Nat) : Prop :=
  (r.after = s ∧ bounds = (lo, hi)) ∨
  (known = none ∧ s.creditQuanta = 0 ∧ {s with status := r.after.status} = r.after ∧
    ∃ t, statusThreshold r.config s = some t ∧
      boundRate r.srcLine (r.nodeId, r.flowId) t r.after.status lo hi = .ok bounds)

def checked (r : SenderRow) (stop : Option Nat) (p q : SenderTrack) : Prop :=
  let src := (r.nodeId, r.flowId)
  let floor := (p.flows.get? src).bind (·.windowParkFloor)
  checkSenderShape r = .ok () ∧
    ∃ flow, q.flows.get? src = some flow ∧
      let out := replaySender r (flow.rateBps.getD 0) floor
      flow.config = r.config ∧ flow.state = r.after ∧ flow.windowParkFloor = replayFloor r floor ∧
      r.emission = out.emission ∧
      checkStop stop r out.stopQuery (r.after.pacer != .stopped) p.stop = .ok q.stop ∧
      ∃ lo hi, compared r flow.rateBps out.state lo hi (flow.rateLow, flow.rateHigh)

set_option maxHeartbeats 500000 in
theorem check_sender_item_sound (r : SenderRow) (stop : Option Nat) (p q : SenderTrack)
    (controller : Option LeanGuard.Days.DcqcnEventLog.Row)
    (ok : checkSenderItem stop p r controller = .ok q) :
    checked r stop p q := by
  unfold checkSenderItem at ok
  -- Name the checker's shared continuations before splitting any branch.
  -- A rejected prefix cannot reach the next continuation.
  extract_lets -underBinder +onlyGivenNames atRow src prior start at ok
  have first : ∃ v, start v = .ok q := by
    clear_value start
    generalize prior = previous at ok
    split at ok
    · split at ok
      · obtain ⟨⟨⟩, _, ok⟩ := accepted ok
        exact ⟨_, ok⟩
      · split at ok
        · obtain ⟨⟨⟩, _, ok⟩ := accepted ok
          split at ok
          · obtain ⟨⟨a, b⟩, _, ok⟩ := accepted ok
            exact ⟨_, ok⟩
          · obtain ⟨⟨⟩, _, ok⟩ := accepted ok
            exact ⟨_, ok⟩
        · contradiction
    · obtain ⟨⟨⟩, _, ok⟩ := accepted ok
      obtain ⟨⟨⟩, _, ok⟩ := accepted ok
      obtain ⟨⟨⟩, _, ok⟩ := accepted ok
      exact ⟨_, ok⟩
  clear ok
  obtain ⟨⟨priorRate, low, high⟩, h⟩ := first
  dsimp -zeta only [start] at h
  obtain ⟨⟨⟩, shape, h⟩ := accepted h
  extract_lets -underBinder +onlyGivenNames pending at h
  have hp : pending () = .ok q := by
    clear_value pending
    generalize prior = previous at h
    split at h <;> obtain ⟨⟨⟩, _, h⟩ := accepted h <;> exact h
  clear h
  dsimp -zeta only [pending] at hp
  extract_lets -underBinder +onlyGivenNames park paused at hp
  have next : paused () = .ok q := by
    clear_value paused
    split at hp
    · obtain ⟨⟨⟩, _, hp⟩ := accepted hp
      exact hp
    · exact hp
  clear hp
  dsimp -zeta only [paused] at next
  obtain ⟨⟨joined, nextController⟩, _, h⟩ := accepted next
  obtain ⟨⟨⟩, _, h⟩ := accepted h
  -- Rate disclosure follows the controller join and due-time check.
  extract_lets -underBinder +onlyGivenNames current at h
  have revealed : ∃ k, current k = .ok q := by
    clear_value current
    split at h
    · obtain ⟨⟨⟩, _, h⟩ := accepted h
      exact ⟨_, h⟩
    · exact ⟨_, h⟩
  clear h
  obtain ⟨known, h⟩ := revealed
  dsimp -zeta only [current] at h
  extract_lets -underBinder +onlyGivenNames rate post at h
  have hr : post () = .ok q := by
    clear_value post
    split at h
    · obtain ⟨⟨⟩, _, h⟩ := accepted h
      exact h
    · exact h
  clear h
  dsimp -zeta only [post] at hr
  obtain ⟨⟨⟩, _, h⟩ := accepted hr
  extract_lets -underBinder +onlyGivenNames replay at h
  have run : replay () = .ok q := by
    clear_value replay
    split at h
    · split at h <;> obtain ⟨⟨⟩, _, h⟩ := accepted h <;> exact h
    · obtain ⟨⟨⟩, _, h⟩ := accepted h
      exact h
  clear h
  dsimp -zeta only [replay] at run
  obtain ⟨⟨⟩, _, run⟩ := accepted run
  obtain ⟨⟨⟩, _, run⟩ := accepted run
  obtain ⟨⟨⟩, _, run⟩ := accepted run
  obtain ⟨⟨⟩, sent, run⟩ := accepted run
  -- The only deferred comparison is the armed status at a hidden rate.
  extract_lets -underBinder +onlyGivenNames save at run
  let floor := prior.bind (·.windowParkFloor)
  let out := replaySender r (known.getD 0) floor
  have state : ∃ b, compared r known out.state low high b ∧ save b = .ok q := by
    clear_value save
    generalize he : statusThreshold r.config
      (replaySender r rate (prior.bind (·.windowParkFloor))).state = st at run
    split at run
    · obtain ⟨⟨⟩, credit, run⟩ := accepted run
      obtain ⟨⟨⟩, view, run⟩ := accepted run
      obtain ⟨b, bound, run⟩ := accepted run
      exact ⟨b, .inr ⟨rfl, of_decide_eq_true ((at_last ..).mp credit),
        of_decide_eq_true ((at_last ..).mp view), _, he, bound⟩, run⟩
    · obtain ⟨⟨⟩, view, run⟩ := accepted run
      exact ⟨(low, high), .inl ⟨of_decide_eq_true ((at_last ..).mp view), rfl⟩, run⟩
  clear run
  obtain ⟨⟨lo, hi⟩, state, run⟩ := state
  dsimp -zeta only [save] at run
  obtain ⟨bounds, clock, run⟩ := accepted run
  extract_lets -underBinder +onlyGivenNames finish at run
  have last : ∃ x, finish x = .ok q := by
    clear_value finish
    split at run
    · exact ⟨_, run⟩
    · split at run
      · obtain ⟨⟨⟩, _, run⟩ := accepted run
        exact ⟨_, run⟩
      · exact ⟨_, run⟩
  clear run
  obtain ⟨x, done⟩ := last
  have emission : r.emission = out.emission := of_decide_eq_true ((at_last ..).mp sent)
  simp only [finish, pure, Except.pure, Except.ok.injEq] at done
  subst q
  simp only [checked, src, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self,
    Option.some.injEq, exists_eq_left']
  exact ⟨shape, trivial, trivial, rfl, emission, clock, low, high, state⟩

/-- With a disclosed rate the complete saved state and emission must
be those of the replay, and the updated floor belongs to the same pair. -/
theorem disclosed_replay (r : SenderRow) (stop : Option Nat) (p q : SenderTrack)
    (controller : Option LeanGuard.Days.DcqcnEventLog.Row) (flow : FlowTrack) (rate : Nat)
    (ok : checkSenderItem stop p r controller = .ok q)
    (saved : q.flows.get? (r.nodeId, r.flowId) = some flow) (known : flow.rateBps = some rate) :
    let floor := (p.flows.get? (r.nodeId, r.flowId)).bind (·.windowParkFloor)
    let out := replaySender r rate floor
    flow.state = out.state ∧ r.after = out.state ∧ r.emission = out.emission ∧
      flow.windowParkFloor = replayFloor r floor ∧
      checkStop stop r out.stopQuery (r.after.pacer != .stopped) p.stop = .ok q.stop := by
  obtain ⟨_, next, found, _, view, floor, sent, clock, lo, hi, matchState⟩ :=
    check_sender_item_sound r stop p q controller ok
  have same : next = flow := Option.some.inj (found.symm.trans saved)
  subst next
  rw [known] at matchState sent clock
  have exactState := matchState.resolve_right (fun h => by cases h.1)
  exact ⟨view.trans exactState.1, exactState.1, sent, floor, clock⟩

end RoceProof.Guard
