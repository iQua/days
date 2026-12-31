import Proof.Accept.RunBbr
import Proof.Dispatch.OnSpec.SprayRun

/-! # The books of one run, computed

`accepted_bbr_on_spec` gives a history of the flow, and leaves open whether it ends in the book `over`. For a run that is written out, this file
finds the last book. `causeAt` reads what an event is for the flow from the state before its call, and `lastBook` computes the books from
these causes with the functions of the specification. It refuses a step outside the limits, so a book that it returns is never `over`. -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {b b' last : Book} {m u : MachineState Rows} {frames : List (Frame Rows)}
  {x z : Rust} {s : MachineState Rows} {a : Raw} {mark : Bool} {κ : Cause} {now : Nat} {out : List SackSpec.Segment}

/-! ## The cause -/

/-- What the event `a` is for the flow, read from the state `x` before its call. An expired resend timer is left out (`Heard.here`). -/
def causeAt (p : Flow) (x : Rust) (a : Raw) : Cause :=
  let own := (content x a.payload.val).filter fun c => decide (c.2.flow = p.flow)
  match a.kind with
  | .PacketArrival => if own.isSome then .first else .other
  | .RemoteArrival => match own.bind fun c => heardAck c.2 (HostArm.held x p.source a.payload.val).sack with
    | some ack => .ack ack
    | none => .other
  | .PacingTimer => if a.payload = p.token then .tick else .other
  | _ => .other

theorem Means.reads {st : image.HostState} (means : Means run p a st κ) (during : run.During x s) (pending : wire a mark ∈ s.pending)
    (home : p.source ∈ run.image.nodes) (target : a.target.val = p.source.id) (pin : Pin run p) (timer : a.kind ≠ .RetransmissionTimeout) :
    κ = causeAt p x a := by
  have comes (arrives : a.kind = .PacketArrival ∨ a.kind = .RemoteArrival) :
      ∃ c, content x a.payload.val = some c ∧ run.values.content a.payload.val a.target.val = some c := by
    obtain ⟨c, here, there, _⟩ := during.comes _ pending (by
      rcases arrives with k | k
      · exact .inr (show kind a.kind = _ by rw [k]; rfl)
      · exact .inl (show kind a.kind = _ by rw [k]; rfl))
    exact ⟨c, here, there⟩
  have carries (remote : a.kind = .RemoteArrival) : HostArm.held x p.source a.payload.val = run.values.carried a.payload.val a.target.val := by
    rw [target]
    exact during.flying _ pending (.inl (show kind a.kind = _ by rw [remote]; rfl)) _ home target.symm
  unfold causeAt
  cases means with
  | first kind came own =>
    obtain ⟨c, here, there⟩ := comes (.inl kind)
    unfold Setting.brings at came
    rw [there] at came
    have flow : c.2.flow = p.flow := by cases came; exact own
    simp [kind, here, flow]
  | ack kind came own reads =>
    obtain ⟨c, here, there⟩ := comes (.inr kind)
    obtain ⟨_, came⟩ := came
    cases there.symm.trans came
    simp only [kind, here, Option.filter_some, own, decide_true, if_true, Option.bind_some, carries kind, reads]
  | timeout kind => exact absurd kind timer
  | tick kind own => simp [kind, pin.same own]
  | other first ack _ tick =>
    cases kind : a.kind with
    | PacketArrival =>
      obtain ⟨c, here, there⟩ := comes (.inl kind)
      have off := first kind c.1 (unmarked c.2) (by unfold Setting.brings; rw [there]; rfl)
      simp [here, show c.2.flow ≠ p.flow from off]
    | RemoteArrival =>
      obtain ⟨c, here, there⟩ := comes (.inr kind)
      by_cases own : c.2.flow = p.flow
      · simp only [here, Option.filter_some, own, decide_true, if_true, Option.bind_some, carries kind, ack kind c.2 ⟨c.1, there⟩ own]
      · simp only [here, Option.filter_some, own, decide_false, Bool.false_eq_true, if_false, Option.bind_none]
    | PacingTimer => simp [show a.payload ≠ p.token from fun same => tick kind (pin.departs same)]
    | _ => rfl

/-! ## The next book -/

def within (s : BbrSpec.Sender) (n cost now : Nat) : Bool :=
  decide (now ≤ BbrProof.lastTime) && decide (s.packets.length + 1 ≤ 1073741823) && decide (n + cost ≤ BbrProof.topBudget)

theorem within_of {s : BbrSpec.Sender} {n cost now : Nat} (yes : within s n cost now = true) : BbrProof.Within s n cost now := by
  simp only [within, Bool.and_eq_true, decide_eq_true_eq] at yes
  exact ⟨yes.1.1, yes.1.2, yes.2⟩

def paces (s : BbrSpec.Sender) (now : Nat) : Bool :=
  match s.next with
  | none => true
  | some (_, g) => !s.room || !decide (s.due ≤ now) ||
      decide (BbrSpec.divUp (g.size * BbrSpec.second * BbrSpec.tick) (s.handleRestartFromIdle now).conn.pacingRate ≤ 2 ^ 62)

theorem paces_of {s : BbrSpec.Sender} {now : Nat} (yes : paces s now = true) : BbrProof.Paces s now := by
  intro t g next room due
  simpa [paces, next, room, due] using yes

/-- The book after a step at `now`, or nothing if the step is outside a limit or the cause does not fit. -/
def nextBook (p : Flow) (now : Nat) : Cause → Book → Option Book
  | .first, .asleep =>
    if decide (now ≤ BbrProof.lastTime) && paces (p.opens now) now then some (.running now p.startCost (p.begin now).1) else none
  | .other, .running last n s => some (.running last n s)
  | .tick, .running _ n s =>
    if within s n (BbrProof.sendCost s) now && paces s now then some (.running now (n + BbrProof.sendCost s) (s.onTick now).1) else none
  | .ack ack, .running _ n s =>
    if within s n (BbrProof.ackCost s) now &&
      decide (((BbrProof.judged s ack now).generateRateSample (BbrProof.heard s ack now).2).2.rate ≤ BbrProof.topRate) &&
      paces ((BbrProof.judged s ack now).updateOnAck (BbrProof.heard s ack now).2 s.checkAppLimited.conn.inflight now) now
    then some (.running now (n + BbrProof.ackCost s) (s.onAck ack now).1) else none
  | _, _ => none

theorem Rule.next {c : Book} (rule : Rule p now κ b out b') (is : nextBook p now κ b = some c) : b' = c := by
  cases rule with
  | still =>
    cases b with
    | running => cases is; rfl
    | asleep | over => cases is
  | start free fits =>
    rcases free with rfl | rfl
    · cases is
    · simp only [nextBook] at is
      split at is
      · cases is; rfl
      · cases is
  | tick | ack | timeout =>
    simp only [nextBook] at is
    first
    | (split at is
       · cases is; rfl
       · cases is)
    | cases is
  | leaves why =>
    exfalso
    cases why with
    | start free no =>
      rcases free with rfl | rfl
      · cases is
      · simp only [nextBook] at is
        split at is
        · rename_i yes
          simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
          exact no ⟨yes.1, paces_of yes.2⟩
        · cases is
    | tick no =>
      simp only [nextBook] at is
      split at is
      · rename_i yes
        simp only [Bool.and_eq_true] at yes
        exact no ⟨within_of yes.1, paces_of yes.2⟩
      · cases is
    | timeout => cases is
    | ack _ no =>
      simp only [nextBook] at is
      split at is
      · rename_i yes
        simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
        exact no ⟨within_of yes.1.1, yes.1.2, paces_of yes.2⟩
      · cases is
  | closed => cases κ <;> cases is

/-- The books of a list of causes with their times. -/
def lastBook (p : Flow) : List (Nat × Cause) → Book → Option Book
  | [], b => some b
  | (now, κ) :: rest, b => (nextBook p now κ b).bind (lastBook p rest)

/-! ## A run that is written out -/

/-- **The causes of a log**, for the events at the host of the sender. `x` is the state before the first call. -/
inductive Heard (p : Flow) : Rust → List (Visit HeapT M Rust) → List (Nat × Cause) → Prop
  | done {x : Rust} : Heard p x [] []
  | away {x : Rust} {v : Visit HeapT M Rust} {log causes} (far : v.parent.target.val ≠ p.source.id) (rest : Heard p v.shown log causes) :
      Heard p x (v :: log) causes
  | here {x : Rust} {v : Visit HeapT M Rust} {log causes} {κ : Cause} (home : v.parent.target.val = p.source.id)
      (timer : v.parent.kind ≠ .RetransmissionTimeout) (is : causeAt p x v.parent = κ) (rest : Heard p v.shown log causes) :
      Heard p x (v :: log) ((v.parent.key.time_ns.val, κ) :: causes)

/-- The frame `i` handles the event of the visit `i`, in a state that shows the flow the same as the state before that visit. -/
def Along (run : Setting HeapT M A Y) (p : Flow) (x : Rust) (log : List (Visit HeapT M Rust)) (frames : List (Frame Rows)) : Prop :=
  ∀ (i : Nat) (f : Frame Rows), frames[i]? = some f → ∃ (v : Visit HeapT M Rust) (w z : Rust) (s : MachineState Rows) (mark : Bool), log[i]? = some v ∧ (x :: log.map Visit.shown)[i]? = some w ∧ causeAt p z v.parent = causeAt p w v.parent ∧
    run.During z s ∧ f.parent = wire v.parent mark ∧ f.parent ∈ s.pending

/-- **The last book of a run is the one that `lastBook` computes.** -/
theorem Heard.computed {log : List (Visit HeapT M Rust)} {causes : List (Nat × Cause)} {c : Book} (heard : Heard p x log causes)
    (along : Along run p x log frames) (long : frames.length = log.length) (home : p.source ∈ run.image.nodes) (host : p.source.kind = .host)
    (ids : (run.image.nodes.map (·.id)).Nodup) (pin : Pin run p) (trace : (history run p).Trace m b frames u last) (is : lastBook p causes b = some c) : last = c := by
  induction heard generalizing m b frames with
  | done =>
    cases trace with
    | done => cases is; rfl
    | next => simp at long
  | away far rest ih =>
    cases trace with
    | done => simp at long
    | @next _ _ _ _ _ _ f fs _ step move tail =>
      obtain ⟨v, w, z, s, mark, at', _, _, _, parent, _⟩ := along 0 f rfl
      cases at'
      have off : f.node ≠ p.source := fun same => far (by rw [← same, ← step.owner, parent]; rfl)
      obtain ⟨rfl, _⟩ := move.record.away off
      exact ih (fun i g at' => along (i + 1) g at') (by simpa using long) tail is
  | @here _ visit _ _ _ target timer reads rest ih =>
    cases trace with
    | done => simp at long
    | @next _ _ _ _ _ _ f fs _ step move tail =>
      obtain ⟨v, w, z, s, mark, at', before, like, during, parent, live⟩ := along 0 f rfl
      cases at'
      cases before
      obtain ⟨next, one, more⟩ := Option.bind_eq_some_iff.mp is
      have own : f.node = p.source := List.inj_on_of_nodup_map ids step.member home (by rw [← step.owner, parent]; exact target)
      obtain ⟨κ', out, rule, means, _⟩ := move.record.rule
      obtain ⟨a, mark', same, means⟩ := means own (by rintro rfl; revert one; unfold nextBook; split <;> simp_all) (own ▸ host)
      obtain rfl : a = visit.parent := (wire_injective (same.symm.trans parent)).1
      obtain rfl := (means.reads during (parent ▸ live) home target pin timer).trans (like.trans reads)
      rw [parent] at rule
      obtain rfl := rule.next one
      exact ih (fun i g at' => along (i + 1) g at') (by simpa using long) tail more

/-- **The log of an execution has these causes**, since the driver only takes the timers out of the state between two calls. -/
theorem along_of {d : Driver A Rust Y} {body : Body Rows} {q q' : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {c : Containers HeapT M A} {log : List (Visit HeapT M Rust)} (exec : Execution c d run.image body run.shape q before x y q' final log frames after)
    (takes : Into.Takes d) : Along run p x log frames := by
  intro i f at'
  obtain ⟨z, _, s, enters, _, sync, live, _, _⟩ := exec.told i f at'
  have view : (log.map (Visit.view c))[i]? = some f.observation := by rw [exec.batches, List.getElem?_map, at']; rfl
  rw [List.getElem?_map] at view
  obtain ⟨v, here, view⟩ := Option.map_eq_some_iff.mp view
  have parent : f.parent = wire v.parent _ := (congrArg Prod.fst view).symm
  cases i with
  | zero =>
    obtain rfl := enters
    exact ⟨v, z, z, s, _, here, rfl, rfl, during_of_sync sync, parent, live⟩
  | succ i =>
    obtain ⟨u, ts, ts', last, run⟩ := enters
    obtain ⟨is, _⟩ := Into.take (takes _ _ ▸ run)
    exact ⟨v, u.shown, z, s, _, here, by simp [last], by rw [is]; rfl, during_of_sync sync, parent, live⟩

end DispatchProof.OnSpec.Bbr
