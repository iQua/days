import Proof.Round.Link
import Proof.Round.Turn

/-! # What a step of the serial run says about its event

`Shipped.passes`: each step of the shipped run meets the premises that `Whole.round` has about the serial engine alone. A run with Swift needs
one fact more, and so does a run with spraying. Both are premises here. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open DispatchProof.Start hiding State packets Packet
open Model

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}

/-- The laws of the arm of this event. -/
theorem Shipped.lawful (E : Shipped r t SWIFT) : Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (ranBodies SWIFT r)) := .dispatched fun h => (E.proves h).lawful

/-- The end of a transmission only wakes the port. -/
theorem completes_children {disc : Discipline (SwitchArm.Role HostArm.Kept)} {h m a mark input seq rows req res}
    (call : Completes r.image disc h m a mark input seq rows req res) : ∀ c ∈ res.children, c.kind = .txReady := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call
  intro c mem
  change c ∈ (if reserve then [_] else []) at mem
  cases reserve with
  | false => cases mem
  | true => cases List.mem_singleton.mp mem; rfl

/-- The body of the end of a transmission is the same with and without Swift. -/
theorem ran_completes {h : model.TransitionHandler} {k : NodeKind} (is : handler h = (k, .txComplete)) :
    ranBodies SWIFT r h = Completes r.image (SwitchArm.ports HostArm.finishing) := by
  cases h <;> simp [handler] at is <;> cases SWIFT <;> rfl

/-- A channel carries arrivals. -/
theorem Shipped.directed (E : Shipped r t SWIFT) : ChannelsReferenceDirectedLinks r.image := by
  have := E.machine.static
  unfold StaticImageWellFormed at this
  tauto

section
variable {g : State} {m : MachineState Rows}

/-- The table has a choice for the packet, so the sprayer has one on record. -/
theorem noted_of {p : event.PayloadId} (some' : picked g.spray p.val ≠ none) : SwitchArm.Noted g p.val := by
  refine ⟨p, rfl, fun no => some' ?_⟩
  unfold Completion.drawnFor at no
  cases h : g.spray with
  | none => rfl
  | some sp =>
    rw [h] at no
    change Completion.choiceAt sp _ = none at no
    unfold Completion.choiceAt at no
    split at no
    · cases no
    · next none' => exact none'

variable (E : Shipped r t SWIFT) (sync : Synced r.image r.shape g m)
include E sync

/-- **A packet with a path choice goes over links in the service lane.** -/
theorem Shipped.steered {p : event.PayloadId} (some' : picked g.spray p.val ≠ none) : (r.image.packetIdentity p.val).kind.deliveryLane = some .service := by
  obtain ⟨u, known, travels⟩ := (during_of sync).steered p.val (noted_of some')
  rw [E.shared.listed.packet known]; exact travels

end

/-- A child is not before its cause. -/
theorem Backed.after' (T : Taken r SWIFT s before b f) {c : Raw} (mem : c ∈ s.children) : s.parent.key.time_ns.val ≤ c.key.time_ns.val := by
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem mem
  have := (EventProof.child_obligations (realized _)).1 _ _ _ _ T.called.transition _ inside
  rw [T.called.parent] at this
  exact time_le (EventKey.lt_implies_le this)

/-- A ready event at the head excludes a completion in the earliest
    time slice, including at a different LP. -/
theorem Backed.clear (T : Taken r SWIFT s before b f) (ready : s.parent.kind = .TxReady) :
    ∀ k q, ¬CompletionDue s.pending s.before.image.stop_time_ns.val k q := by
  rw [T.pending]
  rintro k q ⟨c, mem, done, _, _, _, first⟩
  have least := T.least
  have le := first _ least.1
  have order := least.2.2 c mem (due_before least.2.1 le)
  have sound := T.sync.valid.2.2.2.2.1
  have early : c.key.phase = 1 := by rw [sound.phases c mem, done]; rfl
  have late : (project r.c.marks s.parent).key.phase = 2 := by
    rw [sound.phases _ least.1, show (project r.c.marks s.parent).kind = .txReady from congrArg kind ready]
    rfl
  rcases order with lt | ⟨_, lt | ⟨eq, _⟩⟩ <;> omega

/-- If a transmission still holds an arriving packet, its completion is
    pending and no later than the arrival. The arrival is least eligible. -/
theorem Shipped.overlap (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f)
    (remote : s.parent.kind = .RemoteArrival) (k : Node) (mem : k ∈ s.before.image.nodes.val)
    (busy : serves s.before k s.parent.payload.val ≠ 0) :
    CompletionDue s.pending s.before.image.stop_time_ns.val k s.parent.payload.val := by
  have declared := E.declared T.sync mem
  have stage := during_of T.sync
  rw [(rowed T.sync declared).2] at busy
  have active : s.parent.payload.val ∈ (before.localState (descriptor k)).committedService := by
    by_contra out
    exact busy (ite_eq_right out)
  obtain ⟨c, held, done, home, same⟩ := stage.rests.serves _ declared _ active
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, history, _⟩ := stage.here
  have le := history.flight.due T.sync.valid.2.2.2.2.2.1 T.least.1 (congrArg kind remote) held done same
  rw [T.pending]
  have within : c.key.timeNs ≤ s.before.image.stop_time_ns.val := by
    rw [(still_of T.sync).image, ← E.limit]
    exact le.trans T.least.2.1.1
  refine ⟨c, held, done, home, same, within, fun a pending => ?_⟩
  by_contra tooEarly
  have earlier := (Nat.le_of_lt (Nat.lt_of_not_ge tooEarly)).trans le
  exact tooEarly (le.trans (time_le (T.least.2.2 _ pending (due_before T.least.2.1 earlier))))

section
variable (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
include E T member owner

theorem Shipped.node : f.node = descriptor n := by
  have declared := E.declared T.sync member
  have same : f.node.id = (descriptor n).id := T.called.returned.target.trans (congrArg UScalar.val owner).symm
  have ids : (r.image.nodes.map (·.id)).Nodup := E.machine.ids
  exact List.inj_on_of_nodup_map ids T.called.member declared same

/-- What the LP transmits before the call, and after it. -/
theorem Shipped.served (q : Nat) : (serves s.before n q = if q ∈ f.input.committedService then 1 else 0) ∧
    serves s.called n q = if q ∈ f.result.nextState.committedService then 1 else 0 := by
  have is := E.node T member owner
  have declared := E.declared T.sync member
  constructor
  · rw [(rowed T.sync declared).2 q, T.called.input, is]
  · have here := (rowed T.after declared).2 q
    rw [← is, committed T.called] at here
    have eq : (materializeScalarResult r.image f.node f.parent f.result before).localState f.node = f.result.nextState := by simp [materializeScalarResult]
    rw [eq] at here
    exact here

omit member owner in
theorem Shipped.started : Starts r.image (HostArm.wakeChoice r.port) f.node s.parent f.input f.result := E.lawful.starts T.called.returned.called.1

/-- A choice on a message identifies the step as a service start.
    In particular the sender still holds the packet in service. -/
theorem Shipped.sends_choice : ∀ c ∈ s.sent, picked s.called.spray c.payload.val ≠ none →
    s.parent.kind = .TxReady ∧ serves s.called n c.payload.val ≠ 0 := by
  intro c mem some'
  have lane := E.steered T.after some'
  have starts := E.started T
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem (List.mem_filter.mp mem).1
  have remote : (project r.c.marks c).kind = .remoteArrival := by
    have away := (List.mem_filter.mp mem).2
    have away : (project r.c.marks c).target ≠ f.node.id := fun eq => (of_decide_eq_true away) (UScalar.eq_of_val_eq (eq.trans T.called.returned.target))
    obtain ⟨channel, declared, carries, _⟩ := T.effects.channels _ inside away
    obtain ⟨_, _, _, _, is⟩ := E.directed channel declared
    exact carries.2.2.1.symm.trans is
  have carried : c.payload.val ∈ carried r.image .remoteArrival f.result.children :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨inside, by simp only [decide_eq_true_eq]; exact ⟨remote, lane⟩⟩, rfl⟩
  by_cases ready : s.parent.kind = .TxReady
  · refine ⟨ready, fun idle => ?_⟩
    obtain ⟨_, now, _, sends⟩ := starts.ready ready
    rw [sends] at carried
    replace carried := now.mem_iff.mpr (List.mem_append_left _ carried)
    rw [(E.served T member owner c.payload.val).2, ite_eq_left carried] at idle
    cases idle
  · rw [starts.quiet ready] at carried; cases carried

/-- **What the step says about its event.** `alone` comes from `Shipped.alone`. `control` comes from `Shipped.unrouted`, and `marks` from `starts_marks`. -/
theorem Shipped.passes (alone : n.kind = .Host → s.parent.kind = .TxReady → ∀ q ∈ lines s.before n, MayStamp SWIFT s.called q → serves s.called n q ≠ 0 → ∀ k ∈ s.before.image.nodes.val, serves s.before k q = 0)
    (control : r.SPRAY = true → ∀ c ∈ s.sent, serves s.called n c.payload.val = 0 → picked s.called.spray c.payload.val = none)
    (marks : n.kind = .Switch → s.parent.kind = .TxReady → ∀ q x₀ x, packets s.before q = some x₀ → packets s.called q = some x → Near x.descriptor x₀.descriptor) : Passes SWIFT (Left r) n s := by
  have starts := E.started T
  have served := E.served T member owner
  have before' : ∀ q, serves s.before n q ≠ 0 ↔ q ∈ f.input.committedService := fun q => by rw [(served q).1]; simp
  have after' : ∀ q, serves s.called n q ≠ 0 ↔ q ∈ f.result.nextState.committedService := fun q => by rw [(served q).2]; simp
  have children : ∀ {c : Raw}, c ∈ s.children → project r.c.marks c ∈ f.result.children := fun mem =>
    T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem mem
  have remote : ∀ c ∈ s.sent, (project r.c.marks c).kind = .remoteArrival := fun c mem => by
    obtain ⟨inside, away⟩ := List.mem_filter.mp mem
    have away : (project r.c.marks c).target ≠ f.node.id := fun eq => (of_decide_eq_true away) (UScalar.eq_of_val_eq (eq.trans T.called.returned.target))
    obtain ⟨channel, declared, carries, _⟩ := T.effects.channels _ (children inside) away
    obtain ⟨_, _, _, _, is⟩ := E.directed channel declared
    exact carries.2.2.1.symm.trans is
  refine { wakes := fun kind' c mem => ?_, frees := fun q was gone => ?_, ends := fun kind' => ?_, starts := fun q none' some' => ?_, alone := alone, marks := fun switch due q _ => marks switch due q,
           timers := fun u mem => ?_, crosses := fun c mem => ⟨kind_injective (remote c mem), fun idle => ?_⟩,
           carries := fun c mem some' => (E.sends_choice T member owner c mem some').1, overlap := E.overlap T,
           ordered := Backed.clear T, later := fun _ mem => Backed.after' T mem }
  · have branch := T.called.branch
    rw [T.called.parent, show (project r.c.marks s.parent).kind = .txComplete from congrArg kind kind'] at branch
    have call := T.called.returned.called.1
    rw [Dispatched, ran_completes branch] at call
    exact kind_injective (completes_children call _ (children mem))
  · have inside := (before' q).mp was
    have out : q ∉ f.result.nextState.committedService := fun no => (after' q).mpr no gone
    by_cases ready : s.parent.kind = .TxReady
    · exact (out ((starts.ready ready).2.1.mem_iff.mpr (List.mem_append_right _ inside))).elim
    by_cases done : s.parent.kind = .TxComplete
    · rw [(starts.done done).2] at out
      by_contra ne
      exact out ((List.mem_erase_of_ne ne).mpr inside)
    · rw [starts.other ready done] at out; exact absurd inside out
  · by_contra some'
    have inside := (after' _).mp some'
    rw [(starts.done kind').2, T.called.input] at inside
    have once := (T.sync.valid.2.2.2.2.1.copies _ T.called.member)
    exact (List.nodup_append.mp once).2.1.not_mem_erase inside
  · have inside := (after' q).mp some'
    have out : q ∉ f.input.committedService := fun no => (before' q).mpr no none'
    by_cases ready : s.parent.kind = .TxReady
    · obtain ⟨_, next, _, arrival⟩ := starts.ready ready
      replace inside := (List.mem_append.mp (next.mem_iff.mp inside)).resolve_right out
      rw [← arrival] at inside
      obtain ⟨c, mem, rfl⟩ := List.mem_map.mp inside
      obtain ⟨mem, is⟩ := List.mem_filter.mp mem
      have pending : c ∈ (commit r.image before b f).pending := by
        rw [committed T.called]
        exact (mem_insertEvents_iff ..).mpr (.inl mem)
      obtain ⟨u, there, _⟩ := (during_of T.after).comes c pending (.inl (of_decide_eq_true is).1)
      obtain ⟨x, there, _⟩ := live_iff.mp (fun no => nomatch there.symm.trans no)
      exact fun no => nomatch there.symm.trans no
    by_cases done : s.parent.kind = .TxComplete
    · rw [(starts.done done).2] at inside; exact absurd (List.mem_of_mem_erase inside) out
    · rw [starts.other ready done] at inside; exact absurd inside out
  · rw [T.timers] at mem
    have request := T.called.returned.request
    cases h : b.request with
    | none => rw [h] at mem; cases mem
    | some u' =>
      rw [h] at mem request
      cases List.mem_singleton.mp mem
      cases h' : f.result.supersededTimer with
      | none => rw [h'] at request; exact request.elim
      | some timer => rw [h'] at request; exact UScalar.eq_of_val_eq request.1.symm
  · cases on : r.SPRAY with
    | true => exact control on c mem idle
    | false =>
      have off : r.net.spray.isSome = false := by
        by_contra no
        have := E.machine.mode (Bool.eq_true_of_not_eq_false no)
        rw [on] at this; cases this
      have := (still_of T.after).sprays.trans off
      have : s.after.spray = none := Option.not_isSome_iff_eq_none.mp (by rw [this]; exact Bool.false_ne_true)
      rw [show s.called.spray = none from this]; rfl

end

end RoundProof
