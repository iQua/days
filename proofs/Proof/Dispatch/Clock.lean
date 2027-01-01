import Proof.Dispatch.PortView
import Proof.Dispatch.SwitchState
import Proof.Dispatch.Sound
import Proof.Dispatch.Rational
import Proof.Wfq.Complete

/-! # The WFQ clock of a switch LP

`stepped` is the discipline's completion step, and `wfq_clock` proves that it
is the specification's clock. That needs facts about the running clock.
`Clock` states them for one LP, on its decoded state. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion

/-- The discipline's completion step: the shipped WFQ step at a WFQ queue,
    and nothing at the others. `wfq_clock` relates it to the specification. -/
def stepped (kept : Kept) (seen : List Seen) (parent : event.Event) : Kept :=
  match kept.queues, seen with
  | [q], [some (_, packet)] =>
    match q.scheduler with
    | .WeightedFairQueue wfq =>
      match (scalar.wfq.complete Rational.arithmetic Library.tagOps wfq packet parent.key.time_ns
          (rateOf kept.net q.egress_link) parent.target).match with
      | .ok (.Ok _, after) => { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] }
      | _ => kept
    | _ => kept
  | _, _ => kept

/-- **The shipped WFQ step is the specification's.** The arithmetic and the
    tag table are the proved ones, so nothing is assumed about them. -/
theorem wfq_clock {kept : Kept} {q : image.SwitchQueueState} {stamp : Option Nat}
    {packet : image.PacketDescriptor} {parent : event.Event} {wfq : WfqProof.State Library.Finish}
    (queues : kept.queues = [q]) (kind : q.scheduler = .WeightedFairQueue wfq)
    (valid : WfqProof.Valid wfq) (monotone : wfq.last_updated_ns.val ≤ parent.key.time_ns.val)
    (positive : 0 < WfqProof.count wfq packet)
    (present : WfqProof.Bound Library.tag wfq.packet_finish_times packet.id.val)
    (waiting : List event.PayloadId) :
    ∃ after, stepped kept [some (stamp, packet)] parent =
        { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] } ∧
      WfqProof.Valid after ∧
      WfqSpec.complete (WfqProof.port Library.tag wfq waiting (some packet.id))
          (rateOf kept.net q.egress_link).val parent.key.time_ns.val (WfqProof.packet packet) =
        .ok (WfqProof.port Library.tag after waiting none) := by
  obtain ⟨after, run, good, spec, _⟩ := WfqProof.complete_refines Rational.exact Library.table valid
    parent.key.time_ns (rateOf kept.net q.egress_link) parent.target waiting monotone positive present
  exact ⟨after, by simp only [stepped, queues, kind, run, Result.match.ok], good, spec⟩

/-- The WFQ state of the LP's queue, if WFQ serves it. -/
def wfqOf (kept : Kept) : Option (WfqProof.State Library.Finish) :=
  match kept.queues with
  | [q] => match q.scheduler with
    | .WeightedFairQueue wfq => some wfq
    | _ => none
  | _ => none

/-- The descriptors of the packets that the LP holds. -/
def descriptors (seen : List Seen) : List image.PacketDescriptor :=
  seen.filterMap fun x => x.map Prod.snd

/-- **The clock facts of one LP** that holds the packets `ids`. The clock is
    valid. Every held packet has a finish tag, and the clock counts it once in
    its class. -/
structure Clock (kept : Kept) (ids : List Nat) (seen : List Seen) : Prop where
  /-- Every held packet is resident, under its own payload. -/
  named : seen.map (fun x => x.map fun y => y.2.id.val) = ids.map some
  valid : ∀ wfq, wfqOf kept = some wfq → WfqProof.Valid wfq
  tagged : ∀ wfq, wfqOf kept = some wfq → ∀ d ∈ descriptors seen,
    WfqProof.Bound Library.tag wfq.packet_finish_times d.id.val
  counted : ∀ wfq, wfqOf kept = some wfq → ∀ c < wfq.weights.val.length,
    (WfqProof.clock wfq).activePackets.getD c 0 =
      (descriptors seen).countP fun d => WfqProof.classId wfq d = c

theorem wfqOf_some {kept : Kept} {wfq : WfqProof.State Library.Finish}
    (which : wfqOf kept = some wfq) :
    ∃ q, kept.queues = [q] ∧ q.scheduler = .WeightedFairQueue wfq := by
  unfold wfqOf at which
  split at which
  · rename_i q queues
    split at which
    · rename_i w kind; exact ⟨q, queues, by rw [kind, Option.some.inj which]⟩
    · cases which
  · cases which

/-- The class of a held packet is not empty. -/
theorem Clock.positive {kept : Kept} {ids : List Nat} {seen : List Seen}
    {wfq : WfqProof.State Library.Finish} {packet : image.PacketDescriptor} (clock : Clock kept ids seen)
    (which : wfqOf kept = some wfq) (mine : packet ∈ descriptors seen) :
    0 < WfqProof.count wfq packet := by
  have inside : WfqProof.classId wfq packet < wfq.weights.val.length := by
    have := Nat.mod_lt packet.flow.val (clock.valid wfq which).classes
    simpa [WfqProof.classId, WfqProof.weights, WfqProof.packet,
      LeanGuard.Days.Semantics.packetClass] using this
  rw [WfqProof.count, clock.counted wfq which _ inside]
  exact List.countP_pos_iff.mpr ⟨packet, mine, by simp⟩

/-- **In every state of the invariant, the shipped WFQ completion is the
    specification's.** `Clock` and `BehindAt` give the premises of `wfq_clock`. -/
theorem Clock.meets_spec {kept : Kept} {ids : List Nat} {payload : Nat} {waiting : List Seen}
    {stamp : Option Nat} {packet : image.PacketDescriptor} {parent : event.Event}
    {wfq : WfqProof.State Library.Finish}
    (clock : Clock kept (ids ++ [payload]) (waiting ++ [some (stamp, packet)]))
    (which : wfqOf kept = some wfq) (time : wfq.last_updated_ns.val ≤ parent.key.time_ns.val)
    (queue : List event.PayloadId) :
    ∃ q after, kept.queues = [q] ∧ wfqOf (stepped kept [some (stamp, packet)] parent) = some after ∧
      WfqSpec.complete (WfqProof.port Library.tag wfq queue (some packet.id))
          (rateOf kept.net q.egress_link).val parent.key.time_ns.val (WfqProof.packet packet) =
        .ok (WfqProof.port Library.tag after queue none) := by
  obtain ⟨q, queues, kind⟩ := wfqOf_some which
  have mine : packet ∈ descriptors (waiting ++ [some (stamp, packet)]) := by simp [descriptors]
  obtain ⟨after, result, _, spec⟩ := wfq_clock (stamp := stamp) queues kind (clock.valid wfq which) time
    (clock.positive which mine) (clock.tagged wfq which packet mine) queue
  exact ⟨q, after, queues, by rw [result]; rfl, spec⟩

/-- The specification's completion takes one packet off its class and moves
    the clock to the present. -/
theorem complete_counts {line rate : Nat} {weights : List Nat} {before after : LeanGuard.Days.Semantics.Wfq.State}
    {c now : Nat} (run : LeanGuard.Days.Semantics.Wfq.complete line rate weights before c now = .ok after) :
    after.activePackets = before.activePackets.set c (before.activePackets.getD c 0 - 1) ∧
      after.lastUpdatedNs = now := by
  unfold LeanGuard.Days.Semantics.Wfq.complete LeanGuard.Shared.require at run
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at run
  repeat' split at run
  all_goals first
    | cases run; exact ⟨rfl, rfl⟩
    | cases run

/-- **The completion step keeps the clock facts** and moves the clock to the
    event's time. The LP held `payload` in service, described by `last`. -/
theorem stepped_clock {kept : Kept} {ids : List Nat} {payload : Nat} {waiting : List Seen}
    {last : Seen} {parent : event.Event} (clock : Clock kept (ids ++ [payload]) (waiting ++ [last]))
    (absent : payload ∉ ids)
    (time : ∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) :
    Clock (stepped kept [last] parent) ids waiting ∧
      ∀ wfq, wfqOf (stepped kept [last] parent) = some wfq →
        wfq.last_updated_ns.val ≤ parent.key.time_ns.val := by
  have size : waiting.length = ids.length := by
    have := congrArg List.length clock.named; simpa using this
  have both := clock.named
  rw [List.map_append, List.map_append] at both
  obtain ⟨names, lastName⟩ := List.append_inj both (by simpa using size)
  obtain ⟨⟨stamp, packet⟩, rfl⟩ : ∃ y, last = some y := by
    cases last with
    | none => simp at lastName
    | some y => exact ⟨y, rfl⟩
  have ident : packet.id.val = payload := by simpa using lastName
  have held : descriptors (waiting ++ [some (stamp, packet)]) = descriptors waiting ++ [packet] := by
    simp [descriptors]
  have others : ∀ d ∈ descriptors waiting, d.id.val ≠ packet.id.val := by
    intro d mem same
    obtain ⟨x, inside, eq⟩ := List.mem_filterMap.mp mem
    have : some d.id.val ∈ waiting.map fun x => x.map fun y => y.2.id.val := by
      refine List.mem_map.mpr ⟨x, inside, ?_⟩
      cases x with
      | none => cases eq
      | some y => cases eq; rfl
    rw [names] at this
    exact absent (by simpa [same, ident] using this)
  cases which : wfqOf kept with
  | none =>
    have idle : stepped kept [some (stamp, packet)] parent = kept := by
      unfold wfqOf at which
      unfold stepped
      split
      · rename_i q _ _ queues seen
        rw [queues] at which
        split
        · rename_i w kind; simp [kind] at which
        · rfl
      · rfl
    rw [idle]
    exact ⟨⟨names, by simp [which], by simp [which], by simp [which]⟩, by simp [which]⟩
  | some wfq =>
    obtain ⟨q, queues, kind⟩ := wfqOf_some which
    have valid := clock.valid wfq which
    have mine : packet ∈ descriptors (waiting ++ [some (stamp, packet)]) := by simp [held]
    have positive := clock.positive which mine
    obtain ⟨after, run, good, spec, tags⟩ := WfqProof.complete_refines Rational.exact Library.table
      valid parent.key.time_ns (rateOf kept.net q.egress_link) parent.target [] (time wfq which)
      positive (clock.tagged wfq which packet mine)
    have result : stepped kept [some (stamp, packet)] parent =
        { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] } := by
      simp only [stepped, queues, kind, run, Result.match.ok]
    have now' : wfqOf (stepped kept [some (stamp, packet)] parent) = some after := by
      rw [result]; rfl
    have facts : WfqProof.weights after = WfqProof.weights wfq ∧
        (WfqProof.clock after).activePackets = (WfqProof.clock wfq).activePackets.set
          (WfqProof.classId wfq packet) (WfqProof.count wfq packet - 1) ∧
        after.last_updated_ns.val = parent.key.time_ns.val := by
      simp only [WfqSpec.complete, WfqProof.port, WfqProof.packet, Option.map_some, beq_self_eq_true,
        ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure] at spec
      cases step : LeanGuard.Days.Semantics.Wfq.complete 0 (rateOf kept.net q.egress_link).val
          (WfqProof.weights wfq) (WfqProof.clock wfq)
          (LeanGuard.Days.Semantics.packetClass (WfqProof.packet packet) (WfqProof.weights wfq).length)
          parent.key.time_ns.val with
      | error _ =>
        simp only [WfqProof.packet] at step
        rw [step] at spec; cases spec
      | ok state =>
        have moved := complete_counts step
        simp only [WfqProof.packet] at step
        rw [step] at spec
        have same' := Except.ok.inj spec
        have clocks : state = WfqProof.clock after := congrArg WfqSpec.Port.clock same'
        have loads : WfqProof.weights wfq = WfqProof.weights after := congrArg WfqSpec.Port.weights same'
        rw [clocks] at moved
        exact ⟨loads.symm, moved.1, moved.2⟩
    obtain ⟨loads, counts, moved⟩ := facts
    have lengths : after.weights.val.length = wfq.weights.val.length := by
      have := congrArg List.length loads; simpa [WfqProof.weights] using this
    have classes : ∀ d, WfqProof.classId after d = WfqProof.classId wfq d := fun d => by
      simp only [WfqProof.classId, loads]
    refine ⟨⟨names, ?_, ?_, ?_⟩, ?_⟩
    · intro w eq; cases now'.symm.trans eq; exact good
    · intro w eq d mem
      cases now'.symm.trans eq
      have old := clock.tagged wfq which d (by rw [held]; exact List.mem_append_left _ mem)
      obtain ⟨v, found, fine⟩ := old
      exact ⟨v, by rw [tags, ite_eq_right (others d mem)]; exact found, fine⟩
    · intro w eq c bound
      cases now'.symm.trans eq
      rw [lengths] at bound
      have before := clock.counted wfq which c bound
      rw [held, List.countP_append] at before
      have long : c < (WfqProof.clock wfq).activePackets.length := by
        simpa [WfqProof.clock, valid.counts] using bound
      simp only [classes, counts]
      rw [List.getD_eq_getElem?_getD] at before ⊢
      by_cases mineC : WfqProof.classId wfq packet = c
      · subst mineC
        rw [List.getElem?_set_self long]
        rw [WfqProof.count, List.getD_eq_getElem?_getD, before]
        simp
      · rw [List.getElem?_set_ne mineC, before]
        simp [mineC]
    · intro w eq; cases now'.symm.trans eq; exact moved.le

/-! ## The clock facts of the whole machine -/

variable {H : Type}

/-- `Clock` at a switch LP. A host has no WFQ clock. -/
def ClockAt : {k : NodeKind} → RoleState (family (Role H)) k → Prop
  | .host, _ => True
  | .switch, st => EachPort (fun k _ ids w b => Clock k ids (w ++ b)) st

theorem ClockAt.one {st : RoleState (family (Role H)) .switch} (one : st.privateState.layout = none) :
    ClockAt st ↔ Clock st.privateState.rest st.wireCopies
      (st.privateState.waiting ++ st.privateState.serving) :=
  EachPort.one (P := fun k _ ids w b => Clock k ids (w ++ b)) one

/-- The LP's WFQ clock is not ahead of time `t`. -/
def BehindAt (t : Nat) : {k : NodeKind} → RoleState (family (Role H)) k → Prop
  | .host, _ => True
  | .switch, st => EachPort (fun k _ _ _ _ => ∀ wfq, wfqOf k = some wfq → wfq.last_updated_ns.val ≤ t) st

theorem BehindAt.one {st : RoleState (family (Role H)) .switch} {t : Nat} (one : st.privateState.layout = none) :
    BehindAt t st ↔ ∀ wfq, wfqOf st.privateState.rest = some wfq → wfq.last_updated_ns.val ≤ t :=
  EachPort.one (P := fun k _ _ _ _ => ∀ wfq, wfqOf k = some wfq → wfq.last_updated_ns.val ≤ t) one

theorem BehindAt.mono {t u : Nat} (le : t ≤ u) :
    ∀ {k : NodeKind} {st : RoleState (family (Role H)) k}, BehindAt t st → BehindAt u st
  | .host, _, _ => trivial
  | .switch, st, behind => by
    simp only [BehindAt, EachPort] at behind ⊢
    cases state : st.privateState.layout <;> rw [state] at behind
    · exact fun w eq => (behind w eq).trans le
    · exact fun i port found w eq => (behind i port found w eq).trans le

structure Ticking (image : SimulationImage (family (Role H)))
    (s : MachineState (family (Role H))) : Prop where
  clocks : ∀ m ∈ image.nodes, ClockAt (s.localState m)
  /-- No clock is ahead of an event that has yet to run. -/
  past : ∀ m ∈ image.nodes, ∀ b ∈ s.pending, BehindAt b.key.timeNs (s.localState m)

/-- **What each arm owes for one call** about the WFQ clocks. A host arm owes
    only `later`. -/
structure Ticks {n : NodeDescriptor} (e : Event)
    (r : TransitionResult (family (Role H)) n.kind) : Prop where
  clock : ClockAt r.nextState
  behind : BehindAt e.key.timeNs r.nextState
  later : ∀ c ∈ r.children, e.key.timeNs ≤ c.key.timeNs

variable {image : SimulationImage (family (Role H))} {s : MachineState (family (Role H))}
  {n : NodeDescriptor} {e : Event} {r : TransitionResult (family (Role H)) n.kind}

/-- **Every arm keeps `Ticking`** once it has its `Ticks`. -/
theorem Ticking.step (ticking : Ticking image s) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending)
    (first : ∀ b ∈ s.pending, e.key.timeNs ≤ b.key.timeNs) (ticks : Ticks e r) :
    Ticking image (materializeScalarResult image n e r s) := by
  have here : (materializeScalarResult image n e r s).localState n = r.nextState := by
    simp [materializeScalarResult]
  have away : ∀ m, m ≠ n → (materializeScalarResult image n e r s).localState m = s.localState m :=
    fun m ne => by simp [materializeScalarResult, ne]
  constructor
  · intro m declared
    by_cases eq : m = n
    · subst eq; rw [here]; exact ticks.clock
    · rw [away m eq]; exact ticking.clocks m declared
  · intro m declared b mem
    have late : e.key.timeNs ≤ b.key.timeNs := by
      rcases pending_after canonical b mem with child | ⟨old, _⟩
      · exact ticks.later b child
      · exact first b old
    by_cases eq : m = n
    · subst eq; rw [here]; exact ticks.behind.mono late
    · rw [away m eq]; exact (ticking.past m declared e live).mono late

/-- The least eligible event is not later than any pending event. -/
theorem least_first {stop : Nat} {cut : Option Nat}
    (least : IsLeastEligible (FelSpec.Eligible stop cut) e s.pending) :
    ∀ b ∈ s.pending, e.key.timeNs ≤ b.key.timeNs := by
  intro b mem
  by_cases runs : FelSpec.Eligible stop cut b
  · have le : EventKey.lexLE e.key b.key := least.2.2 b mem runs
    rcases le with less | ⟨eq, _⟩
    · exact less.le
    · exact eq.le
  · obtain ⟨inside, below⟩ := least.2.1
    simp only [FelSpec.Eligible, not_and_or] at runs
    rcases runs with beyond | above
    · exact (Nat.le_of_lt (inside.trans_lt (Nat.not_le.mp beyond)))
    · cases cut with
      | none => exact absurd trivial above
      | some h =>
        have below : EventKey.lexLT e.key (EventKey.timeBoundary h) := below
        have above : ¬EventKey.lexLT b.key (EventKey.timeBoundary h) := above
        simp only [EventKey.lexLT, EventKey.timeBoundary] at below above
        omega

end DispatchProof.SwitchArm
