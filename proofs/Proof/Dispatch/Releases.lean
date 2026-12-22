import Proof.Dispatch.StageRelease
import Proof.Dispatch.StageIndexed
import Proof.Dispatch.HostSource
import Proof.Stage.Start
import Proof.Stage.Progress

/-! # All releases of one event, on the shipped code

`launched` says what `stage::activate` did to the host, the packet store and the list of events:
the steps `Openings`, for any state before it and any events already written. `Openings.kept` says
what the run may rely on after the releases. Both hold for a host whose stages have no TCP
sender. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## What the tables of a host keep -/

/-- **What a release needs of the tables of its host.** A cause and a sender are found under
    their own flow, a flow has one sender, and a TCP sender has no stage. -/
structure Sound (b : Board) : Prop where
  keyed : Keyed b.causes
  finds : Finds b.senders.val (some b.index.generators_by_flow)
  sole : ∀ {p q : Nat} {g g' : image.FlowGeneratorState}, b.senders.val[p]? = some g → b.senders.val[q]? = some g' →
    g.flow = g'.flow → p = q
  plain : ∀ {p : Nat} {g : image.FlowGeneratorState} {s t}, b.senders.val[p]? = some g → b.stages.val[p]? = some (some s) →
    g.kind ≠ .Tcp t

/-- **What a release keeps**, for what the run says of a host. -/
structure Keeps' (sel : Option roce_selective.HostSelectiveRoceState) (b c : Board) : Prop where
  rests : ∀ (i : Nat) (g : image.FlowGeneratorState), b.senders.val[i]? = some g → Idle g →
    ∃ g' : image.FlowGeneratorState, c.senders.val[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g'
  counted : (∀ g ∈ b.senders.val, Counted sel g) → ∀ g ∈ c.senders.val, Counted sel g
  fixed : c.senders.val.map fixedOf = b.senders.val.map fixedOf
  planned : HostArm.planned c.stages.val = HostArm.planned b.stages.val
  unreleased : Unreleased b.senders.val b.stages.val → Unreleased c.senders.val c.stages.val
  table : c.index.generators_by_flow = b.index.generators_by_flow
  indexed : ∀ joins, StageIndexed joins b.senders.val.length b.stages.val b.index →
    StageIndexed joins c.senders.val.length c.stages.val c.index
  timers : armedIn sel c.senders.val = armedIn sel b.senders.val
  heard : c.index.receivers_by_flow = b.index.receivers_by_flow

theorem Keeps'.refl {sel} (b : Board) : Keeps' sel b b :=
  ⟨fun _ g at' idle => ⟨g, at', rfl, idle⟩, id, rfl, rfl, id, rfl, fun _ => id, rfl, rfl⟩

theorem Keeps'.trans {sel} {b c d : Board} (one : Keeps' sel b c) (two : Keeps' sel c d) : Keeps' sel b d where
  rests i g at' idle := by
    obtain ⟨g1, at1, flow1, idle1⟩ := one.rests i g at' idle
    obtain ⟨g2, at2, flow2, idle2⟩ := two.rests i g1 at1 idle1
    exact ⟨g2, at2, flow2.trans flow1, idle2⟩
  counted := two.counted ∘ one.counted
  fixed := two.fixed.trans one.fixed
  planned := two.planned.trans one.planned
  unreleased := two.unreleased ∘ one.unreleased
  table := two.table.trans one.table
  indexed joins := two.indexed joins ∘ one.indexed joins
  timers := two.timers.trans one.timers
  heard := two.heard.trans one.heard

/-- A sender with the same armed timer, at its place. -/
theorem armed_set {sel} {l : List image.FlowGeneratorState} {i : Nat} {g g' : image.FlowGeneratorState} (at' : l[i]? = some g)
    (flow : g'.flow = g.flow) (timer : armedOf sel g' = armedOf sel g) : armedIn sel (l.set i g') = armedIn sel l := by
  induction l generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj at'; simp only [List.set_cons_zero, armedIn, List.filterMap_cons, flow, timer]
    | succ i =>
      have := ih (i := i) at'
      unfold armedIn at this ⊢
      rw [List.set_cons_succ, List.filterMap_cons, List.filterMap_cons, this]

/-- Two senders with the same fixed part are of the same kind. -/
theorem tcp_fixed {g g' : image.FlowGeneratorState} (fixed : fixedOf g' = fixedOf g) {t : image.TcpGenerator}
    (is : g'.kind = .Tcp t) : ∃ t', g.kind = .Tcp t' := by
  have := congrArg Prod.snd fixed
  unfold fixedOf at this
  rw [is] at this
  cases kind : g.kind <;> rw [kind] at this <;> first | exact ⟨_, rfl⟩ | cases this

/-- What is read at a place of a list with the same image. -/
theorem same_at {α β : Type} {f : α → β} {l m : List α} (eq : m.map f = l.map f) {i : Nat} {a : α} (at' : m[i]? = some a) :
    ∃ b, l[i]? = some b ∧ f a = f b := by
  have := congrArg (·[i]?) eq
  simp only [List.getElem?_map, at', Option.map_some] at this
  obtain ⟨b, there, same'⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨b, there, same'.symm⟩

/-- A release keeps what the next one needs. -/
theorem Sound.kept {sel} {b c : Board} (sound : Sound b) (K : Keeps' sel b c) (keyed : Keyed c.causes) : Sound c where
  keyed := keyed
  finds := by
    intro t flow position g table first at'
    rw [K.table] at table
    obtain ⟨g', there, same'⟩ := same_at K.fixed at'
    exact (congrArg Prod.fst same').trans (sound.finds table first there)
  sole := by
    intro p q g g' one two flow
    obtain ⟨h, there, same1⟩ := same_at K.fixed one
    obtain ⟨h', there', same2⟩ := same_at K.fixed two
    exact sound.sole there there' (((congrArg Prod.fst same1).symm.trans flow).trans (congrArg Prod.fst same2))
  plain := by
    intro p g s t one two is
    obtain ⟨h, there, same1⟩ := same_at K.fixed one
    have := K.planned
    obtain ⟨r, there', same2⟩ := same_at (f := fun o : Option image.CollectiveStage => o.map plannedOf) this two
    cases r with
    | none => simp at same2
    | some r =>
      obtain ⟨t', is'⟩ := tcp_fixed same1 is
      exact sound.plain there there' is'

/-! ## One release -/

/-- The search returns a sender that waits, whose stage can start. -/
private theorem scan_waits (gens : Slice image.FlowGeneratorState) (stages : Slice (Option image.CollectiveStage)) :
    ∀ position, Holds (stage_index.first_ready_by_scan_loop gens stages position) fun res => ∀ p ∈ res,
      (∀ g, gens.val[p.val]? = some g → g.next_emission.status = .Blocked) ∧
        ∃ o, stage_index.stage_at stages p = ok o ∧ stage_index.releasable o = ok true := by
  refine stage_index.first_ready_by_scan_loop.fixpoint_induct gens stages
    (fun loop => ∀ position, Holds (loop position) fun res => ∀ p ∈ res,
      (∀ g, gens.val[p.val]? = some g → g.next_emission.status = .Blocked) ∧
        ∃ o, stage_index.stage_at stages p = ok o ∧ stage_index.releasable o = ok true) ?_ ?_
  · repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop step position res run
    dsimp only at run
    split at run
    · obtain ⟨g, look, run⟩ := bound run
      obtain ⟨b, eq, run⟩ := bound run
      split at run
      · rename_i waits
        obtain ⟨o, stage, run⟩ := bound run
        obtain ⟨b1, full, run⟩ := bound run
        split at run
        · rename_i yes
          cases same run
          intro p mem
          cases mem
          refine ⟨fun g' at' => ?_, o, stage, yes ▸ full⟩
          obtain rfl := Option.some.inj ((Route.slice_at look).symm.trans at')
          simp only [image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, ok.injEq] at eq
          subst waits
          cases st : g.next_emission.status <;> rw [st] at eq <;> first | rfl | simp [image.GeneratorStatus.read_discriminant] at eq
        · obtain ⟨_, _, run⟩ := bound run
          exact step _ res run
      · obtain ⟨_, _, run⟩ := bound run
        exact step _ res run
    · cases same run; intro p mem; cases mem

/-- The stage that is ready can start, and its sender waits. -/
theorem ready_full {gens : alloc.vec.Vec image.FlowGeneratorState} {stages : alloc.vec.Vec (Option image.CollectiveStage)}
    {index : stage_index.HostStageIndex} {position : Usize}
    (run : stage_index.HostStageIndex.first_ready index (lentSenders gens) (lentStages stages) = ok (some position, index)) :
    (∀ g, gens.val[position.val]? = some g → g.next_emission.status = .Blocked) ∧
      ∃ o, stages.val[position.val]?.join = o ∧ stage_index.releasable o = ok true := by
  unfold stage_index.HostStageIndex.first_ready stage_index.HostStageIndex.first_ready_in at run
  obtain ⟨⟨o, ready, n⟩, _, run⟩ := bound run
  try simp only [uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨right, scan, run⟩ := bound run
  obtain ⟨b, eq, run⟩ := bound run
  split at run
  · rename_i yes
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, _⟩ := this
    have : right = some position := by
      subst yes
      cases right with
      | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at eq
      | some q =>
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at eq
        simp_all
    subst this
    obtain ⟨blocked, o, stage, full⟩ := scan_waits _ _ _ _ scan _ rfl
    exact ⟨blocked, o, stage_at (l := (lentStages stages).items) stage, full⟩
  · obtain ⟨_, _, run⟩ := bound run; exact absurd run (by simp)

/-- The sender of the stage that is ready waits. -/
theorem ready_waits {gens : alloc.vec.Vec image.FlowGeneratorState} {stages : alloc.vec.Vec (Option image.CollectiveStage)}
    {index : stage_index.HostStageIndex} {position : Usize} {g : image.FlowGeneratorState}
    (run : stage_index.HostStageIndex.first_ready index (lentSenders gens) (lentStages stages) = ok (some position, index))
    (at' : gens.val[position.val]? = some g) : g.next_emission.status = .Blocked := (ready_full run).1 g at'

/-- The search for ready stages leaves the table of the senders. -/
theorem refresh_table {i i' : stage_index.HostStageIndex} {position : Usize} {stage : Option image.CollectiveStage}
    (run : stage_index.HostStageIndex.refresh_releasable i position stage = ok i') :
    i'.generators_by_flow = i.generators_by_flow := by
  unfold stage_index.HostStageIndex.refresh_releasable at run
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run; rfl
  · obtain ⟨_, _, run⟩ := bound run
    cases same run; rfl

/-- The search for ready stages leaves the table of the receivers. -/
theorem refresh_heard {i i' : stage_index.HostStageIndex} {position : Usize} {stage : Option image.CollectiveStage}
    (run : stage_index.HostStageIndex.refresh_releasable i position stage = ok i') :
    i'.receivers_by_flow = i.receivers_by_flow := by
  unfold stage_index.HostStageIndex.refresh_releasable at run
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run; rfl
  · obtain ⟨_, _, run⟩ := bound run
    cases same run; rfl

/-- **What the start of a sender made**: nothing, one new packet with its timer, or the first
    pacing tick of a queue pair. -/
inductive Begins (net : image.SimulationImage) (node : event.NodeId) (flow : event.FlowId) (g : image.FlowGeneratorState) (seq : U64) (m : Begun) : Prop
  | nothing (child : m.child = none) (next : m.next = seq)
  | packet {p : image.PacketDescriptor} {count : U64} (child : m.child = some (some p, ⟨node, .PacingTimer, p.id, m.sender.next_emission.departure_time_ns⟩))
    (nodes : ControlFrame.nodes net = some count) (id : event.PayloadId.from_node_sequence node count seq = ok (some p.id))
    (next : m.next.val = seq.val + 1) (kind : p.kind = .Data ∨ p.kind = .StageNotify) (unmarked : p.ecn_marked = false) (own : p.flow = flow)
  | pace {token time : U64} (child : m.child = some (none, ⟨node, .PacingTimer, token, time⟩)) (own : tokenOf g = some token)
    (next : m.next = seq)

private theorem result_some {α : Type} {m : Result α} {a : α} (h : ControlFrame.result m = some a) : m = ok a := by
  cases m <;> simp_all [ControlFrame.result]

/-- The counters of a sender that is not done do not depend on its status. -/
private theorem busy {P Q : Prop} {a b c : Nat} (no : ¬Q) (h : Counts P a b c) : Counts Q a b c := ⟨h.within, fun q => absurd q no⟩

private theorem roce_busy (r : image.RoceGenerator) : Holds (roce.armed_status r) (· ≠ .Finished) := by
  unfold roce.armed_status
  unwind
  all_goals simp

private theorem hpcc_busy (q : hpcc.HpccGenerator) : Holds (scalar.hpcc.armed_status q) (· ≠ .Finished) := by
  unfold scalar.hpcc.armed_status
  unwind
  all_goals simp

private theorem selective_busy (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) :
    Holds (roce_selective.selective_armed_status r s) (· ≠ .Finished) := by
  unfold roce_selective.selective_armed_status
  unwind
  all_goals simp

/-- A queue pair with a new pacing time and any status but `Finished`. -/
private theorem paced_kept {sel} {g g' : image.FlowGeneratorState}
    (flow : g'.flow = g.flow) (bytes : g'.bytes_emitted = g.bytes_emitted) (on : ¬Idle g')
    (kind : (∃ r, g.kind = .Roce r ∧ ∃ t b, g'.kind = .Roce { r with pacer := { r.pacer with first_pacing_time_ns := t }, pacer_armed := b }) ∨
      ∃ q, g.kind = .Hpcc q ∧ ∃ t b, g'.kind = .Hpcc { q with pacer := { q.pacer with first_pacing_time_ns := t }, pacer_armed := b }) :
    fixedOf g' = fixedOf g ∧ armedOf sel g' = armedOf sel g ∧ (Counted sel g → Counted sel g') := by
  rcases kind with ⟨r, is, t, b, is'⟩ | ⟨q, is, t, b, is'⟩
  · refine ⟨by simp only [fixedOf, is, is', flow], by simp only [armedOf, is, is', flow, bytes], fun old => ?_⟩
    simp only [Counted, is, is', flow, bytes] at old ⊢
    exact ⟨fun back none' => (old.1 back none').imp (busy on) id, fun s back some' => by
      obtain ⟨total, count, counts⟩ := old.2 s back some'
      exact ⟨total, count, busy on counts.1, counts.2⟩⟩
  · refine ⟨by simp only [fixedOf, is, is', flow], by simp only [armedOf, is, is', bytes], fun old => ?_⟩
    simp only [Counted, is, is', bytes] at old ⊢
    exact old.imp (busy on) id

/-- **The start of a sender that waited** keeps what the run says of it. -/
theorem opened_kept {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {seq : U64} {m : Begun}
    (run : opened net node flow now sel g stage seq = some m) :
    fixedOf m.sender = fixedOf g ∧ armedOf sel m.sender = armedOf sel g ∧ (Counted sel g → Counted sel m.sender) ∧ Begins net node flow g seq m := by
  unfold opened at run
  simp only [Option.bind_eq_bind] at run
  obtain ⟨opening, opens, run⟩ := Option.bind_eq_some_iff.mp run
  have opens := result_some opens
  split at run
  · rename_i timer
    obtain ⟨count, nodes, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨r, seq'⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
    have start := result_some start
    split at run
    · rename_i st seq2 eq
      cases eq
      cases run
      have constant : ∃ c, g.kind = .Constant c := by
        unfold scalar.stage.opening at opens
        cases kind : g.kind <;> rw [kind] at opens <;> first | exact ⟨_, rfl⟩ | cases same opens
      obtain ⟨c, is⟩ := constant
      refine ⟨by simp [fixedOf, is], by simp [armedOf, is], fun _ => by simp [Counted, is], ?_⟩
      unfold scalar.stage.Timer.start at start
      obtain ⟨⟨delay, size, kind⟩, which, start⟩ := bound start
      have which : kind = .Data ∨ kind = .StageNotify := by
        split at which <;> cases same which <;> simp
      try simp only [uncurry] at start
      obtain ⟨o, _, start⟩ := bound start
      cases o with
      | none => simp [core.option.Option.ok_or] at start
      | some time =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at start
      split at start
      · cases same start; exact .nothing rfl rfl
      · obtain ⟨o1, id, start⟩ := bound start
        cases o1 with
        | none => simp at start
        | some token =>
        simp only [bind_ok] at start
        obtain ⟨o2, more, start⟩ := bound start
        cases o2 with
        | none => simp at start
        | some next =>
        simp only [bind_ok] at start
        have grows : next.val = seq.val + 1 := by
          have := U64.checked_add_bv_spec seq 1#u64
          rw [show U64.checked_add seq 1#u64 = some next from same more] at this
          simpa using this.2.1
        cases same start
        exact .packet rfl nodes id grows which rfl rfl
    · cases run
  · obtain ⟨⟨o, g1⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
    have start := result_some start
    split at run
    · rename_i child g2 eq
      cases eq
      obtain ⟨g3, arm, rfl⟩ := Option.map_eq_some_iff.mp run
      -- What the pacer wrote.
      have wrote : g1.flow = g.flow ∧ g1.bytes_emitted = g.bytes_emitted ∧ ¬Idle g1 ∧
          (∃ token time, child = ⟨node, .PacingTimer, token, time⟩ ∧ tokenOf g = some token) ∧
          ((∃ r, g.kind = .Roce r ∧ ∃ t b, g1.kind = .Roce { r with pacer := { r.pacer with first_pacing_time_ns := t }, pacer_armed := b }) ∨
            ∃ q, g.kind = .Hpcc q ∧ ∃ t b, g1.kind = .Hpcc { q with pacer := { q.pacer with first_pacing_time_ns := t }, pacer_armed := b }) := by
        unfold scalar.stage.start_roce at start
        cases kind : g.kind <;> rw [kind] at start
        case Roce r =>
          obtain ⟨status, armed, start⟩ := bound start
          cases same start
          exact ⟨rfl, rfl, roce_busy _ _ armed, ⟨_, _, rfl, by simp [tokenOf, fixedOf, kind]⟩, .inl ⟨r, rfl, _, _, rfl⟩⟩
        case Hpcc q =>
          obtain ⟨status, armed, start⟩ := bound start
          cases same start
          exact ⟨rfl, rfl, hpcc_busy _ _ armed, ⟨_, _, rfl, by simp [tokenOf, fixedOf, kind]⟩, .inr ⟨q, rfl, _, _, rfl⟩⟩
        all_goals cases same start
      obtain ⟨flow1, bytes1, on1, ⟨token, time, rfl, own⟩, kinds⟩ := wrote
      -- The selective record may give another status.
      have last : g3.flow = g1.flow ∧ g3.bytes_emitted = g1.bytes_emitted ∧ g3.kind = g1.kind ∧ ¬Idle g3 := by
        unfold reopened at arm
        simp only [Option.bind_eq_bind] at arm
        obtain ⟨record, _, arm⟩ := Option.bind_eq_some_iff.mp arm
        split at arm
        · obtain ⟨status, read, arm⟩ := Option.bind_eq_some_iff.mp arm
          cases arm
          exact ⟨rfl, rfl, rfl, selective_busy _ _ _ (result_some read)⟩
        · cases arm; exact ⟨rfl, rfl, rfl, on1⟩
      obtain ⟨fixed, armed, counts⟩ := paced_kept (sel := sel) (last.1.trans flow1) (last.2.1.trans bytes1) last.2.2.2
        (by rw [last.2.2.1]; exact kinds)
      exact ⟨fixed, armed, counts, .pace rfl own rfl⟩
    · cases run
  · cases run

/-- **One release keeps** what the run says, and the sender that starts is the one of the ready stage. -/
theorem Opens.kept {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now sel b c m) (sound : Sound b) :
    Keeps' sel b c ∧ Sound c ∧ ∃ g ∈ b.senders.val, Begins net node g.flow g b.next m := by
  have viewed := fun joins => one.indexed (joins := joins)
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next⟩ := one
  obtain ⟨own, keyed⟩ := cause_taken sound.keyed take
  have table := refresh_table refresh
  have flow : g.flow = cause.flow := by
    have := first_position_of first
    rw [table] at this
    exact sound.finds rfl this at2
  have here : place.val = position.val := sound.sole at2 wait (flow.trans (own _ rfl))
  rw [here] at at2
  obtain rfl := Option.some.inj (at2.symm.trans wait)
  obtain ⟨fixed, armed, counts, made⟩ := opened_kept start
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at2
  obtain ⟨inside', value'⟩ := List.getElem?_eq_some_iff.mp at'
  have list : c.senders.val = b.senders.val.set position.val m.sender := by rw [senders, ← here]; simp
  have records : c.stages.val = b.stages.val.set position.val (some (started stage)) := by rw [stages]; simp
  have K : Keeps' sel b c := by
    refine ⟨fun i h there idle => ?_, fun all h mem => ?_, ?_, ?_, fun old i h s t there there' off is => ?_, table, viewed,
      by rw [list]; exact armed_set at2 (congrArg Prod.fst fixed) armed, refresh_heard refresh⟩
    · by_cases eq : position.val = i
      · subst eq
        obtain rfl := Option.some.inj (there.symm.trans at2)
        rw [Idle, ready_waits ready wait] at idle
        cases idle
      · exact ⟨h, by rw [list, List.getElem?_set_ne eq]; exact there, rfl, idle⟩
    · rw [list] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact all h old
      · exact counts (all g (List.mem_of_getElem? at2))
    · rw [list, List.map_set, fixed]
      refine List.ext_getElem? fun i => ?_
      by_cases eq : position.val = i
      · subst eq; simp [inside, value]
      · rw [List.getElem?_set_ne eq]
    · rw [records, HostArm.planned, HostArm.planned, List.map_set]
      refine List.ext_getElem? fun i => ?_
      by_cases eq : position.val = i
      · subst eq; simp [inside', value', started, plannedOf]
      · rw [List.getElem?_set_ne eq]
    · by_cases eq : position.val = i
      · subst eq
        rw [records, List.getElem?_set_self inside'] at there'
        cases there'
        simp [started] at off
      · rw [records, List.getElem?_set_ne eq] at there'
        rw [list, List.getElem?_set_ne eq] at there
        exact old i h s t there there' off is
  exact ⟨K, sound.kept K keyed, g, List.mem_of_getElem? at2, flow ▸ made⟩

/-! ## The specification of the stages -/

/-- **A stage that starts has all its inputs** in the sense of the specification: all local parents have
    completed and all bytes have arrived. It has not started before. -/
theorem Opens.spec {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now sel b c m) :
    ∃ (position : Usize) (stage : image.CollectiveStage), b.stages.val[position.val]? = some (some stage) ∧
      stage.activated = false ∧
      StageSpec.ready (StageProof.required stage.dependencies) (StageProof.current stage.dependencies) = true ∧
      c.stages = b.stages.set position (some (started stage)) := by
  obtain ⟨position, _, stage, _, _, _, ready, at', _, _, _, _, _, stages, _⟩ := one
  obtain ⟨_, o, eq, full⟩ := ready_full ready
  rw [at'] at eq
  obtain rfl : some stage = o := eq
  rw [StageProof.releasable_refines] at full
  have full := same full
  simp only [Option.any_some, StageSpec.member, Bool.and_eq_true, Bool.not_eq_true'] at full
  exact ⟨position, stage, at', full.1, full.2, stages⟩

/-- **A timer starts as the specification says**: `StageSpec.start` gives the status, the deadline, the
    packet number and the new counter of the host. -/
theorem opened_spec {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {seq : U64} {m : Begun} {timer : scalar.stage.Timer}
    (run : opened net node flow now sel g stage seq = some m)
    (is : scalar.stage.opening g.kind stage = ok (some (.Timer timer))) :
    ∃ count start, ControlFrame.nodes net = some count ∧ m.sender = { g with next_emission := start.next } ∧
      m.child = start.request.map (fun r => (some r.1, r.2)) ∧
      StageProof.StartRel timer node flow seq
        (StageSpec.start (StageProof.timer timer) now.val net.stop_time_ns.val node.val count.val seq.val) (.Ok start, m.next) := by
  unfold opened at run
  rw [is] at run
  simp only [ControlFrame.result_ok, Option.bind_eq_bind, Option.bind_some] at run
  obtain ⟨count, nodes, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨r, seq'⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
  have start := result_some start
  split at run
  · rename_i st seq2 eq
    cases eq
    cases run
    obtain ⟨ret, ran, spec⟩ := StageProof.start_refines timer node flow now net.stop_time_ns count seq
    obtain rfl := same (ran.symm.trans start)
    exact ⟨count, st, nodes, rfl, rfl, spec⟩
  · cases run

/-! ## All releases -/

/-- The packet of a timer of one of these senders. -/
def TokenIn (l : List image.FlowGeneratorState) (t : event.PayloadId) : Prop := ∃ g ∈ l, tokenOf g = some t

/-- One of these senders sends the flow. -/
def SendsIn (l : List image.FlowGeneratorState) (f : event.FlowId) : Prop := ∃ g ∈ l, g.flow = f

/-- What the starts of `ms` made, in order, each with the next free number for a packet. -/
inductive AllBegin (net : image.SimulationImage) (node : event.NodeId) (senders : List image.FlowGeneratorState) :
    U64 → List Begun → U64 → Prop
  | nil {seq} : AllBegin net node senders seq [] seq
  | cons {g seq m ms last} (flow : SendsIn senders g.flow) (own : ∀ t, tokenOf g = some t → TokenIn senders t)
    (one : Begins net node g.flow g seq m) (rest : AllBegin net node senders m.next ms last) :
    AllBegin net node senders seq (m :: ms) last

/-- Equal fixed parts, equal tokens. -/
theorem tokens_fixed {l l' : List image.FlowGeneratorState} (fixed : l'.map fixedOf = l.map fixedOf) {t : event.PayloadId}
    (h : TokenIn l' t) : TokenIn l t := by
  obtain ⟨g, mem, own⟩ := h
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨g', there, same'⟩ := same_at fixed (List.getElem?_eq_getElem inside)
  exact ⟨g', List.mem_of_getElem? there, by rw [← own]; unfold tokenOf; rw [same']⟩

theorem sends_fixed {l l' : List image.FlowGeneratorState} (fixed : l'.map fixedOf = l.map fixedOf) {f : event.FlowId}
    (h : SendsIn l' f) : SendsIn l f := by
  obtain ⟨g, mem, own⟩ := h
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨g', there, same'⟩ := same_at fixed (List.getElem?_eq_getElem inside)
  exact ⟨g', List.mem_of_getElem? there, (congrArg Prod.fst same').symm.trans own⟩

theorem AllBegin.earlier {net : image.SimulationImage} {node : event.NodeId} {l l' : List image.FlowGeneratorState}
    (fixed : l'.map fixedOf = l.map fixedOf) {seq last : U64} {ms : List Begun} (h : AllBegin net node l' seq ms last) :
    AllBegin net node l seq ms last := by
  induction h with
  | nil => exact .nil
  | cons flow own one _ ih => exact .cons (sends_fixed fixed flow) (fun t eq => tokens_fixed fixed (own t eq)) one ih

/-- **All releases of one event keep** what the run says of the host, and make their packets with
    consecutive numbers. -/
theorem Openings.kept {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now sel b ms c) (sound : Sound b) :
    Keeps' sel b c ∧ Sound c ∧ AllBegin net node b.senders.val b.next ms c.next := by
  induction all with
  | done _ => exact ⟨.refl _, sound, .nil⟩
  | more one _ ih =>
    obtain ⟨K, sound1, g, mem, made⟩ := one.kept sound
    obtain ⟨K', sound2, rest⟩ := ih sound1
    refine ⟨K.trans K', sound2, .cons (g := g) ⟨g, mem, rfl⟩ (fun t own => ⟨g, mem, own⟩) made ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, next⟩ := one
    rw [← next]
    exact rest.earlier K.fixed

/-- **Each new packet has its own number** between the old and the new counter of the host. -/
theorem AllBegin.minted {net : image.SimulationImage} {node : event.NodeId} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin net node l seq ms last) :
    seq.val ≤ last.val ∧ ∀ p ∈ ms.filterMap Begun.packet, ∃ count number, ControlFrame.nodes net = some count ∧
      event.PayloadId.from_node_sequence node count number = ok (some p.id) ∧ seq.val ≤ number.val ∧ number.val < last.val ∧
      (p.kind = .Data ∨ p.kind = .StageNotify) ∧ p.ecn_marked = false ∧ SendsIn l p.flow := by
  induction h with
  | nil => simp
  | @cons g seq m ms last flow own one rest ih =>
    obtain ⟨grows, each⟩ := ih
    have step : seq.val ≤ m.next.val := by cases one with
      | nothing _ next => rw [next]
      | packet _ _ _ next _ _ _ => omega
      | pace _ _ next => rw [next]
    refine ⟨step.trans grows, fun p mem => ?_⟩
    rw [List.filterMap_cons] at mem
    have later : p ∈ ms.filterMap Begun.packet → ∃ count number, ControlFrame.nodes net = some count ∧
        event.PayloadId.from_node_sequence node count number = ok (some p.id) ∧ seq.val ≤ number.val ∧ number.val < last.val ∧
        (p.kind = .Data ∨ p.kind = .StageNotify) ∧ p.ecn_marked = false ∧ SendsIn l p.flow := fun inside => by
      obtain ⟨count, number, nodes, id, low, high, facts⟩ := each p inside
      exact ⟨count, number, nodes, id, step.trans low, high, facts⟩
    cases one with
    | nothing child _ => simp only [Begun.packet, child, Option.bind_none] at mem; exact later mem
    | pace child _ _ => simp only [Begun.packet, child, Option.bind_some] at mem; exact later mem
    | packet child nodes id next kind unmarked own =>
      simp only [Begun.packet, child, Option.bind_some, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨_, seq, nodes, id, Nat.le_refl _, by omega, kind, unmarked, own ▸ flow⟩
      · exact later mem

/-- What a list of events brings, if `later` tells the packets of the timers. -/
def bringsOp (later : event.PayloadId → Prop) [DecidablePred later] (o : scalar.ChildEmission) : Option Nat :=
  if later o.payload then some o.payload.val else none

/-- **Each new packet comes with one event**, in the same order, and every event is a pacing timer at
    this host, for a new packet or for a queue pair. -/
theorem AllBegin.events {net : image.SimulationImage} {node : event.NodeId} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin net node l seq ms last) (later : event.PayloadId → Prop) [DecidablePred later]
    (new : ∀ p ∈ ms.filterMap Begun.packet, later p.id) (old : ∀ t, TokenIn l t → ¬later t) :
    (ms.filterMap Begun.op).filterMap (bringsOp later) = (ms.filterMap Begun.packet).map (·.id.val) ∧
      ∀ o ∈ ms.filterMap Begun.op, o.target = node ∧ o.kind = .PacingTimer ∧
        ((∃ p ∈ ms.filterMap Begun.packet, p.id = o.payload) ∨ TokenIn l o.payload) := by
  induction h with
  | nil => simp
  | @cons g seq m ms last flow own one rest ih =>
    cases one with
    | nothing child _ =>
      have p : m.packet = none := by simp [Begun.packet, child]
      have o : m.op = none := by simp [Begun.op, child]
      simp only [List.filterMap_cons, p, o] at new ⊢
      exact ih new
    | @pace token time child mine _ =>
      have p : m.packet = none := by simp [Begun.packet, child]
      have o : m.op = some ⟨node, .PacingTimer, token, time⟩ := by simp [Begun.op, child]
      simp only [List.filterMap_cons, p, o] at new ⊢
      obtain ⟨same', each⟩ := ih new
      refine ⟨by simp only [bringsOp, old _ (own _ mine), if_false]; exact same', fun q mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨rfl, rfl, .inr (own _ mine)⟩
      · exact each q mem
    | @packet d count child _ _ _ _ _ _ =>
      have p : m.packet = some d := by simp [Begun.packet, child]
      have o : m.op = some ⟨node, .PacingTimer, d.id, m.sender.next_emission.departure_time_ns⟩ := by simp [Begun.op, child]
      simp only [List.filterMap_cons, p, o] at new ⊢
      obtain ⟨same', each⟩ := ih fun q mem => new q (List.mem_cons_of_mem _ mem)
      refine ⟨by simp only [bringsOp, new d (List.mem_cons_self ..), if_true, List.map_cons]; exact congrArg _ same', fun q mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨rfl, rfl, .inl ⟨d, List.mem_cons_self .., rfl⟩⟩
      · obtain ⟨one, two, three⟩ := each q mem
        exact ⟨one, two, three.imp (fun ⟨p, inside, eq⟩ => ⟨p, List.mem_cons_of_mem _ inside, eq⟩) id⟩

/-! ## The shipped loop -/

theorem Holds'.trans {x y z : Rust} {a : Raw} {l m : List image.PacketDescriptor} (one : Holds' x y a l)
    (two : Holds' y z a m) : Holds' x z a (l ++ m) := by
  have apart : ∀ p ∈ m, ∀ q ∈ l, q.id.val ≠ p.id.val := fun p mem q mem' eq => by
    have := (two.fresh p mem).1
    rw [← eq, (one.fresh q mem').2] at this
    cases this
  refine ⟨two.store, fun p mem => ?_, fun id other => ?_, ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · refine ⟨(one.fresh p mem).1, ?_⟩
      rw [two.kept _ fun q mem' eq => apart q mem' p mem eq.symm]; exact (one.fresh p mem).2
    · exact ⟨by rw [← one.kept _ (apart p mem)]; exact (two.fresh p mem).1, (two.fresh p mem).2⟩
  · rw [two.kept id fun p mem => other p (List.mem_append_right _ mem),
      one.kept id fun p mem => other p (List.mem_append_left _ mem)]
  · rw [List.map_append, List.nodup_append]
    refine ⟨one.distinct, two.distinct, ?_⟩
    intro u memU v memV eq
    obtain ⟨q, mem', rfl⟩ := List.mem_map.mp memU
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp memV
    exact apart p mem q mem' eq

theorem Writes.trans {a : Raw} {seq next last : U64} {before mid out : Children} {l m : List scalar.ChildEmission}
    (one : Writes a seq next before mid l) (two : Writes a next last mid out m) : Writes a seq last before out (l ++ m) := by
  obtain ⟨rows, batch, wires, parts⟩ := one
  obtain ⟨rows', batch', wires', parts'⟩ := two
  refine ⟨rows ++ rows', HostArm.batch_append batch batch', ?_, by rw [List.map_append, List.map_append, parts, parts']⟩
  have count : next.val = seq.val + l.length := by
    have := (EventProof.batch_result batch).2.1
    have len := congrArg List.length parts
    simp only [List.length_map] at len
    omega
  rw [List.map_append, wires, wires', count, HostArm.emits_append]

/-- A trace changes no table of the host. -/
theorem Traced.rewritten {x y : Rust} (T : Traced x y) {slot : Nat} {s i} (host : (states x.hosts)[slot]? = some s)
    (index : (indices x.hosts)[slot]? = some i) : Rewritten x y slot s i ∧ y.packets = x.packets := by
  obtain ⟨hs, trace, rfl, hosts, lay⟩ := T
  have R := Rewritten.refl host index
  exact ⟨⟨hosts.trans R.hosts, (congrArg Prod.fst lay).trans R.slots, congrArg Prod.snd lay, _, _, _, _, rfl⟩, rfl⟩

theorem Rewritten.here {x y : Rust} {slot : Nat} {s s' : image.HostState} {i i' : stage_index.HostStageSlot}
    (R : Rewritten x y slot s' i') (host : (states x.hosts)[slot]? = some s) (index : (indices x.hosts)[slot]? = some i) :
    (states y.hosts)[slot]? = some s' ∧ (indices y.hosts)[slot]? = some i' := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp host
  obtain ⟨inside', _⟩ := List.getElem?_eq_some_iff.mp index
  exact ⟨by rw [R.hosts, List.getElem?_set_self inside], by rw [R.slots, List.getElem?_set_self inside']⟩

theorem Rewritten.image {x y : Rust} {slot : Nat} {s i} (R : Rewritten x y slot s i) : y.image = x.image := by
  obtain ⟨_, _, _, _, rfl⟩ := R.others; rfl

/-- **What `stage::activate` did**, from any state and after any events: the releases, their new
    packets in the store, and their events after those of `work`. -/
def Released (x y : Rust) (work work' : scalar.stage.Work) (s : image.HostState) (i : stage_index.HostStageSlot) : Prop :=
  ∃ c ms last, Openings x.image work.node.id work.parent.key.time_ns s.roce_selective (boardOf s i work.causes) ms c ∧
    work' = { work with causes := c.causes, children := work'.children } ∧
    Rewritten x y work.node.state_slot.val (c.host s last) { i with index := c.index } ∧
    Holds' x y work.parent (ms.filterMap Begun.packet) ∧
    Writes work.parent s.next_origin_seq last work.children work'.children (ms.filterMap Begun.op)

/-- **The shipped `stage::activate`** makes exactly the releases of `Openings`, for a host whose
    stages have no TCP sender. -/
theorem launched {SPRAY : Bool} {x y : Rust} {work work' : scalar.stage.Work} {first ordinal : U64} {s : image.HostState}
    {i : stage_index.HostStageSlot} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : work.node.id = work.parent.target)
    (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (index : (indices x.hosts)[work.node.state_slot.val]? = some i) (sound : Sound (boardOf s i work.causes))
    (run : scalar.stage.activate_loop SPRAY scalar.TransitionState.Insts.Days_executorScalarStageBatch x work first =
      ok (.Ok ordinal, y, work')) : Released x y work work' s i := by
  suffices all : ∀ x work first, Holds (scalar.stage.activate_loop SPRAY
      scalar.TransitionState.Insts.Days_executorScalarStageBatch x work first) fun res => ∀ n, res.1 = .Ok n →
      ∀ s i, x.local_node = none → StoreProof.StoreInv StoreProof.payloadOf x.packets → work.node.id = work.parent.target →
        (states x.hosts)[work.node.state_slot.val]? = some s → (indices x.hosts)[work.node.state_slot.val]? = some i →
        Sound (boardOf s i work.causes) → Released x res.2.1 work res.2.2 s i from
    all x work first _ run _ rfl s i whole store owner host index sound
  refine scalar.stage.activate_loop.fixpoint_induct SPRAY scalar.TransitionState.Insts.Days_executorScalarStageBatch
    (fun loop => ∀ (x : Rust) (work : scalar.stage.Work) (first : U64), Holds (loop x work first) fun res => ∀ n, res.1 = .Ok n →
      ∀ s i, x.local_node = none → StoreProof.StoreInv StoreProof.payloadOf x.packets → work.node.id = work.parent.target →
        (states x.hosts)[work.node.state_slot.val]? = some s → (indices x.hosts)[work.node.state_slot.val]? = some i →
        Sound (boardOf s i work.causes) → Released x res.2.1 work res.2.2 s i) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  intro loop step x work first res run n good s i whole store owner host index sound
  beta_reduce at run
  obtain ⟨⟨r, x1, work1⟩, ready, run1⟩ := bound run
  clear run
  cases r with
  | Err e => simp at run1; cases run1; cases good
  | Ok o =>
  cases o with
  | none =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run1
    cases same run1
    obtain ⟨none', traced, rfl⟩ := ready_none whole host index ready
    obtain ⟨R, same'⟩ := traced.rewritten host index
    exact ⟨_, [], s.next_origin_seq, .done none', rfl, R, ⟨by rw [same']; exact store, by simp,
      fun _ _ => by rw [packets, same'], by simp⟩, [], .nil _ _, by simp [emits], rfl⟩
  | some cause =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run1
  obtain ⟨⟨r1, x2, work2⟩, prepare, run2⟩ := bound run1
  clear run1
  cases r1 with
  | Err e => simp at run2; cases run2; cases good
  | Ok plan =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run2
  obtain ⟨⟨r2, x3, work3⟩, record, run3⟩ := bound run2
  clear run2
  cases r2 with
  | Err e => simp at run3; cases run3; cases good
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run3
  obtain ⟨⟨r3, x4, work4⟩, publish, run4⟩ := bound run3
  clear run3
  cases r3 with
  | Err e => simp at run4; cases run4; cases good
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run4
  obtain ⟨o4, _, run5⟩ := bound run4
  clear run4
  cases o4 with
  | none => simp [core.option.Option.ok_or] at run5; cases run5; cases good
  | some next =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run5
  -- The four parts of the round.
  obtain ⟨s0, i0, position, stage, waiting, index1, causes1, host0, slot0, first', at', wait, refresh, take, rfl, same1, R1⟩ :=
    ready_took whole ready
  obtain rfl : s0 = s := Option.some.inj (host0.symm.trans host)
  obtain rfl : i0 = i := Option.some.inj (slot0.symm.trans index)
  obtain ⟨host1, slot1⟩ := R1.here host index
  have whole1 := R1.whole whole
  -- The sender of the ready stage is no TCP sender.
  have plain : ∀ {s i place g t}, (states x1.hosts)[work.node.state_slot.val]? = some s →
      (indices x1.hosts)[work.node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index cause.flow = ok (some place, i.index) →
      s.generators.val[place.val]? = some g → g.kind ≠ .Tcp t := by
    intro s2 i2 place g t h2 j2 found there is
    obtain rfl := Option.some.inj (h2.symm.trans host1)
    obtain rfl := Option.some.inj (j2.symm.trans slot1)
    have table := first_position_of found
    rw [refresh_table refresh] at table
    have flow : g.flow = cause.flow := sound.finds rfl table there
    have here : place.val = position.val :=
      sound.sole there wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))
    exact sound.plain (here ▸ there) at' is
  obtain ⟨s2, i2, place, g, m, host2, slot2, found, sender, start, is, rfl, same2, R2⟩ := prepare_took (work := { work with causes := causes1 }) whole1 plain prepare
  obtain rfl := Option.some.inj (host2.symm.trans host1)
  obtain rfl := Option.some.inj (slot2.symm.trans slot1)
  obtain ⟨host2', slot2'⟩ := R2.here host1 slot1
  have whole2 := R2.whole whole1
  have T : Traced x2 x3 ∧ work3 = { work with causes := causes1 } := by
    unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.record at record
    obtain ⟨⟨r5, x5⟩, push, record⟩ := bound record
    cases same record
    exact ⟨pushed whole2 push, rfl⟩
  obtain ⟨T, rfl⟩ := T
  obtain ⟨R3, same3⟩ := T.rewritten host2' slot2'
  obtain ⟨host3, slot3⟩ := R3.here host2' slot2'
  have whole3 := R3.whole whole2
  have store3 : StoreProof.StoreInv StoreProof.payloadOf x3.packets := by rw [same3, same2, same1]; exact store
  obtain ⟨last1, out1, rfl, R4, H1, W1⟩ :=
    publish_took (work := { work with causes := causes1 }) whole3 store3 owner is host3 slot3 publish
  obtain ⟨host4, slot4⟩ := R4.here host3 slot3
  have R := ((R1.trans R2).trans R3).trans R4
  -- The round is one release.
  let b1 : Board := ⟨s0.generators.set place m.sender, s0.stages.set position (some (started stage)), m.next, index1, causes1⟩
  have one : Opens x.image work.node.id work.parent.key.time_ns s0.roce_selective (boardOf s0 i0 work.causes) b1 m := by
    refine ⟨position, place, stage, waiting, g, cause, first', at', wait, refresh, take, found, sender, rfl, ?_, rfl, rfl⟩
    rw [← R1.image]; exact start
  obtain ⟨_, sound1, _⟩ := one.kept sound
  obtain ⟨c, ms, last, rest, work5, R5, H2, W2⟩ :=
    step x4 _ next res run5 n good _ _ (R4.whole whole3) H1.store owner host4 slot4 sound1
  refine ⟨c, m :: ms, last, .more one (by rw [← R.image]; exact rest), work5, ?_, ?_, ?_⟩
  · exact R.trans R5
  · have H0 : Holds' x x4 work.parent m.packet.toList := by
      have eq : packets x3 = packets x := by rw [packets, packets, same3, same2, same1]
      exact ⟨H1.store, fun p mem => by rw [← eq]; exact H1.fresh p mem, fun id other => by rw [← eq]; exact H1.kept id other, H1.distinct⟩
    have := H0.trans H2
    rwa [show (m :: ms).filterMap Begun.packet = m.packet.toList ++ ms.filterMap Begun.packet by
      cases eq : m.packet <;> simp [eq]]
  · have := W1.trans W2
    rwa [show (m :: ms).filterMap Begun.op = m.op.toList ++ ms.filterMap Begun.op by cases eq : m.op <;> simp [eq]]

end DispatchProof.HostArm
