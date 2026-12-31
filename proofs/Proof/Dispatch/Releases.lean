import Proof.Dispatch.StageBurst
import Proof.Dispatch.SackBoards
import Proof.Dispatch.Unreleased
import Proof.Dispatch.StageIndexed
import Proof.Dispatch.HostSource
import Proof.Stage.Start
import Proof.Stage.Progress

/-! # All releases of one event, on the shipped code

`launched` says what `stage::activate` did to the host, the packet store and the list of events:
the steps `Openings`, for any state before it and any events already written. `Openings.kept` says
what the run may rely on after the releases. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## What the tables of a host keep -/

/-- **What a release needs of the tables of its host.** A cause and a sender are found under
    their own flow, and a flow has one sender. -/
structure Sound (b : Board) : Prop where
  keyed : Keyed b.causes
  finds : Finds b.senders.val (some b.index.generators_by_flow)
  sole : ∀ {p q : Nat} {g g' : image.FlowGeneratorState}, b.senders.val[p]? = some g → b.senders.val[q]? = some g' →
    g.flow = g'.flow → p = q

/-- **What a release keeps**, for what the run says of a host. -/
structure Keeps' (sel : Option roce_selective.HostSelectiveRoceState) (b c : Board) : Prop where
  rests : ∀ (i : Nat) (g : image.FlowGeneratorState), b.senders.val[i]? = some g → Idle g →
    ∃ g' : image.FlowGeneratorState, c.senders.val[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g'
  counted : (∀ g ∈ b.senders.val, Counted sel g) → ∀ g ∈ c.senders.val, Counted sel g
  fixed : c.senders.val.map fixedOf = b.senders.val.map fixedOf
  planned : HostArm.planned c.stages.val = HostArm.planned b.stages.val
  /-- The senders with BBR and their departure events stay. -/
  tickers : tickersOf c.port.boards = tickersOf b.port.boards
  unreleased : Unreleased b.port.boards b.senders.val b.stages.val → Unreleased c.port.boards c.senders.val c.stages.val
  table : c.index.generators_by_flow = b.index.generators_by_flow
  indexed : ∀ joins, StageIndexed joins b.senders.val.length b.stages.val b.index →
    StageIndexed joins c.senders.val.length c.stages.val c.index
  heard : c.index.receivers_by_flow = b.index.receivers_by_flow
  /-- Each sender has the same place at the card. -/
  stands : c.senders.val.map standing = b.senders.val.map standing

theorem Keeps'.refl {sel} (b : Board) : Keeps' sel b b :=
  ⟨fun _ g at' idle => ⟨g, at', rfl, idle⟩, id, rfl, rfl, rfl, id, rfl, fun _ => id, rfl, rfl⟩

theorem Keeps'.trans {sel} {b c d : Board} (one : Keeps' sel b c) (two : Keeps' sel c d) : Keeps' sel b d where
  rests i g at' idle := by
    obtain ⟨g1, at1, flow1, idle1⟩ := one.rests i g at' idle
    obtain ⟨g2, at2, flow2, idle2⟩ := two.rests i g1 at1 idle1
    exact ⟨g2, at2, flow2.trans flow1, idle2⟩
  counted := two.counted ∘ one.counted
  fixed := two.fixed.trans one.fixed
  planned := two.planned.trans one.planned
  tickers := two.tickers.trans one.tickers
  unreleased := two.unreleased ∘ one.unreleased
  table := two.table.trans one.table
  indexed joins := two.indexed joins ∘ one.indexed joins
  heard := two.heard.trans one.heard
  stands := two.stands.trans one.stands

/-- The counter, the causes and, but for the senders with BBR, the sending side of the host are no part of this. -/
theorem Keeps'.alike {sel} {b c b' c' : Board} (one : Keeps' sel b c)
    (old : b'.senders = b.senders ∧ b'.stages = b.stages ∧ b'.index = b.index ∧ tickersOf b'.port.boards = tickersOf b.port.boards)
    (new : c'.senders = c.senders ∧ c'.stages = c.stages ∧ c'.index = c.index ∧ tickersOf c'.port.boards = tickersOf c.port.boards) : Keeps' sel b' c' := by
  obtain ⟨rests, counted, fixed, planned, tickers, unreleased, table, indexed, heard, stands⟩ := one
  obtain ⟨a1, a2, a3, a4⟩ := old
  obtain ⟨b1, b2, b3, b4⟩ := new
  exact ⟨by rw [a1, b1]; exact rests, by rw [a1, b1]; exact counted, by rw [a1, b1]; exact fixed, by rw [a2, b2]; exact planned,
    b4.trans (tickers.trans a4.symm), fun was => by rw [b1, b2]; exact (unreleased (by rw [a1, a2] at was; exact was.tickers a4.symm)).tickers b4,
    by rw [a3, b3]; exact table, by rw [a1, b1, a2, b2, a3, b3]; exact indexed, by rw [a3, b3]; exact heard, by rw [a1, b1]; exact stands⟩

theorem Keeps'.port {sel} {b c : Board} (one : Keeps' sel b c) (p q : TcpBurst.Port) (old : tickersOf p.boards = tickersOf b.port.boards)
    (new : tickersOf q.boards = tickersOf c.port.boards) : Keeps' sel { b with port := p } { c with port := q } :=
  one.alike ⟨rfl, rfl, rfl, old⟩ ⟨rfl, rfl, rfl, new⟩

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

/-- **What the start of a sender made**: nothing, one new packet with its timer, the first
    pacing tick of a queue pair, or the first window of a TCP sender. The timer of a window is due later and
    carries the id of a segment of the window. `T` are the senders with BBR and the packets of their departure events. -/
inductive Begins (T : List (event.FlowId × event.PayloadId)) (net : image.SimulationImage) (node : event.NodeId) (flow : event.FlowId) (now : U64) (g : image.FlowGeneratorState) (seq : U64) (m : Begun) : Prop
  | nothing (child : m.child = none) (next : m.next = seq) (bare : m.burst = [] ∧ m.rings = [] ∧ m.armed = [] := by exact ⟨rfl, rfl, rfl⟩)
  | packet {p : image.PacketDescriptor} {count : U64} (child : m.child = some (some p, ⟨node, .PacingTimer, p.id, m.sender.next_emission.departure_time_ns⟩))
    (nodes : ControlFrame.nodes net = some count) (id : event.PayloadId.from_node_sequence node count seq = ok (some p.id))
    (next : m.next.val = seq.val + 1) (kind : p.kind = .Data ∨ p.kind = .StageNotify) (unmarked : p.ecn_marked = false) (own : p.flow = flow)
    (bare : m.burst = [] ∧ m.rings = [] ∧ m.armed = [] := by exact ⟨rfl, rfl, rfl⟩)
  | pace {token time : U64} (child : m.child = some (none, ⟨node, .PacingTimer, token, time⟩)) (own : tokenIn (fixedOf g) = some token)
    (next : m.next = seq) (bare : m.burst = [] ∧ m.rings = [] ∧ m.armed = [] := by exact ⟨rfl, rfl, rfl⟩)
  | window {t : image.TcpGenerator} {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} {tick : Option (event.PayloadId × U64)}
    (kind : g.kind = .Tcp t) (made : m = windowOf node flow now m.sender m.next m.burst timer ready tick) (next : m.next.val = seq.val + m.burst.length)
    (numbered : ∀ q ∈ m.burst, q.id.val % net.nodes.val.length = node.val ∧ seq.val ≤ q.id.val / net.nodes.val.length ∧
      q.id.val / net.nodes.val.length < m.next.val ∧ q.flow = flow ∧ (∃ h, q.kind = .TcpData h) ∧ q.ecn_marked = false)
    (inside : ∀ q ∈ m.burst, TcpLedger.Inside t.total_bytes q)
    (due : ∀ e, timer = some e → now.val < e.deadline_ns.val ∧ ∃ q ∈ m.burst, q.id = e.attempt) (ticks : ∀ k ∈ tick, (flow, k.1) ∈ T)

private theorem result_some {α : Type} {m : Result α} {a : α} (h : ControlFrame.result m = some a) : m = ok a := by
  cases m <;> simp_all [ControlFrame.result]

/-- The counters of a sender that is not done do not depend on its status. -/
private theorem busy {P Q : Prop} {a b c : Nat} (no : ¬Q) (h : Counts P a b c) : Counts Q a b c := ⟨h.within, fun q => absurd q no⟩

/-- A queue pair whose next tick is on its way does not wait at the card. -/
private theorem armed_free {g : image.FlowGeneratorState}
    (kind : (∃ r, g.kind = .Roce r ∧ r.pacer_armed = true) ∨ ∃ q, g.kind = .Hpcc q ∧ q.pacer_armed = true) :
    scalar.card.waits g ≠ ok true := by
  rcases kind with ⟨r, kind, on⟩ | ⟨q, kind, on⟩ <;> simp [scalar.card.waits, kind, on]

/-- A queue pair with a new pacing time, its next tick on its way, and any status but `Finished`. -/
private theorem paced_kept {sel} {g g' : image.FlowGeneratorState}
    (flow : g'.flow = g.flow) (bytes : g'.bytes_emitted = g.bytes_emitted) (on : ¬Idle g')
    (kind : (∃ r, g.kind = .Roce r ∧ ∃ t, g'.kind = .Roce { r with pacer := { r.pacer with first_pacing_time_ns := t }, pacer_armed := true }) ∨
      ∃ q, g.kind = .Hpcc q ∧ ∃ t, g'.kind = .Hpcc { q with pacer := { q.pacer with first_pacing_time_ns := t }, pacer_armed := true }) :
    fixedOf g' = fixedOf g ∧ armedOf sel g' = armedOf sel g ∧ (Counted sel g → Counted sel g') := by
  rcases kind with ⟨r, is, t, is'⟩ | ⟨q, is, t, is'⟩
  · refine ⟨by simp only [fixedOf, is, is', flow], by simp only [armedOf, is, is', flow, bytes], fun old => ?_⟩
    simp only [Counted, is, is', flow, bytes] at old ⊢
    exact ⟨fun back none' => (old.1 back none').imp (busy on) (And.imp id (And.imp id (And.imp id fun _ waits => absurd waits (armed_free (.inl ⟨_, is', rfl⟩))))), fun s back some' => by
      obtain ⟨total, count, counts⟩ := old.2 s back some'
      exact ⟨total, count, busy on counts.1, counts.2⟩⟩
  · refine ⟨by simp only [fixedOf, is, is', flow], by simp only [armedOf, is, is', bytes], fun old => ?_⟩
    simp only [Counted, is, is', bytes] at old ⊢
    exact old.imp (busy on) (And.imp id (And.imp id (And.imp id fun _ waits => absurd waits (armed_free (.inr ⟨_, is', rfl⟩)))))

variable {T : List (event.FlowId × event.PayloadId)}

/-- **The start of a sender that waited** keeps what the run says of it. -/
theorem opened_kept {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {seq : U64} {m : Begun}
    (run : opened net node flow now g stage seq = some m) :
    fixedOf m.sender = fixedOf g ∧ armedOf sel m.sender = armedOf sel g ∧ (Counted sel g → Counted sel m.sender) ∧ Begins T net node flow now g seq m := by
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
      cases run
      by_cases falcon : ∃ h, g.kind = .Falcon h
      · obtain ⟨h, kind⟩ := falcon
        unfold startTick scalar.stage.start_roce at start
        simp only [kind, bind_ok, uncurry] at start
        cases same start
        exact ⟨by simp [fixedOf, kind], by simp [armedOf, kind], by simp [Counted],
          .pace rfl (by simp [tokenIn, fixedOf, kind]) rfl⟩
      -- What the start wrote.
      have wrote : g1.flow = g.flow ∧ g1.bytes_emitted = g.bytes_emitted ∧ ¬Idle g1 ∧
          (∃ token time, child = ⟨node, .PacingTimer, token, time⟩ ∧ tokenIn (fixedOf g) = some token) ∧
          ((∃ r, g.kind = .Roce r ∧ ∃ t, g1.kind = .Roce { r with pacer := { r.pacer with first_pacing_time_ns := t }, pacer_armed := true }) ∨
            ∃ q, g.kind = .Hpcc q ∧ ∃ t, g1.kind = .Hpcc { q with pacer := { q.pacer with first_pacing_time_ns := t }, pacer_armed := true }) := by
        unfold startTick scalar.stage.start_roce at start
        cases kind : g.kind <;> simp only [kind, scalar.selective.find_sender_mut, bind_ok, uncurry] at start
        case Falcon h => exact absurd ⟨h, kind⟩ falcon
        case Roce r =>
          cases same start
          exact ⟨rfl, rfl, by simp [Idle], ⟨_, _, rfl, by simp [tokenIn, fixedOf, kind]⟩, .inl ⟨r, rfl, _, rfl⟩⟩
        case Hpcc q =>
          cases same start
          exact ⟨rfl, rfl, by simp [Idle], ⟨_, _, rfl, by simp [tokenIn, fixedOf, kind]⟩, .inr ⟨q, rfl, _, rfl⟩⟩
        all_goals cases same start
      obtain ⟨flow1, bytes1, on1, ⟨token, time, rfl, own⟩, kinds⟩ := wrote
      obtain ⟨fixed, armed, counts⟩ := paced_kept (sel := sel) flow1 bytes1 on1 kinds
      exact ⟨fixed, armed, counts, .pace rfl own rfl⟩
    · cases run
  · cases run

/-- **A start does not touch the card.** The sender rested before it, and has a tick after it. -/
theorem opened_stands {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {seq : U64} {m : Begun}
    (run : opened net node flow now g stage seq = some m) (rests : g.next_emission.status = .Blocked) :
    standing m.sender = standing g := by
  unfold opened at run
  simp only [Option.bind_eq_bind] at run
  obtain ⟨opening, opens, run⟩ := Option.bind_eq_some_iff.mp run
  have opens := result_some opens
  split at run
  · obtain ⟨count, nodes, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨r, seq'⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · cases run
      refine standing_plain rfl ?_
      unfold scalar.stage.opening at opens
      unfold grid
      cases kind : g.kind <;> rw [kind] at opens <;> first | rfl | cases same opens
    · cases run
  · obtain ⟨⟨o, g1⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
    have start := result_some start
    split at run
    · rename_i child g2 eq
      cases eq
      cases run
      unfold startTick scalar.stage.start_roce at start
      cases kind : g.kind <;> simp only [kind, scalar.selective.find_sender_mut, bind_ok, uncurry] at start <;> cases same start <;>
        simp [standing, scalar.card.waits, kind, rests, CardProof.status_eq, CardProof.statusOf]
    · cases run
  · cases run

theorem Starts.stands {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {b : Board} {m : Begun} {port : TcpBurst.Port}
    (S : Starts net node flow now g stage b m port) (rests : g.next_emission.status = .Blocked)
    (fixed : fixedOf m.sender = fixedOf g) : standing m.sender = standing g := by
  cases S with
  | plain run _ => exact opened_stands run rests
  | window kind _ _ => exact standing_plain fixed (by unfold grid; rw [kind])

/-- The timer of a sender before and after its start: it stays, or a sender without a timer arms `armed`. -/
def Arms (sel : Option roce_selective.HostSelectiveRoceState) (g g' : image.FlowGeneratorState) (armed : List (Nat × ArmedTimer)) : Prop :=
  armedOf sel g' = armedOf sel g ∧ armed = [] ∨
    armedOf sel g = none ∧ armed = ((armedOf sel g').map (g'.flow.val, ·)).toList

/-- The timers of a host after the start of one sender. -/
theorem Arms.host {sel} {g g' : image.FlowGeneratorState} {armed : List (Nat × ArmedTimer)} (A : Arms sel g g' armed)
    (flow : g'.flow = g.flow) {l : List image.FlowGeneratorState} {i : Nat} (at' : l[i]? = some g) :
    (armedIn sel (l.set i g')).Perm (armedIn sel l ++ armed) := by
  rcases A with ⟨timer, rfl⟩ | ⟨none', rfl⟩
  · rw [armed_set at' flow timer, List.append_nil]
  · obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
    have cut : l = l.take i ++ g :: l.drop (i + 1) := by rw [← value, List.cons_getElem_drop_succ, List.take_append_drop]
    have cut' : l.set i g' = l.take i ++ g' :: l.drop (i + 1) := List.set_eq_take_append_cons_drop.trans (by simp [inside])
    have parts : ∀ a b, armedIn sel (a ++ b) = armedIn sel a ++ armedIn sel b := fun a b => List.filterMap_append ..
    rw [cut']
    conv => rhs; rw [cut]
    rw [parts, parts, List.append_assoc]
    refine List.Perm.append_left _ ?_
    unfold armedIn
    rw [List.filterMap_cons, List.filterMap_cons, none']
    cases armedOf sel g' with
    | none => simp
    | some e => simpa using List.perm_append_comm (l₁ := [(g'.flow.val, e)])

/-- **The start of the sender of a stage** that has not started. -/
theorem Starts.kept {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {b : Board} {m : Begun} {port : TcpBurst.Port}
    (S : Starts net node flow now g stage b m port) (low : node.val < net.nodes.val.length) (mine : g.flow = flow) (counted : Counted sel g)
    (agrees : Boarded [g] b.port.boards) (calm : Watched g) :
    fixedOf m.sender = fixedOf g ∧ Counted sel m.sender ∧ Arms sel g m.sender m.armed ∧
      Begins (tickersOf b.port.boards) net node flow now g b.next m ∧ tickersOf port.boards = tickersOf b.port.boards := by
  cases S with
  | plain run stays =>
    obtain ⟨fixed, armed, counts, made⟩ := opened_kept run
    exact ⟨fixed, counts counted, .inl ⟨armed, (opened_bare run).2.2⟩, made, by rw [stays]⟩
  | @window t timer ready tick kind B made =>
    obtain ⟨counts, fixed⟩ := B.kept mine counted agrees kind
    obtain ⟨t', kind', timed⟩ := B.timed mine counted agrees kind
    obtain ⟨next, numbered⟩ := B.minted mine counted agrees kind low
    refine ⟨fixed, counts, ?_, .window kind made next numbered (B.inside mine counted agrees kind) (fun e is => ?_) (B.ticks mine counted agrees kind),
      B.tickers mine counted agrees kind⟩
    · have own : m.sender.flow = flow := (congrArg Prod.fst fixed).trans mine
      rw [made]
      rcases timed with ⟨none', same'⟩ | ⟨e, some', off, same', _⟩
      · rw [none']; exact .inl ⟨by simp [windowOf, armedOf, kind, kind', same'], by simp [windowOf]⟩
      · rw [some']; exact .inr ⟨by simp [armedOf, kind, off], by simp [windowOf, armedOf, kind', same', own]⟩
    · rcases timed with ⟨none', _⟩ | ⟨e', some', off, _, later⟩
      · rw [none'] at is; cases is
      · obtain rfl := Option.some.inj (some'.symm.trans is)
        have flight := calm t kind off
        obtain ⟨_, _, _, names⟩ := B.names mine counted agrees low kind ⟨fun some' => absurd flight some', fun e is => by rw [off] at is; cases is⟩
        exact ⟨later, names flight _ is⟩

/-- A stage that can start has all its inputs and has not started. -/
theorem releasable {stage : image.CollectiveStage} (full : stage_index.releasable (some stage) = ok true) :
    stage.activated = false ∧
      StageSpec.ready (StageProof.required stage.dependencies) (StageProof.current stage.dependencies) = true := by
  rw [StageProof.releasable_refines] at full
  have full := same full
  simpa only [Option.any_some, StageSpec.member, Bool.and_eq_true, Bool.not_eq_true'] using full

/-- **The senders of the tables `b` agree with their scoreboards.** -/
def Board.Agrees (b : Board) : Prop := Boarded b.senders.val b.port.boards

/-- **One release keeps** what the run says, and the sender that starts is the one of the ready stage. The new
    timers of the host are those of the start. -/
theorem Opens.kept {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now b c m) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (agrees : b.Agrees) :
    Keeps' sel b c ∧ Sound c ∧ (armedIn sel c.senders.val).Perm (armedIn sel b.senders.val ++ m.armed) ∧
      ∃ g ∈ b.senders.val, ¬Idle g ∧ Begins (tickersOf b.port.boards) net node g.flow now g b.next m := by
  have viewed := fun joins => one.indexed (joins := joins)
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next, _⟩ := one
  obtain ⟨own, keyed⟩ := cause_taken sound.keyed take
  have table := refresh_table refresh
  have flow : g.flow = cause.flow := by
    have := first_position_of first
    rw [table] at this
    exact sound.finds rfl this at2
  have here : place.val = position.val := sound.sole at2 wait (flow.trans (own _ rfl))
  rw [here] at at2
  obtain rfl := Option.some.inj (at2.symm.trans wait)
  have off : stage.activated = false := by
    obtain ⟨_, o, eq, full⟩ := ready_full ready
    rw [at'] at eq
    obtain rfl : some stage = o := eq
    exact (releasable full).1
  have known := counted g (List.mem_of_getElem? at2)
  have member := List.mem_of_getElem? at2
  obtain ⟨fixed, counts, arms, made, tickers⟩ := start.kept low flow known (BbrCall.lone_boarded agrees member) fun t kind =>
    (unreleased _ _ _ _ at2 at' off kind).calm known t kind
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at2
  obtain ⟨inside', value'⟩ := List.getElem?_eq_some_iff.mp at'
  have list : c.senders.val = b.senders.val.set position.val m.sender := by rw [senders, ← here]; simp
  have records : c.stages.val = b.stages.val.set position.val (some (started stage)) := by rw [stages]; simp
  have K : Keeps' sel b c := by
    refine ⟨fun i h there idle => ?_, fun all h mem => ?_, ?_, ?_, tickers, fun old => Unreleased.tickers (fun i h s t there there' off is => ?_) tickers, table, viewed, refresh_heard refresh,
      by rw [list]; exact set_view at2 _ (start.stands (ready_waits ready wait) fixed)⟩
    · by_cases eq : position.val = i
      · subst eq
        obtain rfl := Option.some.inj (there.symm.trans at2)
        rw [Idle, ready_waits ready wait] at idle
        cases idle
      · exact ⟨h, by rw [list, List.getElem?_set_ne eq]; exact there, rfl, idle⟩
    · rw [list] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact all h old
      · exact counts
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
  exact ⟨K, sound.kept K keyed, by rw [list]; exact arms.host (congrArg Prod.fst fixed) at2, g, List.mem_of_getElem? at2,
    (fun idle => by
      unfold Idle at idle
      rw [ready_waits ready wait] at idle; cases idle), flow ▸ made⟩

/-! ## The specification of the stages -/

/-- **A stage that starts has all its inputs** in the sense of the specification: all local parents have
    completed and all bytes have arrived. It has not started before. -/
theorem Opens.spec {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {m : Begun}
    (one : Opens net node now b c m) :
    ∃ (position : Usize) (stage : image.CollectiveStage), b.stages.val[position.val]? = some (some stage) ∧
      stage.activated = false ∧
      StageSpec.ready (StageProof.required stage.dependencies) (StageProof.current stage.dependencies) = true ∧
      c.stages = b.stages.set position (some (started stage)) := by
  obtain ⟨position, _, stage, _, _, _, ready, at', _, _, _, _, _, stages, _⟩ := one
  obtain ⟨_, o, eq, full⟩ := ready_full ready
  rw [at'] at eq
  obtain rfl : some stage = o := eq
  exact ⟨position, stage, at', (releasable full).1, (releasable full).2, stages⟩

/-- **A timer starts as the specification says**: `StageSpec.start` gives the status, the deadline, the
    packet number and the new counter of the host. -/
theorem opened_spec {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {seq : U64} {m : Begun} {timer : scalar.stage.Timer}
    (run : opened net node flow now g stage seq = some m)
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
def TokenIn (l : List image.FlowGeneratorState) (t : event.PayloadId) : Prop := ∃ g ∈ l, tokenIn (fixedOf g) = some t

/-- One of these senders sends the flow. -/
def SendsIn (l : List image.FlowGeneratorState) (f : event.FlowId) : Prop := ∃ g ∈ l, g.flow = f

/-- What the starts of `ms` made, in order, each with the next free number for a packet. Each sender that starts was
    not done, and its fixed part is the one of the host's sender. -/
inductive AllBegin (T : List (event.FlowId × event.PayloadId)) (net : image.SimulationImage) (node : event.NodeId) (now : U64) (senders : List image.FlowGeneratorState) :
    U64 → List Begun → U64 → Prop
  | nil {seq} : AllBegin T net node now senders seq [] seq
  | cons {g seq m ms last} (flow : SendsIn senders g.flow) (own : ∀ t, tokenIn (fixedOf g) = some t → TokenIn senders t)
    (live : ∃ g0 ∈ senders, fixedOf g0 = fixedOf g ∧ ¬Idle g0) (one : Begins T net node g.flow now g seq m) (rest : AllBegin T net node now senders m.next ms last) :
    AllBegin T net node now senders seq (m :: ms) last

/-- Equal fixed parts, equal tokens. -/
theorem tokens_fixed {l l' : List image.FlowGeneratorState} (fixed : l'.map fixedOf = l.map fixedOf) {t : event.PayloadId}
    (h : TokenIn l' t) : TokenIn l t := by
  obtain ⟨g, mem, own⟩ := h
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨g', there, same'⟩ := same_at fixed (List.getElem?_eq_getElem inside)
  exact ⟨g', List.mem_of_getElem? there, by rw [← own, same']⟩

theorem sends_fixed {l l' : List image.FlowGeneratorState} (fixed : l'.map fixedOf = l.map fixedOf) {f : event.FlowId}
    (h : SendsIn l' f) : SendsIn l f := by
  obtain ⟨g, mem, own⟩ := h
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨g', there, same'⟩ := same_at fixed (List.getElem?_eq_getElem inside)
  exact ⟨g', List.mem_of_getElem? there, (congrArg Prod.fst same').symm.trans own⟩

theorem AllBegin.earlier {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} (K : Keeps' sel b c)
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now c.senders.val seq ms last) :
    AllBegin T net node now b.senders.val seq ms last := by
  induction h with
  | nil => exact .nil
  | cons flow own live one _ ih =>
    refine .cons (sends_fixed K.fixed flow) (fun t eq => tokens_fixed K.fixed (own t eq)) ?_ one ih
    obtain ⟨g0, mem, fixed, busy⟩ := live
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨g1, there, same'⟩ := same_at K.fixed (List.getElem?_eq_getElem inside)
    refine ⟨g1, List.mem_of_getElem? there, same'.symm.trans fixed, fun idle => ?_⟩
    obtain ⟨g2, at2, _, idle2⟩ := K.rests i g1 there idle
    obtain rfl := Option.some.inj (at2.symm.trans (List.getElem?_eq_getElem inside))
    exact busy idle2

open OnSpec.Sack in
/-- **One release keeps the agreement.** The first window of a SACK sender is a step of the specification. -/
theorem Opens.agreed {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now b c m) (sound : Sound b)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (old : b.Agrees) : c.Agrees := by
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next, _⟩ := one
  have flow : g.flow = cause.flow := by
    have := first_position_of first
    rw [refresh_table refresh] at this
    exact sound.finds rfl this at2
  have here : place.val = position.val := sound.sole at2 wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))
  have at1 := at2
  rw [here] at at2
  obtain rfl := Option.some.inj (at2.symm.trans wait)
  have off : stage.activated = false := by
    obtain ⟨_, o, eq, full⟩ := ready_full ready
    rw [at'] at eq
    obtain rfl : some stage = o := eq
    exact (releasable full).1
  have known := counted g (List.mem_of_getElem? at2)
  unfold Board.Agrees at old ⊢
  rw [senders, alloc.vec.Vec.set_val_eq]
  cases start with
  | plain run stays =>
    rw [stays]
    exact old.write at1 (opened_kept (T := []) (sel := none) run).1 fun t kind => by rw [opened_tcp kind] at run; cases run
  | window kind B _ =>
    have mine := BbrCall.lone_boarded old (List.mem_of_getElem? at2)
    have fixed := (B.kept flow known mine kind).2
    cases B.plans with
    | paced _ _ steps =>
      obtain ⟨_, _, _, rfl, rfl, new, _, W, _⟩ := TcpBurst.first_went kind flow known mine steps
      rw [← new] at W ⊢
      have := BbrCall.boarded (l := b.senders.val) (by simpa [TcpTimeout.lone] using old) W at1 fun j k at3 same' => sound.sole at3 at1 (same'.trans flow.symm)
      simpa [TcpTimeout.lone] using this
    | plain none' _ _ _ _ _ _ _ keeps =>
      rw [keeps]
      refine old.write at1 fixed fun _ _ => .inr ?_
      have := unsacked_sender none'
      rw [scores_scored] at this
      exact flow ▸ this
    | @sack nodes step on free _ _ steps =>
      have alone : TcpTimeout.Boards (TcpTimeout.lone g b.next b.port.sourced b.port.boards) :=
        TcpTimeout.Boards.boarded (by simpa [TcpTimeout.lone] using mine)
      obtain ⟨rows, own, _, pre⟩ := alone.takes (position := 0#usize) (g := g) (input := .Start)
        (src := { node := node, nodes := nodes, flow := cause.flow, now := now }) on rfl flow kind
        ((TcpCounts.counted_tcp kind).mp known).1.valid (by
          change deadline _ = none
          rw [deadline, ((unreleased _ _ _ _ at2 at' off kind).1 (flow ▸ free)).unarmed kind known]; rfl)
      obtain ⟨out, kept, W⟩ := step_spec pre steps
      have new : (TcpTimeout.lone m.sender m.next c.port.sourced c.port.boards).generators.val =
          (TcpTimeout.lone g b.next b.port.sourced b.port.boards).generators.val.set (0#usize).val out.gen := by
        rw [W.frame]; exact alloc.vec.Vec.set_val_eq ..
      have new : m.sender = out.gen := (List.cons.inj new).1
      have := old.stepped pre W (by simp [TcpTimeout.lone]) (own ▸ at1) (fun j k at3 same' => sound.sole at3 at1 (same'.trans flow.symm)) free
      rw [new]
      simpa [TcpTimeout.lone] using this

/-- The packets of a start: the one of a timer, or a first window. -/
def Begun.made (m : Begun) : List image.PacketDescriptor := m.packet.toList ++ m.burst

/-- **All releases of one event keep** what the run says of the host, and make their packets with
    consecutive numbers. The new timers of the host are those of the starts. -/
theorem Openings.kept {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (agrees : b.Agrees) :
    Keeps' sel b c ∧ Sound c ∧ AllBegin (tickersOf b.port.boards) net node now b.senders.val b.next ms c.next ∧
      (armedIn sel c.senders.val).Perm (armedIn sel b.senders.val ++ ms.flatMap Begun.armed) := by
  induction all with
  | done _ => exact ⟨.refl _, sound, .nil, by simp⟩
  | more one _ ih =>
    obtain ⟨K, sound1, timers, g, mem, busy, made⟩ := one.kept sound low counted unreleased agrees
    obtain ⟨K', sound2, rest, timers'⟩ := ih sound1 (K.counted counted) (K.unreleased unreleased) (one.agreed sound counted unreleased agrees)
    refine ⟨K.trans K', sound2, .cons (g := g) ⟨g, mem, rfl⟩ (fun t own => ⟨g, mem, own⟩) ⟨g, mem, rfl, busy⟩ made ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, next, _⟩ := one
      rw [← next]
      rw [← K.tickers]
      exact rest.earlier K
    · rw [List.flatMap_cons, ← List.append_assoc]
      exact timers'.trans (timers.append_right _)

/-- **The host issued the ids that its TCP senders hold**, for the tables `b` of the host. `nodes` is the number of LPs. -/
def Board.Ids (nodes : Nat) (b : Board) : Prop := ∀ g ∈ b.senders.val, IdsIssued nodes b.next.val g

theorem Begins.grows {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {g : image.FlowGeneratorState}
    {seq : U64} {m : Begun} (B : Begins T net node flow now g seq m) : seq.val ≤ m.next.val := by
  cases B with
  | nothing _ next => rw [next]
  | packet _ _ _ next => omega
  | pace _ _ next => rw [next]
  | window _ _ next => omega

/-- **One release keeps the ids of the TCP senders issued.** A TCP sender starts with ids of the host's counter. -/
theorem Opens.issued {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now b c m) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (agrees : b.Agrees)
    (old : b.Ids net.nodes.val.length) : c.Ids net.nodes.val.length := by
  have grows : b.next.val ≤ c.next.val := by
    obtain ⟨_, _, _, _, _, _, begins⟩ := one.kept sound low counted unreleased agrees
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, next, _⟩ := one
    rw [next]; exact begins.grows
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next, _⟩ := one
  have flow : g.flow = cause.flow := by
    have := first_position_of first
    rw [refresh_table refresh] at this
    exact sound.finds rfl this at2
  have here : place.val = position.val := sound.sole at2 wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))
  rw [here] at at2
  obtain rfl := Option.some.inj (at2.symm.trans wait)
  have waits := ready_waits ready wait
  have mine := old g (List.mem_of_getElem? at2)
  intro k mem
  rw [senders, alloc.vec.Vec.set_val_eq] at mem
  rcases List.mem_or_eq_of_mem_set mem with there | rfl
  · exact (old k there).later grows
  · rw [next] at grows ⊢
    cases start with
    | plain run _ =>
      intro t is
      obtain ⟨t', kind⟩ := tcp_fixed (opened_kept (T := []) (sel := none) run).1 is
      rw [opened_tcp kind] at run; cases run
    | window kind B _ =>
      have waiting := TcpIssued.unreserved (g := g) (by rw [waits]; simp)
      cases B.plans with
      | @paced nodes _ _ many steps =>
        have known := counted g (List.mem_of_getElem? at2)
        obtain ⟨a, _, _, rfl, rfl, new, _, W, _⟩ := TcpBurst.first_went kind flow known (BbrCall.lone_boarded agrees (List.mem_of_getElem? at2)) steps
        rw [← new] at W ⊢
        have := W.issued (by change _ < nodes.val; rw [many]; exact low) ((TcpCounts.counted_tcp kind).mp known).1.valid.flight
          (fun is => by rw [waits] at is; cases is) (by change IdsIssued nodes.val _ _; rw [many]; exact mine)
        change IdsIssued nodes.val _ _ at this
        rw [many] at this; exact this
      | @sack nodes _ _ _ _ many steps =>
        obtain ⟨_, _, _, _, S⟩ := TcpBurst.first_begun (counted g (List.mem_of_getElem? at2)) steps
        have := S.issued (by change _ < nodes.val; rw [many]; exact low) (counted g (List.mem_of_getElem? at2))
          (by change IdsIssued nodes.val _ _; rw [many]; exact mine)
        change IdsIssued nodes.val _ _ at this
        rw [many] at this; exact this
      | @plain nodes plan _ _ _ many prepares =>
      have := TcpIssued.planned (x := { node := node, nodes := nodes, flow := cause.flow, now := now }) (by change _ < nodes.val; rw [many]; exact low)
        kind (TcpIssued.unreserved (by rw [waits]; simp)) grows (by change IdsIssued nodes.val _ _; rw [many]; exact mine) prepares
      change IdsIssued nodes.val _ _ at this
      rw [many] at this; exact this

theorem Openings.issued {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (agrees : b.Agrees)
    (old : b.Ids net.nodes.val.length) : c.Ids net.nodes.val.length := by
  induction all with
  | done _ => exact old
  | more one _ ih =>
    obtain ⟨K, sound1, _⟩ := one.kept sound low counted unreleased agrees
    exact ih sound1 (K.counted counted) (K.unreleased unreleased) (one.agreed sound counted unreleased agrees) (one.issued sound low counted unreleased agrees old)

theorem Openings.agreed {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (old : b.Agrees) : c.Agrees := by
  induction all with
  | done _ => exact old
  | more one _ ih =>
    obtain ⟨K, sound1, _⟩ := one.kept sound low counted unreleased old
    exact ih sound1 (K.counted counted) (K.unreleased unreleased) (one.agreed sound counted unreleased old)

/-- **Each new packet has its own number** between the old and the new counter of the host. -/
theorem AllBegin.minted {net : image.SimulationImage} {node : event.NodeId} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) :
    seq.val ≤ last.val ∧ ∀ p ∈ ms.filterMap Begun.packet, ∃ count number, ControlFrame.nodes net = some count ∧
      event.PayloadId.from_node_sequence node count number = ok (some p.id) ∧ seq.val ≤ number.val ∧ number.val < last.val ∧
      (p.kind = .Data ∨ p.kind = .StageNotify) ∧ p.ecn_marked = false ∧ SendsIn l p.flow := by
  induction h with
  | nil => simp
  | @cons g seq m ms last flow own live one rest ih =>
    obtain ⟨grows, each⟩ := ih
    have step : seq.val ≤ m.next.val := by cases one with
      | nothing _ next => rw [next]
      | packet _ _ _ next _ _ _ => omega
      | pace _ _ next => rw [next]
      | window _ _ next => omega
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
    | @window _ _ _ tick _ made => rw [show m.packet = none by rw [made]; cases tick <;> rfl] at mem; exact later mem
    | packet child nodes id next kind unmarked own =>
      simp only [Begun.packet, child, Option.bind_some, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨_, seq, nodes, id, Nat.le_refl _, by omega, kind, unmarked, own ▸ flow⟩
      · exact later mem

/-- The token of a queue pair of `l`, or of a sender with BBR of `T`. -/
def TimerToken (l : List image.FlowGeneratorState) (T : List (event.FlowId × event.PayloadId)) (t : event.PayloadId) : Prop :=
  TokenIn l t ∨ ∃ flow, (flow, t) ∈ T

/-- What a list of events brings, if `later` tells the packets of the timers. -/
def bringsOp (later : event.PayloadId → Prop) [DecidablePred later] (o : scalar.ChildEmission) : Option Nat :=
  if later o.payload then some o.payload.val else none

/-- **Each new packet comes with one event**, in the same order, and every event is a pacing timer at
    this host, for a new packet, for a queue pair, or for a sender with BBR. -/
theorem AllBegin.events {net : image.SimulationImage} {node : event.NodeId} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) (later : event.PayloadId → Prop) [DecidablePred later]
    (new : ∀ p ∈ ms.filterMap Begun.packet, later p.id) (old : ∀ t, TimerToken l T t → ¬later t) :
    (ms.filterMap Begun.op).filterMap (bringsOp later) = (ms.filterMap Begun.packet).map (·.id.val) ∧
      ∀ o ∈ ms.filterMap Begun.op, o.target = node ∧ o.kind = .PacingTimer ∧
        ((∃ p ∈ ms.filterMap Begun.packet, p.id = o.payload) ∨ TimerToken l T o.payload) := by
  induction h with
  | nil => simp
  | @cons g seq m ms last flow own live one rest ih =>
    cases one with
    | @window t timer ready tick _ made _ _ _ _ ticks =>
      have p : m.packet = none := by rw [made]; cases tick <;> rfl
      cases tick with
      | none =>
        have o : m.op = none := by rw [made]; rfl
        simp only [List.filterMap_cons, p, o] at new ⊢
        exact ih new
      | some k =>
        have o : m.op = some (TcpBurst.ticking node k) := by rw [made]; rfl
        have mine : TimerToken l T k.1 := .inr ⟨_, ticks k rfl⟩
        simp only [List.filterMap_cons, p, o] at new ⊢
        obtain ⟨same', each⟩ := ih new
        refine ⟨by simp only [bringsOp, TcpBurst.ticking, old _ mine, if_false]; exact same', fun q mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨rfl, rfl, .inr mine⟩
        · exact each q mem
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
      refine ⟨by simp only [bringsOp, old _ (.inl (own _ mine)), if_false]; exact same', fun q mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨rfl, rfl, .inr (.inl (own _ mine))⟩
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

/-- The other events of the starts are those of first windows: the timers of the senders, and the wakes. -/
theorem AllBegin.wakes {net : image.SimulationImage} {node : event.NodeId} {now : U64} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) :
    (∀ o ∈ ms.flatMap Begun.ops, o ∈ ms.filterMap Begun.op ∨
      o.target = node ∧ (o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout)) ∧
    ∀ {β : Type} (f : scalar.ChildEmission → Option β), (∀ o, o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout → f o = none) →
      (ms.flatMap Begun.ops).filterMap f = (ms.filterMap Begun.op).filterMap f := by
  induction h with
  | nil => simp
  | @cons g seq m ms last flow own live one rest ih =>
    obtain ⟨each, same'⟩ := ih
    have rings : ∀ o ∈ m.rings, o.target = node ∧ (o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout) := by
      cases one with
      | nothing _ _ bare => rw [bare.2.1]; simp
      | packet _ _ _ _ _ _ _ bare => rw [bare.2.1]; simp
      | pace _ _ _ bare => rw [bare.2.1]; simp
      | @window t timer ready tick _ made _ _ _ _ _ =>
        rw [made]
        intro o mem
        cases timer <;> cases ready <;> simp [windowOf, ringing] at mem <;> rcases mem with rfl | rfl <;> simp
    refine ⟨fun o mem => ?_, fun f silent => ?_⟩
    · rw [List.flatMap_cons, List.mem_append, Begun.ops, List.mem_append] at mem
      rw [List.mem_filterMap]
      rcases mem with (mem | mem) | mem
      · exact .inr (rings o mem)
      · exact .inl ⟨m, List.mem_cons_self .., Option.mem_toList.mp mem⟩
      · refine (each o mem).imp_left fun mem => ?_
        obtain ⟨m', inside, is⟩ := List.mem_filterMap.mp mem
        exact ⟨m', List.mem_cons_of_mem _ inside, is⟩
    · have none' : m.rings.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun o mem => silent o (rings o mem).2
      rw [List.flatMap_cons, Begun.ops, List.filterMap_append, List.filterMap_append, none', same' f silent, List.nil_append,
        show (m :: ms).filterMap Begun.op = m.op.toList ++ ms.filterMap Begun.op by cases eq : m.op <;> simp [eq], List.filterMap_append]

/-- **The wake of a first window is due at once.** -/
theorem AllBegin.due {net : image.SimulationImage} {node : event.NodeId} {now : U64} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) :
    ∀ o ∈ ms.flatMap Begun.ops, o.kind = .TxReady → o.time_ns = now := by
  induction h with
  | nil => intro o inside; cases inside
  | @cons g seq m ms last flow own live one rest ih =>
    intro o inside is
    rw [List.flatMap_cons] at inside
    refine (List.mem_append.mp inside).elim (fun inside => ?_) fun inside => ih o inside is
    unfold Begun.ops Begun.op at inside
    cases one with
    | nothing child _ bare => rw [child, bare.2.1] at inside; cases inside
    | packet child _ _ _ _ _ _ bare => rw [child, bare.2.1] at inside; simp at inside; subst inside; cases is
    | pace child _ _ bare => rw [child, bare.2.1] at inside; simp at inside; subst inside; cases is
    | @window t timer ready tick _ made _ _ _ _ _ =>
      rw [made] at inside
      cases timer <;> cases ready <;> cases tick <;> simp [windowOf, ringing, TcpBurst.ticking] at inside <;>
        (first | subst inside | (rcases inside with rfl | rfl | rfl) | (rcases inside with rfl | rfl)) <;> first | rfl | cases is

/-- The packets of the starts: those of first windows, and those of timers. -/
theorem made_perm (ms : List Begun) :
    (ms.flatMap Begun.made).Perm (ms.flatMap Begun.burst ++ ms.filterMap Begun.packet) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.flatMap_cons, List.flatMap_cons, show (m :: ms).filterMap Begun.packet = m.packet.toList ++ ms.filterMap Begun.packet by
      cases eq : m.packet <;> simp [eq], Begun.made]
    refine (List.Perm.append_left _ ih).trans ?_
    refine (List.perm_append_comm.append_right _).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **The first windows join the queue** in the order of the starts. -/
theorem Openings.queued {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) :
    c.port.queue = line now b.port.queue (ms.flatMap Begun.burst) ∧ c.port.busy = b.port.busy := by
  induction all with
  | done _ => exact ⟨rfl, rfl⟩
  | @more b b' b'' m ms one _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, start, _⟩ := one
    have here : b'.port.queue = line now b.port.queue m.burst ∧ b'.port.busy = b.port.busy := by
      cases start with
      | plain run stays => rw [stays, (opened_bare run).1]; exact ⟨rfl, rfl⟩
      | window _ B _ => exact ⟨B.queue, B.busy⟩
    rw [ih.1, ih.2, here.1, List.flatMap_cons]
    refine ⟨?_, here.2⟩
    unfold line
    rw [List.foldl_append]

/-- **The wake of a first window is for a packet of the queue**, also after the later starts. -/
theorem Openings.names {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (even : b.port.queue.1.length = b.port.queue.2.length) :
    ∀ o ∈ ms.flatMap Begun.rings, o.kind = .TxReady → o.payload.val ∈ c.port.queue.1 := by
  induction all with
  | done _ => intro o mem; cases mem
  | @more b b' b'' m ms one rest ih =>
    have joins := rest.queued.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, start, _⟩ := one
    have even' : b'.port.queue.1.length = b'.port.queue.2.length := by
      cases start with
      | plain _ stays => rw [stays]; exact even
      | window _ B _ => rw [B.queue]; exact line_even even
    intro o mem is
    rw [List.flatMap_cons] at mem
    rcases List.mem_append.mp mem with mem | mem
    · rw [joins]
      refine (line_perm even').mem_iff.mpr (List.mem_append_left _ ?_)
      cases start with
      | plain run _ => rw [(opened_bare run).2.1] at mem; cases mem
      | @window t timer ready tick _ B made =>
        rw [made] at mem
        have wakes := B.wakes
        unfold TcpTimeout.wakes at wakes
        have : ∃ p, ready = some p ∧ o.payload = p := by
          cases timer <;> cases ready <;> simp [windowOf, ringing] at mem
          · exact ⟨_, rfl, by rw [mem]⟩
          · rw [mem] at is; cases is
          · rcases mem with rfl | rfl
            · cases is
            · exact ⟨_, rfl, rfl⟩
        obtain ⟨p, rfl, eq⟩ := this
        rw [eq]
        split at wakes
        · exact List.mem_of_mem_head? wakes.symm
        · cases wakes
    · exact ih even' o mem is

/-- The event of a start that is no first window is a pacing timer. -/
theorem AllBegin.paces {net : image.SimulationImage} {node : event.NodeId} {now : U64} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) : ∀ o ∈ ms.filterMap Begun.op, o.kind = .PacingTimer := by
  induction h with
  | nil => intro o mem; cases mem
  | @cons g seq m ms last flow own live one rest ih =>
    intro o mem
    obtain ⟨m', inside, is⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp inside with rfl | inside
    · unfold Begun.op at is
      cases one with
      | nothing child _ _ => rw [child] at is; cases is; try rfl
      | packet child _ _ _ _ _ _ _ => rw [child] at is; cases is; rfl
      | pace child _ _ _ => rw [child] at is; cases is; rfl
      | @window _ _ _ tick _ made => rw [made] at is; cases tick with
        | none => cases is
        | some k => cases is; rfl
    · exact ih o (List.mem_filterMap.mpr ⟨m', inside, is⟩)

/-- **Each wake of the starts is for a packet of the queue.** -/
theorem Openings.woken {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (even : b.port.queue.1.length = b.port.queue.2.length) {l : List image.FlowGeneratorState}
    {seq last : U64} (begins : AllBegin T net node now l seq ms last) :
    ∀ o ∈ ms.flatMap Begun.ops, o.kind = .TxReady → o.payload.val ∈ c.port.queue.1 := by
  intro o mem is
  obtain ⟨m, inside, mem⟩ := List.mem_flatMap.mp mem
  rcases (List.mem_append.mp mem).symm with mem | mem
  · have := begins.paces o (List.mem_filterMap.mpr ⟨m, inside, Option.mem_toList.mp mem⟩)
    rw [this] at is; cases is
  · exact all.names even o (List.mem_flatMap.mpr ⟨m, inside, mem⟩) is

/-- **The segments of the first windows.** Each has its own number, is data without a mark, and lies within the flow
    of a sender of this host that was not done. -/
theorem AllBegin.windows {net : image.SimulationImage} {node : event.NodeId} {now : U64} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) : ∀ q ∈ ms.flatMap Begun.burst,
      (q.id.val % net.nodes.val.length = node.val ∧ seq.val ≤ q.id.val / net.nodes.val.length ∧
        q.id.val / net.nodes.val.length < last.val) ∧ q.ecn_marked = false ∧
      ∃ g ∈ l, ∃ t, g.kind = .Tcp t ∧ ¬Idle g ∧ q.flow = g.flow ∧ TcpLedger.Inside t.total_bytes q := by
  induction h with
  | nil => simp
  | @cons g seq m ms last flow own live one rest ih =>
    have grows := (AllBegin.cons flow own live one rest).minted.1
    have rises := rest.minted.1
    have step : seq.val ≤ m.next.val := by cases one with
      | nothing _ next => rw [next]
      | packet _ _ _ next _ _ _ => omega
      | pace _ _ next => rw [next]
      | window _ _ next => omega
    intro q mem
    rcases List.mem_append.mp (List.flatMap_cons ▸ mem) with mem | mem
    · cases one with
      | nothing _ _ bare => rw [bare.1] at mem; cases mem
      | packet _ _ _ _ _ _ _ bare => rw [bare.1] at mem; cases mem
      | pace _ _ _ bare => rw [bare.1] at mem; cases mem
      | window kind made next numbered inside _ =>
        obtain ⟨home, above, below, mine, _, unmarked⟩ := numbered q mem
        obtain ⟨g0, there, fixed, busy⟩ := live
        obtain ⟨t0, kind0, total⟩ := TcpCounts.same_total fixed kind
        exact ⟨⟨home, above, by omega⟩, unmarked, g0, there, t0, kind0, busy, mine.trans (congrArg Prod.fst fixed).symm,
          by rw [total]; exact inside q mem⟩
    · obtain ⟨⟨home, above, below⟩, others⟩ := ih q mem
      exact ⟨⟨home, by omega, below⟩, others⟩

/-- The event is a retransmission timer. -/
def alarming (o : scalar.ChildEmission) : Bool :=
  match o.kind with
  | .RetransmissionTimeout => true
  | _ => false

/-- A retransmission timer among events, as the host arms it. `flow` is the flow of its packet. -/
def armedBy (flow : Nat → Nat) (o : scalar.ChildEmission) : Nat × ArmedTimer :=
  (flow o.payload.val, ⟨.tcp o.payload.val, o.time_ns.val⟩)

/-- **The timers of the starts.** Their events are the timers that the senders arm. Each is due later, and carries the
    id of a segment of the same start. `flow` is the flow of a packet. -/
theorem AllBegin.alarms {net : image.SimulationImage} {node : event.NodeId} {now : U64} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} (h : AllBegin T net node now l seq ms last) {flow : Nat → Nat}
    (flows : ∀ q ∈ ms.flatMap Begun.burst, flow q.id.val = q.flow.val) :
    ((ms.flatMap Begun.ops).filter alarming).map (armedBy flow) = ms.flatMap Begun.armed ∧
      ∀ o ∈ ms.flatMap Begun.ops, o.kind = .RetransmissionTimeout →
        o.target = node ∧ now.val < o.time_ns.val ∧ ∃ q ∈ ms.flatMap Begun.burst, q.id = o.payload := by
  induction h with
  | nil => simp
  | @cons g seq m ms last _ own live one rest ih =>
    obtain ⟨same', each⟩ := ih fun q mem => flows q (by rw [List.flatMap_cons]; exact List.mem_append_right _ mem)
    have here : (m.ops.filter alarming).map (armedBy flow) = m.armed ∧
        ∀ o ∈ m.ops, o.kind = .RetransmissionTimeout → o.target = node ∧ now.val < o.time_ns.val ∧ ∃ q ∈ m.burst, q.id = o.payload := by
      cases one with
      | nothing child _ bare => simp [Begun.ops, Begun.op, child, bare, alarming]
      | packet child _ _ _ _ _ _ bare => simp [Begun.ops, Begun.op, child, bare, alarming]
      | pace child _ _ bare => simp [Begun.ops, Begun.op, child, bare, alarming]
      | @window t timer ready tick _ made _ numbered _ due _ =>
        have paces : m.op.toList.filter alarming = [] ∧ ∀ o ∈ m.op.toList, o.kind = .PacingTimer := by
          rw [made]; cases tick <;> simp [windowOf, Begun.op, TcpBurst.ticking, alarming]
        have less : ∀ {o}, o ∈ m.ops → o.kind = .RetransmissionTimeout → o ∈ m.rings := fun {o} mem timer =>
          (List.mem_append.mp mem).elim id fun mem => by rw [paces.2 o mem] at timer; cases timer
        have rings : m.rings = ringing node now timer ready := by rw [made]; rfl
        have armed : m.armed = (timer.map fun e => (g.flow.val, (⟨.tcp e.attempt.val, e.deadline_ns.val⟩ : ArmedTimer))).toList := by rw [made]; rfl
        refine (?_ : (m.rings.filter alarming).map (armedBy flow) = m.armed ∧ ∀ o ∈ m.rings, o.kind = .RetransmissionTimeout →
          o.target = node ∧ now.val < o.time_ns.val ∧ ∃ q ∈ m.burst, q.id = o.payload).imp
          (fun h => by rw [Begun.ops, List.filter_append, paces.1, List.append_nil]; exact h) (fun h o mem timer => h o (less mem timer) timer)
        rw [rings, armed]
        cases timer with
        | none => cases ready <;> simp [ringing, alarming]
        | some e =>
          obtain ⟨later, q, inside, eq⟩ := due e rfl
          have mine := (numbered q inside).2.2.2.1
          have named := flows q (by rw [List.flatMap_cons]; exact List.mem_append_left _ inside)
          rw [eq, mine] at named
          refine ⟨by cases ready <;> simp [ringing, armedBy, named, alarming, List.filter_cons], fun o mem timer => ?_⟩
          have : o = ⟨node, .RetransmissionTimeout, e.attempt, e.deadline_ns⟩ := by
            cases ready <;> simp [ringing] at mem
            · exact mem
            · rcases mem with rfl | rfl
              · rfl
              · cases timer
          subst this
          exact ⟨rfl, later, q, inside, eq⟩
    refine ⟨by rw [List.flatMap_cons, List.filter_append, List.map_append, here.1, same', List.flatMap_cons], fun o mem timer => ?_⟩
    rw [List.flatMap_cons] at mem ⊢
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨target, later, q, inside, eq⟩ := here.2 o mem timer
      exact ⟨target, later, q, List.mem_append_left _ inside, eq⟩
    · obtain ⟨target, later, q, inside, eq⟩ := each o mem timer
      exact ⟨target, later, q, List.mem_append_right _ inside, eq⟩

/-! ## The shipped loop -/

theorem Holds'.trans {x y z : Rust} {a : Raw} {l m : List image.PacketDescriptor} (one : Holds' x y a l)
    (two : Holds' y z a m) : Holds' x z a (l ++ m) := by
  have apart : ∀ p ∈ m, ∀ q ∈ l, q.id.val ≠ p.id.val := fun p mem q mem' eq => by
    have := (two.fresh p mem).1
    rw [← eq, (one.fresh q mem').2] at this
    cases this
  refine ⟨two.store, fun p mem => ?_, fun id other => ?_, ?_, two.lengths.trans one.lengths⟩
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
  rw [List.map_append, wires, wires', count, emits_append]

/-- A trace changes no table of the host. -/
theorem Traced.rewritten {x y : Rust} (T : Traced x y) {slot : Nat} {s i} (host : (states x.hosts)[slot]? = some s)
    (index : (indices x.hosts)[slot]? = some i) : Rewritten x y slot s i ∧ Restocked x y := by
  obtain ⟨hs, trace, rfl, hosts, lay⟩ := T
  have R := Rewritten.refl host index
  exact ⟨⟨hosts.trans R.hosts, (congrArg Prod.fst lay).trans R.slots, congrArg Prod.snd lay, ⟨rfl, rfl⟩, .silent rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩

theorem Rewritten.here {x y : Rust} {slot : Nat} {s s' : image.HostState} {i i' : stage_index.HostStageSlot}
    {lot joins} (R : Rewritten x y slot s' i' lot joins) (host : (states x.hosts)[slot]? = some s) (index : (indices x.hosts)[slot]? = some i) :
    (states y.hosts)[slot]? = some s' ∧ (indices y.hosts)[slot]? = some i' := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp host
  obtain ⟨inside', _⟩ := List.getElem?_eq_some_iff.mp index
  exact ⟨by rw [R.hosts, List.getElem?_set_self inside], by rw [R.slots, List.getElem?_set_self inside']⟩

theorem Rewritten.image {x y : Rust} {slot : Nat} {s i lot joins} (R : Rewritten x y slot s i lot joins) : y.image = x.image := R.others.2.1

/-- New packets that do not wait yet leave the sending side of the host. -/
theorem Holds'.port {x y : Rust} {a : Raw} {made : List image.PacketDescriptor} (H : Holds' x y a made)
    (segments : y.tcp_sent_segments = x.tcp_sent_segments) {keep : event.FlowId → Bool} {s : image.HostState}
    (apart : ∀ o ∈ s.queue.contents, ∀ p ∈ made, p.id.val ≠ o.val) : TcpBurst.portOf keep y s = TcpBurst.portOf keep x s := by
  unfold TcpBurst.portOf
  rw [segments]
  have : (s.queue.contents.map (·.val)).map (seesIn (packets y)) = (s.queue.contents.map (·.val)).map (seesIn (packets x)) := by
    refine List.map_congr_left fun o mem => ?_
    obtain ⟨p, waits, rfl⟩ := List.mem_map.mp mem
    unfold seesIn
    rw [H.kept _ (apart p waits)]
  rw [this]

/-- **What the starts need of the state.** The segments of the TCP flows are in order, the ids of the packets that
    wait are below the counter of the host, and its senders have the counters of the run. -/
structure Supplied (x : Rust) (node : event.NodeId) (s : image.HostState) (i : stage_index.HostStageSlot)
    (causes : scalar.PendingCauses) : Prop where
  whole : x.local_node = none
  store : StoreProof.StoreInv StoreProof.payloadOf x.packets
  low : node.val < x.image.nodes.val.length
  sorted : TcpLedger.Ordered x.tcp_sent_segments.entries
  older : ∀ o ∈ s.queue.contents, o.val % x.image.nodes.val.length = node.val →
    o.val / x.image.nodes.val.length < s.next_payload_seq.val
  counted : ∀ g ∈ s.generators.val, Counted s.roce_selective g
  unreleased : Unreleased (scores s.tcp_receivers) s.generators.val s.stages.val
  /-- Each sender agrees with its scoreboard. -/
  agrees : Boarded s.generators.val (scores s.tcp_receivers)
  sound : Sound (boardOf x s i causes)

/-- **What `stage::activate` did**, from any state and after any events: the releases, their new
    packets in the store, their events after those of `work`, and the segments of first windows in the
    queue `q` and in the table. With spraying each segment gets its path. -/
def Released (SPRAY : Bool) (x y : Rust) (work work' : scalar.stage.Work) (s : image.HostState) (i : stage_index.HostStageSlot) : Prop :=
  ∃ c ms q last, Openings x.image work.node.id work.parent.key.time_ns (boardOf x s i work.causes) ms c ∧
    work' = { work with causes := c.causes, children := work'.children } ∧
    Rewritten x y work.node.state_slot.val (c.host s q last) { i with index := c.index } (drawing SPRAY (ms.flatMap Begun.burst))
      (ms.flatMap Begun.burst) ∧
    c.port = TcpBurst.portOf (TcpTimeout.sends s) y (c.host s q last) ∧
    Holds' x y work.parent (ms.flatMap Begun.made) ∧
    Writes work.parent s.next_origin_seq last work.children work'.children (ms.flatMap Begun.ops) ∧
    TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments (ms.flatMap Begun.burst)

/-- **One round of the loop** is one release. -/
theorem round {SPRAY : Bool} {x x1 x2 x3 x4 : Rust} {work work1 work2 work3 work4 : scalar.stage.Work}
    {cause : scalar.PendingCollectiveProgress} {plan : scalar.stage.Publication} {ordinal : U64} {lit : Bool} {s : image.HostState}
    {i : stage_index.HostStageSlot} (supplied : Supplied x work.node.id s i work.causes) (owner : work.node.id = work.parent.target)
    (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (index : (indices x.hosts)[work.node.state_slot.val]? = some i)
    (ready : scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready x work = ok (.Ok (some cause), x1, work1))
    (prepare : scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x1 work1 cause.flow = ok (.Ok plan, x2, work2))
    (record : scalar.TransitionState.Insts.Days_executorScalarStageBatch.record x2 work2 cause ordinal lit = ok (.Ok (), x3, work3))
    (publish : scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish SPRAY x3 work3 plan = ok (.Ok (), x4, work4)) :
    ∃ c m q last, Opens x.image work.node.id work.parent.key.time_ns (boardOf x s i work.causes) c m ∧
      work4 = { work with causes := c.causes, children := work4.children } ∧
      Rewritten x x4 work.node.state_slot.val (c.host s q last) { i with index := c.index } (drawing SPRAY m.burst) m.burst ∧
      c.port = TcpBurst.portOf (TcpTimeout.sends s) x4 (c.host s q last) ∧
      Holds' x x4 work.parent m.made ∧
      Writes work.parent s.next_origin_seq last work.children work4.children m.ops ∧
      TcpBurst.Notes s.generators.val x.tcp_sent_segments x4.tcp_sent_segments m.burst := by
  have whole := supplied.whole
  have sound := supplied.sound
  obtain ⟨s0, i0, position, stage, waiting, index1, causes1, host0, slot0, first', at', wait, refresh, take, rfl, same1, R1⟩ :=
    ready_took whole ready
  obtain rfl : s0 = s := Option.some.inj (host0.symm.trans host)
  obtain rfl : i0 = i := Option.some.inj (slot0.symm.trans index)
  obtain ⟨host1, slot1⟩ := R1.here host index
  have whole1 := R1.whole whole
  -- The sender that starts is the one of the ready stage.
  have here : ∀ {place : Usize} {g : image.FlowGeneratorState},
      stage_index.HostStageIndex.first_generator index1 cause.flow = ok (some place, index1) →
      s0.generators.val[place.val]? = some g → g.flow = cause.flow ∧ place.val = position.val := by
    intro place g found there
    have table := first_position_of found
    rw [refresh_table refresh] at table
    have flow : g.flow = cause.flow := sound.finds rfl table there
    exact ⟨flow, sound.sole there wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))⟩
  have T : work3 = work2 ∧ (x2.local_node = none → Traced x2 x3) := by
    unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.record at record
    obtain ⟨⟨r5, x5⟩, push, record⟩ := bound record
    cases same record
    exact ⟨rfl, fun whole2 => pushed whole2 push⟩
  obtain ⟨rfl, T⟩ := T
  have older1 : ∀ o ∈ s0.queue.contents, ∀ number : U64, s0.next_payload_seq.val ≤ number.val →
      ∀ id : event.PayloadId, id.val = idOf x.image.nodes.val.length work.node.id.val number.val → id.val ≠ o.val := by
    intro o waits number above id eq same'
    have below := supplied.older o waits (by rw [← same', eq]; exact idOf_mod supplied.low)
    rw [← same', eq, idOf_div supplied.low] at below
    omega
  by_cases tcp : ∃ (place : Usize) (g : image.FlowGeneratorState) (t : image.TcpGenerator),
      stage_index.HostStageIndex.first_generator index1 cause.flow = ok (some place, index1) ∧
      s0.generators.val[place.val]? = some g ∧ g.kind = .Tcp t
  · obtain ⟨place, g, t, found, there, kind⟩ := tcp
    obtain ⟨flow, _⟩ := here found there
    have sole : ∀ g1 ∈ s0.generators.val, g1.flow = cause.flow → g1 = g := by
      intro g1 mem own
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      have at1 : s0.generators.val[j]? = some s0.generators.val[j] := List.getElem?_eq_getElem inside
      obtain rfl := sound.sole at1 there (own.trans flow.symm)
      exact Option.some.inj (at1.symm.trans there)
    have on : TcpTimeout.sends s0 cause.flow = true :=
      List.any_eq_true.mpr ⟨g, List.mem_of_getElem? there, by simp [flow]⟩
    have net1 : x1.image = x.image := R1.image
    have port0 : TcpBurst.portOf (TcpTimeout.sends s0) x1 { s0 with stages := s0.stages.set position (some (started stage)) } =
        TcpBurst.portOf (TcpTimeout.sends s0) x s0 := same1.port rfl rfl rfl rfl rfl
    obtain ⟨rfl, work5, m, port, q, cursor, timer, rings, tick, made, B, ends, R2, H, W, N⟩ :=
      burst_took (work := { work with causes := causes1 }) (keep := TcpTimeout.sends s0) whole1 (by rw [same1.1]; exact supplied.store)
        owner (by rw [net1]; exact supplied.low) host1 slot1 found there kind flow (supplied.counted g (List.mem_of_getElem? there))
        (BbrCall.lone_boarded supplied.agrees (List.mem_of_getElem? there)) on
        (by rw [same1.2]; exact supplied.sorted) sole (by rw [net1]; exact supplied.older) prepare T publish
    rw [port0, net1] at B
    refine ⟨⟨s0.generators.set place m.sender, s0.stages.set position (some (started stage)), m.next, index1, causes1, port, s0.roce_selective⟩, m, q, cursor,
      ⟨position, place, stage, waiting, g, cause, first', at', wait, refresh, take, found, there, rfl, .window kind B made, rfl, rfl,
        .plain _ _ _ (fun _ h => by rw [kind] at h; cases h)⟩,
      work5, R1.trans R2, ends, ?_, ?_, by rw [← same1.2]; exact N⟩
    · have eq : packets x1 = packets x := by rw [packets, packets, same1.1]
      rw [Begun.made, show m.packet = none by rw [made]; cases tick <;> rfl]
      exact ⟨H.store, fun p mem => by rw [← eq]; exact H.fresh p mem, fun id other => by rw [← eq]; exact H.kept id other, H.distinct, by rw [← same1.1]; exact H.lengths⟩
    · exact W
  · obtain ⟨s2, i2, place, g, m, pairs, host2, slot2, found, sender, start, is, rfl, same2, table, R2⟩ :=
      prepare_took (work := { work with causes := causes1 }) whole1 (by
        intro s2 i2 place g t h2 j2 found there is
        obtain rfl := Option.some.inj (h2.symm.trans host1)
        obtain rfl := Option.some.inj (j2.symm.trans slot1)
        exact tcp ⟨place, g, t, found, there, is⟩) prepare
    obtain rfl := Option.some.inj (host2.symm.trans host1)
    obtain rfl := Option.some.inj (slot2.symm.trans slot1)
    obtain ⟨host2', slot2'⟩ := R2.here host1 slot1
    have whole2 := R2.whole whole1
    obtain ⟨R3, same3⟩ := (T whole2).rewritten host2' slot2'
    obtain ⟨host3, slot3⟩ := R3.here host2' slot2'
    have whole3 := R3.whole whole2
    have S := (same1.trans same2).trans same3
    obtain ⟨last1, out1, rfl, R4, H1, W1, ledger⟩ :=
      publish_took (work := { work with causes := causes1 }) whole3 (by rw [S.1]; exact supplied.store) owner is host3 slot3 publish
    have R := ((R1.trans R2).trans R3).trans R4
    obtain ⟨bare1, bare2, bare3⟩ := opened_bare start
    have net1 : x1.image = x.image := R1.image
    rw [net1] at start
    have H0 : Holds' x x4 work.parent m.packet.toList := by
      have eq : packets x3 = packets x := by rw [packets, packets, S.1]
      exact ⟨H1.store, fun p mem => by rw [← eq]; exact H1.fresh p mem, fun id other => by rw [← eq]; exact H1.kept id other, H1.distinct, by rw [← S.1]; exact H1.lengths⟩
    have apart : ∀ o ∈ s0.queue.contents, ∀ p ∈ m.packet.toList, p.id.val ≠ o.val := by
      intro o waits p mem
      obtain ⟨_, _, _, B⟩ := opened_kept (T := []) (sel := none) start
      cases B with
      | nothing child _ => simp [Begun.packet, child] at mem
      | pace child _ _ => simp [Begun.packet, child] at mem
      | @window _ _ _ tick _ made => rw [show m.packet = none by rw [made]; cases tick <;> rfl] at mem; cases mem
      | packet child nodes id _ _ _ _ =>
        obtain rfl : p = _ := by simpa [Begun.packet, child] using mem
        refine older1 o waits s0.next_payload_seq (Nat.le_refl _) _ ?_
        have := DispatchProof.made id
        rwa [nodes_total nodes] at this
    refine ⟨⟨s0.generators.set place m.sender, s0.stages.set position (some (started stage)), m.next, index1, causes1,
      TcpBurst.portOf (TcpTimeout.sends s0) x s0, pairs⟩, m, s0.queue, last1,
      ⟨position, place, stage, waiting, g, cause, first', at', wait, refresh, take, found, sender, rfl, .plain start rfl, rfl, rfl, table⟩,
      rfl, by rw [bare1, drawing_nil, Board.host_same rfl]; exact R, ?_, by rw [Begun.made, bare1, List.append_nil]; exact H0, by rw [Begun.ops, bare2, List.nil_append]; exact W1,
      by rw [ledger, S.2]; exact .refl _ _ _⟩
    rw [Board.host_same rfl]
    exact (H0.port (ledger.trans S.2) apart).symm


/-- The host sends the same flows after a release. -/
theorem sends_same {s s' : image.HostState} (fixed : s'.generators.val.map fixedOf = s.generators.val.map fixedOf) :
    TcpTimeout.sends s' = TcpTimeout.sends s := by
  have flows := congrArg (List.map Prod.fst) fixed
  rw [List.map_map, List.map_map] at flows
  funext id
  have := congrArg (fun l => l.any fun f => decide (f = id)) flows
  rw [List.any_map, List.any_map] at this
  exact this

/-- After one release the state still has what the next one needs. -/
theorem Supplied.next {x y : Rust} {node : event.NodeId} {a : Raw} {s : image.HostState} {i : stage_index.HostStageSlot}
    {causes : scalar.PendingCauses} (supplied : Supplied x node s i causes) {c : Board} {m : Begun} {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {cursor now : U64} {slot : Nat}
    (one : Opens x.image node now (boardOf x s i causes) c m)
    {lot joins} (R : Rewritten x y slot (c.host s q cursor) { i with index := c.index } lot joins)
    (port : c.port = TcpBurst.portOf (TcpTimeout.sends s) y (c.host s q cursor)) (H : Holds' x y a m.made)
    (N : TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments m.burst) :
    Supplied y node (c.host s q cursor) { i with index := c.index } c.causes := by
  obtain ⟨K, sound1, _⟩ := one.kept supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees
  have net := R.image
  have same' : scores (c.host s q cursor).tcp_receivers = c.port.boards := (congrArg (·.boards) port).symm
  refine ⟨R.whole supplied.whole, H.store, by rw [net]; exact supplied.low, N.order supplied.sorted, ?_,
    fun g mem => (K.counted supplied.counted g mem).of_record (one.recovery.record _),
    same' ▸ K.unreleased supplied.unreleased, same' ▸ one.agreed supplied.sound supplied.counted supplied.unreleased supplied.agrees, ⟨sound1.keyed, sound1.finds, sound1.sole⟩⟩
  intro o waits home
  rw [net] at home ⊢
  have there : o.val ∈ c.port.queue.1 := by rw [port]; exact List.mem_map_of_mem waits
  obtain ⟨_, _, _, _, g, _, _, _, _, refresh0, _, first0, there0, _, start, _, next, _⟩ := one
  change o.val / _ < c.next.val
  rw [next]
  cases start with
  | plain run stays =>
    rw [stays] at there
    obtain ⟨o', was, eq⟩ := List.mem_map.mp there
    have below := supplied.older o' was (by rw [eq]; exact home)
    rw [eq] at below
    obtain ⟨_, _, _, B⟩ := opened_kept (T := []) (sel := none) run
    have grows : s.next_payload_seq.val ≤ m.next.val := by
      cases B with
      | nothing _ next => rw [next]; exact Nat.le_refl _
      | packet _ _ _ next _ _ _ => exact next ▸ Nat.le_succ _
      | pace _ _ next => rw [next]; exact Nat.le_refl _
      | window _ _ next => exact next ▸ Nat.le_add_right _ _
    omega
  | window kind B _ =>
    have flow0 := supplied.sound.finds rfl (by have := first_position_of first0; rwa [refresh_table refresh0] at this) there0
    obtain ⟨used, each⟩ := B.minted flow0 (supplied.counted g (List.mem_of_getElem? there0))
      (BbrCall.lone_boarded supplied.agrees (List.mem_of_getElem? there0)) kind supplied.low
    have used : m.next.val = s.next_payload_seq.val + m.burst.length := used
    rcases List.mem_append.mp ((B.joins (by simp [boardOf, TcpBurst.portOf])).mem_iff.mp there) with was | isNew
    · obtain ⟨o', was, eq⟩ := List.mem_map.mp was
      have below := supplied.older o' was (by rw [eq]; exact home)
      rw [eq] at below
      omega
    · obtain ⟨p, new, eq⟩ := List.mem_map.mp isNew
      have := (each p new).2.2.1
      rwa [eq] at this

/-- **The shipped `stage::activate`** makes exactly the releases of `Openings`, with and without spraying. -/
theorem launched {SPRAY : Bool} {x y : Rust} {work work' : scalar.stage.Work} {first ordinal : U64} {s : image.HostState}
    {i : stage_index.HostStageSlot} (supplied : Supplied x work.node.id s i work.causes) (owner : work.node.id = work.parent.target)
    (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (index : (indices x.hosts)[work.node.state_slot.val]? = some i)
    (run : scalar.stage.activate_loop SPRAY scalar.TransitionState.Insts.Days_executorScalarStageBatch x work first =
      ok (.Ok ordinal, y, work')) : Released SPRAY x y work work' s i := by
  suffices all : ∀ x work first, Holds (scalar.stage.activate_loop SPRAY
      scalar.TransitionState.Insts.Days_executorScalarStageBatch x work first) fun res => ∀ n, res.1 = .Ok n →
      ∀ s i, Supplied x work.node.id s i work.causes → work.node.id = work.parent.target →
        (states x.hosts)[work.node.state_slot.val]? = some s → (indices x.hosts)[work.node.state_slot.val]? = some i →
        Released SPRAY x res.2.1 work res.2.2 s i from
    all x work first _ run _ rfl s i supplied owner host index
  refine scalar.stage.activate_loop.fixpoint_induct SPRAY scalar.TransitionState.Insts.Days_executorScalarStageBatch
    (fun loop => ∀ (x : Rust) (work : scalar.stage.Work) (first : U64), Holds (loop x work first) fun res => ∀ n, res.1 = .Ok n →
      ∀ s i, Supplied x work.node.id s i work.causes → work.node.id = work.parent.target →
        (states x.hosts)[work.node.state_slot.val]? = some s → (indices x.hosts)[work.node.state_slot.val]? = some i →
        Released SPRAY x res.2.1 work res.2.2 s i) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  intro loop step x work first res run n good s i supplied owner host index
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
    obtain ⟨none', traced, rfl⟩ := ready_none supplied.whole host index ready
    obtain ⟨R, same'⟩ := traced.rewritten host index
    exact ⟨_, [], s.queue, s.next_origin_seq, .done none', rfl, by rw [List.flatMap_nil, drawing_nil, Board.host_same rfl]; exact R, by rw [Board.host_same rfl]; exact (same'.port rfl rfl rfl rfl rfl).symm,
      ⟨by rw [same'.1]; exact supplied.store, by simp, fun _ _ => by rw [packets, same'.1], by simp, by rw [same'.1]⟩,
      ⟨[], .nil _ _, by simp [emits], rfl⟩, by rw [same'.2]; exact .refl _ _ _⟩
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
  obtain ⟨b1, m, q1, last1, one, work5, R, port, H1, W1, N1⟩ := round supplied owner host index ready prepare record publish
  obtain ⟨K, _⟩ := one.kept supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees
  obtain ⟨host4, slot4⟩ := R.here host index
  have supplied' := supplied.next one R port H1 N1
  -- The board of the next round is the one that this round left.
  have board : boardOf x4 (b1.host s q1 last1) { i with index := b1.index } b1.causes = b1 := by
    have sends : TcpTimeout.sends (b1.host s q1 last1) = TcpTimeout.sends s := sends_same K.fixed
    unfold boardOf
    rw [sends, ← port]
    rfl
  obtain ⟨c, ms, q, last, rest, work6, R5, port5, H2, W2, N2⟩ := step x4 work4 next res run5 n good (b1.host s q1 last1) { i with index := b1.index }
    (by rw [work5]; exact supplied') (by rw [work5]; exact owner) (by rw [work5]; exact host4) (by rw [work5]; exact slot4)
  rw [work5] at rest work6 R5 H2 W2
  dsimp only at rest work6 R5 H2 W2
  rw [board] at rest
  have again := Board.host_host (congrArg TcpBurst.Port.boards port5)
  rw [again] at R5 port5
  refine ⟨c, m :: ms, q, last, .more one (by rw [← R.image]; exact rest), work6,
    by rw [List.flatMap_cons, drawing_append]; exact R.trans R5, ?_, ?_, ?_, by rw [List.flatMap_cons]; exact N1.trans (.fixed K.fixed N2)⟩
  · have sends : TcpTimeout.sends (b1.host s q1 last1) = TcpTimeout.sends s := sends_same K.fixed
    rw [← sends]; exact port5
  · rw [List.flatMap_cons]; exact H1.trans H2
  · rw [List.flatMap_cons]; exact W1.trans W2

end DispatchProof.HostArm
