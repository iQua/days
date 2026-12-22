import Proof.Pfc.HostRoleCapture
import Proof.Pfc.HostRoleTick
import Proof.Pfc.Settlement
import Proof.Pfc.HostRoleCompletion

/-! The incast sender parks at a tick and restarts on an ACK while
the pause remains active. The bidirectional host releases an occupied
port and selects a feedback packet ahead of a data packet. -/

namespace PfcControl.HostRole.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace RustTime.roce
open LeanGuard.Days LeanGuard.Days.Semantics Reception

def unpaused : Pfc.PauseMask := ∅
def paused : Pfc.PauseMask := unpaused.insert 3 [7]
def stages : Slice (Option CollectiveStage) := Slice.from [] (Nat.zero_le _)
def classes (id : FlowId) : Option U8 := if id = source.id then some source.priority else none
def single (g : FlowGeneratorState) : Host.Generators := ⟨Slice.from [g] (by scalar_tac)⟩

private theorem choices (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

private theorem ctrl : Counts OrderedSet.ops asserted paused := by
  apply Holds.counts _ OrderedSet.model
  intro c valid
  rcases choices c valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨_, rfl, ?_⟩ <;> simp [paused, unpaused, Std.HashMap.getD_insert, OrderedSet.ids,
      BoundedSet.empty, OrderedSet.ofList]

private theorem openPort : Counts OrderedSet.ops clearPort unpaused := by
  apply Holds.counts _ OrderedSet.model
  intro c valid
  rcases choices c valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨_, rfl, ?_⟩ <;> simp [unpaused, OrderedSet.ids, BoundedSet.empty]

private theorem closed : Pfc.eligible paused 3 = false := by
  simp [Pfc.eligible, paused]

private theorem laws : SetLaws PositionSet.ops PositionSet.entries :=
  ⟨PositionSet.sorted, PositionSet.insert_mem, PositionSet.remove_mem⟩

private theorem cell (s : PositionSet) (c j : Nat) :
    Contains PositionSet.entries (atThree BoundedSet.empty s) c j ↔
      c = 3 ∧ j ∈ PositionSet.entries s := by
  by_cases h : c < 8
  · rcases choices c h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Contains, atThree, PositionSet.entries, BoundedSet.empty]
  · have past : (atThree BoundedSet.empty s).val.length ≤ c := by simpa using Nat.le_of_not_gt h
    simp [Contains, List.getElem?_eq_none past, show c ≠ 3 by omega]

private theorem selected (g : FlowGeneratorState) (r : RoceGenerator)
    (kind : g.kind = .Roce r) (flow : g.flow = source.id) (c j : Nat) :
    Host.Selected (single g).items stages classes paused c j ↔
      c = 3 ∧ j = 0 ∧ Host.member true r.window_parked paused 3
        (Grid.senderConfig r) (Grid.senderState g r) := by
  cases j with
  | zero =>
    have slot : (single g).items.val[(0#usize).val]? = some g := by simp [single]
    have cls : classes g.flow = some source.priority := by simp [classes, flow]
    have h := selected_at (stages := stages) (mask := paused) slot kind cls c
    change Host.Selected (single g).items stages classes paused c 0 ↔
      3 = c ∧ Host.member true r.window_parked paused c
        (Grid.senderConfig r) (Grid.senderState g r) at h
    rw [h]
    by_cases same : c = 3
    · subst c; simp
    · simp [same, Ne.symm same]
  | succ j => simp [Host.Selected, single]

private theorem initial :
    Inventory PositionSet.entries emptyIndex (single original) stages classes paused := by
  intro c j
  rw [selected original sender rfl rfl, emptyIndex, cell]
  have no : Host.member true sender.window_parked paused 3
      (Grid.senderConfig sender) (Grid.senderState original sender) = false := by
    rw [Host.member, closed]
    decide
  simp [no, PositionSet.entries, BoundedSet.empty]

private theorem blocked :
    Inventory PositionSet.entries holding (single parked) stages classes paused := by
  intro c j
  rw [selected parked pausedSender rfl rfl, holding, cell]
  have yes : Host.member true pausedSender.window_parked paused 3
      (Grid.senderConfig pausedSender) (Grid.senderState parked pausedSender) = true := by
    rw [Host.member, closed]
    decide
  simp [yes, PositionSet.entries]

private theorem final :
    Inventory PositionSet.entries emptyIndex (single installed) stages classes paused := by
  intro c j
  rw [selected installed restarted rfl rfl, emptyIndex, cell]
  have no : Host.member true restarted.window_parked paused 3
      (Grid.senderConfig restarted) (Grid.senderState installed restarted) = false := by
    rw [Host.member, closed]
    decide
  simp [no, PositionSet.entries, BoundedSet.empty]

private theorem start : Located (single original) classes 0#usize original sender source :=
  ⟨by simp [single], rfl, rfl, by simp [classes, original], by decide⟩

private theorem held : Located (single parked) classes 0#usize parked pausedSender source :=
  ⟨by simp [single], rfl, rfl, by simp [classes, parked, original], by decide⟩

/-- The arrival count and rearmed timer are the observable transport
writes before settlement. The previous sender still occupies the slot. -/
def staged := {parked with
  next_emission := {parked.next_emission with departure_time_ns := 329000#u64}
  feedback := {parked.feedback with arrivals := 20#u64}}

def signal : Signal := some (false, ack)

private theorem transported : Transport parked staged pausedSender restarted
    (expected feedback signal parked pausedSender restarted true) := by
  exact ⟨rfl, rfl, rfl, rfl, by decide, by simp [restarted, sender], rfl⟩

private theorem chosen : Descriptors PhysicalQueue.read PhysicalQueue.flows
    [reply, data] [reverse, forward] (PhysicalQueue.contents queue)
    [(reverse, reply), (forward, data)] := by
  refine ⟨by simp [PhysicalQueue.contents, queue], ?_, ?_, ?_⟩ <;>
    intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl
  all_goals first | rfl | decide

/-- The event's resulting physical index has exactly the positions in
the captured state, without assuming any particular tree layout. -/
def Observed (sets : Sets PositionSet) (g : FlowGeneratorState) (r : RoceGenerator)
    (s : StateRow) : Prop :=
  ∃ stored, s = stateRow asserted stored g r ∧ ∀ c i,
    Contains PositionSet.entries sets c i ↔ Contains PositionSet.entries stored c i

private theorem matches_capture {sets stored : Sets PositionSet}
    {g : FlowGeneratorState} {r : RoceGenerator}
    (actual : Inventory PositionSet.entries sets (single g) stages classes paused)
    (expected : Inventory PositionSet.entries stored (single g) stages classes paused) :
    Observed sets g r (stateRow asserted stored g r) :=
  ⟨stored, rfl, fun c i => (actual c i).trans (expected c i).symm⟩

private theorem install (g t : FlowGeneratorState) :
    (⟨(single g).items.set 0#usize t⟩ : Host.Generators) = single t := by
  have same : (single g).items.set 0#usize t = (single t).items := by
    rw [Slice.eq_iff, Slice.set_val_eq]
    simp [single]
  rw [same]

private theorem status {k : GeneratorStatus} (h : Grid.status k = .blocked) : k = .Blocked := by
  cases k <;> cases h
  rfl

private theorem notDue :
    Dcqcn.later tick.key.time_ns.val 1 ≤ DcqcnProof.due sender.controller := by decide

private theorem inactive :
    pfc.host.phase_one tick original.flow true (frozen sender) sender.controller =
      ok (none, controller) := by
  have bound : (core.num.U64.saturating_add tick.key.time_ns 1#u64).val ≤
      DcqcnProof.due sender.controller := by rw [DcqcnProof.sat_val]; exact notDue
  have skip := (DcqcnProof.skipped_iff sender.controller (frozen sender) _).mpr (Or.inr bound)
  simp only [pfc.host.phase_one, lift, bind_ok, skip, uncurry]
  rfl

/-- The caller's class lookup, already answered. -/
def dataClass : core.ops.function.FnOnce U8 Unit (core.result.Result U8 ExecutionError) where
  call_once p _ := ok (.Ok p)

def Gated (s : Sender) : Prop :=
  s.before = stateRow asserted emptyIndex original sender ∧
  ∃ before step row out,
    TickPrefix (single original) 0#usize original tick sender true before controller none ∧
    pfc.host.tick OrderedSet.ops PositionSet.ops dataClass 0#usize
      original pausedSender (some ⟨asserted, emptyIndex, none⟩) source.priority =
      ok (.Ok (some step), parked, some ⟨asserted, out, none⟩) ∧
    step.record tick parked pausedSender (some before) = ok row ∧
    row.bind traceRow = s.rows.head? ∧ Observed out parked pausedSender s.parked ∧
    Inventory PositionSet.entries out (single parked) stages classes paused

private theorem gated : Gated captured.sender := by
  obtain ⟨before, dc, advance, result, t, out, pre, run, _, phase, _, effect, inv⟩ :=
    tick_refines (data := dataClass) (key := source.priority) (parent := tick)
      laws ctrl initial start ⟨rfl, rfl, rfl⟩ (by simp [Host.activeAt, stages])
      rfl (by decide) rfl (fun _ due => False.elim ((Nat.not_lt_of_ge notDue) due)) true
  rw [inactive, ok.injEq, Prod.mk.injEq] at phase
  obtain ⟨rfl, rfl⟩ := phase
  have pausedClass : Pfc.eligible paused source.priority.val = false := closed
  simp only [TickEffect, gate, pausedClass, Bool.false_eq_true, ↓reduceIte] at effect
  obtain ⟨step, row, rfl, answer, update, record, _, _⟩ := effect
  have actual : t.next_emission.status = .Blocked :=
    status (congrArg (fun x : Roce.SenderResult => x.state.status) answer.symm)
  have outstanding : t.feedback.outstanding_bytes = 22000#u64 :=
    (UScalar.eq_equiv _ _).mpr update.outstanding
  have installed : t = parked := by rw [update.generator, actual, outstanding]; rfl
  subst t
  rw [install] at inv
  refine ⟨rfl, before, step, row, out, pre, run, record, ?_, matches_capture inv blocked, inv⟩
  obtain ⟨_, _, _, _, typed⟩ := update.trace
  have actual := record.symm.trans typed
  rw [ok.injEq] at actual
  rw [actual]
  rfl

/-- No timeout is present, and the ACK re-arms a tick at 329000 ns. -/
def metadata : Option U64 × Option U64 × Option U64 × Option RustTime.dcqcn.DcqcnTransitionRecord × U64 :=
  (none, none, some 329000#u64, none, 19000#u64)

def Acknowledged (s : Sender) : Prop :=
  s.parked = stateRow asserted holding parked pausedSender ∧
  ∃ before row out,
    pfc.host.snapshot true {parked with feedback := {parked.feedback with arrivals := 20#u64}}
      pausedSender = ok (some before) ∧
    pfc.host.respond PositionSet.ops feedback source signal 0#usize (single staged)
      (some holding) restarted (some before) (.Ok metadata) =
      ok (.Ok (metadata, row), single installed, fun t => t, some out) ∧
    row.bind traceRow = s.rows[1]? ∧ Observed out installed restarted s.after ∧
    Inventory PositionSet.entries out (single installed) stages classes paused

private theorem acknowledged : Acknowledged captured.sender := by
  have slot : (single staged).items.val[(0#usize).val]? = some staged := by simp [single]
  have same (j : Nat) (other : (0#usize).val ≠ j) :
      (single staged).items.val[j]? = (single parked).items.val[j]? := by
    cases j with
    | zero => exact False.elim (other rfl)
    | succ j => simp [single]
  obtain ⟨before, t, out, row, snapshot, _, run, result, _, inv⟩ :=
    respond_refines laws blocked held slot same transported (by decide)
      (by simp [restarted, sender]) true metadata
  have actual : t.next_emission.status = .Blocked := by
    apply status
    change (Grid.senderState t restarted).status = .blocked
    rw [result.settled]
    decide
  have outstanding : t.feedback.outstanding_bytes = 21000#u64 :=
    (UScalar.eq_equiv _ _).mpr result.outstanding
  have eq : t = installed := by rw [result.fields, actual, outstanding]; rfl
  subst t
  rw [install] at run inv
  refine ⟨rfl, before, row, out, snapshot, run, ?_, matches_capture inv final, inv⟩
  obtain ⟨_, _, _, _, typed⟩ := result.trace
  rw [typed]
  rfl

def packets : Packets := [(reverse, reply), (forward, data)]

private theorem eligible :
    Host.eligible unpaused (packets.map Switch.waiter) = some (Switch.waiter (reverse, reply)) := by
  simp [Host.eligible, packets, Pfc.eligible, unpaused]

def released : Port := ⟨unpaused, packets.map Switch.waiter, none, true, 79⟩
def occupied : Port := ⟨unpaused, packets.map Switch.waiter, some 101, false, 78⟩

private theorem completion :
    HostRole.complete occupied 6 (EventProof.wire complete false) true =
      ⟨released, 7, [EventProof.wire ready false], none⟩ := by
  simp only [HostRole.complete, occupied, eligible]
  rfl

private theorem selection :
    HostRole.ready released = ⟨⟨unpaused, [Switch.waiter (forward, data)], some 115, false, 79⟩,
      some 115, false⟩ := by
  simp only [HostRole.ready, released, eligible]
  simp [packets, Pfc.eligible, unpaused]
  rfl

def noChildren : EventProof.Children := alloc.vec.Vec.from [] (Nat.zero_le _)

def Issued (s : Service) : Prop :=
  s.after.departed = 7 ∧ ∃ token seq out,
    pfc.host.complete PhysicalQueue.ops OrderedSet.ops PhysicalQueue.read PhysicalQueue.kinds
      complete queue (some 101#u64) false 6#u64 (some (clearPort, none))
      [reply, data] [reverse, forward] = ok (.Ok token, none, true, 7#u64) ∧
    pfc.host.Completion.issue token complete (.Ok ()) 78#u64 noChildren = ok (.Ok (), seq, out) ∧
    seq.val = 79 ∧ out.val.map (fun e => EventProof.wire e false) = [EventProof.wire ready false]

private theorem issued : Issued captured.service := by
  obtain ⟨reserved, busy, n, run, serving, count, issue⟩ :=
    complete_refines (PhysicalQueue.model queue) chosen (Switch.classified chosen) openPort complete
      (some 101#u64) false 6#u64 78#u64 noChildren (.Ok ()) rfl
      (by simp [noChildren]; scalar_tac)
  have eq : HostRole.complete
      ⟨unpaused, [(reverse, reply), (forward, data)].map Switch.waiter,
        (some 101#u64).map UScalar.val, false, (78#u64).val⟩
      (6#u64).val (EventProof.wire complete false) (accepted (.Ok ())) =
      ⟨released, 7, [EventProof.wire ready false], none⟩ := completion
  rw [eq] at run serving count issue
  have idle : busy = none := Option.map_eq_none_iff.mp serving
  have counted : n = 7#u64 := (UScalar.eq_equiv _ _).mpr count
  subst busy n
  cases reserved with
  | Err e => simp [Delivered, verdict] at issue
  | Ok token =>
    obtain ⟨seq, out, rows, emit, last, push, emitted⟩ := issue
    refine ⟨rfl, token, seq, out, run, emit, last, ?_⟩
    rw [push]
    simpa [noChildren] using emitted

def Selected (s : Service) : Prop :=
  ∃ remaining, ∃ picked serving : Option PayloadId,
    pfc.host.ready PhysicalQueue.ops OrderedSet.ops PhysicalQueue.read PhysicalQueue.kinds
      ready.target 3#u64 queue none true (some clearPort) none [reply, data] [reverse, forward] =
      ok (.Ok (picked.map fun id => (3#u64, id)), remaining, serving, s.after.pending,
        none) ∧
    picked.map UScalar.val = s.after.busy ∧ serving.map UScalar.val = s.after.busy ∧
    remaining.val.map UScalar.val = s.after.queue

private theorem selectedPacket : Selected captured.service := by
  obtain ⟨remaining, picked, serving, run, winner, busy, kept⟩ :=
    ready_refines (PhysicalQueue.model queue) chosen (Switch.classified chosen) openPort ready.target 3#u64 none true 79
  have eq : HostRole.ready
      ⟨unpaused, [(reverse, reply), (forward, data)].map Switch.waiter,
        (none : Option PayloadId).map UScalar.val, true, 79⟩ =
      ⟨⟨unpaused, [Switch.waiter (forward, data)], some 115, false, 79⟩, some 115, false⟩ :=
    selection
  rw [eq] at run winner busy kept
  exact ⟨remaining, picked, serving, run, winner, busy, kept⟩

/-- The two successive calls on each host, instantiated on the observed
queues, descriptors, controller sets, timer and single-generator table.
The ordinary transmission's later child allocations belong to dispatch. -/
structure Realized (c : Capture) : Prop where
  input : c.sender.events = [eventRow tick, eventRow feedback] ∧ c.sender.flow = flowRow source ∧
    c.sender.timer = packetRow ⟨tick.payload, source.id, 0#u64, false, .RocePacingTimer⟩ ∧
    c.sender.feedback = packetRow ⟨feedback.payload, source.id, 64#u64, false, .RoceAck ack⟩
  tickStep : Gated c.sender
  ackStep : Acknowledged c.sender
  service : c.service.events = [eventRow complete, eventRow ready] ∧
    c.service.before = ⟨3, holders clearPort, some 101, false, 78, 6, queue.val.map UScalar.val⟩ ∧
    c.service.packets = [packetRow reply, packetRow data] ∧
    c.service.flows = [flowRow reverse, flowRow forward]
  issue : Issued c.service
  selection : Selected c.service

theorem applies : Realized captured :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, gated, acknowledged, ⟨rfl, rfl, rfl, rfl⟩, issued, selectedPacket⟩

end PfcControl.HostRole.Witness
