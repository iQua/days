import Proof.Dispatch.HostReply
import Proof.Dispatch.HostState

/-! # Shared steps of data that arrives at a host

Data of a transport borrows the parts of its host, notes the progress of the stages that wait
for its flow, claims the transmitter and queues an answer. Each lemma here says what one
successful call of such a step does. All read a host by `states` and `indices`, so they hold
for every form of the host store. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `y` is `x` with the host at `slot` changed to `h`. -/
def Rehomed (x y : Rust) (slot : Nat) (h : image.HostState) : Prop :=
  ∃ hs, y = { x with hosts := hs } ∧ indices hs = indices x.hosts ∧ states hs = (states x.hosts).set slot h

/-- Writing back an entry keeps all others, and an unchanged index keeps the indices. -/
theorem rehomed {x : Rust} {slot : Usize} {at' : Nat} {s : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (E : Entered x.hosts slot s i back) (same : slot.val = at') (h : image.HostState) :
    Rehomed x { x with hosts := back (some (h, i)) } at' h := by
  refine ⟨_, rfl, ?_, same ▸ E.stored h i⟩
  rw [E.indexed]
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
  exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)

/-- **The borrow of a host's port.** -/
theorem port_lent {x : Rust} {node : image.NodeDescriptor} {p : scalar.HostPort × U64}
    {back : core.result.Result (scalar.HostPort × U64) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.port_mut x node = ok (.Ok p, back)) :
    ∃ h, (states x.hosts)[node.state_slot.val]? = some h ∧
      p = (Arrival.portOf h x.packets, h.sourced_packets) ∧
      ∀ port sourced, Rehomed x (back (.Ok (port, sourced))) node.state_slot.val (Arrival.Ported h port sourced) := by
  unfold scalar.TransitionState.port_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some q =>
  obtain ⟨h, i⟩ := q
  cases same run
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  exact ⟨h, at' ▸ E.state, rfl, fun port sourced => rehomed E at' _⟩

/-- **The transmitter is claimed** if it is idle and has no pending `TxReady`. -/
theorem claimed {busy : Option event.PayloadId} {pending ready after : Bool}
    (run : scalar.source.claim busy pending = ok (ready, after)) :
    ready = (busy.isNone && !pending) ∧ after = (pending || busy.isNone) := by
  unfold scalar.source.claim core.option.Option.is_none at run
  cases busy <;> cases pending <;> (cases same run; exact ⟨rfl, rfl⟩)

/-- The loop over the stages that wait for a flow does nothing if the host has no stage record. -/
private theorem quiet_loop {give : Option (alloc.vec.Vec Usize × stage_index.ReleasableStages) → stage_index.HostStageIndex}
    {gens : Slice image.FlowGeneratorState} {stages : Slice (Option image.CollectiveStage)}
    {flow : event.FlowId} {progress : scalar.InboundProgress} {node : event.NodeId} {causes : scalar.PendingCauses}
    {successors : alloc.vec.Vec Usize} {releasable : stage_index.ReleasableStages}
    (none' : ∀ o ∈ stages.val, o = none) :
    ∀ (fuel : Nat) (i : Usize) {back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage)} {res},
      successors.val.length - i.val = fuel →
      scalar.record_inbound_progress_loop give back gens stages flow progress node causes successors releasable i = ok res →
      res = (.Ok (), give (some (successors, releasable)), causes, back stages) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i back res left run
    rw [scalar.record_inbound_progress_loop] at run
    have stop : ¬ i < alloc.vec.Vec.len successors := by
      have := alloc.vec.Vec.len_val successors; scalar_tac
    simp only [stop, ite_false] at run
    exact (same run).symm
  | succ fuel step =>
    intro i back res left run
    rw [scalar.record_inbound_progress_loop] at run
    have go : i < alloc.vec.Vec.len successors := by
      have := alloc.vec.Vec.len_val successors; scalar_tac
    simp only [go, ite_true] at run
    obtain ⟨position, _, run⟩ := bound run
    obtain ⟨g, _, run⟩ := bound run
    obtain ⟨o, look, run⟩ := bound run
    have nothing : o = none := by
      unfold stage_index.ProbedTable0OptionCollectiveStage.stage stage_index.stage_at at look
      dsimp only at look
      split at look
      · unfold Slice.index_usize at look
        split at look
        · simp at look
        · rename_i found
          cases same look
          exact none' o (List.mem_of_getElem? found)
      · exact (same look).symm
    subst nothing
    simp only [scalar.receive_stage, bind_ok, uncurry] at run
    obtain ⟨j, next, run⟩ := bound run
    have grown : j.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [next] at this
      exact this.2.1
    exact step j (by omega) run

/-- **`record_inbound_progress` at a host without stage records** changes nothing. -/
theorem no_stage {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)}
    {index index' : stage_index.HostStageIndex} {flow : event.FlowId} {progress : scalar.InboundProgress}
    {node : event.NodeId} {causes causes' : scalar.PendingCauses} {r}
    (none' : ∀ o ∈ stages.items.val, o = none)
    (run : scalar.record_inbound_progress gens stages index flow progress node causes =
      ok (r, gens', stages', index', causes')) :
    r = .Ok () ∧ gens' = gens ∧ stages' = stages ∧ index' = index ∧ causes' = causes := by
  unfold scalar.record_inbound_progress at run
  obtain ⟨⟨o, give⟩, look, run⟩ := bound run
  have back : give o = index := by
    unfold stage_index.HostStageIndex.inbound_successors_of at look
    cases views : index.stage_views with
    | none =>
      rw [views] at look
      obtain ⟨_, note, look⟩ := bound look
      cases same note; cases same look
      dsimp only; rw [← views]
    | some v =>
      rw [views] at look
      dsimp only at look
      obtain ⟨o', _, look⟩ := bound look
      cases o' with
      | none =>
        obtain ⟨_, note, look⟩ := bound look
        cases same note; cases same look
        dsimp only; rw [← views]
      | some successors =>
        obtain ⟨_, _, look⟩ := bound look
        obtain ⟨_, note, look⟩ := bound look
        cases same note; cases same look
        cases index; simp_all
  cases o with
  | none => cases same run; exact ⟨rfl, rfl, rfl, back, rfl⟩
  | some p =>
    obtain ⟨successors, releasable⟩ := p
    dsimp only at run
    obtain ⟨⟨r1, i1, c1, b1⟩, loop, run⟩ := bound run
    cases same run
    cases quiet_loop none' _ _ rfl loop
    exact ⟨rfl, rfl, rfl, back, rfl⟩

/-- **Without causes no stage starts**, with or without spraying. -/
theorem no_cause {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {causes : scalar.PendingCauses}
    {before out : Children} (none' : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok causes)
    (run : scalar.host.TransitionState.activate_causes SPRAY x node a causes before = ok (.Ok (), y, out)) :
    y = x ∧ out = before := by
  have empty : scalar.PendingCauses.is_empty causes = ok true := by
    unfold scalar.PendingCauses.Insts.CoreDefaultDefault.default at none'
    obtain ⟨v, first, none'⟩ := bound none'
    obtain ⟨_, _, none'⟩ := bound none'
    obtain ⟨_, _, none'⟩ := bound none'
    cases same none'
    cases same first
    rfl
  unfold scalar.host.TransitionState.activate_causes at run
  rw [empty, bind_ok] at run
  cases same run
  exact ⟨rfl, rfl⟩

end DispatchProof.HostArm
