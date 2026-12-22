import Proof.Dispatch.PortBinding
import Proof.Dispatch.Replay
import Proof.Dispatch.Results

/-! # An inhabited production theorem

Drive the projected host from the real loader to the 118 ns cut,
including the concrete branch selector, mutable callback, repeated
insertions, and final failed time guard. Both pop modes are covered.
-/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof ServiceProof
open DispatchSpec FelProof FelProof.Live Lists FelProof.Witness
open private DispatchProof.Tcp.first_tick DispatchProof.Tcp.second_tick
  DispatchProof.Tcp.firstReply DispatchProof.Tcp.secondReply DispatchProof.Tcp.append_wake
  DispatchProof.Tcp.guard from Proof.Dispatch.Projection

private theorem lookup (hot : Bool) :
    scalar.node_descriptor (driver hot).nodes 0#u64 = ok (.Ok hostNode) := by
  have zero : UScalar.cast .Usize 0#u64 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simp
  have bound : (0#usize).val < (driver hot).nodes.length := by
    change 0 < 3
    decide
  obtain ⟨_, read, rfl⟩ := Protocols.success
    (Slice.index_usize_spec (driver hot).nodes 0#usize bound)
  have readHost : (driver hot).nodes.index_usize 0#usize = ok hostNode := read
  have lt : 0#usize < (driver hot).nodes.len := bound
  simp only [scalar.node_descriptor, scalar.indexed_lookup,
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
    zero, lt, ↓reduceIte, readHost]
  simp [scalar.node_descriptor.closure.Insts.CoreOpsFunctionFnTupleShared2NodeDescriptorBool.call,
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, hostNode]

private theorem targets (hot : Bool) :
    scalar.dispatch_target (driver hot).nodes parent = ok (.Ok (hostNode, .HostTxComplete)) ∧
    scalar.dispatch_target (driver hot).nodes ready = ok (.Ok (hostNode, .HostTxReady)) := by
  have left : parent.target = 0#u64 := rfl
  have right : ready.target = 0#u64 := rfl
  constructor <;> unfold scalar.dispatch_target
  · rw [left, lookup hot]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
      show model.resolve_transition hostNode.kind parent.kind = ok (some .HostTxComplete) from rfl]
  · rw [right, lookup hot]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
      show model.resolve_transition hostNode.kind ready.kind = ok (some .HostTxReady) from rfl]

def visit (a : Raw) (p : Port) (out : Children) : Visit L L Port where
  queue := queue a
  residual := residual
  shown := p
  parent := a
  children := out

private theorem space (a : Raw) (p : Port) (out : Children) (small : out.val.length ≤ 2) :
    StorageOK api (visit a p out) := by
  refine ⟨trivial, ?_⟩
  intro layout seen
  change layout = store.small api.marks
    {heap := [Sample.rawRemote 0], timers := [deadline]} at seen
  subst layout
  change 2 + out.val.length ≤ Usize.max
  exact Nat.le_trans (Nat.add_le_add_left small 2) (by scalar_tac)

def observations := [completionFrame.observation, serviceFrame.observation]

private theorem calls (hot : Bool) :
    ∃ last log, Calls api (driver hot) (queue parent) active [] (alloc.vec.Vec.new Raw)
      (alloc.vec.Vec.new scalar.SupersededTimer) log last serving ∧
      log.map (Visit.view api) = observations ∧ (∀ v ∈ log, StorageOK api v) := by
  obtain ⟨left, complete, leftRows⟩ := finish_call
  obtain ⟨right, start, rightRows⟩ := start_call
  obtain ⟨_, tick, _⟩ := DispatchProof.Tcp.first_tick
  obtain ⟨out, tick'⟩ := DispatchProof.Tcp.second_tick awake_rep
  obtain ⟨_, mid, last, removed, pushed, done⟩ := dispatch laws awake_rep tick'
  change mid = residual at removed
  subst mid
  have eq : commit network secondState (DispatchProof.Tcp.secondReply out) serviceFrame = finalState :=
    committed tick'.call
  rw [eq] at done
  obtain ⟨_, _, wrote⟩ := batch_result tick'.call.returned.batch
  change out.val = (send.pair 234#u64 1234#u64 7#u64).map Recorded.event at wrote
  change Drain api residual out.val last at pushed
  rw [wrote, ← rightRows] at pushed
  have add : Drain api residual left.val (queue ready) := by
    rw [leftRows]; exact DispatchProof.Tcp.append_wake
  refine ⟨last, [visit parent awake left, visit ready serving right], ?_, ?_, ?_⟩
  · obtain ⟨firstTarget, secondTarget⟩ := targets hot
    refine .step tick.check tick.pop firstTarget (complete _ _) rfl rfl (.nil _) add ?_
    exact .step tick'.check tick'.pop secondTarget (start _ _) rfl rfl (.nil _) pushed
      (.done (DispatchProof.Tcp.guard done rfl))
  · simp only [List.map_cons, List.map_nil, Visit.view, visit, leftRows, rightRows]
    rfl
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | second
    · exact space _ _ _ (by rw [leftRows]; decide)
    · obtain rfl := List.mem_singleton.mp second
      exact space _ _ _ (by rw [rightRows]; decide)

set_option maxHeartbeats 800000 in
theorem port_run (hot : Bool) :
    ∃ last log frames after,
      execute api (driver hot) (queue parent) active [] = ok (.Ok (), last, serving) ∧
      InitialMachine network firstState ∧
      Execution api (driver hot) network Fired view (queue parent) firstState
        active [] last serving log frames after ∧
      log.map (Visit.view api) = observations ∧
      after.pending = [nextTx 0, remote 0, nextArrival 0, old] ∧
      after.nextOriginSeq source.id = capture.after.cursor ∧
      (after.localState source).committedService = capture.after.busy.toList ∧
      (after.localState source).serviceQueue = capture.after.queue ∧
      ∀ f ∈ frames, ∀ packet, SelectionIntroduced f.input f.result.nextState packet →
        f.parent.kind = .txReady ∧ f.result.decisions.map ServiceDecision.packet = [packet] ∧
        ServiceDecisionChildrenMatch network f.result := by
  obtain ⟨last, log, runs, same, fits⟩ := calls hot
  have arena : view.arena active = network.stateArena := by funext k; cases k <;> rfl
  obtain ⟨other, frames, after, init, ex⟩ :=
    production (binding hot) static_image initial_roles fallback arena rfl
      (.inl ⟨rfl, rfl⟩) startup (runs.storage fits) runs.replay
  cases runs.unique ex.calls
  have atHost : (after.localState source) = Plain.port [] [96] false 1 :=
    Option.some.inj (ex.synced.arena source List.mem_cons_self).symm
  refine ⟨last, log, frames, after, runs.replay, init, ex, same, ?_,
    (congrFun ex.synced.cursor source.id).symm, by rw [atHost]; rfl,
    by rw [atHost]; rfl, Plain.decisions ex⟩
  rcases ex.synced.valid with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, result⟩
  · have : 8 = (5 : Nat) := congrArg (fun p => p.cursor.val) eq
    contradiction
  · have : 8 = (6 : Nat) := congrArg (fun p => p.cursor.val) eq
    contradiction
  · exact result

/-- The canonical export of just this port's work in the Full capture.
    The raw list uses the scheduled children and the two untouched inputs. -/
def saved : List Raw :=
  [(send.done 234#u64).event, Sample.rawRemote 0,
    (send.arrival 1234#u64 7#u64).event, deadline]

theorem port_cut (hot : Bool) :
    ∃ last after, execute api (driver hot) (queue parent) active [] = ok (.Ok (), last, serving) ∧
      Export api last saved ∧
      Completed network (graph Fired) (some 118) firstState after observations
        (saved.map (project api.marks)) ∧
      after.pending.map fields = [capture.after.pending[0]!, capture.after.pending[16]!,
        capture.after.pending[32]!, capture.after.pending[48]!] ∧
      after.nextOriginSeq source.id = capture.after.cursor ∧
      (after.localState source).committedService = capture.after.busy.toList ∧
      (after.localState source).serviceQueue = capture.after.queue := by
  obtain ⟨last, log, frames, after, ran, init, ex, same, pending, cursor, busy, fifo, _⟩ :=
    port_run hot
  have exactList : saved.map (project api.marks) = after.pending := pending.symm
  have exported : Export api last saved := by
    unfold Export
    rw [exactList]
    exact ⟨ex.pending.machine.1, fun e => (contains ex.pending.model e).symm⟩
  have done := ex.completed init exported
  rw [same] at done
  exact ⟨last, after, ran, exported, done, by rw [pending]; rfl, cursor, busy, fifo⟩

end DispatchProof.Tcp
