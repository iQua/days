import Proof.Dispatch.Port

/-! # Bind every invocation of the port adapter through the cut -/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof ServiceProof
open DispatchSpec FelProof FelProof.Live Lists FelProof.Witness

open private DispatchProof.Tcp.first_tick DispatchProof.Tcp.second_tick
  DispatchProof.Tcp.firstReply DispatchProof.Tcp.secondReply DispatchProof.Tcp.append_wake
  from Proof.Dispatch.Projection
open private DispatchProof.Tcp.slots from Proof.Dispatch.Admission

theorem awake_rep : Represents api network (queue ready) secondState := by
  obtain ⟨out, tick, wrote⟩ := DispatchProof.Tcp.first_tick
  have drain : Drain api residual (DispatchProof.Tcp.firstReply out).output.val (queue ready) := by
    change Drain api residual out.val _
    rw [wrote]
    exact DispatchProof.Tcp.append_wake
  have rep := (iteration laws startup_rep.2 tick (show Retire api residual
    (DispatchProof.Tcp.firstReply out).request residual from rfl) drain).2
  have one : commit network firstState (DispatchProof.Tcp.firstReply out) completionFrame = secondState :=
    committed tick.call
  rwa [one] at rep

private theorem chosen {n : Descriptor} {a : Raw} {h k : model.TransitionHandler}
    (mem : descriptor n ∈ network.nodes) (target : (descriptor n).id = a.target.val)
    (atHost : a.target.val = 0) (branch : handler h = ((descriptor n).kind, kind a.kind))
    (resolve : model.resolve_transition .Host a.kind = ok (some k)) :
    descriptor n = source ∧ h = k := by
  have this : descriptor n = source := by
    change descriptor n ∈ [source, peer, physical] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    have zero := target.trans atHost
    rcases mem with left | right | endpoint
    · exact left
    · rw [right] at zero; contradiction
    · rw [endpoint] at zero; contradiction
  rw [this] at branch
  exact ⟨this, Option.some.inj (ok_injective
    (((handler_iff .Host a.kind h).mpr branch).symm.trans resolve))⟩

private theorem early {a : Raw} {e : Event}
    (member : project api.marks a ∈ [e, remote 0, old])
    (bound : belowBound (fun _ => 118) (project api.marks a)) : wire a false = e := by
  rcases List.mem_cons.mp member with head | rest
  · exact head
  rcases List.mem_cons.mp rest with later | timer
  · rw [later] at bound; exact absurd bound (by decide)
  · rw [List.mem_singleton.mp timer] at bound; exact absurd bound (by decide)

private theorem stopped {a : Raw} (member : project api.marks a ∈ finalState.pending)
    (bound : belowBound (fun _ => 118) (project api.marks a)) : False := by
  have late : ∀ e ∈ finalState.pending, ¬ belowBound (fun _ => 118) e := by decide
  exact late _ member bound

set_option maxHeartbeats 1000000 in
theorem implements (hot : Bool) :
    Implements network Fired api.marks view (driver hot) := by
  intro x shown next before n h a oldBatch children previous timers slot
    sync wf live declared target branch read input invoke take
  obtain ⟨member, ⟨_, bound⟩, _⟩ := live
  change belowBound (fun _ => 118) (project api.marks a) at bound
  change portOps.dispatch_into x n h a oldBatch = _ at invoke
  change ok (shown, alloc.vec.Vec.new scalar.SupersededTimer) = _ at take
  cases ok_injective take
  obtain ⟨_, call, index⟩ := scalar_slot n
  cases ok_injective (call.symm.trans read)
  rw [index] at input
  rcases sync.valid with ⟨rfl, queue⟩ | ⟨rfl, queue⟩ | ⟨rfl, queue⟩
  · rw [queue] at member
    have eq : a = parent := wire_injective (early (e := tx 0) member bound)
    subst a
    obtain ⟨src, rfl⟩ := chosen (k := .HostTxComplete) declared target rfl branch rfl
    rw [src] at input ⊢
    have localEq : before.localState source = firstState.localState source :=
      Option.some.inj input.symm
    obtain ⟨out, call, rows⟩ := finish_call
    cases ok_injective ((call n oldBatch).symm.trans invoke)
    obtain ⟨_, tick, _⟩ := DispatchProof.Tcp.first_tick
    refine ⟨5#u64, [Host.wake parent 5#u64], none, completed, ?_, rfl, rows,
      tick.call.marks, rfl, ?_, ?_, ?_, fun _ => trivial, trivial⟩
    · rw [localEq]; exact tick.call.returned.called
    · funext k; cases k <;> rfl
    · funext i; by_cases h : i = source.id <;> simp [view, h, active, awake]
    · refine .inr (.inl ⟨rfl, ?_⟩)
      simp only [materializeScalarResult, queue]
      rfl
  · rw [queue] at member
    have eq : a = ready := wire_injective (early (e := wire ready false) member bound)
    subst a
    obtain ⟨src, rfl⟩ := chosen (k := .HostTxReady) declared target rfl branch rfl
    rw [src] at input ⊢
    have localEq : before.localState source = secondState.localState source :=
      Option.some.inj input.symm
    obtain ⟨out, call, rows⟩ := start_call
    cases ok_injective ((call n oldBatch).symm.trans invoke)
    obtain ⟨_, tick⟩ := DispatchProof.Tcp.second_tick awake_rep
    refine ⟨6#u64, send.pair 234#u64 1234#u64 7#u64, none, served, ?_, rfl, rows,
      tick.call.marks, rfl, ?_, ?_, ?_, fun _ => trivial, trivial⟩
    · rw [localEq]; exact tick.call.returned.called
    · funext k; cases k <;> rfl
    · funext i; by_cases h : i = source.id <;> simp [view, h, serving, awake, Service.pair]
    · refine .inr (.inr ⟨rfl, ?_⟩)
      simp only [materializeScalarResult, queue]
      rfl
  · rw [queue] at member
    exact (stopped member bound).elim

theorem binding (hot : Bool) : Binding api (driver hot) network Fired view where
  nodes := rfl
  stop := rfl
  slots := DispatchProof.Tcp.slots
  protocol := Plain.protocol laws.ids laws.oracle
  handlers := implements hot

end DispatchProof.Tcp
