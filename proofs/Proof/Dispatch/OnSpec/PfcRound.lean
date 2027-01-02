import Proof.Dispatch.OnSpec.PfcOffered

/-! # A successful ready call does not mask a round-robin error

The dispatch model exposes the optional winner. For an open class we
also need to distinguish a successful empty selection from a rejected
scheduler operation. Use the actual selection in the Rust call. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open scoped HostArm

def RoundAnswer (q : image.SwitchQueueState) (k : Kept) (line : List Seen) : Prop :=
  ∀ state, roundOf q.scheduler = some state → candidates k line ≠ [] →
    ∃ service, RoundSpec.choose state ((descriptors line).map RoundProof.packet) (candidates k line) =
      .ok (some service) ∧ service.selected ∈ candidates k line

variable {x y : Rust} {s : image.SwitchState} {q : image.SwitchQueueState}
    {port : scalar.switch.SwitchPort} {k : Kept} {served : Option scalar.switch.ServedPacket}
    {cursor : Nat} {trim : Bool} {a : Raw} {node : image.NodeDescriptor}

theorem round_answer (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q)
    (queues : k.queues = [erase q]) (net : k.net = x.image)
    (low : high q.pfc = []) (known : Telemetric false q.pfc)
    (names : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lines : Lines k cursor (seenOf x q.queue.contents))
    (serve : scalar.switch.TransitionState.serve false true trim x node a port = ok (.Ok served, y)) :
    RoundAnswer (erase q) k (seenOf x q.queue.contents) := by
  intro state round nonempty
  change roundOf q.scheduler = some state at round
  obtain ⟨kind, shares, counts, turn, eq, rfl⟩ : ∃ kind shares counts turn,
      q.scheduler = RoundProof.wrap _ kind shares counts turn ∧
      state = RoundProof.profile kind shares counts turn := by
    cases h : q.scheduler <;> rw [h] at round
    case DeficitRoundRobin => exact ⟨.drr, _, _, _, rfl, (Option.some.inj round).symm⟩
    case WeightedRoundRobin => exact ⟨.wrr, _, _, _, rfl, (Option.some.inj round).symm⟩
    all_goals cases round
  have fair : scalar.scheduler_serves_head q.scheduler = ok false := by rw [eq]; cases kind <;> rfl
  rcases serve_split read found (fun _ => low) serve with ⟨_, run⟩ | ⟨_, _, _, more, _⟩
  swap
  · rw [low] at more; cases more
  simp only [fair, bind_ok, Bool.false_eq_true, ite_false] at run
  unfold scalar.switch.TransitionState.serve_round_robin at run
  obtain ⟨⟨r, x1⟩, gather, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨eligible, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  obtain ⟨states, offered'⟩ := offered store read found queues net known names lines gather
  have view : eligible.packets.deref.val.map RoundProof.packet = candidates k (seenOf x q.queue.contents) := by
    rw [← offered']; unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  have live : eligible.packets.deref.val ≠ [] := fun empty => nonempty (by rw [← view, empty]; rfl)
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨s0, _⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, _⟩, readQueue, run⟩ := bound run
  have old := (taken readState).1
  rw [states] at old
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans old)
  obtain rfl : q = q0 := Option.some.inj (found.symm.trans (taken readQueue).1)
  obtain ⟨⟨r, _⟩, _, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  obtain ⟨⟨r, sk⟩, choose, run⟩ := bound run
  cases r with
  | Err => stopped run
  | Ok choice =>
  unfold scalar.round_robin.choose at choose
  obtain ⟨_, _, choose⟩ := bound choose
  obtain ⟨⟨r, sk'⟩, select, choose⟩ := bound choose
  cases r with
  | Err => stopped choose
  | Ok out =>
  rw [eq] at select
  obtain ⟨rank, steps, d, counts', turn', _, _, hit, _, spec⟩ :=
    RoundProof.scheduler_select_position_left live select
  rw [← view]
  exact ⟨_, spec _, List.mem_map_of_mem (List.mem_of_getElem? hit)⟩

end DispatchProof.OnSpec.Adaptive.Pause
