import Proof.Dispatch.OnSpec.SwiftWitness

/-! # The first tick and the first segment of one compiled image with Swift

The rows of `SwiftOnSpec` ask for a host in a state of the run and for a call that returned. Here the image of
[SwiftWitness.lean](SwiftWitness.lean) supplies both: the engine starts with the state `x`, and the shipped code runs on
the sender and on the receiver of this state. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start

namespace DispatchProof.Small.Swift

/-- Decide a fact about the lists of the image. -/
local macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {maxSteps := 1000000, decide := true, failIfUnchanged := false}) [compiled, vec_val, slice_val', nodes,
    hosts, switches, flows, packets, links, channels, events, $ls,*] $[$loc]?)

attribute [local congr] lazy
set_option maxHeartbeats 4000000

variable {x : Rust} {mode : scalar.ObservationMode}

/-- The host `slot` in the first state `x`. Its transmitter is idle and its queue is empty. -/
noncomputable def host (x : Rust) (slot : Nat) (s : image.HostState) : RoleState Rows .host :=
  { privateState := { wake := false, departed := 0, cursor := 0, waiting := [], serving := []
                      rest := { state := HostArm.erase s, index := (HostArm.indices x.hosts)[slot]?, segments := [], net := compiled, records := fun _ => none } }
    serviceQueue := [], committedService := [] }

/-- The first state of a host is one of the run, and it is good. -/
theorem begins (start : Start.Starts compiled mode x) {id slot : Nat} (one : slot < 2) :
    ∃ s, HostCopy (hosts[slot]'one) s ∧ (HostArm.states x.hosts)[slot]? = some s ∧ OnSpec.OccursAt compiled slot (host x slot s).privateState.rest ∧
      OnSpec.Healthy compiled ⟨id, .host, slot⟩ (host x slot s) := by
  have at' : compiled.host_states.val[slot]? = some (hosts[slot]'one) := by
    simp only [compiled, vec_val]; exact List.getElem?_eq_getElem one
  have inside : slot < (HostArm.states x.hosts).length := by
    rw [← (List.forall₂_iff_get.mp start.hosts).1]; exact (List.getElem?_eq_some_iff.mp at').1
  have copy := (List.forall₂_iff_get.mp start.hosts).2 slot (List.getElem?_eq_some_iff.mp at').1 inside
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at').2] at copy
  refine ⟨_, copy, List.getElem?_eq_getElem inside, ⟨x, _, approved.toPassed.still start, List.getElem?_eq_getElem inside, rfl, rfl, rfl⟩, ?_⟩
  refine OnSpec.Healthy.start approved.toPassed approved.bound vetted at' ?_ ?_ ?_ <;>
    (simp only [host, HostArm.erase]; rw [copy.1])

/-- The pacing event of the image. -/
def tick0 : Raw := events[0]

/-- A new vector is empty. -/
theorem bare (T : Type) (n : Usize) : (alloc.vec.Vec.with_capacity T n).slice.val = [] := rfl

/-- The stage index that the engine builds for the first host finds the pair. -/
theorem indexed (s : image.HostState) (copy : HostCopy hosts[0] s) : ∃ i,
    stage_index.HostStageSlot.build s compiled.stage_joins.deref = ok i ∧
      stage_index.HostStageIndex.first_generator i.index 0#u64 = ok (some 0#usize, i.index) := by
  rw [copy.1]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · evaluate [hosts, compiled, core.slice.Slice.sort_unstable, Sorted.of, sliceOf, bare]
    rfl
  · evaluate

/-- The Swift pair of the image. -/
def sender : image.FlowGeneratorState := hosts[0].generators.val[0]'(by simp [hosts, vec_val])

/-- **The shipped tick runs on the pair**: the pair sends its first 1,000 bytes. -/
theorem first_paced : ∃ step g' seq sourced pfc sel,
    (∃ d, step.data = some d ∧ d.size_bytes = 1000#u64) ∧
    scalar.host.pair.tick (HostArm.transportOf sender.kind false) false
      { network := compiled, full := false, node := tick0.target, node_count := 6#u64, parent := tick0, flow := 0#u64, position := 0#usize }
      sender 1#u64 0#u64 none none ⟨none, none⟩ = ok (.Ok step, g', seq, sourced, pfc, sel, ⟨none, none⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · evaluate [sender, hosts, compiled, tick0, events, HostArm.transportOf, HostArm.swiftPair, core.result.Result.map_err, shifted]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  · exact ⟨_, rfl, rfl⟩

/-- The Swift receiver of the image. -/
def receiver : image.SwiftReceiverState := ((hosts[1].swift_receivers).get (by simp [hosts])).receivers.val[0]'(by simp [hosts, slice_val'])

/-- The first segment of the pair, with its departure time, reaches the second host at time 3,000 ns. -/
def segment : image.PacketDescriptor := ⟨6#u64, 0#u64, 1000#u64, false, .SwiftData ⟨0#u64, 0#u64, false, true⟩⟩
def arrival : Raw := ⟨⟨3000#u64, 0#u16, 4#u64, 0#u64⟩, 1#u64, .RemoteArrival, 6#u64⟩

/-- The buffer level moves to its place in the header of an answer. -/
theorem level_moves (v : U64) : ∃ z, (v <<< 56#u32 : Result U64) = ok z := by
  obtain ⟨z, run, _⟩ := Protocols.success (U64.ShiftLeft_spec v 56#u32 (by decide))
  exact ⟨z, run⟩
noncomputable def placed (v : U64) : U64 := (level_moves v).choose
theorem places_at (v : U64) : (v <<< 56#u32 : Result U64) = ok (placed v) := (level_moves v).choose_spec

/-- **The shipped receiver takes the segment** and answers it at once. -/
theorem first_received : ∃ out r' total next sourced wake, (∃ reply, out.reply = some reply ∧ reply.size_bytes = 64#u64) ∧
    scalar.swift.receive_data arrival.target 6#u64 arrival segment ⟨0#u64, 0#u64, false, true⟩ compiled.stop_time_ns false receiver
      0#u64 1#u64 0#u64 true false = ok (.Ok out, r', total, next, sourced, wake) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · evaluate [receiver, segment, arrival, hosts, compiled, core.result.Result.map_err, shifted, places_at]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  · exact ⟨_, rfl, rfl⟩

/-- A result of a host that carries out `plan`. -/
def carriedOut (a : Raw) (seq : Nat) (plan : Plan HostArm.Kept) (summary : RunSummary) : TransitionResult Rows .host :=
  { nextState := { privateState := { wake := plan.wake, departed := 0, cursor := 0, waiting := plan.waiting, serving := [], rest := plan.rest }
                   serviceQueue := plan.join.queue, committedService := [] }
    children := emits a seq plan.ops
    packetReferenceIncrements := [], packetReferenceConsumptions := [], summaryDelta := summary
    observedPackets := [], departures := [], arrivals := [], decisions := [] }

/-- **The premises of the row of a pacing tick hold together**, and the tick sends a packet. -/
theorem tick_premises (start : Start.Starts compiled mode x) (summary : RunSummary) : ∃ input b res,
    OnSpec.OccursAt compiled 0 input.privateState.rest ∧ OnSpec.Healthy compiled ⟨0, .host, 0⟩ input ∧
      HostArm.PairTicks false 0#u64 input.privateState.rest (HostArm.idle input) tick0 b ∧
      OnSpec.Follows tick0 1 (HostArm.takes input tick0 none b) res ∧ b.fresh ≠ [] ∧ OnSpec.SwiftTick compiled tick0 1 input res := by
  obtain ⟨s, copy, at', now, all⟩ := begins (id := 0) start (slot := 0) (by decide)
  obtain ⟨i, build, first⟩ := indexed s copy
  obtain ⟨step, g', seq, sourced, pfc, sel, ⟨d, data, _⟩, run⟩ := first_paced
  have index : (HostArm.indices x.hosts)[0]? = some i := by
    have inside : 0 < (HostArm.indices x.hosts).length := by
      rw [start.indexed]; exact (List.getElem?_eq_some_iff.mp at').1
    have built := start.built 0 _ s (List.getElem?_eq_getElem inside) at'
    rw [List.getElem?_eq_getElem inside]; exact congrArg some (by simpa using built.symm.trans build)
  obtain ⟨b, does, fresh⟩ : ∃ b, HostArm.PairTicks false 0#u64 (host x 0 s).privateState.rest (HostArm.idle (host x 0 s)) tick0 b ∧
      b.fresh ≠ [] := by
    refine ⟨_, ⟨none, 0#usize, sender, 6#u64, step, g', seq, sourced, pfc, sel, ⟨i, index, first⟩, ?_, ?_, ?_, ?_, rfl⟩, by simp [data]⟩
    · simp only [host, HostArm.erase]; rw [copy.1]; rfl
    · simp only [host, HostArm.erase]; rw [copy.1]; evaluate [hosts]
    · rfl
    · simp only [host, HostArm.erase]; rw [copy.1]; exact run
  have follows : OnSpec.Follows tick0 1 (HostArm.takes (host x 0 s) tick0 none b) (carriedOut tick0 1 _ summary) := ⟨rfl, rfl, rfl⟩
  refine ⟨_, _, _, now, all, does, follows, fresh, ?_⟩
  refine (OnSpec.swift_tick now all does follows).resolve_right ?_
  rintro ⟨position, g, _, at', other⟩
  simp only [host, HostArm.erase] at at'
  rw [copy.1] at at'
  have mem := List.mem_of_getElem? at'
  look [] at mem
  exact other _ (by rw [mem])

/-- **The premises of the row of data hold together**, and the receiver answers. -/
theorem segment_premises (start : Start.Starts compiled mode x) (summary : RunSummary) : ∃ input plan res,
    let sent : Nat → Nat → Option Content := fun _ _ => some (0#u64, segment)
    OnSpec.OccursAt compiled 1 input.privateState.rest ∧ OnSpec.Healthy compiled ⟨1, .host, 1⟩ input ∧
      HostArm.swiftDataReplies sent .host input arrival plan none ∧ OnSpec.Follows arrival 0 plan res ∧ plan.join.queue ≠ [] ∧
      OnSpec.SwiftSegment compiled sent arrival 0 input res := by
  obtain ⟨s, copy, at', now, all⟩ := begins (id := 1) start (slot := 1) (by decide)
  obtain ⟨out, r', total, next, sourced, wake, ⟨reply, answers, _⟩, run⟩ := first_received
  obtain ⟨plan, does, joins⟩ : ∃ plan, HostArm.swiftDataReplies (fun _ _ => some (0#u64, segment)) .host (host x 1 s) arrival plan none ∧
      plan.join.queue ≠ [] := by
    refine ⟨_, ⟨segment, _, (hosts[1].swift_receivers).get (by simp [hosts]), 0#usize, receiver, r', 6#u64, none, out, total, next, sourced, wake,
      ⟨0#u64, rfl⟩, rfl, ?_, ?_, ?_, rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
    · simp only [host, HostArm.erase]; rw [copy.1]; rfl
    · evaluate [hosts, segment]
    · rfl
    · simp only [host, HostArm.erase]; rw [copy.1]; exact run
    · simp [answers, HostArm.settles, HostArm.line, HostArm.enter, host]
      have zero := HostArm.spot_le reply arrival.key.time_ns []
      simp only [List.length_nil, Nat.le_zero] at zero
      simp [zero]
  have follows : OnSpec.Follows arrival 0 plan (carriedOut arrival 0 plan summary) := ⟨rfl, rfl, rfl⟩
  exact ⟨_, _, _, now, all, does, follows, joins, OnSpec.swift_segment now all does follows⟩

end DispatchProof.Small.Swift
