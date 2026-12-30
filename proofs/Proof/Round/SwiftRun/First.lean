import Proof.Round.SwiftRun.Checks

/-! # The start of the serial run with Swift

The state that the shipped `new` returns, and the event queue. [SwiftStart.lean](../../Dispatch/OnSpec/SwiftStart.lean) has the same fact about the table of the flow scale, but it cannot be
imported beside [Multicore.lean](../Multicore.lean): both have the same generated equation. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem stop_is : compiled.stop_time_ns = 499#u64 := rfl
theorem nodes_is : compiled.nodes = vec nodes := rfl
theorem hosts_is : compiled.host_states = vec hosts := rfl
theorem switches_is : compiled.switch_states = vec switches := rfl
theorem flows_is : compiled.flows = vec flows := rfl
theorem packets_is : compiled.initial_packets = vec packets := rfl
theorem links_is : compiled.links = vec links := rfl
theorem channels_is : compiled.channels = vec channels := rfl
theorem events_is : compiled.initial_events = vec events := rfl
theorem spray_is : compiled.spray = none := rfl
theorem joins_is : compiled.stage_joins = vec [] := rfl
theorem streams_is : compiled.stage_streams = slice [] := rfl

/-- The table of the flow scale is built. Its 130 entries are those of `Swift/Spec.lean`, so none is computed here. -/
theorem table_exists : ∃ rows, swift.build_scale_table_loop 66#u64 65536000#u64 0#u64 (Array.repeat 130#usize 0#u64) 0#usize = ok rows := by
  obtain ⟨t, run, _⟩ := SwiftProof.build_scale_table_refines 66#u64 65536000#u64 0#u64 (by decide) (by decide)
  rw [show RustSwift.swift.build_scale_table = swift.build_scale_table by with_unfolding_all rfl] at run
  unfold swift.build_scale_table at run
  obtain ⟨rows, run, _⟩ := Start.bound run
  exact ⟨rows, run⟩
noncomputable def scales : Array U64 130#usize := table_exists.choose
theorem table_built : swift.build_scale_table_loop 66#u64 (UScalar.ofNat 65536000 (by decide)) 0#u64 (Array.repeat 130#usize 0#u64) 0#usize = ok scales :=
  table_exists.choose_spec

evaluation start.state := started compiled using [started, table_built]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)

/-- The serial engine starts in the state returned by the extracted constructor. -/
theorem start.new_eq : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
  have run := start.state_eq
  unfold Accept.started at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

end DispatchProof.Accept.Swift.Whole
