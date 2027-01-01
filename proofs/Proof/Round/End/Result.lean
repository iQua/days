import Proof.Round.End.Flows
import Proof.Dispatch.Cloned
import Proof.Round.End.Merged
import Proof.Round.End.Gives

/-! # The parts of a result

`run_result` builds the `RunResult` of both engines from the same record of parts. This file says what each engine puts into this record. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Start (bound same)

theorem vec_eq {α : Type} {v w : alloc.vec.Vec α} (eq : v.val = w.val) : v = w := by
  exact (alloc.vec.Vec.eq_iff _ _).mpr eq

/-! ## `run_result` -/

/-- **`run_result` does not read the choices of the packets that have left**, if there are no diagnostics. -/
theorem run_alike {p q : result.RunParts} (off : q.diagnostics = none) (parts : p = { q with spray := p.spray })
    (sprays : p.spray.map (fun s => ((s.flows, s.packets), s.switches)) = q.spray.map fun s => ((s.flows, s.packets), s.switches)) : result.run_result p = result.run_result q := by
  rw [parts]
  cases q with | mk hs ws sum rs os ds ars dia evs sp =>
  obtain rfl : dia = none := off
  generalize p.spray = sp' at sprays
  cases sp' <;> cases sp <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at sprays
  · rfl
  · rename_i s t
    cases s; cases t
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := sprays
    simp only [result.run_result, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, bind_ok, Std.uncurry_apply_pair]

/-! ## The multicore engine -/

section
variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {im : image.SimulationImage} {lps : alloc.vec.Vec (cpu.CpuLp H M)}

private theorem equal (a b : image.PacketDescriptor) (run : image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.ne a b = ok false) : a = b := not_differ run

/-- **What `gather_lps` returns**: what `gather` has collected, with the packets, the segments and the events sorted, and with one sprayer. -/
theorem gather_lps_is {r : cpu.end.GatheredLps} (run : cpu.end.gather_lps P F im lps = ok (.Ok r)) :
    ∃ blank all ys, Blank im blank ∧ cpu.end.gather P F lps blank (alloc.vec.Vec.new _) = ok (.Ok (), all, ys) ∧
      r.host_states = all.host_states ∧ r.switch_states = all.switch_states ∧ r.summary = all.summary ∧ r.observed_packets = all.observed_packets ∧
      r.departures = all.departures ∧ r.arrivals = all.arrivals ∧
      ((r.resident_packets.val.map (·.id.val)).Pairwise (· < ·) ∧ ∀ d, d ∈ r.resident_packets.val ↔ d ∈ all.resident_packets.val) ∧
      ((r.tcp_segment_ledger.val.map (·.id.val)).Pairwise (· < ·) ∧ ∀ d, d ∈ r.tcp_segment_ledger.val ↔ d ∈ all.tcp_segment_ledger.val) ∧
      fel.sort_events all.pending_events = ok (.Ok r.pending_events) ∧
      match im.spray with
      | none => r.spray = none
      | some _ => ∃ s, r.spray = some { s with switches := all.switches } ∧ cpu.end.join_sprayed (alloc.vec.Vec.len im.flows) ys = ok (.Ok s) := by
  unfold cpu.end.gather_lps at run
  dsimp only at run
  obtain ⟨hs, free, run⟩ := bound run
  obtain ⟨ws, free', run⟩ := bound run
  obtain ⟨sum, zero, run⟩ := bound run
  obtain ⟨os, empty, run⟩ := bound run
  obtain ⟨memory, initial, run⟩ := bound run
  obtain ⟨⟨e, all, ys⟩, gather, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  obtain ⟨⟨e, ps⟩, sort, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  obtain ⟨⟨e, ss⟩, sort', run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  obtain ⟨e, events, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases Start.carried branch with ⟨evs, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  have blank : Blank im { host_states := hs, switch_states := ws, summary := sum, resident_packets := alloc.vec.Vec.new _, tcp_segment_ledger := alloc.vec.Vec.new _, observed_packets := os,
                          departures := alloc.vec.Vec.new _, arrivals := alloc.vec.Vec.new _, tcp_transitions := alloc.vec.Vec.new _, aqm_transitions := alloc.vec.Vec.new _,
                          mechanism_transitions := alloc.vec.Vec.new _, pending_events := alloc.vec.Vec.new _, spray := none, switches := memory } :=
    { hosts := by simpa using absent_is free
      switches := by simpa using absent_is free'
      summary := by cases same zero; rfl
      residents := rfl, segments := rfl
      observed := by cases same empty; rfl
      departures := rfl, arrivals := rfl, events := rfl
      memory := by
        cases is : im.spray <;> rw [is] at initial
        · cases same initial; rfl
        · dsimp only at initial
          rw [Cloned.vec (c := adaptive.AdaptiveState.Insts.CoreCloneClone) (fun _ => rfl)] at initial
          cases same initial; rfl }
  have apart := (gather_adds gather).apart
  have packets := sort_packets_is (pay := (·.id)) (fun _ => rfl) equal sort
  have ledger := sort_packets_is (pay := (·.id)) (fun _ => rfl) equal sort'
  refine ⟨_, all, ys, blank, gather, ?_⟩
  cases sprayed : im.spray with
  | none =>
    rw [sprayed] at run
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, packets, ledger, events, apart⟩
  | some plan =>
    rw [sprayed] at run
    simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at run
    obtain ⟨e, join, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    rcases Start.carried branch with ⟨s, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨rows, _⟩, take, run⟩ := bound run
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at take
    cases same take
    cases same run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, packets, ledger, events, s, rfl, join⟩

/-- **The parts of the multicore engine** in `Summary` mode. -/
theorem assemble_is {r' : scalar.RunResult} (run : cpu.end.assemble_result P F im lps .Summary = ok (.Ok r')) :
    ∃ r hs ws rs, cpu.end.gather_lps P F im lps = ok (.Ok r) ∧ r.host_states.val = hs.val.map some ∧ r.switch_states.val = ws.val.map some ∧
      cpu.end.with_segments r.resident_packets (alloc.vec.Vec.deref r.tcp_segment_ledger) = ok rs ∧
      result.run_result { host_states := hs, switch_states := ws, summary := r.summary, resident_packets := rs, observed_packets := r.observed_packets, departures := r.departures,
                          arrivals := r.arrivals, diagnostics := none, pending_events := r.pending_events, spray := r.spray } = ok r' := by
  unfold cpu.end.assemble_result at run
  obtain ⟨e, gather, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases Start.carried branch with ⟨r, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  obtain ⟨hs, hosts, run⟩ := bound run
  obtain ⟨ws, switches, run⟩ := bound run
  obtain ⟨rs, merge, run⟩ := bound run
  simp only [bind_ok] at run
  obtain ⟨rr, build, run⟩ := bound run
  cases same run
  exact ⟨r, hs, ws, rs, gather, owned_states_is hosts, owned_states_is switches, merge, build⟩

end

/-! ## The serial engine -/

/-- **The parts of the serial engine** in `Summary` mode. -/
theorem finish_parts {x : scalar.TransitionState} {pending : alloc.vec.Vec event.Event} {r : scalar.RunResult} (mode : x.observation_mode = .Summary)
    (run : scalar.TransitionState.finish x pending = ok r) :
    ∃ hs rs o, hs.val = HostArm.states x.hosts ∧
      scalar.resumable_packets scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket x.packets x.tcp_sent_segments () = ok rs ∧
      (match x.spray with
        | none => o = none
        | some y => ∃ ids s, o = some s ∧ scalar.SprayRuntime.finish y = ok (ids, s)) ∧
      result.run_result { host_states := hs, switch_states := x.switch_states, summary := x.summary, resident_packets := rs, observed_packets := x.observed_packets, departures := x.departures,
                          arrivals := x.arrivals, diagnostics := none, pending_events := pending, spray := o } = ok r := by
  unfold scalar.TransitionState.finish at run
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨hs, hosts, run⟩ := bound run
  obtain ⟨rs, resume, run⟩ := bound run
  rw [mode] at run
  simp only [bind_ok] at run
  obtain ⟨o, spray, run⟩ := bound run
  refine ⟨hs, rs, o, ?_, resume, ?_, run⟩
  · cases store : x.hosts <;> rw [store] at hosts <;> simp only [scalar.HostStore.into_states, lift, bind_ok] at hosts <;> cases same hosts <;> rfl
  · cases is : x.spray with
    | none => rw [is] at spray; exact (same spray).symm
    | some y =>
      rw [is, core.option.Option.map_some] at spray
      obtain ⟨s, finish, spray⟩ := bound spray
      simp only [scalar.TransitionState.finish.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoxSprayRuntimeSprayParts.call_once] at finish
      obtain ⟨⟨ids, s'⟩, finish, eq⟩ := bound finish
      cases same eq
      exact ⟨ids, s, (same spray).symm, finish⟩

end EndCode
