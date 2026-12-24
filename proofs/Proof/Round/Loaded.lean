import Proof.Round.Counters
import Proof.Dispatch.SwiftStore

/-! # What the two constructors compute from the image

`Starts` and `StartsLocal` ([Start.lean](../Dispatch/Start.lean)) say what the state of a constructor means. To compare the serial state with the state of a worker one also needs that both computed
a table with the same function: the clone of a host or of a switch, the stage index, the tables for Swift, the ledger of TCP segments, the sprayer. `Loads` and `LoadsLocal` say
which functions the two constructors called, and on what. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof
open DispatchProof.Start hiding State Packet

abbrev cloneHost := image.HostState.Insts.CoreCloneClone.clone
abbrev cloneSwitch := image.SwitchState.Insts.CoreCloneClone.clone

/-- What `TransitionState::new` computed. -/
structure Loads (im : image.SimulationImage) (x : State) : Prop where
  hosts : ∃ t : alloc.vec.Vec image.HostState, List.Forall₂ (fun a b => cloneHost a = ok b) im.host_states.val t.val ∧ scalar.HostStore.tables t im.stage_joins.deref = ok x.hosts
  switches : List.Forall₂ (fun a b => cloneSwitch a = ok b) im.switch_states.val x.switch_states.val
  sprays : match im.spray with
    | none => x.spray = none
    | some plan => ∃ s, x.spray = some s ∧ scalar.SprayRuntime.for_scalar plan = ok s
  queues : Derives x

/-- What `TransitionState::new_local` computed for LP `n`. `segments` are the TCP segments that it got. -/
structure LoadsLocal (im : image.SimulationImage) (n : Node) (segments : Slice Packet) (x : State) : Prop where
  role : match n.kind with
    | .Host => ∃ h c, im.host_states.val[(home n).val]? = some h ∧ cloneHost h = ok c ∧ scalar.HostStore.local c im.stage_joins.deref = ok x.hosts ∧
        x.has_selective_roce = h.roce_selective.isSome ∧ ∃ own : Slice image.HostState, own.val = [h] ∧ tcp_ledger.seed_packets own segments = ok (.Ok x.tcp_sent_segments)
    | .Switch => ∃ s c, im.switch_states.val[(home n).val]? = some s ∧ cloneSwitch s = ok c ∧ x.switch_states.val = [c] ∧
        x.has_selective_roce = false ∧ x.tcp_sent_segments.entries = []
  sprays : match im.spray with
    | none => x.spray = none
    | some plan => ∃ s, x.spray = some s ∧ scalar.SprayRuntime.for_local im plan n x.packets = ok s
  queues : Derives x

variable {im : image.SimulationImage} {mode : scalar.ObservationMode} {x : State}

private theorem blank' {node : Option Node} (run : scalar.TransitionState.blank im node mode = ok x) : x.has_selective_roce = false ∧ x.tcp_sent_segments.entries = [] := by
  unfold scalar.TransitionState.blank at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, segments, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same segments
  cases same run
  exact ⟨rfl, rfl⟩

theorem new_loads (run : scalar.TransitionState.new im mode = ok (.Ok x)) : Loads im x := by
  unfold scalar.TransitionState.new at run
  obtain ⟨s, start, run⟩ := bound run
  obtain ⟨_, _, _, _, _, _, noSpray, _, unordered⟩ := blank start
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨ledger, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, a⟩, _, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, b⟩, _, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, d⟩, _, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨flag, _, run⟩ := bound run
  obtain ⟨hostTable, cloneHosts, run⟩ := bound run
  obtain ⟨store, index, run⟩ := bound run
  obtain ⟨switchTable, cloneSwitches, run⟩ := bound run
  obtain ⟨sprays, choose, run⟩ := bound run
  obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  cases same run
  have queues := derives derive unordered
  obtain ⟨_, _, rfl, _⟩ := derived derive
  exact
    { hosts := ⟨hostTable, copied_vec (fun _ _ one => one) cloneHosts, index⟩
      switches := copied_vec (fun _ _ one => one) cloneSwitches
      sprays := by
        cases plan : im.spray with
        | none => rw [plan] at choose; cases same choose; exact noSpray
        | some plan' =>
          rw [plan] at choose
          obtain ⟨runtime, build, choose⟩ := bound choose
          cases same choose
          exact ⟨runtime, rfl, build⟩
      queues }

theorem new_local_loads {T : Type} {src : TcpProof.Bank.Next T Packet} {it : T} {n : Node} {segments : Slice Packet}
    (run : scalar.TransitionState.new_local src im n it segments mode = ok (.Ok x)) : LoadsLocal im n segments x := by
  unfold scalar.TransitionState.new_local at run
  obtain ⟨slot, place, run⟩ := bound run
  obtain rfl : home n = slot := same place
  obtain ⟨s, start, run⟩ := bound run
  obtain ⟨_, _, _, _, _, _, noSpray, _, unordered⟩ := blank start
  obtain ⟨noRoce, noSegments⟩ := blank' start
  have sprayer : ∀ {ps : Packets} {o : Sprayer}, (match im.spray with
      | none => ok s.spray
      | some plan => do
        let runtime ← scalar.SprayRuntime.for_local im plan n ps
        ok (some runtime)) = ok o → match im.spray with
      | none => o = none
      | some plan => ∃ s, o = some s ∧ scalar.SprayRuntime.for_local im plan n ps = ok s := fun {ps o} choose => by
    cases plan : im.spray with
    | none => rw [plan] at choose; cases same choose; exact noSpray
    | some plan' =>
      rw [plan] at choose
      obtain ⟨runtime, build, choose⟩ := bound choose
      cases same choose
      exact ⟨runtime, rfl, build⟩
  cases role : n.kind with
  | Host =>
    simp only [role] at run
    split at run
    · cases same run
    obtain ⟨h, read, run⟩ := bound run
    obtain ⟨flag, test, run⟩ := bound run
    obtain ⟨copy, clone, run⟩ := bound run
    obtain ⟨store, build, run⟩ := bound run
    obtain ⟨⟨r, a⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨j, step, run⟩ := bound run
    obtain ⟨own, cut, run⟩ := bound run
    obtain ⟨seeds, seed, run⟩ := bound run
    obtain ⟨_, wrap, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨ledger, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, b⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨sprays, choose, run⟩ := bound run
    obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    cases same run
    have queues := derives derive unordered
    obtain ⟨_, _, rfl, _⟩ := derived derive
    refine ⟨?_, sprayer choose, queues⟩
    rw [role]
    refine ⟨h, copy, vec_at read, clone, build, ?_, own, lone_host (vec_at read) step cut, ?_⟩
    · change flag = _
      unfold image.HostState.has_selective_roce at test
      cases kept : h.roce_selective <;> simp_all [core.option.Option.is_some]
    · cases seeds with
      | Ok l => cases same wrap; exact seed
      | Err e =>
        unfold scalar.seeded at wrap
        obtain ⟨_, _, wrap⟩ := bound wrap
        cases same wrap
  | Switch =>
    simp only [role] at run
    split at run
    · cases same run
    obtain ⟨h, read, run⟩ := bound run
    obtain ⟨copy, clone, run⟩ := bound run
    obtain ⟨y, list, run⟩ := bound run
    cases same list
    obtain ⟨⟨r, a⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, b⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨sprays, choose, run⟩ := bound run
    obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    cases same run
    have queues := derives derive unordered
    obtain ⟨_, _, rfl, _⟩ := derived derive
    refine ⟨?_, sprayer choose, queues⟩
    rw [role]
    exact ⟨h, copy, vec_at read, clone, by simp [alloc.slice.Slice.into_vec, Array.to_slice, alloc.vec.Vec.val], noRoce, noSegments⟩

end RoundProof.Opening
