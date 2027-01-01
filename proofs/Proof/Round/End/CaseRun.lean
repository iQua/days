import Proof.Round.Threads.Case
import Proof.Round.Setup.RenoCase

/-! # One worker runs the Reno image

The six LPs that the shipped loader builds from the accepted Reno image ([RenoLps.lean](../Setup/RenoLps.lean)) belong to one worker. Lean evaluates each call of the
worker: one round, in which the host handles its two events, then the merge of the message for the switch port, and the end. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open LocalCase (run_bind)
open ThreadCase (Wire Desk copy₁ copy₂ copy₃ far bit₀)
open scoped ThreadCase

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

abbrev v {α : Type} (l : List α) : alloc.vec.Vec α := ⟨lit l⟩

/-- The placement: worker 0 has all LPs, in the order of the image. -/
def solo : cpu.StaticPlacement := ⟨v [0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize], v [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize]⟩

/-- The packet arrives at the switch port as a message, although the port belongs to the same worker. -/
def batch : cpu.rounds.Batch := ⟨0#u64, v [⟨arrival, ⟨0#u64, 0#u64, 1000#u64, false, .TcpData ⟨0#u64, 0#u64, false⟩⟩⟩], none⟩
def start₁ : cpu.rounds.Inbound := .Command (.Run 1#u64 0#u64)
def finish₁ : cpu.rounds.Inbound := .Command (.Finish 1#u64)
/-- What the worker receives: the command for one round, its own batch, and the command to end. -/
def comes : List cpu.rounds.Inbound := [start₁, .Batch batch, finish₁]

abbrev ops := (Accept.containers fun _ => false).search.ops
abbrev wires := ThreadCase.wires

theorem copies₁ : alloc.vec.from_elem_global core.clone.CloneU64 0#u64 6#usize = ok (v (List.replicate 6 0#u64)) := ThreadCase.copies _ _ _ _ rfl rfl rfl
theorem copies₂ : alloc.vec.from_elem_global core.clone.CloneBool false 6#usize = ok (v (List.replicate 6 false)) := ThreadCase.copies _ _ _ _ rfl rfl rfl
theorem copies₃ : alloc.vec.from_elem_global core.clone.CloneUsize core.num.Usize.MAX 6#usize = ok (v (List.replicate 6 core.num.Usize.MAX)) := ThreadCase.copies _ _ _ _ rfl rfl rfl

/-- `calls f := e using [ls]` is `evaluation` with the lists that stand for the heap and the timers, and with the channels of the worker. -/
macro "calls" f:ident " := " e:term " using " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : command =>
  `(evaluation $f := $e using [$ls,*, heap, timers, Lists.storage, ops, Accept.containers, drain_lit, place_cons, place_nil, Lists.same, Lists.copy, ThreadCase.wires, copies₁, copies₂, copies₃,
      copy₁, copy₂, copy₃, far, solo, start₁, finish₁, comes, batch, arrival, List.replicate])

noncomputable def opening : Result (cpu.rounds.Worker L L) := do
  let r ← cpu.rounds.open_worker heap timers ops 0#usize 1#usize lps
  match r with
  | .Ok w => ok w
  | .Err _ => fail .panic

calls began := opening using [opening, lps]
calls least := cpu.rounds.least_pending heap timers ops began using [began]
/-- The worker at the start of `work`. -/
noncomputable abbrev ready : cpu.rounds.Worker L L := { least.2 with counters := { least.2.counters with probes := 0#u64 } }

/-- The host with the sender. -/
noncomputable abbrev lp0 : cpu.CpuLp L L := ⟨0#usize, one.node, local0, ⟨[one.event], []⟩, ⟨[]⟩⟩
/-- The outgoing batches before the round. -/
abbrev quiet : cpu.rounds.Outgoing := ⟨v [⟨core.num.U64.MAX, v [], none⟩], v [], none, 0#u64⟩
/-- The buffers of a worker between two events. -/
abbrev none₃ : cpu.rounds.Buffers := ⟨v [], v [], v []⟩

/-- The call of a handler for an LP that pins no packet. `target` and `shown` are the calls of the serial engine. -/
theorem event_runs {lp : cpu.CpuLp L L} {n : image.NodeDescriptor} {h : model.TransitionHandler} {a : event.Event} {x : Start.State} {cs : alloc.vec.Vec event.Event} {o} {out : cpu.rounds.Outgoing} {result}
    (free : lp.pinned_packets = ⟨[]⟩) (target : scalar.dispatch_target lp.transitions.image.nodes.deref a = ok (.Ok (n, h)))
    (shown : scalar.TransitionState.dispatch_selected false false false lp.transitions n h a (alloc.vec.Vec.new _) none = ok (.Ok (), x, cs, o))
    (settled : cpu.rounds.settle false false heap timers ops { lp with transitions := x } a none ⟨cs, v [], v []⟩ solo out = ok result) :
    cpu.rounds.run_event false false false false heap timers ops lp a none₃ solo out = ok result := by
  have new : (v [] : alloc.vec.Vec event.Event) = alloc.vec.Vec.new _ := (alloc.vec.Vec.eq_iff _ _).mpr ((lit_val [] rfl).trans (by simp))
  have inner : scalar.TransitionState.dispatch_with_ports false false false false lp.transitions a (v []) none = ok (.Ok (), x, cs, o) := by
    unfold scalar.TransitionState.dispatch_with_ports
    dsimp only
    refine run_bind target ?_
    refine run_bind (a := .Continue (n, h)) rfl ?_
    simp only [Bool.false_eq_true, ite_false, new]
    exact shown
  have pin : cpu.rounds.pinned heap timers ops lp a = ok (.Ok none) := by
    unfold cpu.rounds.pinned
    rw [free]
    simp [alloc.collections.btree.set.BTreeSet.contains, alloc.collections.btree.set.BTreeSet.units, Entries.find]
  have call : cpu.rounds.call false false false false heap timers ops lp a none₃ = ok (.Ok none, { lp with transitions := x }, ⟨cs, v [], v []⟩) := by
    unfold cpu.rounds.call
    rw [pin, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false, inner, Std.uncurry_apply_pair, cpu.rounds.restore]
  unfold cpu.rounds.run_event
  rw [call, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.uncurry_apply_pair]
  exact settled

/-! ## The two events of the host -/

calls next₀ := cpu.rounds.next_event heap timers ops lp0 none 1#u64 using [lp0, local0, one.node, one.event]
calls settled₀ := cpu.rounds.settle false false heap timers ops { next₀.2 with transitions := first.after } one.event none ⟨first.children, v [], v []⟩ solo quiet
  using [next₀, first.after, first.children, one.event, quiet]
calls next₁ := cpu.rounds.next_event heap timers ops settled₀.2.1 none 1#u64 using [settled₀]
calls settled₁ := cpu.rounds.settle false false heap timers ops { next₁.2 with transitions := second.after } two.event none ⟨second.children, v [], v []⟩ solo settled₀.2.2.2
  using [next₁, settled₀, second.after, second.children, two.event]
calls next₂ := cpu.rounds.next_event heap timers ops settled₁.2.1 none 1#u64 using [settled₁]

/-- One turn of the loop of a process. -/
theorem process_turns {lp lp₁ lp₂ : cpu.CpuLp L L} {a : event.Event} {out out₁ : cpu.rounds.Outgoing} {e e₁ k : U64} {result}
    (next : cpu.rounds.next_event heap timers ops lp none 1#u64 = ok (.Ok (some a), lp₁)) (event : cpu.rounds.run_event false false false false heap timers ops lp₁ a none₃ solo out = ok (.Ok none, lp₂, none₃, out₁))
    (more : e + 1#u64 = ok e₁)
    (rest : cpu.rounds.run_process_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false false false false heap timers ops) lp₂ 1#u64 none₃ solo out₁ e₁ k none = ok result) :
    cpu.rounds.run_process_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false false false false heap timers ops) lp 1#u64 none₃ solo out e k none = ok result := by
  rw [cpu.rounds.run_process_loop.eq_def]
  simp only [cpu.CpuLp.Insts.Days_executorCpuRoundsProcess, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess.next, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess.run, next, bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, event, more, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
  exact rest
theorem process_ends {lp lp₁ : cpu.CpuLp L L} {out : cpu.rounds.Outgoing} {e k : U64} (next : cpu.rounds.next_event heap timers ops lp none 1#u64 = ok (.Ok none, lp₁)) :
    cpu.rounds.run_process_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false false false false heap timers ops) lp 1#u64 none₃ solo out e k none = ok (.Ok (e, k), lp₁, none₃, out) := by
  rw [cpu.rounds.run_process_loop.eq_def]
  simp only [cpu.CpuLp.Insts.Days_executorCpuRoundsProcess, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess.next, next, bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ite_false]

/-- The host after the round, and the batches of the worker. -/
noncomputable abbrev sent₀ : cpu.rounds.Outgoing := settled₁.2.2.2
/-- **The host handles its two events**, and there is one message. -/
theorem host_runs : cpu.rounds.run_process (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false false false false heap timers ops) lp0 1#u64 none₃ solo quiet = ok (.Ok (2#u64, 0#u64), next₂.2, none₃, sent₀) :=
  process_turns next₀_eq (event_runs rfl one.target_eq first.shown_eq settled₀_eq) rfl
    (process_turns next₁_eq (event_runs rfl two.target_eq second.shown_eq settled₁_eq) rfl (process_ends next₂_eq))

/-! ## The round, the message and the end -/

calls took₀ := cpu.rounds.take false false false heap timers ops wires ready start₁ solo ⟨[.Batch batch, finish₁], [start₁], [], []⟩ using [least]
theorem hosts₀ : local0.hosts = local0.hosts := rfl
value round₀ := cpu.rounds.run_round false false false heap timers ops wires took₀.2.1 1#u64 solo took₀.2.2 by
  round host_runs hosts₀ [took₀, heap, timers, ops, wires, solo, local0, quiet, search, sent₀, settled₁, next₂, copies₁, copies₂, copies₃, List.replicate]
/-- The fourth of six elements goes back after a change. -/
theorem back₃ {A : Type} (a₀ a₁ a₂ a₃ a₄ a₅ b : A) : (lit [a₀, a₁, a₂, a₃, a₄, a₅]).set_opt 3#usize (some b) = lit [a₀, a₁, a₂, b, a₄, a₅] := by
  have small : [a₀, a₁, a₂, b, a₄, a₅].length ≤ Usize.max := of_eq_true (LocalCase.within 6 rfl)
  rw [Slice.set_opt, ← from_lit _ small]; congr 1; rw [lit_val _ rfl]; rfl
theorem mut_at {A : Type} (l : List A) (i : Usize) : Aeneas.Std.core.slice.Slice.get_mut (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice A) (lit l) i = ok ((lit l)[i]?, fun o => (lit l).set_opt i o) := by rfl
value early₀ := cpu.rounds.merge_early false false false heap timers ops wires round₀.2.1 1#u64 solo round₀.2.2 by
  outside [round₀, mut_at, back₃, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃, List.replicate, Lists.storage]
value took₁ := cpu.rounds.take false false false heap timers ops wires early₀.2.1 (.Batch batch) solo (ThreadCase.after early₀.2.2 (.Batch batch)) by
  outside [early₀, ThreadCase.after, batch, arrival, finish₁, comes, mut_at, back₃, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃, List.replicate, Lists.storage]
value took₂ := cpu.rounds.take false false false heap timers ops wires took₁.2.1 finish₁ solo (ThreadCase.after took₁.2.2 finish₁) by
  outside [took₁, ThreadCase.after, batch, arrival, finish₁, comes, mut_at, back₃, solo, heap, timers, ops, Accept.containers, wires, ThreadCase.wires, copies₁, copies₂, copies₃, List.replicate, Lists.storage]

theorem due₁ : cpu.rounds.ready took₀.2.1.command took₀.2.1.merged = ok (.Ok (some (.Run 1#u64 0#u64))) := by
  simp only [took₀]; outside [quiet]
theorem due₂ : cpu.rounds.ready took₂.2.1.command took₂.2.1.merged = ok (.Ok (some (.Finish 1#u64))) := by
  simp only [took₂]; outside [quiet]

/-- **The worker runs**: one round, and the merge of its own message. -/
theorem works : cpu.rounds.work false false false heap timers ops wires ready solo ⟨comes, [], [], []⟩ = ok (.Ok (), took₂.2.1, took₂.2.2) :=
  ThreadCase.takes rfl rfl took₀_eq (ThreadCase.turns due₁ round₀_eq early₀_eq (ThreadCase.takes rfl rfl took₁_eq (ThreadCase.takes rfl rfl took₂_eq (ThreadCase.stops due₂))))

end DispatchProof.Accept.Reno.Whole
