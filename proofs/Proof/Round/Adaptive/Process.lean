import Proof.Round.Adaptive.Load
import Proof.Round.End.CaseRun

/-! # Evaluating one process of the six-slot worker

The host is active in the first round, the leaf in the second.
A completion can hand a same-time TxReady straight to the next handler. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (ops solo quiet none₃ v wires copies₁ copies₂ copies₃)
open ThreadCase (copy₁ copy₂ copy₃ far)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

abbrev lpProcess := cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false true false false heap timers ops

theorem turns {lp lp₁ lp₂ : cpu.CpuLp L L} {a : event.Event} {out out₁ : cpu.rounds.Outgoing}
    {h e e₁ k k₁ : U64} {prev cont : Option event.Event} {result}
    (next : cpu.rounds.next_event heap timers ops lp prev h = ok (.Ok (some a), lp₁))
    (event : cpu.rounds.run_event false true false false heap timers ops lp₁ a none₃ solo out = ok (.Ok cont, lp₂, none₃, out₁))
    (more : e + 1#u64 = ok e₁) (count : (if cont.isSome then k + 1#u64 else ok k) = ok k₁)
    (rest : cpu.rounds.run_process_loop lpProcess lp₂ h none₃ solo out₁ e₁ k₁ cont = ok result) :
    cpu.rounds.run_process_loop lpProcess lp h none₃ solo out e k prev = ok result := by
  rw [cpu.rounds.run_process_loop.eq_def]
  cases cont <;>
    simp only [lpProcess, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess.next,
      cpu.CpuLp.Insts.Days_executorCpuRoundsProcess.run, next, bind_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch, event, more, core.option.Option.is_some, Option.isSome_none,
      Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at count ⊢
  · cases Start.same count
    exact rest
  · rw [count, bind_ok]
    exact rest

theorem ends {lp lp₁ : cpu.CpuLp L L} {out : cpu.rounds.Outgoing} {e k h : U64}
    (next : cpu.rounds.next_event heap timers ops lp none h = ok (.Ok none, lp₁)) :
    cpu.rounds.run_process_loop lpProcess lp h none₃ solo out e k none = ok (.Ok (e, k), lp₁, none₃, out) := by
  rw [cpu.rounds.run_process_loop.eq_def]
  simp only [lpProcess, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess, cpu.CpuLp.Insts.Days_executorCpuRoundsProcess.next, next,
    bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ite_false]

/-- Keep the heap, timer map, placement and scratch buffers fixed across the worker steps. -/
macro "worker_call" f:ident " := " e:term " using " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : command =>
  `(evaluation $f := $e using [$ls,*, heap, timers, Lists.storage, ops, Accept.containers, drain_lit, place_cons, place_nil,
    Lists.same, Lists.copy, ThreadCase.wires, copies₁, copies₂, copies₃, copy₁, copy₂, copy₃, far,
    solo, Reno.Whole.quiet, none₃, List.replicate, Entries.find, Array.to_slice_mut, Array.to_slice, Array.empty, Array.from_slice,
    List.resize, alloc.vec.Vec.resize, alloc.vec.Vec.length, core.option.OptionShared0T.copied, event.PayloadId.Insts.CoreMarkerCopy])

evaluation lp0 := alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (cpu.CpuLp L L)) lps 0#usize using [lps]

end DispatchProof.Accept.Adaptive.Whole
