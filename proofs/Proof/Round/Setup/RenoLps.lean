import Proof.Round.RenoStart
import Proof.Round.Setup.RenoShares

/-! # The processes of a concrete image

Lean runs the second half of the shipped loader (`open_owned`) on the shares of [RenoShares.lean](RenoShares.lean). It calls `new_local` for each of the six LPs. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

noncomputable def processes : Result (alloc.vec.Vec (cpu.CpuLp L L)) := do
  let (r, o, _) ← cpu.start.open_owned heap timers (cpu.start.Opened.Insts.Days_executorCpuStartOpen L L) accept { input := compiled, observation_mode := .Summary, lps := alloc.vec.Vec.new _ } ()
    shares.1.deref_mut.1
  match r with
  | .Ok _ => ok o.lps
  | .Err _ => fail .panic

evaluation lps := processes using [processes, shares, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]

/-- The two loops of the loader in one call: the first collects the shares, the second makes the processes. -/
theorem builds {im : image.SimulationImage} {given : alloc.vec.Vec (cpu.start.Share L L) × U64} {o : cpu.start.Opened L L} {u : Unit} {s : Slice (cpu.start.Share L L)}
    (first : cpu.start.share_all heap timers accept im () = ok (.Ok given))
    (second : cpu.start.open_owned heap timers (cpu.start.Opened.Insts.Days_executorCpuStartOpen L L) accept { input := im, observation_mode := .Summary, lps := alloc.vec.Vec.new _ } ()
      given.1.deref_mut.1 = ok (.Ok u, o, s)) :
    cpu.start.build_owned_lps heap timers accept im .Summary () = ok (.Ok (o.lps, given.2)) := by
  obtain ⟨given, events⟩ := given
  rcases split : given.deref_mut with ⟨slice, back⟩
  simp only [split] at second
  simp only [cpu.start.build_owned_lps, first, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift, Std.uncurry_apply_pair, split, second]

/-- **The shipped loader returns these processes.** -/
theorem loader_runs : cpu.start.build_owned_lps heap timers accept compiled .Summary () = ok (.Ok (lps, shares.2)) := by
  have first := shares_eq
  unfold shared at first
  obtain ⟨r, first, same⟩ := Start.bound first
  cases r with
  | Err => simp at same
  | Ok =>
    cases Start.same same
    have second := lps_eq
    unfold processes at second
    obtain ⟨⟨r, o, s⟩, second, same⟩ := Start.bound second
    cases r with
    | Err => simp at same
    | Ok =>
      have same : o.lps = lps := Start.same same
      exact same ▸ builds first second

end DispatchProof.Accept.Reno.Whole
