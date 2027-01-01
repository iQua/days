import Proof.Round.Adaptive.Join

/-! # The multicore result, including the four switch memories -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (v news first₁ second₁ shuffled_nil)
open DispatchProof.Accept.SprayTcp.Whole (memory_lit)
open LocalCase (run_bind)
open SetupProof (begun taken ended)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

noncomputable abbrev parts₂ : cpu.end.GatheredLps :=
  { gathered.2.1 with
    resident_packets := v [first₁, second₁], tcp_segment_ledger := v [first₁, second₁],
    pending_events := v waiting, spray := some sprayParts, switches := alloc.vec.Vec.new _ }

theorem clone : (match compiled.spray with
    | none => ok (alloc.vec.Vec.new adaptive.AdaptiveState)
    | some plan => alloc.vec.CloneVec.clone adaptive.AdaptiveState.Insts.CoreCloneClone plan.switches) =
      ok (v [cold, cold, cold, cold]) := by
  rw [spray_is]
  simp only [memory_lit]
  congr 1
  refine (alloc.vec.Vec.eq_iff _ _).mpr ?_
  rw [v, vec_lit _ rfl, vec_val]
  rfl

theorem gathers_all : cpu.end.gather_lps heap timers compiled took₄.2.1.lps = ok (.Ok parts₂) := by
  unfold cpu.end.gather_lps
  apply run_bind hosts₁_eq
  apply run_bind ports₁_eq
  apply run_bind none₄_eq
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_ok]
  apply run_bind clone
  have run : cpu.end.gather heap timers took₄.2.1.lps empty₀ (v []) =
      ok (.Ok (), gathered.2.1, gathered.2.2) := gathered_eq
  unfold empty₀ at run
  have count : alloc.vec.Vec.len compiled.flows = 1#usize := rfl
  simp only [news, bind_ok, run, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    residents, ledger_sorted, pending, spray_is, core.option.Option.is_some, Option.isSome_some,
    ↓reduceIte, count, joined, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  rfl

worker_call hostRows := cpu.end.owned_states gathered.2.1.host_states using [gathered, ↓begun, ↓taken, ↓ended]
worker_call portRows := cpu.end.owned_states gathered.2.1.switch_states using [gathered, ↓begun, ↓taken, ↓ended]

noncomputable def parts₃ : result.RunParts := ⟨hostRows, portRows, gathered.2.1.summary, Reno.Whole.joined,
  gathered.2.1.observed_packets, gathered.2.1.departures, gathered.2.1.arrivals, none, v waiting, some sprayParts⟩

worker_call result₂ := result.run_result parts₃ using [parts₃, gathered, hostRows, portRows, Reno.Whole.joined,
  shuffled_nil, waiting, completing, via₅, via₄, timeout, sprayParts, v, rank₀, rank₆, flow, rememberedRows,
  cold, ↓begun, ↓taken, ↓ended]

theorem assembles : cpu.end.assemble_result heap timers compiled took₄.2.1.lps .Summary = ok (.Ok result₂) := by
  unfold cpu.end.assemble_result
  simp only [gathers_all, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parts₂,
    hostRows_eq, portRows_eq, v, Reno.Whole.joined_eq]
  exact run_bind result₂_eq rfl

end DispatchProof.Accept.Adaptive.Whole
