import Proof.Pfc.ForecastDirection

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast

/-- Ordinary dense flow lookup, resident grouping and route position
inventory. Counts include executable residents, fresh packets, retries
and transport replies, without a PFC filter. -/
abbrev Counts := FlowDescriptor × U64 × U64
abbrev Flows (F : Type) := core.ops.function.Fn F Usize Counts
abbrev Groups (G R : Type) := core.ops.function.Fn G FlowId R

structure Motion where
  flow : Usize → Counts
  residents : FlowId → List PacketDescriptor
  position : PayloadId → PacketPosition

structure Reads {R F G S : Type} (next : Packets R) (row : Flows F) (group : Groups G R)
    (index : Positions S) (flows : F) (groups : G) (ctx : S) (v : Motion) : Prop where
  flow : ∀ i triple, row.call flows i = ok triple → triple = v.flow i
  packets : ∀ f it, group.call groups f = ok it → Enumerates next it (v.residents f)
  position : ∀ id, index.call ctx id = ok (v.position id)

def Motion.rows (v : Motion) (link : LinkId) (i : Usize) (data : Bool) : List Traffic :=
  let (f, n, r) := v.flow i
  demand v.position link f data (if data then n else r) (v.residents f.id)

theorem packet_add {x y z : U64}
    (run : add_packet_count x y = ok (.Ok (), z)) : z.val = x.val + y.val := by
  have checked := U64.checked_add_bv_spec x y
  cases sum : U64.checked_add x y with
  | none =>
    simp [add_packet_count, lift, sum, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | some total =>
    rw [sum] at checked
    simp [add_packet_count, lift, sum, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch] at run
    rw [← run]
    exact checked.2.1

private theorem doubled {x y : U64}
    (run : (do
      let o ← lift (U64.checked_mul x 2#u64)
      let r ← core.option.Option.ok_or o CountError.Frames
      ok r) = ok (core.result.Result.Ok y)) : y.val = 2 * x.val := by
  have checked := U64.checked_mul_bv_spec x 2#u64
  cases result : U64.checked_mul x 2#u64 with
  | none => simp [result, lift, core.option.Option.ok_or] at run
  | some total =>
    rw [result] at checked
    simp [result, lift, core.option.Option.ok_or] at run
    rw [← run, checked.2.1, Nat.mul_comm]
    rfl

variable {R F G S : Type} {next : Packets R} {row : Flows F} {group : Groups G R}
  {index : Positions S} {flows : F} {groups : G} {ctx : S} {v : Motion}
  {m : PfcIngressState} {before after : Flags} {frames : U64}

private theorem entry {f : FlowDescriptor} {n r : U64} {forward reverse : Bool}
    (reads : Reads next row group index flows groups ctx v)
    (run : contribution next group index m before (f, n, r) (forward, reverse) groups ctx =
      ok (.Ok frames, after)) :
    let traffic :=
      (if forward then demand v.position m.controlled_link f true n (v.residents f.id) else []) ++
      (if reverse then demand v.position m.controlled_link f false r (v.residents f.id) else [])
    Marked m.xoff_threshold_bytes before after traffic ∧
      frames.val = 2 * charge m.xoff_threshold_bytes traffic := by
  unfold contribution at run
  obtain ⟨⟨mid, flow, data⟩, step, run⟩ := bound run
  let first := if forward then demand v.position m.controlled_link f true n (v.residents f.id)
    else []
  have forwardCount : flow = f ∧ Marked m.xoff_threshold_bytes before mid first ∧
      data.val = charge m.xoff_threshold_bytes first := by
    unfold first
    split at step
    case isTrue yes =>
      obtain ⟨it, lookup, step⟩ := bound step
      obtain ⟨⟨total, active⟩, call, done⟩ := bound step
      simp only [uncurry, ok.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl, rfl⟩ := done
      rw [ite_eq_left yes]
      exact ⟨rfl, direction reads.position (reads.packets _ _ lookup) call⟩
    case isFalse no =>
      simp only [ok.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      rw [ite_eq_right no]
      exact ⟨rfl, marked_nil _ _, rfl⟩
  obtain ⟨same, marked, number⟩ := forwardCount
  simp only [uncurry, same] at run
  split at run
  case isTrue yes =>
    obtain ⟨it, lookup, run⟩ := bound run
    obtain ⟨⟨replies, active⟩, call, run⟩ := bound run
    obtain ⟨reverseMarked, reverseCount⟩ := direction reads.position (reads.packets _ _ lookup) call
    simp only [uncurry] at run
    obtain ⟨⟨status, total⟩, sum, run⟩ := bound run
    cases status with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok u =>
      have added := packet_add sum
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨o, result, run⟩ := bound run
      obtain ⟨answer, classify, run⟩ := bound run
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp run
      have twice : frames.val = 2 * total.val := doubled (by rw [result, bind_ok, classify, bind_ok])
      simp only [yes, ↓reduceIte, charge_append]
      exact ⟨marked.append reverseMarked, by rw [twice, added, number, reverseCount]⟩
  case isFalse no =>
    obtain ⟨o, result, run⟩ := bound run
    obtain ⟨answer, classify, run⟩ := bound run
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp run
    have twice : frames.val = 2 * data.val := doubled (by rw [result, bind_ok, classify, bind_ok])
    simp only [ite_eq_right no, List.append_nil]
    exact ⟨marked, by rw [twice, number]⟩

theorem contribution_exact {i : Usize} {forward reverse : Bool} {triple : Counts}
    (reads : Reads next row group index flows groups ctx v)
    (selected : row.call flows i = ok triple)
    (run : contribution next group index m before triple (forward, reverse) groups ctx =
      ok (.Ok frames, after)) :
    let traffic := (if forward then v.rows m.controlled_link i true else []) ++
      (if reverse then v.rows m.controlled_link i false else [])
    Marked m.xoff_threshold_bytes before after traffic ∧
      frames.val = 2 * charge m.xoff_threshold_bytes traffic := by
  obtain ⟨f, n, r⟩ := triple
  simpa only [Motion.rows, ← reads.flow _ _ selected, Bool.false_eq_true, ↓reduceIte] using
    entry reads run

end PfcControl.Validated.Forecast
