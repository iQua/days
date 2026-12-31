import Proof.Dispatch.TcpBurst

/-! # What a start of a sender with BBR does not change, whatever its counters are

The start writes the row of its flow and its own generator. So the flow of the generator stays, and the host has the same senders with BBR. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open RustTime.image (HostState TcpAckHeader)
open RustTime.scalar.host.bbr (Step)
open BbrProof BbrProof.Host
open HostArm (scores tickersOf WithBbr)

variable {src : Source} {host host' : HostState} {pos : Usize} {step : Step}

private theorem closing_tables {a : Rows} {live : Replies} {gen : Generator}
    {sup : Option scalar.SupersededTimer} {completed : Option TcpAckHeader} {g : Tcp} {b : Board} {row : BbrProof.Row} {out : alloc.vec.Vec sack.Segment}
    (run : closing src host pos a live gen sup completed g b row out = ok (.Ok step, host')) :
    ∃ gen' u b' row' next sourced, host' = place src host pos a live gen' b' row' next sourced ∧ gen'.kind = .Tcp u ∧ gen'.flow = gen.flow ∧
      host.next_payload_seq.val ≤ next.val ∧ ∀ p ∈ step.plan.packets.val, ∃ id s, Carries src id s p := by
  unfold closing at run
  obtain ⟨⟨o3, row2⟩, -, run⟩ := Completion.bound run
  dsimp only at run
  obtain ⟨⟨row3, departure⟩, -, run⟩ := Completion.bound run
  try dsimp only at run
  obtain ⟨⟨result, gen1, g1, i⟩, call, run⟩ := Completion.bound run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
  have sent := attempts_spec call
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨result, g2⟩, -, run⟩ := Completion.bound run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok timer =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨gs, -, run⟩ := Completion.bound run
  simp only [scalar.tcp.store, lift, bind_ok] at run
  obtain ⟨result, -, run⟩ := Completion.bound run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sourced =>
  simp only [bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  refine ⟨_, _, _, _, _, _, run.2.symm, rfl, congrArg (·.flow) sent.generator, by have := sent.advance; omega, fun p mem => ?_⟩
  rw [← run.1] at mem
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  have fits := sent.length ▸ inside
  obtain ⟨q, here, carries⟩ := sent.packet i _ (List.getElem?_eq_getElem fits)
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans here)
  exact ⟨_, _, carries⟩

/-- **The start keeps the flow of its generator and the senders with BBR**, no packet number is used twice, and each packet is one of the
    flow. The host has this sender alone. -/
theorem start_tables {g g' : Generator} {next next' sourced sourced' : U64} {o o' : HostArm.Scores} (own : g.flow = src.flow)
    (run : scalar.host.bbr.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    g'.flow = g.flow ∧ (∃ u, g'.kind = .Tcp u) ∧ (tickersOf o').map (·.1) = (tickersOf o).map (·.1) ∧ next.val ≤ next'.val ∧
      ∀ p ∈ step.plan.packets.val, ∃ id s, Carries src id s p := by
  obtain ⟨gen, t, first, kind⟩ := ran_sender run
  obtain rfl : g = gen := by simpa [TcpTimeout.lone] using first
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran first own kind run
  rw [start_eq at'] at run
  obtain ⟨⟨u, b, row, out⟩, -, run⟩ := Completion.bound run
  simp only [uncurry] at run
  obtain ⟨gen', u', b', row', cursor, count, eq, kind', flow, more, carries⟩ := closing_tables run
  have seq : next' = cursor := congrArg (fun h : HostState => h.next_payload_seq) eq
  have gens := congrArg (fun h : HostState => h.generators.val) eq
  have table := congrArg (fun h : HostState => tickersOf (scores h.tcp_receivers)) eq
  obtain rfl : g' = gen' := by simpa [TcpTimeout.lone, place, alloc.vec.Vec.set_val_eq] using gens
  refine ⟨flow, ⟨u', kind'⟩, ?_, by rw [seq]; exact more, carries⟩
  obtain ⟨tab, has, entries⟩ := at'.bbr
  have mode := at'.mode
  change HostArm.scored o = _ at mode
  have old : tickersOf o = tab.senders.entries.map fun e => (e.1, e.2.token) := by
    rw [← HostArm.scores_scored o, mode]
    simp [tickersOf, scores, has]
  simp only [TcpTimeout.lone, HostArm.scores_scored] at table
  rw [table, old, entries]
  simp [BbrProof.Host.place, BbrProof.Host.tableOf, tickersOf, scores, has]

end DispatchProof.BbrCall
