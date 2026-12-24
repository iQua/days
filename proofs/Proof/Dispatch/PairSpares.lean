import Proof.Dispatch.PairTick
import Proof.Dispatch.SelectiveSpares

/-! # What a timer keeps of a queue pair

A timeout and a tick end with `settle`, which finds the next turn of the pair. Before that a timeout goes back to the first
byte that is not acknowledged, and a tick only releases the pacer. So a pair keeps its flow, its size and its token, its
sequence numbers stay packet boundaries (`Edges.lean`), and it is done exactly if all its data is acknowledged. `any_spares`
says this of the four timeouts, and `tick_spares` of the tick. `SelectiveSpares.lean` has the selective transport. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes FelProof.Live

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The counters after `settle` -/

variable {sel : Option roce_selective.HostSelectiveRoceState} {g g0 g1 : image.FlowGeneratorState} {tick due : Option U64}

/-- **`settle` keeps the counters.** It may start from `g0`, which has the flow of `g` and sent no more than the total. -/
theorem Settles.counts {total una una' : Nat} {more : Prop} (S : Settles (total ≤ una') more g0 g1)
    (counts : Counts (Idle g) g.bytes_emitted.val una total) (grows : una ≤ una')
    (bytes : g.bytes_emitted.val ≤ total → g0.bytes_emitted.val ≤ total) (idle : Idle g0 → Idle g) :
    Counts (Idle g1) g1.bytes_emitted.val una' total ∧ (Idle g → Idle g1) :=
  ⟨⟨by rw [S.bytes]; exact bytes counts.within, fun done => (S.just done).elim id fun old => (counts.all (idle old)).trans grows⟩,
    fun old => S.done ((counts.all old).trans grows)⟩

/-- **A Go-back-N pair that settled.** -/
theorem roce_kept {r r1 : image.RoceGenerator} {back} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (absent : scalar.selective.find_sender_mut sel g.flow = ok (none, back)) (keeps : Edges.Keeps (Edges.roce r) (Edges.roce r1))
    (una : r1.snd_una = r.snd_una) (kind1 : g1.kind = .Roce r1) 
    (S : Settles (r1.pacer.total_bytes.val ≤ r1.snd_una.val) (r1.next_psn.val < r1.pacer.total_bytes.val) g0 g1)
    (flow : g0.flow = g.flow) (bytes : g.bytes_emitted.val ≤ r.pacer.total_bytes.val → g0.bytes_emitted.val ≤ r.pacer.total_bytes.val)
    (idle : Idle g0 → Idle g) : Spares sel g ⟨g1, sel, tick, due⟩ := by
  have tally := Edges.roce_tally counted kind absent
  have flow1 : g1.flow = g.flow := S.flow.trans flow
  have total : r1.pacer.total_bytes = r.pacer.total_bytes := keeps.total
  have ready := S.ready
  rw [total] at S
  obtain ⟨counts, rests⟩ := S.counts tally.counts (Nat.le_of_eq (congrArg (·.val) una.symm)) bytes idle
  refine ⟨?_, rfl, fun _ => id, Edges.roce_counted (tally.keeps keeps (by rw [keeps.total]; exact counts)) kind1 (flow1 ▸ absent) ready, rests⟩
  unfold fixedOf
  rw [kind, kind1, flow1]
  exact congrArg _ keeps.fixed

/-- **An HPCC pair that settled.** -/
theorem hpcc_kept {q q1 : hpcc.HpccGenerator} (counted : Counted sel g) (kind : g.kind = .Hpcc q)
    (keeps : Edges.Keeps (Edges.hpcc q) (Edges.hpcc q1)) (una : q1.snd_una = q.snd_una) (kind1 : g1.kind = .Hpcc q1)
    (S : Settles (q1.pacer.total_bytes.val ≤ q1.snd_una.val) (q1.next_psn.val < q1.pacer.total_bytes.val) g0 g1)
    (flow : g0.flow = g.flow) (bytes : g.bytes_emitted.val ≤ q.pacer.total_bytes.val → g0.bytes_emitted.val ≤ q.pacer.total_bytes.val)
    (idle : Idle g0 → Idle g) : Spares sel g ⟨g1, sel, tick, due⟩ := by
  have tally := Edges.hpcc_tally counted kind
  have total : q1.pacer.total_bytes = q.pacer.total_bytes := keeps.total
  have ready := S.ready
  rw [total] at S
  obtain ⟨counts, rests⟩ := S.counts tally.counts (Nat.le_of_eq (congrArg (·.val) una.symm)) bytes idle
  refine ⟨?_, rfl, fun _ => id, Edges.hpcc_counted (tally.keeps keeps (by rw [keeps.total]; exact counts)) kind1 ready, rests⟩
  unfold fixedOf
  rw [kind, kind1, S.flow.trans flow]
  exact congrArg _ keeps.fixed

/-- **A Swift pair that settled.** -/
theorem swift_kept {q q1 : image.SwiftGenerator} (counted : Counted sel g) (kind : g.kind = .Swift q)
    (keeps : Edges.Keeps (Edges.swift q) (Edges.swift q1)) (una : q1.snd_una = q.snd_una) (kind1 : g1.kind = .Swift q1)
    (S : Settles (q1.total_bytes.val ≤ q1.snd_una.val) (q1.next_psn.val < q1.total_bytes.val) g0 g1)
    (flow : g0.flow = g.flow) (bytes : g.bytes_emitted.val ≤ q.total_bytes.val → g0.bytes_emitted.val ≤ q.total_bytes.val)
    (idle : Idle g0 → Idle g) : Spares sel g ⟨g1, sel, tick, due⟩ := by
  obtain ⟨old, _⟩ := Edges.swift_whole counted kind
  have total : q1.total_bytes = q.total_bytes := keeps.total
  have ready := S.ready
  rw [total] at S
  obtain ⟨counts, rests⟩ := S.counts old (Nat.le_of_eq (congrArg (·.val) una.symm)) bytes idle
  refine ⟨?_, rfl, fun _ => id, Edges.swift_counted (by rw [total]; exact counts) keeps.whole kind1 ready, rests⟩
  unfold fixedOf
  rw [kind, kind1, S.flow.trans flow]
  exact congrArg _ keeps.fixed

/-! ## The timeouts -/

/-- `anyQp` says that the host has no selective record of a Go-back-N pair. -/
theorem plain.absent {flow : event.FlowId} (alone : plain sel flow) :
    ∃ back, scalar.selective.find_sender_mut sel flow = ok (none, back) := by
  unfold scalar.selective.find_sender_mut
  cases sel with
  | none => exact ⟨_, rfl⟩
  | some state => dsimp only; rw [alone state rfl, bind_ok]; exact ⟨_, rfl⟩

variable {net : image.SimulationImage} {flow : event.FlowId} {position : Usize} {a : Raw} {new : Renewal}

/-- **What a live Go-back-N timeout keeps.** -/
theorem roce_spares (alone : plain sel flow) (step : roceQp net flow sel position g a (some new))
    (own : g.flow = flow) (counted : Counted sel g) : Spares sel g new := by
  obtain ⟨r, kind, _, row, ctrl, deadline, r1, _, late, records, _⟩ := step
  subst own
  obtain ⟨back, absent⟩ := alone.absent
  have keeps : Edges.Keeps (Edges.roce r) (Edges.roce r1) :=
    Edges.roce_timeout (r := { r with controller := ctrl }) (Edges.roce_tally counted kind absent).whole _ late
  unfold scalar.qp.timeout at late
  obtain ⟨_, _, late⟩ := bound late
  obtain ⟨res, _, late⟩ := bound late
  cases res with
  | Err e => simp at late
  | Ok due =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at late
  obtain ⟨⟨res, g1, r2⟩, settle, late⟩ := bound late
  cases res with
  | Err e => simp [uncurry] at late
  | Ok t =>
  simp only [bind_ok, uncurry] at late
  obtain ⟨g', s', t', d'⟩ := new
  dsimp only at records late
  subst records
  have e := same late
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨_, rfl, rfl⟩ := e
  obtain ⟨armed, rfl, kind1, S⟩ := roce_settles settle
  exact roce_kept counted kind absent keeps rfl kind1 S rfl id id

/-- **What a live HPCC timeout keeps.** -/
theorem hpcc_spares (step : hpccQp net flow sel position g a (some new)) (counted : Counted sel g) : Spares sel g new := by
  obtain ⟨q, kind, _, deadline, q1, late, records, _⟩ := step
  have keeps : Edges.Keeps (Edges.hpcc q) (Edges.hpcc q1) := Edges.hpcc_timeout (Edges.hpcc_tally counted kind).whole _ late
  unfold scalar.hpcc.timeout at late
  obtain ⟨_, _, late⟩ := bound late
  obtain ⟨res, _, late⟩ := bound late
  cases res with
  | Err e => simp at late
  | Ok due =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at late
  obtain ⟨⟨res, g1, q2⟩, settle, late⟩ := bound late
  cases res with
  | Err e => simp [uncurry] at late
  | Ok t =>
  simp only [bind_ok, uncurry] at late
  obtain ⟨g', s', t', d'⟩ := new
  dsimp only at records late
  subst records
  have e := same late
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨_, rfl, rfl⟩ := e
  obtain ⟨armed, rfl, kind1, S⟩ := hpcc_settles settle
  exact hpcc_kept counted kind keeps rfl kind1 S rfl id id

private theorem swift_una {q : image.SwiftGenerator} {now : U64} :
    Holds (swift.on_timeout q now) fun res => res.2.snd_una = q.snd_una := by
  unfold swift.on_timeout
  unwind
  all_goals rfl

/-- **What a live Swift timeout keeps.** -/
theorem swift_spares (step : swiftQp net flow sel position g a (some new)) (counted : Counted sel g) : Spares sel g new := by
  obtain ⟨q, kind, _, q1, late, records, _⟩ := step
  have keeps : Edges.Keeps (Edges.swift q) (Edges.swift q1) := Edges.swift_timeout (Edges.swift_whole counted kind).2 _ late
  unfold scalar.swift.timeout at late
  obtain ⟨⟨res, q2⟩, expire, late⟩ := bound late
  dsimp only [uncurry] at late
  cases res with
  | Err e => obtain ⟨_, _, late⟩ := bound late; cases same late
  | Ok _ =>
  have una := swift_una _ expire
  obtain ⟨g', s', t', d'⟩ := new
  dsimp only at una records late
  subst records
  obtain ⟨armed, rfl, kind1, S⟩ := swift_settles late
  exact swift_kept counted kind keeps una kind1 S rfl id id

/-- **What a live timeout keeps, for each of the four transports.** -/
theorem any_spares (step : anyQp net flow sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  rcases step with ⟨alone, step⟩ | step | step | step
  · exact roce_spares alone step own counted
  · exact selective_spares step own counted
  · exact hpcc_spares step counted
  · exact swift_spares step counted

/-! ## The tick -/

/-- A search that finds no record changes none. -/
theorem unchanged {back} (absent : scalar.selective.find_sender_mut sel flow = ok (none, back)) : back none = sel := by
  unfold scalar.selective.find_sender_mut at absent
  cases sel with
  | none => cases same absent; rfl
  | some state =>
    dsimp only at absent
    obtain ⟨o, _, absent⟩ := bound absent
    cases o with
    | none => cases same absent; rfl
    | some p => obtain ⟨_, _, absent⟩ := bound absent; cases same absent

/-- **What a tick keeps**, for each of the four transports. -/
theorem tick_spares (step : tickQp net flow sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  obtain ⟨new', cls, rows, e, _, run, _⟩ := step
  cases e
  obtain ⟨g1, sel1, tick, due⟩ := new
  dsimp only at run
  subst own
  unfold scalar.host.pair.tick at run
  cases kind : g.kind <;> simp only [kind] at run
  case Roce r =>
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨o, back⟩, found, run⟩ := bound run
    dsimp only [uncurry] at run
    cases o with
    | none =>
      obtain ⟨⟨res, g2, r2, rows2⟩, ran, run⟩ := bound run
      dsimp only [uncurry] at run
      have e := same run
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, _⟩ := e
      unfold scalar.host.pair.go_back_n_tick at ran
      obtain ⟨before, _, ran⟩ := bound ran
      obtain ⟨⟨se, b⟩, freed, ran⟩ := bound ran
      dsimp only [uncurry] at ran
      obtain ⟨⟨o, ctrl⟩, _, ran⟩ := bound ran
      dsimp only [uncurry] at ran
      obtain ⟨⟨res, g3, r3⟩, settle, ran⟩ := bound ran
      cases res with
      | Err e => simp [uncurry] at ran
      | Ok t =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at ran
      obtain ⟨_, _, ran⟩ := bound ran
      cases same ran
      cases same freed
      obtain ⟨armed, rfl, kind1, S⟩ := roce_settles settle
      rw [unchanged found]
      exact roce_kept (r1 := { r with controller := ctrl, pacer_armed := armed }) counted kind found
        ⟨rfl, id, rfl, rfl, (Edges.roce_tally counted kind found).whole⟩ rfl kind1 S rfl id nofun
    | some s =>
      obtain ⟨⟨res, g2, r2, rows2⟩, ran, run⟩ := bound run
      dsimp only [uncurry] at run
      have e := same run
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, _⟩ := e
      unfold scalar.host.pair.selective_tick at ran
      obtain ⟨before, _, ran⟩ := bound ran
      obtain ⟨⟨se, b⟩, freed, ran⟩ := bound ran
      dsimp only [uncurry] at ran
      obtain ⟨b1, _, ran⟩ := bound ran
      obtain ⟨⟨s1, frozen⟩, choose, ran⟩ := bound ran
      dsimp only [uncurry] at ran
      obtain ⟨⟨o, ctrl⟩, _, ran⟩ := bound ran
      dsimp only [uncurry] at ran
      obtain ⟨⟨res, g3, r3⟩, settle, ran⟩ := bound ran
      cases res with
      | Err e => simp [uncurry] at ran
      | Ok t =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at ran
      obtain rfl : s = s1 := by
        split at choose <;> (cases same choose; rfl)
      obtain ⟨rfl, rfl⟩ : t = tick ∧ g3 = g2 := by
        cases before with
        | none => cases same ran; exact ⟨rfl, rfl⟩
        | some _ =>
          obtain ⟨_, _, ran⟩ := bound ran
          obtain ⟨_, _, ran⟩ := bound ran
          cases same ran; exact ⟨rfl, rfl⟩
      cases same freed
      obtain ⟨armed, rfl, kind1, S⟩ := selective_settles settle
      exact selective_kept (r1 := { r with controller := ctrl, pacer_armed := armed }) counted kind found
        ⟨rfl, rfl, rfl, rfl, le_refl _, id, id⟩ rfl kind1 S rfl nofun
  case Swift q =>
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
    dsimp only [uncurry] at run
    obtain ⟨⟨res, g3, q3⟩, settle, run⟩ := bound run
    cases res with
    | Err e => simp [uncurry] at run
    | Ok t =>
    simp only [bind_ok, uncurry, tickContext, Bool.false_eq_true, ite_false] at run
    have e := same run
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl, rfl, _⟩ := e
    cases same freed
    obtain ⟨armed, rfl, kind1, S⟩ := swift_settles settle
    exact swift_kept (q1 := { q with pacer_armed := armed }) counted kind ⟨rfl, id, rfl, rfl, (Edges.swift_whole counted kind).2⟩ rfl
      kind1 S rfl id nofun
  case Hpcc q =>
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
    dsimp only [uncurry] at run
    obtain ⟨⟨res, g3, q3⟩, settle, run⟩ := bound run
    dsimp only [uncurry] at run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, _⟩ := e
    cases same freed
    obtain ⟨armed, rfl, kind1, S⟩ := hpcc_settles settle
    exact hpcc_kept (q1 := { q with pacer_armed := armed }) counted kind
      ⟨rfl, id, rfl, rfl, (Edges.hpcc_tally counted kind).whole⟩ rfl kind1 S rfl id nofun
  all_goals
    obtain ⟨_, _, run⟩ := bound run
    cases same run

/-- Only a queue pair has a tick. -/
theorem tick_pair {out : Option Renewal} (step : tickQp net flow sel position g a out) : ∀ t, g.kind ≠ .Tcp t := by
  intro t kind
  obtain ⟨new, cls, rows, _, _, run, _⟩ := step
  unfold scalar.host.pair.tick at run
  simp only [kind] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run

end DispatchProof.HostArm
