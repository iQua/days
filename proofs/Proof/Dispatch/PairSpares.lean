import Proof.Dispatch.Edges
import Proof.Dispatch.SelectiveSpares

/-! # What a timeout keeps of a queue pair

`any_spares` is the premise `spares` of the host timeout (`TimeoutOpen.lean`), for the four
transports. A live timeout goes back to the first byte that is not acknowledged. The pair keeps
its flow, its size and its token, its sequence numbers stay packet boundaries (`Edges.lean`),
and it is done only if all its data is acknowledged. `SelectiveSpares.lean` has the selective
transport. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes Edges FelProof.Live

/-- What a restart of the pacer keeps of a pair. -/
private abbrev Same (g g' : image.FlowGeneratorState) : Prop :=
  g'.flow = g.flow ∧ g'.bytes_emitted = g.bytes_emitted ∧ (Idle g' → Idle g)

/-! ## Go-back-N and HPCC -/

private theorem roce_open {r : image.RoceGenerator} : Holds (roce.armed_status r) (· ≠ .Finished) := by
  unfold roce.armed_status
  unwind
  all_goals simp

/-- `split` for a call that branches. -/
private theorem either {α : Type} {c : Prop} [Decidable c] {a b : Result α} {P : α → Prop}
    (yes : c → Holds a P) (no : ¬c → Holds b P) : Holds (if c then a else b) P := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem roce_rewound {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64} {back : Bool} :
    Holds (scalar.restart_roce_pacer g r now stop back) fun res => Same g res.2.1 := by
  unfold scalar.restart_roce_pacer
  dsimp only [core.mem.replace, uncurry]
  repeat' first
    | refine either (fun _ => ?_) fun _ => ?_
    | refine Holds.back fun _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | refine Holds.pure ?_
    | split
  all_goals first
    | exact ⟨rfl, rfl, id⟩
    | exact ⟨rfl, rfl, fun idle => by cases idle⟩

private theorem roce_same {g : image.FlowGeneratorState} {r : image.RoceGenerator} {flow : event.FlowId} {now stop : U64} :
    Holds (scalar.qp.timeout g r flow now stop) fun res => Same g res.2.1 := by
  unfold scalar.qp.timeout
  unwind
  all_goals first
    | exact ⟨rfl, rfl, id⟩
    | exact roce_rewound _ ‹scalar.restart_roce_pacer _ _ _ _ _ = ok _›

/-- The pair after the answer to the timeout. It is done only if all is acknowledged. -/
private theorem finishes {e : event.Event} {cls : U8} {tracked : Option Usize} {g : image.FlowGeneratorState}
    {r : image.RoceGenerator} {before : Option roce.RoceSenderView} (busy : ¬Idle g) :
    Holds (scalar.pfc.Response.finish .Timeout e cls tracked g r before) fun res =>
      res.2.flow = g.flow ∧ res.2.bytes_emitted = g.bytes_emitted ∧ res.2.kind = .Roce r ∧
        (Idle res.2 → r.pacer.total_bytes.val ≤ r.snd_una.val) := by
  intro res run
  unfold scalar.pfc.Response.finish at run
  obtain ⟨g1, settled, run⟩ := bound run
  unfold scalar.settle_roce_sender at settled
  obtain ⟨status, now, settled⟩ := bound settled
  obtain ⟨_, _, settled⟩ := bound settled
  obtain rfl := same settled
  have done : status = .Finished → r.pacer.total_bytes.val ≤ r.snd_una.val := by
    intro is
    unfold roce.settled_status at now
    split at now
    · rename_i all; scalar_tac
    · split at now
      · exact absurd is (roce_open _ now)
      · exact absurd ((same now).trans is) busy
  obtain ⟨⟨se, rp, remove⟩, choice, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain rfl := same run
  refine ⟨rfl, rfl, rfl, fun idle => done ?_⟩
  have idle : se.status = .Finished := idle
  split at choice
  · cases same choice; exact idle
  · obtain ⟨⟨gs, b⟩, st, choice⟩ := bound choice
    obtain ⟨_, _, choice⟩ := bound choice
    cases same choice
    have idle : gs = .Finished := idle
    dsimp only at st
    cases status <;> cases same st <;> first | rfl | cases idle

/-- **What a live Go-back-N timeout keeps.** -/
theorem roce_spares {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (alone : plain sel flow) (step : roceQp net flow pfc sel position g a (some new))
    (own : g.flow = flow) (counted : Counted sel g) : Spares sel g new := by
  have busy : ¬Idle g := anyQp_live (.inl ⟨alone, step⟩) own counted
  obtain ⟨r, kind, _, cls, row, ctrl, deadline, g1, r1, parked, record, _, _, late, finish, _, records, _⟩ := step
  subst own
  obtain ⟨back, absent⟩ : ∃ back, scalar.selective.find_sender_mut sel g.flow = ok (none, back) := by
    unfold scalar.selective.find_sender_mut
    cases sel with
    | none => exact ⟨_, rfl⟩
    | some state => dsimp only; rw [alone state rfl, bind_ok]; exact ⟨_, rfl⟩
  have tally := roce_tally counted kind absent
  have keeps : Edges.Keeps (Edges.roce r) (Edges.roce r1) := Edges.roce_timeout (r := { r with controller := ctrl }) tally.whole _ late
  obtain ⟨flow1, sent1, idle1⟩ := roce_same _ late
  obtain ⟨flow2, sent2, kind2, done⟩ := finishes (fun idle => busy (idle1 idle)) _ finish
  dsimp only at flow1 sent1 flow2 sent2 kind2 done
  rw [← flow1, ← flow2] at absent
  rw [Spares, records]
  refine ⟨?_, rfl, fun _ => id, roce_counted (r := r1) (tally.keeps keeps ⟨?_, done⟩) kind2 absent⟩
  · have fixed := keeps.fixed
    unfold fixedOf
    rw [kind, kind2, flow2, flow1]
    exact congrArg _ fixed
  · rw [sent2, sent1, keeps.total]; exact tally.counts.within

private theorem hpcc_open {q : hpcc.HpccGenerator} : Holds (scalar.hpcc.armed_status q) (· ≠ .Finished) := by
  unfold scalar.hpcc.armed_status
  unwind
  all_goals simp

private theorem hpcc_rewound {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} {back : Bool} :
    Holds (scalar.hpcc.restart_pacer g q now stop back) fun res => Same g res.2.1 := by
  unfold scalar.hpcc.restart_pacer
  unwind
  all_goals first
    | exact ⟨rfl, rfl, id⟩
    | exact ⟨rfl, rfl, fun idle => by cases idle⟩

/-- **What a live HPCC timeout keeps.** -/
theorem hpcc_spares {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (step : hpccQp net flow pfc sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  have busy : ¬Idle g := anyQp_live (.inr (.inr (.inl step))) own counted
  obtain ⟨q, kind, _, cls, deadline, q1, _, late, _, records, _⟩ := step
  have tally := hpcc_tally counted kind
  have keeps : Edges.Keeps (Edges.hpcc q) (Edges.hpcc q1) := Edges.hpcc_timeout tally.whole _ late
  have kept : new.generator.flow = g.flow ∧ new.generator.bytes_emitted = g.bytes_emitted ∧
      new.generator.kind = .Hpcc q1 ∧ (Idle new.generator → q1.pacer.total_bytes.val ≤ q1.snd_una.val) := by
    unfold scalar.hpcc.timeout at late
    obtain ⟨_, _, late⟩ := bound late
    obtain ⟨_, _, late⟩ := bound late
    obtain ⟨_, _, late⟩ := bound late
    split at late; swap
    · obtain ⟨_, back, late⟩ := bound late
      obtain ⟨_, rfl⟩ := Sizes.Holds.back' (P := fun v => ∃ e, v = .Err e) (fun e => ⟨e, rfl⟩) _ back
      cases same late
    obtain ⟨⟨r1, g1, q2⟩, restart, late⟩ := bound late
    obtain ⟨flow1, sent1, idle1⟩ := hpcc_rewound _ restart
    dsimp only at flow1 sent1 idle1
    simp only [uncurry] at late
    obtain ⟨_, _, late⟩ := bound late
    split at late; swap
    · obtain ⟨_, back, late⟩ := bound late
      obtain ⟨_, rfl⟩ := Sizes.Holds.back' (P := fun v => ∃ e, v = .Err e) (fun e => ⟨e, rfl⟩) _ back
      cases same late
    obtain ⟨g2, settled, late⟩ := bound late
    unfold scalar.hpcc.settle_sender at settled
    obtain ⟨status, now, settled⟩ := bound settled
    obtain ⟨_, _, settled⟩ := bound settled
    obtain rfl := same settled
    have late := same late
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at late
    obtain ⟨_, eq, rfl⟩ := late
    rw [← eq]
    refine ⟨flow1, sent1, rfl, fun idle => ?_⟩
    have idle : status = .Finished := idle
    unfold scalar.hpcc.settled_status at now
    split at now
    · rename_i all; scalar_tac
    · split at now
      · exact absurd idle (hpcc_open _ now)
      · exact absurd ((same now).trans idle) fun idle => busy (idle1 idle)
  obtain ⟨flow1, sent1, kind1, done⟩ := kept
  rw [Spares, records]
  refine ⟨?_, rfl, fun _ => id, hpcc_counted (q := q1) (tally.keeps keeps ⟨?_, done⟩) kind1⟩
  · have fixed := keeps.fixed
    unfold fixedOf
    rw [kind, kind1, flow1]
    exact congrArg _ fixed
  · rw [sent1, keeps.total]; exact tally.counts.within

/-! ## Swift -/

/-- What the pacer's restart keeps. -/
private theorem swift_schedules {q : image.SwiftGenerator} {next now stop : U64} {status : image.GeneratorStatus} :
    Holds (swift.maybe_schedule_pace q next status now stop) fun res => swift res.2.1 = swift q ∧
      ∀ t, res.1 = .Ok t → res.2.2.2 = .Finished → q.total_bytes.val ≤ q.snd_una.val := by
  unfold swift.maybe_schedule_pace
  split
  · refine Holds.bind fun status1 now => Holds.pure ⟨rfl, fun _ _ is => ?_⟩
    have is : status1 = .Finished := is
    unfold swift.settle_status at now
    split at now
    · rename_i all; scalar_tac
    · rw [is] at now; cases same now
  split
  · rename_i all; exact Holds.pure ⟨rfl, fun _ _ _ => by scalar_tac⟩
  unwind
  all_goals exact ⟨rfl, fun _ ok' is => by first | (cases ok'; done) | (cases is; done)⟩

private theorem swift_rewinds {q : image.SwiftGenerator} {sent next stop now : U64} {status : image.GeneratorStatus} :
    Holds (swift.on_timeout q sent next status stop now) fun res => ∀ t, res.1 = .Ok t →
      swift res.2.1 = swift { q with next_psn := q.snd_una } ∧
        (res.2.2.2 = .Finished → q.total_bytes.val ≤ q.snd_una.val) := by
  unfold swift.on_timeout
  unwind
  all_goals intro t ok'
  all_goals first
    | (cases ok'; done)
    | (obtain ⟨same', done⟩ := swift_schedules _ ‹swift.maybe_schedule_pace _ _ _ _ _ = ok _›
       exact ⟨same', done _ (went ‹_›)⟩)

/-- **What a live Swift timeout keeps.** -/
theorem swift_spares {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (step : swiftQp net flow pfc sel position g a (some new)) (counted : Counted sel g) :
    Spares sel g new := by
  obtain ⟨q, kind, _, out, q1, departs, status, late, rfl⟩ := step
  obtain ⟨counts, whole⟩ := swift_whole counted kind
  obtain ⟨same', done⟩ := swift_rewinds _ late out rfl
  have total : q1.total_bytes = q.total_bytes := congrArg Marks.total same'
  have una : q1.snd_una = q.snd_una := congrArg Marks.una same'
  have whole' : (swift q1).Whole := same' ▸ ⟨whole.una, whole.una⟩
  refine ⟨?_, rfl, fun _ => id, swift_counted (q := q1) ⟨?_, fun idle => ?_⟩ whole' rfl⟩
  · unfold fixedOf
    rw [kind]
    exact congrArg _ (congrArg Marks.fixed same')
  · rw [total]; exact counts.within
  · rw [total, una]; exact done idle

/-- **What a live timeout keeps, for each of the four transports.** -/
theorem any_spares {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (step : anyQp net flow pfc sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  rcases step with ⟨alone, step⟩ | step | step | step
  · exact roce_spares alone step own counted
  · exact selective_spares step own counted
  · exact hpcc_spares step own counted
  · exact swift_spares step counted

end DispatchProof.HostArm
