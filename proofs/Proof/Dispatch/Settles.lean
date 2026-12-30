import Proof.Dispatch.Edges
import Proof.Card.Decide

/-! # What `settle` keeps of a queue pair

After feedback, a timeout or a frame, each transport asks `card::decide` when its pair looks at its next turn, and stores
the answer in the pair (`settle`). This changes only the pair's place at its pacer. The pair is done if the transport has
nothing more to send, and in no other case. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## Paths through a call -/

/-- The result of a choice between two values. -/
theorem branched {α : Type} {c : Prop} [Decidable c] {x y z : α} (run : (if c then ok x else ok y) = ok z) :
    z = if c then x else y := by
  split at run <;> (cases same run; simp [*])

/-- The deadline of a new timer is the sum of the time and of the timeout. -/
theorem timer_sum {now rto due : U64} {o : Option U64} {E : Type} {e : E} {res}
    (sum : lift (U64.checked_add now rto) = ok o) (some' : core.option.Option.ok_or o e = ok res)
    (go : core.result.Result.Insts.CoreOpsTry.branch res = ok (.Continue due)) : due.val = now.val + rto.val := by
  cases res with
  | Err e => simp at go
  | Ok v =>
    cases same go
    cases o with
    | none => simp [core.option.Option.ok_or] at some'
    | some w =>
      cases same some'
      exact Sizes.plus (same sum)

/-- Which way a test went. -/
private theorem splits {T : Type} {c : Prop} [Decidable c] {l r : T} {z : T} (run : (if c then l else r) = z) :
    c ∧ l = z ∨ ¬c ∧ r = z := by
  split at run
  · exact .inl ⟨‹_›, run⟩
  · exact .inr ⟨‹_›, run⟩

/-! ## The decision of the card -/

/-- A pair is marked as done exactly when its transport is finished. -/
theorem decide_idle {T : Type} {inst : core.ops.function.FnOnce T Unit (Option U64)} {flow : event.FlowId}
    {next next' : image.ScheduledEmission} {armed armed' : Bool} {need : scalar.card.Need} {turn : T} {latest byNs stop : U64}
    {tick : Option U64} (run : scalar.card.decide inst flow next armed need turn latest byNs stop = ok (.Ok tick, next', armed')) :
    (need = .Finished → next'.status = .Finished) ∧ (next'.status = .Finished → need = .Finished ∨ next.status = .Finished) := by
  unfold scalar.card.decide at run
  cases need with
  | Finished => cases same run; exact ⟨fun _ => rfl, fun _ => .inl rfl⟩
  | Exhausted => cases same run; exact ⟨nofun, nofun⟩
  | Rest =>
    refine ⟨nofun, fun over => .inr ?_⟩
    dsimp only at run
    split at run
    · cases same run; exact over
    · obtain ⟨b, _, run⟩ := bound run
      split at run
      · cases same run; cases over
      · cases same run; exact over
  | Send =>
    refine ⟨nofun, fun over => .inr ?_⟩
    dsimp only at run
    obtain ⟨b, _, run⟩ := bound run
    split at run
    · cases same run; exact over
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | none => simp at run
    | some t =>
    dsimp only at run
    split at run
    · cases same run; cases over
    obtain ⟨t', _, run⟩ := bound run
    split at run
    · cases same run; cases over
    · cases same run; cases over

/-- A pair that comes from the decision and waits at the card has a frame to send. -/
theorem decide_ready {T : Type} {inst : core.ops.function.FnOnce T Unit (Option U64)} {flow : event.FlowId}
    {next next' : image.ScheduledEmission} {armed armed' : Bool} {need : scalar.card.Need} {turn : T} {latest byNs stop : U64}
    {tick : Option U64} (run : scalar.card.decide inst flow next armed need turn latest byNs stop = ok (.Ok tick, next', armed'))
    (waits : next'.status = .Scheduled) (free : armed' = false) : need = .Send := by
  subst free
  unfold scalar.card.decide at run
  cases need with
  | Finished => cases same run; cases waits
  | Exhausted => cases same run; cases waits
  | Send => rfl
  | Rest =>
    exfalso
    dsimp only at run
    split at run
    · rename_i on; cases same run; cases on
    · obtain ⟨b, differs, run⟩ := bound run
      split at run
      · cases same run; cases waits
      · rename_i stopped
        cases same run
        obtain rfl : b = false := by simpa using stopped
        rw [CardProof.status_ne, waits] at differs
        exact absurd (same differs) (by simp [CardProof.statusOf])

/-- What `card::waits` says of a queue pair. -/
theorem waits_free {g : image.FlowGeneratorState} (waits : scalar.card.waits g = ok true) :
    g.next_emission.status = .Scheduled ∧ (∀ r, g.kind = .Roce r → r.pacer_armed = false) ∧
      (∀ q, g.kind = .Hpcc q → q.pacer_armed = false) ∧ ∀ q, g.kind = .Swift q → q.pacer_armed = false := by
  unfold scalar.card.waits at waits
  cases kind : g.kind <;> rw [kind] at waits <;> try (cases same waits)
  all_goals
    dsimp only at waits
    split at waits
    · cases same waits
    rename_i free
    rw [CardProof.status_eq] at waits
    have status := of_decide_eq_true (same waits)
    refine ⟨CardProof.statusOf_inj.mp status, ?_, ?_, ?_⟩ <;> intro _ is <;> cases is <;> simpa using free

/-- **What `settle` keeps.** `over` says that the transport of the pair is finished, and `more` that it has data left. -/
structure Settles (over more : Prop) (g g' : image.FlowGeneratorState) : Prop where
  flow : g'.flow = g.flow
  bytes : g'.bytes_emitted = g.bytes_emitted
  done : over → Idle g'
  just : Idle g' → over ∨ Idle g
  ready : scalar.card.waits g' = ok true → more

/-! ## Go-back-N -/

theorem roce_need {r : image.RoceGenerator} {need : scalar.card.Need} (run : roce.need r = ok need) :
    need = .Finished ↔ r.pacer.total_bytes.val ≤ r.snd_una.val := by
  unfold roce.need at run
  split at run
  · rename_i all; cases same run; simpa using all
  · rename_i more
    have more : ¬r.pacer.total_bytes.val ≤ r.snd_una.val := by simpa using more
    refine iff_of_false ?_ more
    split at run
    · cases same run; nofun
    · obtain ⟨b, _, run⟩ := bound run
      cases b <;> cases same run <;> nofun

/-- A sender that can send has data left. -/
theorem roce_more {r : image.RoceGenerator} {need : scalar.card.Need} (run : roce.need r = ok need) (sends : need = .Send) :
    r.next_psn.val < r.pacer.total_bytes.val := by
  subst sends
  unfold roce.need at run
  rcases splits run with ⟨_, run⟩ | ⟨_, run⟩
  · cases same run
  rcases splits run with ⟨_, run⟩ | ⟨left, _⟩
  · cases same run
  · simpa [UScalar.le_equiv] using left

/-- `decide` and `install`, which Go-back-N and selective repeat share. -/
private theorem decided {g g1 g2 : image.FlowGeneratorState} {r r1 : image.RoceGenerator} {need : scalar.card.Need} {byNs stop : U64}
    {tick : Option U64} {over more : Prop} (means : need = .Finished ↔ over) (left : need = .Send → more)
    (run : scalar.qp.decide g r need byNs stop = ok (.Ok tick, g1, r1)) (store : scalar.qp.install g1 r1 = ok g2) :
    ∃ armed, r1 = { r with pacer_armed := armed } ∧ g2.kind = .Roce r1 ∧ Settles over more g g2 := by
  unfold scalar.qp.decide at run
  obtain ⟨⟨res, se, armed⟩, decide', run⟩ := bound run
  dsimp only [uncurry] at run
  have run := same run
  simp only [Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  unfold scalar.qp.install at store
  obtain ⟨_, _, store⟩ := bound store
  cases same store
  obtain ⟨over', back⟩ := decide_idle decide'
  refine ⟨armed, rfl, rfl, rfl, rfl, fun done => over' (means.2 done), fun idle => (back idle).imp_left means.1, fun waits => ?_⟩
  obtain ⟨status, free, _⟩ := waits_free waits
  exact left (decide_ready decide' status (free _ rfl))

/-- **`settle` of Go-back-N.** -/
theorem roce_settles {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {byNs stop : U64} {tick : Option U64}
    (run : scalar.qp.settle g r byNs stop = ok (.Ok tick, g', r')) :
    ∃ armed, r' = { r with pacer_armed := armed } ∧ g'.kind = .Roce r' ∧
      Settles (r.pacer.total_bytes.val ≤ r.snd_una.val) (r.next_psn.val < r.pacer.total_bytes.val) g g' := by
  unfold scalar.qp.settle at run
  obtain ⟨need, needs, run⟩ := bound run
  obtain ⟨⟨res, g1, r1⟩, decide', run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨g2, install, run⟩ := bound run
  cases same run
  exact decided (roce_need needs) (roce_more needs) decide' install

/-! ## Selective repeat -/

/-- The selective transport is finished if the receiver has every packet. -/
def Received (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) : Prop :=
  roce_selective.is_complete r s = ok true

/-- The receiver has every packet, by the count of packets. -/
theorem received_iff {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} :
    Received r s ↔ ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧ n.val ≤ s.una_ord.val := by
  unfold Received roce_selective.is_complete
  constructor
  · intro run
    obtain ⟨n, count, all⟩ := bound run
    exact ⟨n, count, by simpa using same all⟩
  · rintro ⟨n, count, all⟩
    rw [count, bind_ok]
    exact congrArg ok (decide_eq_true all)

theorem selective_need {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {need : scalar.card.Need}
    (run : roce_selective.need r s = ok need) : need = .Finished ↔ Received r s := by
  unfold roce_selective.need at run
  obtain ⟨b, whole, run⟩ := bound run
  unfold Received
  rw [whole]
  cases b with
  | true => cases same run; simp
  | false =>
    refine iff_of_false ?_ (by simp)
    simp only [Bool.false_eq_true, ite_false] at run
    split at run
    · cases same run; nofun
    · obtain ⟨b1, _, run⟩ := bound run
      split at run
      · obtain ⟨b2, _, run⟩ := bound run
        cases b2 <;> cases same run <;> nofun
      · cases same run; nofun

/-- Both controllers check for completion before deciding whether to send. -/
theorem nscc_need {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {c : nscc.NsccSender}
    {need : scalar.card.Need} (run : nscc.need r s c = ok need) : need = .Finished ↔ Received r s := by
  unfold nscc.need at run
  obtain ⟨b, whole, run⟩ := bound run
  unfold Received
  rw [whole]
  cases b with
  | true => cases same run; simp
  | false =>
    refine iff_of_false ?_ (by simp)
    simp only [Bool.false_eq_true, ite_false] at run
    split at run
    · cases same run; nofun
    obtain ⟨b1, _, run⟩ := bound run
    split at run
    · obtain ⟨b2, _, run⟩ := bound run
      split at run
      · split at run
        · obtain ⟨_, _, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          split at run <;> cases same run <;> nofun
        · cases same run; nofun
      · cases same run; nofun
    · cases same run; nofun

/-- **`settle` of selective repeat.** -/
theorem selective_settles {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {byNs stop : U64} {tick : Option U64}
    {c c' : Option nscc.NsccSender}
    (run : scalar.selective.settle g r s c byNs stop = ok (.Ok tick, g', r', c')) :
    c' = c ∧ ∃ armed, r' = { r with pacer_armed := armed } ∧ g'.kind = .Roce r' ∧ Settles (Received r s) True g g' := by
  unfold scalar.selective.settle at run
  obtain ⟨need, needs, run⟩ := bound run
  obtain ⟨⟨res, g1, r1⟩, decide', run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨g2, install, run⟩ := bound run
  cases same run
  refine ⟨rfl, decided ?_ (fun _ => trivial) decide' install⟩
  cases c with
  | none => exact selective_need needs
  | some _ => exact nscc_need needs

/-! ## HPCC -/

theorem hpcc_need {q : hpcc.HpccGenerator} {need : scalar.card.Need} (run : scalar.hpcc.need q = ok need) :
    need = .Finished ↔ q.pacer.total_bytes.val ≤ q.snd_una.val := by
  unfold scalar.hpcc.need at run
  split at run
  · rename_i all; cases same run; simpa using all
  · rename_i more
    have more : ¬q.pacer.total_bytes.val ≤ q.snd_una.val := by simpa using more
    refine iff_of_false ?_ more
    split at run
    · cases same run; nofun
    · obtain ⟨b, _, run⟩ := bound run
      cases b <;> cases same run <;> nofun

/-- A sender that can send has data left. -/
theorem hpcc_more {q : hpcc.HpccGenerator} {need : scalar.card.Need} (run : scalar.hpcc.need q = ok need) (sends : need = .Send) :
    q.next_psn.val < q.pacer.total_bytes.val := by
  subst sends
  unfold scalar.hpcc.need at run
  rcases splits run with ⟨_, run⟩ | ⟨_, run⟩
  · cases same run
  rcases splits run with ⟨_, run⟩ | ⟨left, _⟩
  · cases same run
  · simpa [UScalar.le_equiv] using left

/-- **`settle` of HPCC.** -/
theorem hpcc_settles {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} {now byNs stop : U64} {tick : Option U64}
    (run : scalar.hpcc.settle g q now byNs stop = ok (.Ok tick, g', q')) :
    ∃ armed, q' = { q with pacer_armed := armed } ∧ g'.kind = .Hpcc q' ∧
      Settles (q.pacer.total_bytes.val ≤ q.snd_una.val) (q.next_psn.val < q.pacer.total_bytes.val) g g' := by
  unfold scalar.hpcc.settle at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨need, needs, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨res, se, armed⟩, decide', run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  obtain ⟨over, back⟩ := decide_idle decide'
  have means := hpcc_need needs
  refine ⟨armed, rfl, rfl, rfl, rfl, fun done => over (means.2 done), fun idle => (back idle).imp_left means.1, fun waits => ?_⟩
  obtain ⟨status, _, free, _⟩ := waits_free waits
  exact hpcc_more needs (decide_ready decide' status (free _ rfl))

/-! ## Swift -/

theorem swift_need {q : image.SwiftGenerator} {need : scalar.card.Need} (run : swift.need q = ok need) :
    need = .Finished ↔ q.total_bytes.val ≤ q.snd_una.val := by
  unfold swift.need at run
  split at run
  · rename_i all; cases same run; simpa using all
  · rename_i more
    have more : ¬q.total_bytes.val ≤ q.snd_una.val := by simpa using more
    refine iff_of_false ?_ more
    split at run
    · cases same run; nofun
    · obtain ⟨b, _, run⟩ := bound run
      cases b <;> cases same run <;> nofun

/-- A sender that can send has data left. -/
theorem swift_more {q : image.SwiftGenerator} {need : scalar.card.Need} (run : swift.need q = ok need) (sends : need = .Send) :
    q.next_psn.val < q.total_bytes.val := by
  subst sends
  unfold swift.need at run
  rcases splits run with ⟨_, run⟩ | ⟨_, run⟩
  · cases same run
  rcases splits run with ⟨_, run⟩ | ⟨left, _⟩
  · cases same run
  · simpa [UScalar.le_equiv] using left

/-- **`settle` of Swift.** -/
theorem swift_settles {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {byNs stop : U64} {tick : Option U64}
    (run : scalar.swift.settle g q byNs stop = ok (.Ok tick, g', q')) :
    ∃ armed, q' = { q with pacer_armed := armed } ∧ g'.kind = .Swift q' ∧
      Settles (q.total_bytes.val ≤ q.snd_una.val) (q.next_psn.val < q.total_bytes.val) g g' := by
  unfold scalar.swift.settle at run
  obtain ⟨need, needs, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨res, se, armed⟩, decide', run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  obtain ⟨over, back⟩ := decide_idle decide'
  have means := swift_need needs
  refine ⟨armed, rfl, rfl, rfl, rfl, fun done => over (means.2 done), fun idle => (back idle).imp_left means.1, fun waits => ?_⟩
  obtain ⟨status, _, _, free⟩ := waits_free waits
  exact swift_more needs (decide_ready decide' status (free _ rfl))

end DispatchProof.HostArm
