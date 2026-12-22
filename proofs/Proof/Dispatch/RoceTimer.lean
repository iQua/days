import Proof.Dispatch.TimerEffect
import Proof.Dispatch.Sizes

/-! # The retransmission timer of a queue pair, when feedback arrives

`rearmed` reads from the shipped `qp::feedback` which timer it releases and which one it
sends. It needs no fact about the pair before the call. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

/-- A step that does not touch the retransmission timer of the pair. -/
structure Clocked (r r' : image.RoceGenerator) : Prop where
  rto : r'.rto_ns = r.rto_ns
  deadline : r'.rto_deadline_ns = r.rto_deadline_ns
  una : r'.snd_una = r.snd_una

theorem Clocked.trans {a b c : image.RoceGenerator} (first : Clocked a b) (second : Clocked b c) : Clocked a c :=
  ⟨second.rto.trans first.rto, second.deadline.trans first.deadline, second.una.trans first.una⟩

/-- **The reaction keeps the timeout of the pair and follows the rule of its timer** (`Clock`). -/
def Rearms (sent now : U64) (r r' : image.RoceGenerator) (t : scalar.qp.Timers) : Prop :=
  r'.rto_ns = r.rto_ns ∧
    Clock sent now r.rto_ns r.snd_una r.rto_deadline_ns r'.snd_una r'.rto_deadline_ns t.superseded_ns t.timer_ns

/-- A later step that does not touch the timer. -/
theorem Rearms.then {sent now : U64} {r r' r'' : image.RoceGenerator} {t t' : scalar.qp.Timers} (R : Rearms sent now r r' t)
    (keep : Clocked r' r'') (old : t'.superseded_ns = t.superseded_ns) (new : t'.timer_ns = t.timer_ns) :
    Rearms sent now r r'' t' := by
  unfold Rearms at *
  rw [keep.rto, keep.deadline, keep.una, old, new]
  exact R

/-- The host has no selective record for the flow. -/
def Bare (selective : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∃ back, scalar.selective.find_sender_mut selective flow = ok (none, back)

theorem either {T : Type} {c : Prop} [Decidable c] {m n : Result T} {P : T → Prop} (yes : c → Holds m P)
    (no : ¬c → Holds n P) : Holds (if c then m else n) P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

/-- `unwind`, with a rule for the choices in which `split` finds no motive. -/
macro "follow" : tactic => `(tactic| repeat' first
  | refine Holds.back fun _ => ?_
  | refine Holds.back' fun _ => ?_
  | refine Holds.bind fun _ _ => ?_
  | refine Holds.pair ?_
  | exact Holds.fail
  | refine Holds.pure ?_
  | refine either (fun _ => ?_) (fun _ => ?_)
  | split)

private theorem restart_clocked {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64} {fed : Bool} :
    Holds (scalar.restart_roce_pacer g r now stop fed) fun v => Clocked r v.2.2 := by
  unfold scalar.restart_roce_pacer
  dsimp only [core.mem.replace]
  follow
  all_goals exact ⟨rfl, rfl, rfl⟩

private theorem recheck_clocked {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64} :
    Holds (scalar.recheck_window_park_due g r now stop) fun v => Clocked r v.2.2 := by
  unfold scalar.recheck_window_park_due
  follow
  all_goals exact ⟨rfl, rfl, rfl⟩

private theorem added {now rto d : U64} {o : Option U64} {e : scalar.ExecutionError} {res} (sum : lift (U64.checked_add now rto) = ok o)
    (some' : core.option.Option.ok_or o e = ok res)
    (go : core.result.Result.Insts.CoreOpsTry.branch res = ok (.Continue d)) : d.val = now.val + rto.val := by
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at go
  | Ok v =>
    cases Completion.same go
    cases o with
    | none => simp [core.option.Option.ok_or] at some'
    | some w =>
      cases Completion.same some'
      exact plus (Completion.same sum)

private theorem picked {α : Type} {c : Prop} [Decidable c] {x y z : α} (run : (if c then ok x else ok y) = ok z) :
    z = if c then x else y := by
  split at run <;> (cases Completion.same run; simp [*])

private theorem acknowledge_rearms {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {packet : image.PacketDescriptor} {ack now stop : U64} {nack : Bool} :
    Holds (scalar.qp.acknowledge g r packet ack nack now stop) fun v =>
      ∀ t, v.1 = .Ok t → Rearms g.bytes_emitted now r v.2.2 t := by
  unfold scalar.qp.acknowledge
  follow
  all_goals intro t eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)
    | cases eq
  all_goals first
    | (have off : r.rto_ns = 0#u64 := by_contra fun some' => ‹¬(r.rto_ns != 0#u64) = true› (bne_iff_ne.mpr some')
       first
         | exact ⟨rfl, .inr (.inl ⟨off, rfl, rfl⟩)⟩
         | (have kept : Clocked _ _ := restart_clocked _ ‹scalar.restart_roce_pacer _ _ _ _ _ = ok _›
            exact ⟨kept.rto, .inr (.inl ⟨off, rfl, rfl⟩)⟩))
    | (have on : r.rto_ns ≠ 0#u64 := bne_iff_ne.mp ‹(r.rto_ns != 0#u64) = true›
       have old := picked ‹(if r.snd_una < g.bytes_emitted then ok (some r.rto_deadline_ns) else ok none) = ok _›
       first
         | exact ⟨rfl, .inr (.inr ⟨on, old, .inr ⟨by assumption, rfl⟩⟩)⟩
         | exact ⟨rfl, .inr (.inr ⟨on, old, .inl ⟨by assumption, rfl,
             added ‹lift (U64.checked_add now r.rto_ns) = ok _› ‹core.option.Option.ok_or _ _ = ok _› (by assumption)⟩⟩)⟩
         | (have kept : Clocked _ _ := restart_clocked _ ‹scalar.restart_roce_pacer _ _ _ _ _ = ok _›
            first
              | (refine Rearms.then (t := ⟨_, none, none⟩) ?_ kept rfl rfl
                 exact ⟨rfl, .inr (.inr ⟨on, old, .inr ⟨by assumption, rfl⟩⟩)⟩)
              | (refine Rearms.then (t := ⟨_, some _, none⟩) ?_ kept rfl rfl
                 exact ⟨rfl, .inr (.inr ⟨on, old, .inl ⟨by assumption, rfl,
                   added ‹lift (U64.checked_add now r.rto_ns) = ok _› ‹core.option.Option.ok_or _ _ = ok _› (by assumption)⟩⟩)⟩)))

/-- **The timers of a reaction**, for a pair that has sent `g.bytes_emitted` bytes. -/
theorem rearmed {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {node : event.NodeId}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {stop una : U64}
    {timers : scalar.qp.Timers} {row : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.qp.feedback g r node a packet header nack stop false = ok (.Ok (timers, row, una), g', r')) :
    Rearms g.bytes_emitted a.key.time_ns r r' timers := by
  unfold scalar.qp.feedback at run
  obtain ⟨⟨o, before⟩, h1, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨advance, h2, run⟩ := bound run
  obtain ⟨⟨res, g1, r1⟩, h3, run⟩ := bound run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  have first : Rearms g.bytes_emitted a.key.time_ns r r1 val := acknowledge_rearms _ h3 _ rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨g2, r2, froze⟩, h4, run⟩ := bound run
  have second : r2 = r1 := by
    split at h4
    · obtain ⟨_, _, h4⟩ := bound h4; cases same h4; rfl
    · cases same h4; rfl
  obtain ⟨⟨r3, advance1⟩, h5, run⟩ := bound run
  have settled : Clocked r2 r3 := by
    refine (?_ : Holds _ fun v => Clocked r2 v.1) _ h5
    follow
    all_goals exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨r4, echoed⟩, h6, run⟩ := bound run
  have tested : r4 = r3 := by
    split at h6
    · obtain ⟨_, _, h6⟩ := bound h6; cases same h6; rfl
    · cases same h6; rfl
  obtain ⟨⟨g3, r5, advance2, t⟩, h7, run⟩ := bound run
  have third : Clocked r4 r5 ∧ t.superseded_ns = val.superseded_ns ∧ t.timer_ns = val.timer_ns := by
    cases echoed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h7; cases same h7; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    | true =>
      simp only [ite_true] at h7
      obtain ⟨⟨fed, dc⟩, _, h7⟩ := bound h7
      simp only [uncurry] at h7
      obtain ⟨_, _, h7⟩ := bound h7
      obtain ⟨_, _, h7⟩ := bound h7
      obtain ⟨_, _, h7⟩ := bound h7
      obtain ⟨⟨g4, r4', t'⟩, inner, h7⟩ := bound h7
      cases same h7
      refine (?_ : Holds _ fun v => Clocked r4 v.2.1 ∧ v.2.2.superseded_ns = val.superseded_ns ∧
        v.2.2.timer_ns = val.timer_ns) _ inner
      follow
      all_goals first
        | exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
        | (have kept : Clocked _ _ := recheck_clocked _ ‹scalar.recheck_window_park_due _ _ _ _ = ok _›
           exact ⟨⟨kept.rto, kept.deadline, kept.una⟩, rfl, rfl⟩)
  simp only [Bool.false_eq_true, ite_false] at run
  cases same run
  rw [second] at settled
  rw [tested] at third
  exact first.then (settled.trans third.1) third.2.1 third.2.2

/-- **The timer of the pair after its reaction**, for a pair without a selective record. -/
theorem Reacts.swap {node : event.NodeId} {stop : U64} {cls : U8} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {a : Raw} {out : Reaction} {ack seq : Nat}
    {sel : Option roce_selective.HostSelectiveRoceState}
    (run : Reacts node stop cls packet header nack pfc position g a out)
    (P : Reacted g out.generator r out.sender ack) (bare : Bare sel g.flow) :
    Swap a.target.val a.key.time_ns.val (armedOf sel g) (armedOf sel out.generator)
      (out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩)
      ((emits a seq (asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns)).filter
        fun child => child.kind == .retransmissionTimeout) := by
  obtain ⟨r0, g1, g2, una, answer, kind, note, react, _, _⟩ := run
  obtain rfl : r = r0 := by simpa using P.before.symm.trans kind
  have count : g1.bytes_emitted = g.bytes_emitted := by
    unfold scalar.qp.note_feedback at note
    obtain ⟨_, _, note⟩ := bound note
    obtain ⟨_, _, note⟩ := bound note
    obtain ⟨cf, _, note⟩ := bound note
    cases cf with
    | Continue _ => cases same note; rfl
    | Break _ => obtain ⟨_, _, note⟩ := bound note; cases same note; rfl
  obtain ⟨back, none'⟩ := bare
  have free := recordFor_none none'
  obtain ⟨rto, rule⟩ := rearmed react
  rw [count] at rule
  have := rule.swap (seq := seq) (token := out.sender.pacing_timer_payload) (tick := out.timers.tick_ns) P.keeps.una
  unfold armedOf
  rw [P.before, P.after]
  dsimp only
  rw [P.flow, free, P.bytes, rto, ← P.keeps.token]
  exact this

end DispatchProof.HostArm
