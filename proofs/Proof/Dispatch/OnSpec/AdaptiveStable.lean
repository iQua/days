import Proof.Dispatch.OnSpec.AdaptiveRelease

/-! # Every operation after the optional comparison

The chain ends at the state returned by the handler. At each operation
a live choice persists or is retired. Any previously unseen value is
zero. No operation writes the memory table. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

inductive Stable (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks)
    (x : Rust) : Rust → Prop
  | done : Stable im plan now asks x x
  | step {u y} (before : Stable im plan now asks x u)
      (spec : SprayStep im plan now asks u y)
      (memory : memories y = memories u)
      (live : ∀ p k, choiceNow u p = some k → choiceNow y p = some k ∨ Released u y p)
      (source : ∀ p k, Held y p k → Held u p k ∨ k = 0#u32) :
      Stable im plan now asks x y

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {x w y : Rust} {now : U64} {asks : Asks} {p : event.PayloadId} {k : U32}
    {n : image.NodeDescriptor} {v : Visit H M Rust} {h : model.TransitionHandler}
    {s : MachineState Rows} {swift : Bool} {frame : Frame Rows}

theorem Stable.lasts (chain : Stable r.net plan now asks w y) (had : choiceNow w p = some k) :
    choiceNow y p = some k ∨
      ∃ u z, Stable r.net plan now asks w u ∧ choiceNow u p = some k ∧
        Released u z p ∧ Stable r.net plan now asks z y := by
  induction chain with
  | done => exact .inl had
  | step before spec memory live source ih =>
    rcases ih with here | ⟨u, z, left, choice, clear, right⟩
    · exact (live p k here).imp_right fun gone => ⟨_, _, before, here, gone, .done⟩
    · exact .inr ⟨u, z, left, choice, clear, .step right spec memory live source⟩

theorem Network.stable (net : Network r plan) (fresh : Fresh asks w)
    (table : SprayTable r.net plan now.val w) (moves : SprayMoves now asks w y) :
    Stable r.net plan now asks w y := by
  induction moves with
  | refl => exact .done
  | step before move ih =>
    have here := (before.stepped table net.woven net.checked.present).1
    obtain ⟨_, step, source⟩ := move.stepped here net.woven net.checked.present
    refine .step ih step move.memory (fun _ _ => net.preserved fresh table before move) ?_
    intro p k held
    rcases source p k held with old | drew | ⟨d, _, permit⟩
    · exact .inl old
    · exact .inr (drew_zero net drew)
    · exact .inr (fresh _ _ permit).2

theorem Network.after (net : Network r plan) {T} (table : SprayTable r.net plan T x)
    (first : BeforeMoves plan x n h v.parent w) : SprayTable r.net plan T w := by
  rcases first.change with rfl | ⟨_, active, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, step⟩
  · exact table
  have off : plan.config.mode ≠ .Feedback := by rw [active]; nofun
  obtain ⟨_, _, rfl, valid, _, _⟩ := step.installed (table.other off) (table.net ▸ net.checked.present)
  exact ⟨table.net, rfl, fun yes => absurd yes off, fun _ => valid⟩

theorem Network.rest (net : Network r plan) (sync : Synced r.image r.shape x s)
    (call : SprayCall swift r.d r.net plan x v n h frame) (first : BeforeMoves plan x n h v.parent w) :
    ∃ asks, Fresh asks w ∧ Stable r.net plan v.parent.key.time_ns asks w v.shown ∧
      (∀ p k, Held v.shown p k → Held w p k ∨ k = 0#u32) ∧
      ∀ p k, choiceNow w p = some k → choiceNow v.shown p = some k ∨
        ∃ u z, Stable r.net plan v.parent.key.time_ns asks w u ∧ choiceNow u p = some k ∧
          Released u z p ∧ Stable r.net plan v.parent.key.time_ns asks z v.shown := by
  obtain ⟨asks, moved, fresh⟩ := net.moves sync call first
  have table := net.after call.table first
  have stable := net.stable fresh table moved
  exact ⟨asks, fresh, stable, fun _ _ => net.noNew fresh table moved, fun _ _ => stable.lasts⟩

end DispatchProof.OnSpec.Adaptive
