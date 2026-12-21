import Proof.Stage.Calls

/-! Invert success of the extracted loops one iteration at a time. The
decreasing measure is the number of live causes, independent of the scan
order or the number of slots in the host. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event
open TcpProof.Host (tagged)

private theorem unwrap {α β : Type} (x : Result α) {f : α → Result β} {y : β}
    (ran : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using ran⟩
  | vis | div => simp at ran

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

inductive Moves (p : Event) (full : Bool) : Host → Host → Nat → Nat → List Nat → List Release → Prop where
  | stop {x n} (empty : Scanned x.generators (view x.stages) none) :
      Moves p full x x n n [] []
  | step {x y z n m i r is rs} (first : Move p x y full n i r)
      (rest : Moves p full y z (n + 1) m is rs) : Moves p full x z n m (i :: is) (r :: rs)

private theorem decrease {p : Event} {x y : Host} {full : Bool} {n i : Nat} {r : Release}
    (step : Move p x y full n i r) :
    (pending y.causes).length < (pending x.causes).length := by
  obtain ⟨left, right, before, after⟩ := step.spent
  simp [before, after]

variable {S : Type} {ops : stage.Batch S} {host : S → Host} {p : Event} {full : Bool}

private theorem activate_loop (calls : Calls ops host p full) (x y : S) (n m : U64)
    (ran : stage.activate_loop ops p.target x n = ok (.Ok m, y)) :
    ∃ is rs, Moves p full (host x) (host y) n.val m.val is rs := by
  rw [stage.activate_loop.eq_def] at ran
  obtain ⟨⟨r, a⟩, ready, ran⟩ := unwrap (ops.ready x) ran
  rcases r with (o | err)
  case Err => simp [uncurry] at ran
  cases o with
  | none =>
    simp [uncurry] at ran
    obtain ⟨rfl, rfl⟩ := ran
    obtain ⟨empty, same⟩ := calls.stop x a ready
    rw [same]
    exact ⟨_, _, .stop empty⟩
  | some c =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨⟨r, b⟩, prepare, ran⟩ := unwrap (ops.prepare a c.flow) ran
    rcases r with (plan | err)
    case Err => simp [uncurry] at ran
    simp only [uncurry, bind_ok] at ran
    obtain ⟨⟨r, d⟩, record, ran⟩ := unwrap (ops.record b c n true) ran
    rcases r with (_ | err)
    case Err => simp [uncurry] at ran
    simp only [uncurry, bind_ok] at ran
    obtain ⟨⟨r, z⟩, publish, ran⟩ := unwrap (ops.publish d plan) ran
    rcases r with (_ | err)
    case Err => simp [uncurry] at ran
    have inc := checked_add n 1#u64
    split at inc
    case isFalse => simp [uncurry, lift, inc] at ran
    obtain ⟨k, add, val⟩ := inc
    simp [uncurry, lift, add] at ran
    obtain ⟨i, head, step⟩ := activation_frame calls ready prepare record publish
    obtain ⟨is, rs, rest⟩ := activate_loop calls z y k m ran
    have next : k.val = n.val + 1 := val
    rw [next] at rest
    exact ⟨_, _, .step step rest⟩
termination_by (pending (host x).causes).length
decreasing_by exact decrease step

theorem activation_loop (calls : Calls ops host p full) (x y : S) (n : U64)
    (ran : stage.activate ops p.target x = ok (.Ok n, y)) :
    ∃ is rs, Moves p full (host x) (host y) 0 n.val is rs :=
  activate_loop calls x y 0#u64 n ran

/-- Unspent causes keep their original order. They have no host write
other than the progress buffer and never contribute a child. -/
theorem unused_progress {T : Type} (calls : Calls ops host p full)
    (read : Feed T Cause) (s : T) (xs : List Cause) (x y : S) (n : U64)
    (feed : Reads read s xs)
    (ran : stage.finish_progress ops read p.target x n s = ok (.Ok (), y)) :
    logRows (host y).rows = logRows (host x).rows ++
      (if full then (xs.map (fun c => (c, false))).zipIdx n.val else []) ∧
    (host y).queue = (host x).queue ∧ (host y).cursor = (host x).cursor ∧
    (host y).generators = (host x).generators ∧ (host y).stages = (host x).stages := by
  unfold stage.finish_progress at ran
  induction xs generalizing s x n with
  | nil =>
    obtain ⟨t, done⟩ := feed
    rw [stage.finish_progress_loop.eq_def] at ran
    simp [done, uncurry] at ran
    simp [ran]
  | cons c xs ih =>
    obtain ⟨t, step, rest⟩ := feed
    rw [stage.finish_progress_loop.eq_def] at ran
    simp only [step, bind_ok, uncurry] at ran
    obtain ⟨⟨r, z⟩, recd, ran⟩ := unwrap (ops.record x c n false) ran
    rcases r with (_ | err)
    case Err => simp [uncurry] at ran
    have inc := checked_add n 1#u64
    split at inc
    case isFalse => simp [uncurry, lift, inc] at ran
    obtain ⟨k, add, val⟩ := inc
    simp [uncurry, lift, add] at ran
    obtain ⟨rows, wrote, hz⟩ := calls.record x z c n false recd
    have more := ih t z k rest ran
    have next : k.val = n.val + 1 := val
    rw [hz, next] at more
    have row := logged wrote
    cases full <;> simpa [row, List.zipIdx_cons, List.append_assoc] using more

end StageProof
