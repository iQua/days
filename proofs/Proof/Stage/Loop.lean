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

variable {S : Type} {spray : Bool} {ops : stage.Batch S} {host : S → stage.Work → Host}
  {p : Event} {full : Bool}

private theorem activate_loop (calls : Calls spray ops host p full) (x y : S) (v w : stage.Work)
    (n m : U64) (ran : stage.activate_loop spray ops x v n = ok (.Ok m, y, w)) :
    ∃ is rs, Moves p full (host x v) (host y w) n.val m.val is rs := by
  rw [stage.activate_loop.eq_def] at ran
  obtain ⟨⟨r, a, a'⟩, ready, ran⟩ := unwrap (ops.ready x v) ran
  rcases r with (o | err)
  case Err => simp [uncurry] at ran
  cases o with
  | none =>
    simp [uncurry] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    obtain ⟨empty, same⟩ := calls.stop x v a a' ready
    rw [same]
    exact ⟨_, _, .stop empty⟩
  | some c =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨⟨r, b, b'⟩, prepare, ran⟩ := unwrap (ops.prepare a a' c.flow) ran
    rcases r with (plan | err)
    case Err => simp [uncurry] at ran
    simp only [uncurry, bind_ok] at ran
    obtain ⟨⟨r, d, d'⟩, record, ran⟩ := unwrap (ops.record b b' c n true) ran
    rcases r with (_ | err)
    case Err => simp [uncurry] at ran
    simp only [uncurry, bind_ok] at ran
    obtain ⟨⟨r, z, z'⟩, publish, ran⟩ := unwrap (ops.publish spray d d' plan) ran
    rcases r with (_ | err)
    case Err => simp [uncurry] at ran
    have inc := checked_add n 1#u64
    split at inc
    case isFalse => simp [uncurry, lift, inc] at ran
    obtain ⟨k, add, val⟩ := inc
    simp [uncurry, lift, add] at ran
    obtain ⟨i, head, step⟩ := activation_frame calls ready prepare record publish
    obtain ⟨is, rs, rest⟩ := activate_loop calls z y z' w k m ran
    have next : k.val = n.val + 1 := val
    rw [next] at rest
    exact ⟨_, _, .step step rest⟩
termination_by (pending (host x v).causes).length
decreasing_by exact decrease step

theorem activation_loop (calls : Calls spray ops host p full) (x y : S) (v w : stage.Work) (n : U64)
    (ran : stage.activate spray ops x v = ok (.Ok n, y, w)) :
    ∃ is rs, Moves p full (host x v) (host y w) 0 n.val is rs :=
  activate_loop calls x y v w 0#u64 n ran

/-- Unspent causes keep their original order. They have no host write
other than the progress buffer and never contribute a child. -/
theorem unused_progress {T : Type} (calls : Calls spray ops host p full)
    (read : Feed T Cause) (s : T) (xs : List Cause) (x y : S) (v w : stage.Work) (n : U64)
    (feed : Reads read s xs)
    (ran : stage.finish_progress ops read x v n s = ok (.Ok (), y, w)) :
    logRows (host y w).rows = logRows (host x v).rows ++
      (if full then (xs.map (fun c => (c, false))).zipIdx n.val else []) ∧
    (host y w).queue = (host x v).queue ∧ (host y w).cursor = (host x v).cursor ∧
    (host y w).generators = (host x v).generators ∧ (host y w).stages = (host x v).stages := by
  unfold stage.finish_progress at ran
  induction xs generalizing s x v n with
  | nil =>
    obtain ⟨t, done⟩ := feed
    rw [stage.finish_progress_loop.eq_def] at ran
    simp [done, uncurry] at ran
    simp [ran]
  | cons c xs ih =>
    obtain ⟨t, step, rest⟩ := feed
    rw [stage.finish_progress_loop.eq_def] at ran
    simp only [step, bind_ok, uncurry] at ran
    obtain ⟨⟨r, z, z'⟩, recd, ran⟩ := unwrap (ops.record x v c n false) ran
    rcases r with (_ | err)
    case Err => simp [uncurry] at ran
    have inc := checked_add n 1#u64
    split at inc
    case isFalse => simp [uncurry, lift, inc] at ran
    obtain ⟨k, add, val⟩ := inc
    simp [uncurry, lift, add] at ran
    obtain ⟨rows, wrote, hz⟩ := calls.record x v z z' c n false recd
    have more := ih t z z' k rest ran
    have next : k.val = n.val + 1 := val
    rw [hz, next] at more
    have row := logged wrote
    cases full <;> simpa [row, List.zipIdx_cons, List.append_assoc] using more

end StageProof
