import Proof.Dispatch.OnSpec.PairStands
import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.Open

/-! # Several steps of the senders of a host

One event may move several senders: an acknowledgment moves its own sender, and the stages that it completes start others.
`Path R` says that each sender of a list went to its new state by a number of steps of `R`. The scan for a due TCP timer is such a
path (`Path.expired_loop`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **The senders `l` become `l'`**, each by a number of steps of `R`. -/
def Path (R : image.FlowGeneratorState → image.FlowGeneratorState → Prop) (l l' : List image.FlowGeneratorState) : Prop :=
  List.Forall₂ (Relation.ReflTransGen R) l l'

namespace Path

variable {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} {l m n : List image.FlowGeneratorState}

theorem refl (l : List image.FlowGeneratorState) : Path R l l := List.forall₂_same.mpr fun _ _ => .refl

theorem trans (one : Path R l m) (two : Path R m n) : Path R l n := by
  induction one generalizing n with
  | nil => cases two; exact .nil
  | cons h _ ih => cases two with | cons h' t => exact .cons (h.trans h') (ih t)

theorem set {i : Nat} {g g' : image.FlowGeneratorState} (at' : l[i]? = some g) (one : R g g') : Path R l (l.set i g') := by
  induction l generalizing i with
  | nil => simp at at'
  | cons h t ih =>
    cases i with
    | zero => obtain rfl : h = g := by simpa using at'
              exact .cons (.single one) (refl t)
    | succ i => exact .cons .refl (ih (by simpa using at'))

end Path

/-- A sender table with one place written. -/
theorem Path.at {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} {l : alloc.vec.Vec image.FlowGeneratorState}
    {position : Usize} {g g' : image.FlowGeneratorState} (at' : l.val[position.val]? = some g) (one : R g g') :
    Path R l.val (l.set position g').val := by
  simpa using Path.set at' one

/-- A TCP timer that is not due changes nothing. -/
theorem still_timer {g g' : image.FlowGeneratorState} {node : event.NodeId} {e : event.Event}
    (run : scalar.tcp.timeout g node e = ok (none, g')) : g' = g := by
  unfold scalar.tcp.timeout at run
  split at run
  all_goals try (cases same run; rfl)
  split at run
  · cases same run; rfl
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run; rfl
  split at run
  · cases same run; rfl
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run

/-- The scan for a due TCP timer changes at most the sender that has it. -/
theorem Path.expired_loop {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} {node : event.NodeId} {a : Raw}
    (one : ∀ {hit g g'}, scalar.tcp.timeout g node a = ok (some hit, g') → R g g') (gs : Slice image.FlowGeneratorState) (i : Usize)
    {found : Option (event.FlowId × U64 × scalar.TcpTransitionRecord)} {gs' : Slice image.FlowGeneratorState}
    (run : scalar.tcp.expire_loop gs node a i = ok (found, gs')) : Path R gs.val gs'.val := by
  rw [scalar.tcp.expire_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  · rename_i lt
    have slot : gs.val[i.val]? = some gs.val[i.val] := List.getElem?_eq_getElem lt
    have get : gs.index_mut_usize i = ok (gs.val[i.val], gs.set i) := by
      simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq, slot]
    simp only [get, bind_ok, uncurry] at run
    obtain ⟨⟨hit, g'⟩, due, run⟩ := bound run
    cases hit with
    | some hit =>
      simp only [core.option.Option.is_some, Option.isSome] at run
      cases same run
      rw [Slice.set_val_eq]
      exact Path.set slot (one due)
    | none =>
      have same' := still_timer due
      subst same'
      have : gs.set i gs.val[i.val] = gs := by rw [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]
      simp only [core.option.Option.is_some, Option.isSome] at run
      obtain ⟨j, add, run⟩ := bound run
      have next : j.val = i.val + 1 := by
        obtain ⟨j', add', step⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        cases same (add.symm.trans add'); exact step
      rw [this] at run
      exact Path.expired_loop one gs j run
  · cases same run; exact .refl _
termination_by gs.val.length - i.val
decreasing_by omega

/-- The two timers of a queue pair serve no other sender. -/
theorem QueuePair.of_timeout {net : image.SimulationImage} {flow sel position g a out} (step : anyQp net flow sel position g a out) :
    QueuePair g := by
  rcases step with ⟨_, r, kind, _⟩ | ⟨r, _, _, kind, _⟩ | ⟨q, kind, _⟩ | ⟨q, kind, _⟩
  exacts [.inl ⟨r, kind⟩, .inl ⟨r, kind⟩, .inr (.inl ⟨q, kind⟩), .inr (.inr ⟨q, kind⟩)]

theorem QueuePair.of_tick {net : image.SimulationImage} {flow sel position g a out} (step : tickQp net flow sel position g a out) :
    QueuePair g := by
  have other := tickQp.other step
  obtain ⟨_, _, _, _, _, run, _⟩ := step
  unfold scalar.host.pair.tick at run
  cases kind : g.kind <;> simp only [kind] at run
  case Roce r => exact .inl ⟨r, kind⟩
  case Hpcc q => exact .inr (.inl ⟨q, kind⟩)
  case Swift q => exact .inr (.inr ⟨q, kind⟩)
  case Falcon h => exact absurd kind (other h)
  all_goals obtain ⟨_, _, run⟩ := bound run; cases same run

end DispatchProof.OnSpec
