import Proof.Dispatch.PathChange
import Proof.Dispatch.Facts

/-! # The routing phase of a switch arrival

Before the queue handler, the only mutable field is the spray runtime.
The arriving packet may acquire another suffix. There is no new
injection, record of retirement, or change of sender ordinal. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof Completion

structure ArrivalChoice (spray : Bool) (net : image.SimulationImage) (course : Course)
    (parent : Event) (x w : Rust) : Prop where
  frame : ∃ runtime, w = {x with spray := runtime}
  choosing : Choosing w
  sprays : w.spray.isSome = x.spray.isSome
  counts : Undrawing x w
  noted : ∀ p, drawnFor w p ≠ none → drawnFor x p ≠ none
  spent : ∀ p, Spent w p → Spent x p
  chosen : ∀ p old, chosenPath spray x p = some old →
    Trip.Update (Trip.Shares net) course parent p old (chosenPath spray w p)

namespace ArrivalChoice

variable {spray : Bool} {net : image.SimulationImage} {course : Course} {e : Event} {x w y : Rust}

theorem unchanged (before : Choosing x) : ArrivalChoice spray net course e x x :=
  ⟨⟨_, rfl⟩, before, rfl, .of rfl rfl, fun _ => id, fun _ => id, fun _ _ h => .inl h⟩

theorem still (h : ArrivalChoice spray net course e x w) (before : HostArm.Still net x) :
    HostArm.Still net w := by
  obtain ⟨_, rfl⟩ := h.frame
  exact { before with
    choosing := h.choosing
    sprays := h.sprays.trans before.sprays
    counted := ⟨before.counted.at'⟩
    received := ⟨before.received.at'⟩
    unreleased := ⟨before.unreleased.at'⟩
    finds := ⟨before.finds.at'⟩
    indexed := ⟨before.indexed.at'⟩
    heard := ⟨before.heard.at'⟩
    issued := ⟨before.issued.at'⟩
    attended := ⟨before.attended.at'⟩
    boarded := ⟨before.boarded.at'⟩ }

theorem drew (h : ArrivalChoice spray net course e x w) (paths : KeepsPaths w y)
    {seen : List PacketDescriptor} (idle : firstSent x.image e seen = []) : Drew x y e seen := by
  intro _ _
  exact ⟨y, [], h.counts.trans (paths.counts h.choosing), paths.choosing h.choosing,
    fun p now => .inl (h.noted p ((paths.noted h.choosing p now).resolve_right id)),
    nofun, .nil, ⟨rfl, rfl⟩, idle.symm⟩

theorem was_noted (h : ArrivalChoice spray net course e x w) {p : Nat} (now : Noted w p) : Noted x p := by
  obtain ⟨id, eq, drawn⟩ := now
  exact ⟨id, eq, h.noted id drawn⟩

theorem retired (h : ArrivalChoice spray net course e x w) (paths : KeepsPaths w y)
    (p : Nat) (now : Spent y p) :
    Spent x p ∨ Noted x p ∧ ((packets y p).map (fun a => (factsOf a.descriptor).original net) ≠ none →
      (packets x p).map (fun a => (factsOf a.descriptor).original net) = none) := by
  obtain ⟨_, rfl⟩ := h.frame
  exact (spent_kept (net := net) paths h.choosing p now).imp (h.spent p) fun ⟨old, gone⟩ =>
    ⟨h.was_noted old, gone⟩

end ArrivalChoice

end DispatchProof.SwitchArm
