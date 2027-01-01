import Proof.Local.Spray
import Proof.Local.SwitchState
import Proof.Dispatch.AdaptiveWrite

/-! # Replacing an adaptive packet rank at the worker

Both stores replace an existing entry. The switch writes one memory row,
at its physical slot in the serial engine and at zero in the worker. -/

namespace LocalProof.Adaptive

open Aeneas Aeneas.Std Result RustTime DispatchProof AdaptiveProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (choiceOf)
open StoreProof (StoreInv storeMap)

variable {n : Node} {g l : State} {p : event.PayloadId}
  {rt localRt : scalar.SprayRuntime} {ps localPs : packet_store.PacketStore scalar.SprayPacketEntry}
  {st next : adaptive.AdaptiveState} {r rank : U32}

def updated (rt : scalar.SprayRuntime) (i : Usize) (next : adaptive.AdaptiveState)
    (ps : packet_store.PacketStore scalar.SprayPacketEntry) : Sprayer :=
  some { rt with packets := ps, switches := rt.switches.set i next }

private theorem written {i : Usize} (atRow : rt.switches.val[i.val]? = some st) (j : Nat) :
    memoryAt (updated rt i next ps) j = if j = i.val then some next else rt.switches.val[j]? := by
  simp only [memoryAt, updated, Option.bind_some, alloc.vec.Vec.set_val_eq]
  exact set_look atRow next j

private theorem replaced {i : Usize} {x : Sprayer} (has : x = some rt)
    (effect : storeMap entryId ps = (storeMap entryId rt.packets).put p.val ⟨p, rank⟩) (q : Nat) :
    picked (updated rt i next ps) q = if q = p.val then some ⟨p, rank⟩ else picked x q := by
  subst x
  change storeMap entryId ps q = if q = p.val then _ else storeMap entryId rt.packets q
  rw [effect]
  rfl

theorem advance (T : Twin n (arrival p) (g, l) g l) (switch : n.kind = .Switch)
    (mode : Routing.adaptive g.image = true) (here : packets l p.val ≠ none)
    (has : g.spray = some rt) (worker : l.spray = some localRt)
    (row : rt.switches.val[(home n).val]? = some st) (localRow : localRt.switches.val[0]? = some st)
    (before : picked g.spray p.val = some ⟨p, r⟩)
    (valid : StoreInv entryId ps)
    (effect : storeMap entryId ps = (storeMap entryId rt.packets).put p.val ⟨p, rank⟩)
    (localValid : StoreInv entryId localPs)
    (localEffect : storeMap entryId localPs = (storeMap entryId localRt.packets).put p.val ⟨p, rank⟩)
    (run : scalar.adaptive.TransitionState.adaptive_choice g n p =
      ok (.Ok (), {g with spray := updated rt (home n) next ps})) :
    Twin n (arrival p) (g, l) {g with spray := updated rt (home n) next ps}
      {l with spray := updated localRt 0#usize next localPs} := by
  let x := updated rt (home n) next ps
  let y := updated localRt 0#usize next localPs
  have globalPick := replaced (i := home n) (next := next) has effect
  have localPick := replaced (i := 0#usize) (next := next) worker localEffect
  have live (q) : picked x q = none ↔ picked g.spray q = none := by
    unfold x
    rw [globalPick]
    split
    · next eq => rw [eq, before]; simp
    · rfl
  have logs (q) : Archived x q ↔ Archived g.spray q := by simp [Archived, x, updated, has]
  have logs' (q) : Archived y q ↔ Archived l.spray q := by simp [Archived, y, updated, worker]
  have recorded (q) : Recorded g.observation_mode g.spray q → Recorded g.observation_mode x q :=
    Or.imp (logs q).mpr (And.imp_right (mt (live q).mp))
  have after : picked x p.val = some ⟨p, rank⟩ := (globalPick _).trans (ite_eq_left rfl)
  have changed : Advanced g.image p.val (picked g.spray p.val) (picked x p.val) := by
    rw [before, after]
    exact .choice rfl mode rfl run before after
  exact { T with
    prior := fun q old => by
      unfold Earlier at old
      rw [globalPick, localPick] at old
      by_cases eq : q = p.val
      · exact absurd (by rw [ite_eq_left eq, ite_eq_left eq]) old.2
      · rw [ite_eq_right eq, ite_eq_right eq] at old; exact old
    sprays := {
      memory := by
        unfold OwnMemory
        rw [ite_eq_left switch, written row, written localRow, ite_eq_left rfl]; simp
      store := fun _ h => by cases h; exact valid
      lstore := fun _ h => by cases h; exact localValid
      archive := fun q old => recorded q (T.sprays.archive q ((logs' q).mp old))
      both := rfl
      lack := fun q gone => (live q).mpr (T.sprays.lack q gone)
      same := fun q => by
        rw [globalPick, localPick]
        by_cases eq : q = p.val
        · subst q; exact .inl (by rw [ite_eq_right here, ite_eq_left rfl, ite_eq_left rfl])
        · rw [ite_eq_right eq, ite_eq_right eq]; exact T.sprays.same q
      flows := fun f own => by
        have eq := T.sprays.flows f own
        rw [worker, has] at eq
        exact eq }
    steered := {
      on := by change x.isSome = g.spray.isSome; rw [has]; rfl
      kept := fun q e h => by
        by_cases eq : q = p.val
        · subst q; exact .inr (.inr (.inr ⟨rfl, switch, changed⟩))
        · exact .inr (.inl ((globalPick q).trans (ite_eq_right eq)))
      others := fun f _ _ => by change flowed x f = flowed g.spray f; rw [has]; rfl
      routed := fun routed q e h read need data => mt (live q).mp (routed q e h read need data)
      ready := fun ready q e h read need gone old =>
        ready q e h read need ((live q).mp gone) ((logs q).mp old)
      recorded := recorded
      outside := fun j off => by
        change memoryAt x j = memoryAt g.spray j
        rw [has]
        exact (written row j).trans (ite_eq_right (off.resolve_right (not_not.mpr switch))) } }

end LocalProof.Adaptive
