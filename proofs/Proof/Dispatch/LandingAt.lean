import Proof.Dispatch.SwitchRemote

/-! # The landing selected by the parent event

When the input gives the queue boundaries, read the waiting slice
for the selected link. A single port uses the original protocol,
including link control. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady
open HostArm (pathsOf)
open scoped HostArm

noncomputable def landingsAt (via : HostArm.Paths) (content : Nat → Nat → Option Content)
    (carried : Nat → Nat → SideRecords) (slot : Raw → Nat) : Landings (Role H)
  | .host, _, _, _ => none
  | .switch, input, a, seq =>
    let k := input.privateState
    match k.layout with
    | none => landings via content carried .switch input a seq
    | some ps =>
      let i := slot a
      ps[i]?.bind fun p =>
        let line := (k.waiting.drop (PortRow.offset ps i)).take p.queue.length
        let r : Row Kept := ⟨ps, k.departed, k.cursor, k.rest⟩
        (arrivalAt i (k.rest.focus i) p.wake p.busy.isNone line (content a.payload.val a.target.val) a seq).map
          fun l => (l.bring a.payload.val (carried a.payload.val a.target.val)).spread r i

theorem landingsAt_one {input : RoleState (family (Role H)) .switch}
    (via content carried slot a seq) (one : input.privateState.layout = none) :
    landingsAt via content carried slot .switch input a seq =
      landings via content carried .switch input a seq := by simp only [landingsAt, one]

variable {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {x : Rust} {a : Raw} {R : Row Kept} {l : Landing Kept} {p : PortRow} {i slot : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} {seq : U64}

theorem landing_read (before : AtQueue x.image fix x a slot R e) (at' : fix.slot a = i)
    (found : R.ports[i]? = some p) (plain : Bare (atPort R i))
    (pause : ∀ h, e.descriptor.kind ≠ .Pfc h) (credit : ∀ h, e.descriptor.kind ≠ .CreditReturn h)
    (does : (arrivalAt i (atPort R i) p.wake p.busy.isNone (seenIn x p.queue)
        (some (e.sourceTime, e.descriptor)) a seq).map (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l) :
    landingsAt (pathsOf fix.chosen) fix.content fix.carried fix.slot .switch
      (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq = some (l.spread R i) := by
  by_cases one : R.layout = none
  · obtain ⟨w, ps⟩ := R.singleton one
    have size := (List.getElem?_eq_some_iff.mp found).1
    rw [ps] at size found
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ size)
    cases found
    obtain ⟨queue, busy, _, wake, service, _⟩ := R.single ps
    rw [atPort_one one] at plain does
    have bare : onCredit R.rest = false ∧ SwitchReady.paused R.rest = false := by
      cases qs : R.rest.queues with
      | nil => simp [onCredit, SwitchReady.paused, qs]
      | cons q xs =>
        cases xs with
        | cons t ts => simp [onCredit, SwitchReady.paused, qs]
        | nil =>
          obtain ⟨a, b, _⟩ := plain q qs
          simp only [onCredit, SwitchReady.paused, qs, a, b]; exact ⟨rfl, rfl⟩
    have idle : p.busy.toList.isEmpty = p.busy.isNone := by cases p.busy <;> rfl
    rw [landingsAt_one _ _ _ _ _ _ (by exact one), l.spread_one one]
    simp only [landings, before.sent, Option.map_some, switch_decode one, queueing,
      bare.1, bare.2, Bool.false_eq_true, ↓reduceIte, busy, idle, queue, wake]
    cases kind : e.descriptor.kind <;>
      first | exact absurd kind (pause _) | exact absurd kind (credit _) | exact does
  · let t := (hostStorage fix.sent).table x
    have decoded : decode (R := Role H) (k := .switch) t R =
        ⟨⟨R.wake, R.departed, R.cursor, R.queue.map (fun p => (t p).map Resident.seen),
          R.committed.map t.serving, R.rest, some R.ports⟩, R.queue, R.committed,
          (R.queue.filter fun p => (t p).any Resident.marked) ++ PortRow.marked R.ports⟩ := by
      rw [← Row.layout_some one]; rfl
    rw [decoded]
    simp only [landingsAt, at', found, Option.bind_some, before.sent]
    rw [PortRow.offset, Row.queue, port_waiting found]
    rw [atPort, Row.layout_some one] at does
    have map := congrArg (Option.map (fun l => Landing.spread l R i)) does
    rw [Option.map_map] at map
    exact map

end DispatchProof.SwitchArrive
