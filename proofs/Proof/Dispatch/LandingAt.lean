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

/-- The link named by a frame selects its receiver. Other packets
    use the routing decision taken on the way into the switch. -/
def headerOf : Option Content → Option image.PfcHeader
  | some (_, d) => match d.kind with
    | .Pfc h => some h
    | _ => none
  | none => none

def landingIndex (qs : List image.SwitchQueueState) (slot : Nat) (c : Option Content) : Nat :=
  match headerOf c with
  | some h => pausePort qs h.controlled_link
  | none => slot

/-- On an adaptive switch credits are disabled. A data admission
    sees the counters of its port and the monitors of the whole row. -/
def queueingAt (i : Nat) (qs : List image.SwitchQueueState) (via : HostArm.Paths) (kept : Kept) :
    Bool → Bool → List Seen → Option Content → Raw → U64 → Option (Landing Kept) :=
  if SwitchReady.paused kept then meteredArrivalAt i qs via kept else arrivalAt i kept

noncomputable def gateAt (i : Nat) (qs : List image.SwitchQueueState) (via : HostArm.Paths)
    (content : Nat → Nat → Option Content) (k : Kept) (p : PortRow) (line : List Seen)
    (a : Raw) (seq : U64) : Option (Landing Kept) :=
  let c := content a.payload.val a.target.val
  match headerOf c with
  | some _ => pauseOn content k p.wake p.busy.toList p.queue line a seq
  | none => queueingAt i qs via k p.wake p.busy.isNone line c a seq

noncomputable def landingsAt (via : HostArm.Paths) (content : Nat → Nat → Option Content)
    (carried : Nat → Nat → SideRecords) (slot : Raw → Nat) : Landings (Role H)
  | .host, _, _, _ => none
  | .switch, input, a, seq =>
    let k := input.privateState
    match k.layout with
    | none => landings via content carried .switch input a seq
    | some ps =>
      let i := landingIndex k.rest.queues (slot a) (content a.payload.val a.target.val)
      ps[i]?.bind fun p =>
        let line := (k.waiting.drop (PortRow.offset ps i)).take p.queue.length
        let r : Row Kept := ⟨ps, k.departed, k.cursor, k.rest⟩
        (gateAt i k.rest.queues via content (k.rest.focus i) p line a seq).map
          fun l => (l.bring a.payload.val (carried a.payload.val a.target.val)).spread r i

theorem landingsAt_one {input : RoleState (family (Role H)) .switch}
    (via content carried slot a seq) (one : input.privateState.layout = none) :
    landingsAt via content carried slot .switch input a seq =
      landings via content carried .switch input a seq := by simp only [landingsAt, one]

variable {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {x : Rust} {a : Raw} {R : Row Kept} {l : Landing Kept} {p : PortRow} {i slot : Nat}
    {e : StoreSpec.Entry image.PacketDescriptor} {seq : U64}

theorem landing_many (before : AtQueue x.image fix x a slot R e) (many : R.layout ≠ none)
    (at' : landingIndex R.rest.queues (fix.slot a) (some (e.sourceTime, e.descriptor)) = i)
    (found : R.ports[i]? = some p)
    (does : (gateAt i R.rest.queues (pathsOf fix.chosen) fix.content (atPort R i) p (seenIn x p.queue) a seq).map
      (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l) :
    landingsAt (pathsOf fix.chosen) fix.content fix.carried fix.slot .switch
      (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq = some (l.spread R i) := by
  let t := (hostStorage fix.sent).table x
  have decoded : decode (R := Role H) (k := .switch) t R =
      ⟨⟨R.wake, R.departed, R.cursor, R.queue.map (fun p => (t p).map Resident.seen),
        R.committed.map t.serving, R.rest, some R.ports⟩, R.queue, R.committed,
        (R.queue.filter fun p => (t p).any Resident.marked) ++ PortRow.marked R.ports⟩ := by
    rw [← Row.layout_some many]; rfl
  rw [decoded]
  simp only [landingsAt, before.sent, at', found, Option.bind_some]
  rw [PortRow.offset, Row.queue, port_waiting found]
  rw [atPort, Row.layout_some many] at does
  have map := congrArg (Option.map (fun l => Landing.spread l R i)) does
  rw [Option.map_map] at map
  exact map

theorem queueingAt_one {k : Kept} (off : onCredit k = false) (one : k.queues.length = 1)
    (via wake idle waiting content a seq) :
    queueingAt 0 k.queues via k wake idle waiting content a seq = queueing via k wake idle waiting content a seq := by
  simp only [queueingAt, queueing, off, Bool.false_eq_true, ite_false]
  split
  · exact metered_one one.le _ _ _ _ _ _ _ _
  · rfl

theorem landing_read (before : AtQueue x.image fix x a slot R e) (at' : fix.slot a = i)
    (found : R.ports[i]? = some p) (off : onCredit (atPort R i) = false)
    (pause : ∀ h, e.descriptor.kind ≠ .Pfc h) (credit : ∀ h, e.descriptor.kind ≠ .CreditReturn h)
    (does : (queueingAt i R.rest.queues (pathsOf fix.chosen) (atPort R i) p.wake p.busy.isNone (seenIn x p.queue)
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
    rw [atPort_one one] at off does
    have length : R.rest.queues.length = 1 := by
      have count := R.layout_length.mp one
      obtain ⟨s, rfl⟩ := row_of before.old
      simpa only [row, List.length_map] using count
    rw [queueingAt_one off length] at does
    have idle : p.busy.toList.isEmpty = p.busy.isNone := by cases p.busy <;> rfl
    rw [landingsAt_one _ _ _ _ _ _ (by exact one), l.spread_one one]
    simp only [landings, before.sent, Option.map_some, switch_decode one, busy, idle, queue, wake]
    cases kind : e.descriptor.kind <;>
      first | exact absurd kind (pause _) | exact absurd kind (credit _) | exact does
  · have no : headerOf (some (e.sourceTime, e.descriptor)) = none := by
      simp only [headerOf]
    refine landing_many before one (by simp only [landingIndex, no, at']) found ?_
    simp only [gateAt, before.sent, no]
    exact does

theorem pause_read {header : image.PfcHeader} (before : AtQueue x.image fix x a slot R e)
    (kind : e.descriptor.kind = .Pfc header)
    (at' : pausePort R.rest.queues header.controlled_link = i) (found : R.ports[i]? = some p)
    (does : pauseOn fix.content (atPort R i) p.wake p.busy.toList p.queue (seenIn x p.queue) a seq = some l) :
    landingsAt (pathsOf fix.chosen) fix.content fix.carried fix.slot .switch
      (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq = some (l.spread R i) := by
  by_cases one : R.layout = none
  · obtain ⟨w, ps⟩ := R.singleton one
    have size := (List.getElem?_eq_some_iff.mp found).1
    rw [ps] at size found
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ size)
    cases found
    obtain ⟨queue, busy, _, wake, service, _⟩ := R.single ps
    rw [atPort_one one] at does
    rw [landingsAt_one _ _ _ _ _ _ (by exact one), l.spread_one one]
    simp only [landings, before.sent, Option.map_some, kind, pauses, switch_decode one, busy, queue, wake]
    exact does
  · have yes : headerOf (some (e.sourceTime, e.descriptor)) = some header := by simp [headerOf, kind]
    refine landing_many before one (by simp only [landingIndex, yes, at']) found ?_
    simp only [gateAt, before.sent, yes, does, Option.map_some]
    have ends : l.place = none := by
      unfold pauseOn at does
      split at does
      · split at does
        · split at does
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp does; rfl
          · cases does
        · cases does
      · cases does
    simp [Landing.bring, ends]

end DispatchProof.SwitchArrive
