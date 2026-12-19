import Proof.Pfc.HostWakeCount
import Proof.Pfc.ForecastPass
import Proof.Pfc.ValidatedHost

/-! Lift per-channel occurrences to the actual target-host sweep.
Keep zero placeholders for other destinations during the matching so
that the original channel indices are valid throughout. -/

namespace PfcControl.HostWake

open Aeneas Aeneas.Std Result RustTime.image RustTime.validate RustTime.validate.control
open Validated Validated.Forecast

private def blank : LaneWork := ⟨0, []⟩

private def full (v : Commands) (target : Nat) :
    Nat → List RemoteChannel → List ControlWork → List LaneWork
  | i, c :: cs, w :: ws =>
    (if c.target.val = target then laneWork v i w else blank) ::
      full v target (i + 1) cs ws
  | _, _, _ => []

variable {v : Commands} {target : Nat} {cs : List RemoteChannel} {ws : List ControlWork}

private theorem full_size (same : ws.length = cs.length) (i : Nat) :
    (full v target i cs ws).length = cs.length := by
  induction cs generalizing ws i with
  | nil => simp [full]
  | cons c cs ih =>
    cases ws with
    | nil => simp at same
    | cons w ws => simp [full, ih (by simpa using same)]

private theorem full_at {c : RemoteChannel} {w : ControlWork} {j : Nat}
    (channel : cs[j]? = some c) (work : ws[j]? = some w) (i : Nat) :
    (full v target i cs ws)[j]? =
      some (if c.target.val = target then laneWork v (i + j) w else blank) := by
  induction cs generalizing i j ws with
  | nil => simp at channel
  | cons c' cs ih =>
    cases ws with
    | nil => simp at work
    | cons w' ws =>
      cases j with
      | zero => simp_all [full]
      | succ j =>
        simp only [List.getElem?_cons_succ] at channel work
        rw [full, List.getElem?_cons_succ, ih channel work]
        rw [show i + 1 + j = i + j.succ by omega]

private theorem full_counts (f : LaneWork → Nat) (zero : f blank = 0) (i : Nat) :
    let a := (full v target i cs ws).map f
    let b := (hostLanes v target i cs ws).map f
    a.sum = b.sum ∧ ∀ base, a.foldl max base = b.foldl max base := by
  induction cs generalizing i ws with
  | nil => simp [full, hostLanes]
  | cons c cs ih =>
    cases ws with
    | nil => simp [full, hostLanes]
    | cons w ws =>
      obtain ⟨sum, peak⟩ := ih (i + 1) (ws := ws)
      by_cases here : c.target.val = target <;>
        simp [full, hostLanes, here, sum, peak, zero]

private theorem full_wakes :
    wakeups (full v target 0 cs ws) = wakeups (hostLanes v target 0 cs ws) := by
  rw [wakeups, wakeups, (full_counts (fun l => (l.imported.filter (!·)).length) rfl 0).1,
    (full_counts LaneWork.racers rfl 0).1, (full_counts LaneWork.racers rfl 0).2]

/-- Channel routing and delivery without duplication. The fresh
allowance counts actual threshold signals in the histories used by
the pass. The imported occurrences come from the original journal. -/
structure Delivered (target : Nat) (cs : List RemoteChannel) (signals : Signals)
    (installed : List Ingress) (table : Table) (raw : List Command) (xs : List Item) : Prop where
  destination : ∀ x ∈ xs, ∀ c, cs[x.lane]? = some c → c.target.val = target
  pending : Imported table xs raw
  fresh : ∀ i, (xs.filter (sentAt i)).length ≤ onIndex byLane signals i installed

variable {xs : List Item} {n : Nat} {table : Table} {raw : List Command}
  {signals : Signals} {installed : List Ingress} {routes : Nat → Lane}
  {a z : Origins} {b w : Charges}
  {I S : Type} {ops : Actions S} {log : Log ops} {index : Index I} {ctx : I}
  {initial final : S}

private theorem Delivered.cover (delivered : Delivered target cs signals installed table raw xs)
    (pass : Pass signals a b installed z w) (healthy : Healthy installed)
    (journal : Journal log index ctx table initial final raw)
    (aligned : ws.length = cs.length)
    (slots : ∀ i, i < cs.length → ws[i]? = some (w i)) :
    let lanes := full (pendingBits table raw) target 0 cs ws
    ∀ i, ∀ h : i < lanes.length,
      (xs.filter (oldAt i false)).length ≤ (lanes[i].imported.filter (!·)).length ∧
      (xs.filter (racer i)).length ≤ lanes[i].racers := by
  intro lanes i h
  have pos : i < cs.length := by simpa only [lanes, full_size aligned] using h
  have atChannel := List.getElem?_eq_getElem pos
  have lane : lanes[i] = if cs[i].target.val = target then laneWork (pendingBits table raw) i
      (w i) else blank := by
    have row := full_at (v := pendingBits table raw) (target := target)
      atChannel (slots i pos) 0
    rw [Nat.zero_add] at row
    exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans row)
  rw [lane]
  split
  · have budget := (pass.totals healthy i).2
    have paid : (xs.filter (sentAt i)).length ≤ (w i).frames.val :=
      (delivered.fresh i).trans ((Nat.le_add_left _ _).trans budget)
    rw [racers_at]
    exact ⟨delivered.pending.count journal i false,
      Nat.add_le_add paid (delivered.pending.count journal i true)⟩
  · rename_i other
    have outside : ∀ x ∈ xs, x.lane ≠ i := by
      intro x hx eq
      exact other (delivered.destination x hx _ (eq.symm ▸ atChannel))
    have absent : xs.filter (oldAt i false) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [oldAt, outside x hx]
    have unused : xs.filter (racer i) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [racer, outside x hx]
    simp [absent, unused]

/-- The inferred matching fits the precise list visited by the shipped
sweep, including any non-controller channels with aliased low bits. -/
theorem Tally.sweep (tally : Tally xs n) (schedule : Schedule routes cs.length xs)
    (delivered : Delivered target cs signals installed table raw xs)
    (pass : Pass signals a b installed z w) (healthy : Healthy installed)
    (journal : Journal log index ctx table initial final raw)
    (aligned : ws.length = cs.length)
    (slots : ∀ i, i < cs.length → ws[i]? = some (w i)) :
    n ≤ wakeups (hostLanes (pendingBits table raw) target 0 cs ws) := by
  let lanes := full (pendingBits table raw) target 0 cs ws
  have counted := delivered.cover pass healthy journal aligned slots
  have current : Schedule routes lanes.length xs := by
    simpa only [lanes, full_size aligned] using schedule
  rw [← full_wakes]
  exact tally.bound current
    (imported_total lanes current.slot fun i h => (counted i h).1)
    (fun i h => (counted i h).2)

end PfcControl.HostWake
