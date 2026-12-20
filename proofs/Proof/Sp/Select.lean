import Proof.Sp.Replay
import Proof.Sp.Rank
import Proof.Pfc.SwitchService

/-! A ready event is a reservation only. SP takes position zero in the
current eligible sequence, which need not be position zero in the deque. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open PfcControl PfcControl.Switch PfcControl.SwitchRole PfcControl.HostRole

def allowed (m : Pfc.PauseMask) (x : Entry) : Bool :=
  Pfc.eligible m (Admission.packetClass x.1 x.2.kind)

def project (t : Slice U64) (x : Entry) :=
  SpSpec.row (table t) (packet x.2) (Admission.packetClass x.1 x.2.kind)

def skipped (m : Pfc.PauseMask) (xs : List Entry) : Nat :=
  (xs.takeWhile fun x => !allowed m x).length

variable {K Q C P F I H R : Type} {ops : pfc.host.Queue Q}
  {ctrl : pfc.reception.Controllers C} {sets : Reception.Sets C}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {packets : P} {image : F}
  {lanes : pfc.order.Lane K} {contents : K → List U64}
  {lookup : OrderRead I K} {slot : I} {values : Q → List PayloadId} {q : Q}
  {b : pfc.egress.Buffer K} {cursor : U64} {m : Pfc.PauseMask}
  {xs history : List Entry} {hop : Hop} {s : PfcSelection} {t : Slice U64}

/-- The actual scheduler tag exposes the same table to the enqueue scan
and checkpoint writer, and selects the head of the eligible list. -/
theorem scheduler_state (Fair : Type) (priorities : alloc.vec.Vec U64) :
    let kind : RustTime.model.SchedulerKind Fair := .StaticPriority priorities
    kind.sp_priorities = ok (some priorities.deref) ∧
      scheduler_serves_head kind = ok true ∧
      table priorities.deref = priorities.val.map UScalar.val := by
  exact ⟨rfl, rfl, by simp [table, alloc.vec.Vec.deref]⟩

private theorem candidates (m : Pfc.PauseMask) (hop : Hop) (xs : List Entry) (i : Nat) :
    (((xs.map (traffic hop)).zipIdx i).filter fun (x, _) => Pfc.eligible m x.priority).head? =
      (xs.find? (allowed m)).map fun p => (traffic hop p, i + skipped m xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have gate : Pfc.eligible m (traffic hop x).priority = allowed m x := rfl
    cases h : allowed m x with
    | true => simp [gate, h, skipped]
    | false => simpa [gate, h, skipped, Nat.add_assoc, Nat.add_comm 1] using ih (i+1)

private theorem find_at (m : Pfc.PauseMask) (xs : List Entry) :
    xs[skipped m xs]? = xs.find? (allowed m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold skipped at *
    cases h : allowed m x <;> simp [h, ih]

/-- Includes the selected descriptor (not only a key), its absolute index,
the physical class, and the two independent LeanGuard decisions. -/
structure Winner (t : Slice U64) (m : Pfc.PauseMask) (xs history : List Entry)
    (s : PfcSelection) (p : Entry) : Prop where
  first : xs.find? (allowed m) = some p
  selected : SpSpec.select (level t) (allowed m) history = some p
  position : s.position.val = skipped m xs
  descriptor : s.packet = p.2
  priority : s.priority.val = Admission.packetClass p.1 p.2.kind
  checker : ∀ line, LeanGuard.Days.Sp.Semantics.bestQueued line
    ((history.filter (allowed m)).map (project t)) = .ok (project t p)
  boundary : ∀ line, (LeanGuard.Days.Scheduler.State.sp (table t)).select line (xs.map fun x => packet x.2)
    ((xs.filter (allowed m)).map fun x => packet x.2) = .ok (.sp (table t), p.2.id.val)

private theorem winner_agrees {indexed : Bool} (rep : SpSpec.Represents (level t) xs history)
    (sel : Selected indexed m hop xs s)
    (eq : some (winner s) = (contenders m (xs.map (traffic hop))).head?) :
    ∃ p, Winner t m xs history s p := by
  unfold contenders at eq
  rw [candidates] at eq
  obtain ⟨p, hit, fields⟩ := Option.map_eq_some_iff.mp eq.symm
  have index : s.position.val = skipped m xs := by
    simpa [winner, chosen] using congrArg Prod.snd fields.symm
  have gate : s.priority.val = Admission.packetClass p.1 p.2.kind :=
    congrArg (fun pair => pair.1.priority) fields.symm
  have same := sel.descriptor
  rw [index, List.getElem?_map, find_at, hit] at same
  have desc : s.packet = p.2 := (Option.some.inj same).symm
  refine ⟨p, hit, (rep.first _).symm.trans hit, index, desc, gate,
    rep.best hit (project t) (fun _ => rfl), ?_⟩
  intro line
  have eligible : ((xs.filter (allowed m)).map fun x => packet x.2).head? = some (packet p.2) := by
    rw [List.head?_map, List.head?_filter, hit]; rfl
  simp only [LeanGuard.Days.Scheduler.State.select, eligible]
  rfl

/-- Both empty and all-paused inputs return no selection. A nonempty
eligible input returns the exact descriptor at the first eligible slot. -/
theorem select_refines {fetch : SelectedRead R} {route : RouteRead H} {ctx : R} {links : H}
    (rep : SpSpec.Represents (level t) xs history)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values q) (ds : Descriptors read flows packets image (values q) xs)
    (counts : Reception.Counts ctrl sets m) (rings : Storage.Rings lanes contents)
    (get : lookup.call_once slot () = ok b.order)
    (data : ∀ v ∈ xs, fetch.call_once ctx v.2.id = ok (.Ok v.2))
    (routes : ∀ v ∈ xs, route.call_once links v.2 = ok (.Ok (v.1, hop v.1 v.2.kind)))
    (node : NodeId) :
    ∃ hit reads out,
      pfc.order.first lanes ops ctrl lookup read flows node q sets slot packets image =
        ok (.Ok (hit, reads)) ∧ pfc.order.selected fetch route hit ctx links = ok (.Ok out) ∧
      (out = none ↔ SpSpec.select (level t) (allowed m) history = none) ∧
      (out = none ↔ history.filter (allowed m) = []) ∧
      ∀ sel ∈ out, Selected b.order.isSome m hop xs sel ∧ ∃ p, Winner t m xs history sel p := by
  obtain ⟨hit, reads, out, run, choose, eq, picked, _⟩ :=
    PfcControl.Switch.head_refines pre deque ds counts rings get data routes node
  have idle : out = none ↔ xs.find? (allowed m) = none := by
    unfold contenders at eq
    rw [candidates] at eq
    simpa only [Option.map_eq_none_iff] using congrArg (· = none) eq |>.to_iff
  refine ⟨hit, reads, out, run, choose, by rw [← rep.first]; exact idle,
    idle.trans rep.idle, ?_⟩
  intro sel hs
  have chosen := picked sel hs
  rw [show out = some sel from hs] at eq
  exact ⟨chosen, winner_agrees rep chosen eq⟩

/-- A successful SP discipline callback has no mutable scheduler state.
M10 supplies the actual drain, byte debit, controller effects and busy
slot. Erasure preserves every other FIFO, including paused packets. -/
theorem start_refines {T : Type} {work : Discipline T Q} {ctx : T} {p : Entry}
    (rep : SpSpec.Represents (level t) xs history)
    (sel : Selected b.order.isSome m hop xs s) (win : Winner t m xs history s p)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values q) (ds : Descriptors read flows packets image (values q) xs)
    (rings : Storage.Rings lanes contents) (e : Event) (phase : e.key.phase.val = 2)
    (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val)
    (discipline : ∀ rest, values rest = (values q).eraseIdx s.position.val →
      work.call_once ctx (rest, s.packet.id) = ok (.Ok ())) :
    ∃ result b' rest busy signals,
      pfc.egress.start lanes ops work e 0#u64 s b q none ctx = ok (result, b', rest, busy) ∧
      StartView lanes contents b b' busy (xs.map (traffic hop)) m e cursor s
        sel.class_bound (.Ok ()) result ∧
      result = .Ok (p.2.id, signals) ∧ busy = some p.2.id ∧
      values rest = ids (xs.eraseP (allowed m)) ∧
      SpSpec.Represents (level t) (xs.eraseP (allowed m))
        (SpSpec.remaining (level t) (allowed m) history) := by
  obtain ⟨result, b', rest, busy, answer, run, call, post, view⟩ :=
    sel.start pre deque ds rings e phase positive
      (fun w h => ⟨_, discipline w h⟩)
  rw [discipline rest post] at call
  simp only [ok.injEq] at call
  subst answer
  have effects := view
  unfold StartView at effects
  obtain ⟨signals, output, service, _⟩ := effects
  refine ⟨result, b', rest, busy, signals, run, view, win.descriptor ▸ output,
    win.descriptor ▸ service, ?_, rep.pop _⟩
  rw [post, ds.ids_match, win.position, skipped, List.eraseIdx_map, SpSpec.erase_at_first]
  rfl

end SpProof
