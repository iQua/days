import Proof.RoundRobin.Choice
import Proof.Pfc.SwitchService

/-! Candidate construction supplies the actual input to the scheduler.
The position in the physical queue can differ from its eligible rank. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open Aeneas.Std.alloc.vec (Vec)
open RustTime.event RustTime.scalar RustTime.image
open PfcControl PortQueue SwitchRole

variable {K Q C P F : Type} {ops : pfc.host.Queue Q}
  {ctrl : pfc.reception.Controllers C} {sets : Option (Reception.Sets C)}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {store : P} {image : F}
  {classes : Switch.KindRead F} {ids : Q → List PayloadId} {queue : Q}
  {b : pfc.egress.Buffer K} {m : Pfc.PauseMask} {xs : Packets} {hop : Switch.Hop}
  {input : pfc.order.Eligible}

/-- Without a controller table, all priorities are eligible. -/
def Gates (ctrl : pfc.reception.Controllers C) (sets : Option (Reception.Sets C))
    (m : Pfc.PauseMask) : Prop :=
  match sets with
  | some table => Reception.Counts ctrl table m
  | none => m = {}

def Offers (indexed : Bool) (m : Pfc.PauseMask) (hop : Switch.Hop)
    (xs : Packets) (input : pfc.order.Eligible) : Prop :=
  input.packets.val = Switch.offered m xs ∧
    ∀ rank : Usize, rank.val < input.packets.val.length →
      ∃ v ∈ xs, input.packets.val[rank.val]? = some v.2 ∧
      ∀ incoming, incoming = hop v.1 v.2.kind → ∃ sel, input.winner rank incoming = ok sel ∧
        (contenders m (xs.map (Switch.traffic hop)))[rank.val]? = some (Switch.winner sel) ∧
        Switch.Selected indexed m hop xs sel

theorem candidates_refines (hop : Switch.Hop) (deque : Deque ops ids queue)
    (ds : Descriptors read flows store image (ids queue) xs)
    (labels : Switch.Classified classes image xs)
    (counts : Gates ctrl sets m) (active : Switch.Active false b.order.isSome m) :
    ∃ input, pfc.order.candidates ops ctrl read classes queue sets store image =
      ok (.Ok input) ∧ Offers b.order.isSome m hop xs input := by
  cases sets with
  | some table => exact Switch.round_robin_refines hop deque ds labels counts active
  | none =>
    change m = {} at counts
    subst m
    obtain ⟨input, run, aligned⟩ := Switch.candidates_unmonitored ctrl deque ds labels
    refine ⟨_, run, aligned.input, ?_⟩
    intro rank valid
    rw [aligned.input] at valid
    obtain ⟨v, inside, named, make⟩ := aligned.winner (hop := hop) rank valid
    refine ⟨v, inside, by rw [aligned.input, List.getElem?_eq_getElem valid, named], ?_⟩
    intro incoming link
    obtain ⟨sel, pick, value, fields⟩ := make incoming link
    have off : b.order.isSome = false := by
      cases eq : b.order.isSome
      · rfl
      · cases active.indexed_fifo eq
    refine ⟨sel, pick, fields, Switch.selected_of_pick ds
      (by rw [off]; exact Switch.Pick.rank fields) ?_⟩
    obtain ⟨v, mem, eq⟩ := List.mem_map.mp (List.getElem_mem valid)
    exact ⟨v, (List.mem_filter.mp mem).1, value.trans eq.symm⟩

theorem offered_eq (m : Pfc.PauseMask) (xs : Packets) (hop : Switch.Hop) :
    RoundSpec.offered m (xs.map (Switch.traffic hop)) = (Switch.offered m xs).map packet := by
  unfold RoundSpec.offered contenders
  generalize 0 = i
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have cls : (Switch.traffic hop x).priority = (Switch.waiter x).priority := rfl
    have fields : RoundSpec.packet (Switch.traffic hop x) = packet x.2 := rfl
    cases gate : Pfc.eligible m (Switch.waiter x).priority <;>
      simpa only [List.map_cons, List.zipIdx_cons, List.filter_cons, cls, gate, Bool.false_eq_true,
        ↓reduceIte, Switch.offered, fields, List.cons.injEq, true_and] using ih (i+1)

theorem Offers.packets {indexed : Bool} (aligned : Offers indexed m hop xs input) :
    input.packets.deref.val.map packet = RoundSpec.offered m (xs.map (Switch.traffic hop)) := by
  simp [Vec.deref, aligned.1, offered_eq]

theorem Offers.winner {indexed : Bool} (aligned : Offers indexed m hop xs input)
    {rank : Usize} {x : PacketDescriptor} (pos : input.packets.deref.val[rank.val]? = some x) :
    ∃ v ∈ xs, x = v.2 ∧ ∀ incoming, incoming = hop v.1 v.2.kind →
    ∃ sel, input.winner rank incoming = ok sel ∧
      (contenders m (xs.map (Switch.traffic hop)))[rank.val]? = some (Switch.winner sel) ∧
      Switch.Selected indexed m hop xs sel ∧ packet sel.packet = packet x := by
  have pos' : input.packets.val[rank.val]? = some x := by simpa [Vec.deref] using pos
  obtain ⟨v, inside, named, make⟩ := aligned.2 rank (List.getElem?_eq_some_iff.mp pos').choose
  refine ⟨v, inside, Option.some.inj (pos'.symm.trans named), ?_⟩
  intro incoming link
  obtain ⟨sel, get, win, selected⟩ := make incoming link
  have h := congrArg (fun ys => ys[rank.val]?) aligned.packets
  simp only [RoundSpec.offered, List.getElem?_map, pos, win, Option.map_some, Option.some.injEq] at h
  exact ⟨_, get, win, selected, h.symm⟩

/-- Per-frame consequence of the validator's maximum-frame check. No
restriction on the size or ordering of other classes is required. -/
def Frames (kind : RoundSpec.Kind) (q : Vec U64) (xs : Packets) : Prop :=
  kind = .drr → ∀ v ∈ xs,
    (values q).toArray[packetClass (packet v.2) (values q).length]! +
      (v.2.size_bytes.val - 1) < 2^64

/-- The per-class maximum need only dominate the physical waiters. A
zero maximum cannot be used by a positive-size packet of that class. -/
theorem frames_of_maxima (q d : Vec U64) (u : U64) (wf : Shape q d u)
    (xs : Packets) (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val) (maximum : Nat → Nat)
    (covers : ∀ v ∈ xs,
      v.2.size_bytes.val ≤ maximum (packetClass (packet v.2) (values q).length))
    (checked : ∀ i < (values q).length, maximum i ≠ 0 →
      (values q).toArray[i]! + (maximum i - 1) < 2^64) :
    Frames .drr q xs := by
  intro _ v mem
  have inside : packetClass (packet v.2) (values q).length < (values q).length :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt wf.1)
  have bound := covers v mem
  have live := positive v mem
  have fit := checked _ inside (by omega)
  omega

theorem Offers.capacity {kind : RoundSpec.Kind} {q : Vec U64} {indexed : Bool}
    (aligned : Offers indexed m hop xs input) (bounds : Frames kind q xs) (d : Vec U64) (u : U64) :
    Capacity kind q d u input.packets.deref := by
  intro drr i inside x head
  change i < (values q).length at inside
  change heads (values q).length (input.packets.deref.val.map packet) i = some x at head
  rw [first_eligible _ _ inside, aligned.packets, offered_eq] at head
  have cls : packetClass x (values q).length = i := by
    simpa using List.find?_some head
  obtain ⟨y, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some head)
  obtain ⟨v, mem, rfl⟩ := List.mem_map.mp member
  right
  subst i
  exact bounds drr v (List.mem_filter.mp mem).1

end RoundProof
