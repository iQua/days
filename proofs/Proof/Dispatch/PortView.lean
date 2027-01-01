import Proof.Dispatch.SwitchState
import Proof.Dispatch.PortRelease

/-! # Reading a single port of a switch

A discipline sees its own queue, one byte counter, and its class order
and side tables. All ports see the same physical number, event counts,
and node cursor. The two lists of descriptors are split using the lengths
of the preceding queues and the number of earlier occupied slots. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion

namespace Kept

def info (k : Kept) (i : Nat) : PortInfo :=
  match i with
  | 0 => ⟨k.order, k.records, k.options⟩
  | j + 1 => k.more[j]?.getD ⟨none, fun _ => none, fun _ => none⟩

def oneByte (b : U64) : alloc.vec.Vec U64 := alloc.vec.Vec.from [b] (by scalar_tac)

def byteAt (bytes : Option (alloc.vec.Vec U64)) (i : Nat) : Option (alloc.vec.Vec U64) :=
  (bytes.bind fun v => v.val[i]?).map oneByte

def focus (k : Kept) (i : Nat) : Kept :=
  let side := k.info i
  { k with queues := k.queues[i]?.toList, bytes := byteAt k.bytes i,
           order := side.order, records := side.records, options := side.options, more := [] }

/-- The completion step changes only the scheduler of the selected port.
    The shared counters are taken directly from the new node row. -/
def finish (k : Kept) (i : Nat) (done : Kept) : Kept :=
  match done.queues with
  | [q] => { k with queues := k.queues.set i q }
  | _ => k

end Kept

/-- The private data the discipline reads at this port. -/
def atPort (r : Row Kept) (i : Nat) : Kept :=
  match r.layout with
  | none => r.rest
  | some _ => r.rest.focus i

def Configured (good : Kept → Prop) (r : Row Kept) : Prop :=
  ∀ i p, r.ports[i]? = some p → good (atPort r i)

theorem atPort_one {r : Row Kept} (one : r.layout = none) (i : Nat) : atPort r i = r.rest := by
  rw [atPort, one]

theorem Configured.one {good : Kept → Prop} {r : Row Kept} (single : r.layout = none) :
    Configured good r ↔ good r.rest := by
  obtain ⟨p, eq⟩ := r.singleton single
  simp only [Configured, atPort_one single]
  exact ⟨fun h => h 0 p (by simp [eq]), fun h _ _ _ => h⟩

abbrev PortInvariant := Kept → Nat → List Nat → List Seen → List Seen → Prop

variable {H : Type}

/-- Each port has a separate invariant, including when others are busy.
    On a host or a single-queue switch this is the original role view. -/
def EachPort (P : PortInvariant) (st : RoleState (family (Role H)) .switch) : Prop :=
  let x := st.privateState
  match x.layout with
  | none => P x.rest x.cursor st.wireCopies x.waiting x.serving
  | some ps => ∀ i port, ps[i]? = some port →
    let prior := ps.take i
    P (Kept.focus x.rest i) x.cursor (port.queue ++ port.busy.toList)
      ((x.waiting.drop (PortRow.waiting prior).length).take port.queue.length)
      ((x.serving.drop (PortRow.committed prior).length).take port.busy.toList.length)

theorem EachPort.one {P : PortInvariant} {st : RoleState (family (Role H)) .switch}
    (one : st.privateState.layout = none) :
    EachPort P st ↔ P st.privateState.rest st.privateState.cursor st.wireCopies
      st.privateState.waiting st.privateState.serving := by simp only [EachPort, one]

theorem slice_of {α β : Type} (f : α → β) (xs ys zs : List α) :
    ((((xs ++ (ys ++ zs)).map f).drop xs.length).take ys.length) = ys.map f := by
  rw [List.map_append, List.map_append]
  have left : (xs.map f).length = xs.length := List.length_map f
  have mid : (ys.map f).length = ys.length := List.length_map f
  rw [← left, ← mid, List.drop_left, List.take_left]

theorem port_waiting {ps : List PortRow} {i : Nat} {p : PortRow} (found : ps[i]? = some p)
    {α : Type} (f : Nat → α) :
    (((PortRow.waiting ps).map f).drop (PortRow.waiting (ps.take i)).length).take p.queue.length =
      p.queue.map f := by
  obtain ⟨l, r, length, split, _⟩ := PortRow.focus found
  rw [split, ← length, List.take_left, PortRow.waiting_eq, PortRow.waiting_eq,
    List.flatMap_append, List.flatMap_cons]
  exact slice_of ..

theorem port_serving {ps : List PortRow} {i : Nat} {p : PortRow} (found : ps[i]? = some p)
    {α : Type} (f : Nat → α) :
    (((PortRow.committed ps).map f).drop (PortRow.committed (ps.take i)).length).take p.busy.toList.length =
      p.busy.toList.map f := by
  obtain ⟨l, r, length, split, _⟩ := PortRow.focus found
  rw [split, ← length, List.take_left]
  have slices : PortRow.committed (l ++ p :: r) =
      PortRow.committed l ++ (p.busy.toList ++ PortRow.committed r) := by
    cases h : p.busy <;> simp [PortRow.committed, h]
  rw [slices]
  exact slice_of ..

theorem EachPort.decode_iff {t : Table} {r : Row Kept} {P : PortInvariant} :
    EachPort P (decode (R := Role H) (k := .switch) t r) ↔
      ∀ i p, r.ports[i]? = some p →
        P (atPort r i) r.cursor (p.queue ++ p.busy.toList) (p.queue.map fun x => (t x).map Resident.seen)
          (p.busy.toList.map t.serving) := by
  by_cases one : r.layout = none
  · obtain ⟨p, shape⟩ := r.singleton one
    rw [EachPort.one (by exact one)]
    simp only [decode, RoleState.wireCopies, atPort_one one, shape]
    erw [(r.single shape).1, (r.single shape).2.2.2.2.1]
    refine ⟨fun h i q read => ?_, fun h => h 0 p rfl⟩
    cases i <;> simp at read
    subst q
    exact h
  · simp only [EachPort, decode, Row.layout_some one, atPort, Row.queue]
    erw [Row.layout_some one, Row.committed_eq]
    dsimp only [Row.queue]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro p
    exact forall_congr' fun found => by rw [port_waiting found, port_serving found]

end DispatchProof.SwitchArm
