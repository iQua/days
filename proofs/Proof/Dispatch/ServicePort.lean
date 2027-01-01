import Proof.Dispatch.Model
import Proof.Dispatch.Clock
import Proof.Dispatch.Ledger

/-! # A ready token names a port. The discipline names a packet.

The per-port functions still take positions relative to their own queue.
Only the interface to the LP uses positions in the concatenated queues.
The order of active transmissions and of their marks is port order. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live ServiceProof TimeProof

/-- What the rows supply to the body, as functions of the private state. -/
structure Port (R : NodeKind → Type) where
  /-- The queue position of the packet that leaves, if one may leave. -/
  pick : (k : NodeKind) → R k → Raw → List Nat → List Seen → Option Nat
  /-- The link out of the port, and the next LP of a packet. -/
  path : (k : NodeKind) → R k → image.PacketDescriptor → Option (Hop × U64)
  /-- The discipline's own step for the packet at a position. -/
  start : (k : NodeKind) → R k → List Seen → Nat → Raw → R k
  /-- What the packet brings to the next LP besides itself, from the state
      before the service. HPCC's record is the only case. -/
  hands : (k : NodeKind) → R k → List Seen → Nat → Service → Prop := fun _ _ _ _ _ => True
  /-- The control frame that the start sends first, with the cursor as its
      sequence number. A port without PFC and credits sends none. -/
  ahead : (k : NodeKind) → R k → List Seen → Nat → Raw → U64 → Option Recorded := fun _ _ _ _ _ _ => none
  /-- A successful start accounts for any control frame selected for
      publication. The new state includes the other ports. -/
  confirmed : (k : NodeKind) → R k → R k → List Seen → Nat → Raw → Option Recorded → Prop :=
    fun _ _ _ _ _ _ _ => True
  /-- The selected frame may acquire CE at a switch after the byte debit. -/
  departure : (k : NodeKind) → R k → List Seen → Nat → Raw → U64 → Bool := fun _ _ _ _ _ _ => false
  /-- The port marks at departure, and records the packet as it leaves. -/
  notes : (k : NodeKind) → R k → List Seen → Nat → Bool := fun _ _ _ _ => false
  /-- The packet in service, from the packet that waited. A Swift host writes the time
      into its header. -/
  sends : (k : NodeKind) → List Seen → Raw → List Seen := fun _ seen _ => seen

  /-- The queue looked up by the ready token, before taking any packet. -/
  slot : Raw → Nat := fun _ => 0
  focus : (k : NodeKind) → R k → Nat → R k := fun _ r _ => r
  install : (k : NodeKind) → R k → Nat → R k → R k := fun _ _ _ q => q
  /-- The publication decision at a selected port can also read sibling monitors. -/
  aheadAt : (k : NodeKind) → R k → Nat → List Seen → Nat → Raw → U64 → Option Recorded :=
    fun k r j => ahead k (focus k r j)

variable {R : NodeKind → Type} {T : Type}

namespace Port

/-- Translate a port's local scheduler positions to and from LP positions. -/
def select (p : Port R) (layout : Option (List PortRow)) (a : Raw) : Port R :=
  match layout with
  | none => p
  | some ps =>
    let j := p.slot a
    let skip := (PortRow.waiting (ps.take j)).length
    let ids := (ps[j]?.map PortRow.queue).getD []
    let view := fun (w : List Seen) => (w.drop skip).take ids.length
    { p with
      pick := fun k r e _ w => (p.pick k (p.focus k r j) e ids (view w)).map (skip + ·)
      path := fun k r packet => p.path k (p.focus k r j) packet
      start := fun k r w i e => p.install k r j (p.start k (p.focus k r j) (view w) (i - skip) e)
      hands := fun k r w i s => p.hands k (p.focus k r j) (view w) (i - skip) s
      confirmed := fun k r out w i => p.confirmed k (p.focus k r j) out (view w) (i - skip)
      ahead := fun k r w i e seq => p.aheadAt k r j (view w) (i - skip) e seq
      departure := fun k r w i e _ => p.departure k (p.focus k r j) (view w) (i - skip) e ⟨BitVec.ofNat _ j⟩
      notes := fun k r w i => p.notes k (p.focus k r j) (view w) (i - skip) }

@[simp] theorem select_one (p : Port R) (a : Raw) : p.select none a = p := rfl

theorem select_quiet {p : Port R} {k : NodeKind} (quiet : ∀ r w i, p.notes k r w i = false)
    (layout : Option (List PortRow)) (a : Raw) (r : R k) (w : List Seen) (i : Nat) :
    (p.select layout a).notes k r w i = false := by
  cases layout <;> exact quiet ..

end Port

/-- The private state after a token that serves nothing. -/
def spent {T : Type} (p : Private T) : Private T := { p with wake := false }

/-- The private state after the packet at position `i` starts service. -/
def started {T : Type} (p : Private T) (rest : T) (i seq : Nat) : Private T :=
  { p with wake := false, cursor := seq + 2, waiting := p.waiting.eraseIdx i
           serving := p.waiting[i]?.toList, rest := rest }

/-- The marks follow the wire copies in order, and the served packet is now
    the last of them. -/
def remark (marks : List Nat) (id : Nat) : List Nat :=
  marks.filter (· != id) ++ (if marks.contains id then [id] else [])

namespace Private

/-- A ready single port has no service. A ready port of a switch may
    have siblings with outstanding transmissions. -/
def occupied (p : Private T) : List Nat := (p.layout.map PortRow.committed).getD []

def free (p : Private T) (k : NodeKind) (j : Nat) : Prop :=
  match p.layout with
  | none => True
  | some ps => k = .switch ∧ ∃ t, ps[j]? = some t ∧ t.busy = none

theorem free_host {p : Private T} {j : Nat} (h : p.free .host j) : p.layout = none := by
  unfold free at h
  split at h
  · assumption
  · cases h.1

/-- The position of the new service amongst the active ports. -/
def before (p : Private T) (j : Nat) : Nat :=
  ((p.layout.map fun ps => PortRow.committed (ps.take j)).getD []).length

def engage (p : Private T) (j id : Nat) : List Nat :=
  match p.layout with
  | none => [id]
  | some _ => p.occupied.insertIdx (p.before j) id

/-- The marked services of ports after j stay at the end. -/
def moveMark (p : Private T) (j : Nat) (marks : List Nat) (id : Nat) : List Nat :=
  match p.layout with
  | none => remark marks id
  | some ps =>
    let rest := marks.filter (· != id)
    if marks.contains id then rest.insertIdx (rest.length - (PortRow.marked (ps.drop j)).length) id
    else rest

theorem engage_perm (p : Private T) (j id : Nat) :
    (p.engage j id).Perm (id :: p.occupied) := by
  unfold engage
  cases h : p.layout with
  | none => simp [occupied, h]
  | some ps =>
    apply List.perm_insertIdx
    simp only [before, occupied, h, Option.map_some, Option.getD_some]
    exact (List.take_sublist j ps |>.filterMap PortRow.busy).length_le

theorem moveMark_perm (p : Private T) (j : Nat) (marks : List Nat) (id : Nat) :
    (p.moveMark j marks id).Perm (remark marks id) := by
  cases h : p.layout with
  | none => simp [moveMark, h]
  | some ps =>
    simp only [moveMark, h, remark]
    split
    · exact (List.perm_insertIdx _ _ (Nat.sub_le ..)).trans (List.perm_append_singleton ..).symm
    · simp

/-- Spending a token clears the reservation only on its port. -/
def spend (p : Private T) (j : Nat) : Private T :=
  match p.layout with
  | none => spent p
  | some ps => { p with wake := p.wake && j != 0, layout := some (ps.modify j ({ · with wake := false })) }

/-- Install the service in its port and retain all other snapshots. -/
def launch (p : Private T) (r : T) (j i id seq : Nat) (mark : Bool) (sent : List Seen) : Private T :=
  let base := { started p r i seq with serving := sent }
  match p.layout with
  | none => base
  | some ps =>
    let skip := (PortRow.waiting (ps.take j)).length
    let serving := p.serving.take (p.before j) ++ sent ++ p.serving.drop (p.before j)
    { base with wake := p.wake && j != 0, serving := serving
                layout := some (ps.modify j fun t => ⟨t.queue.eraseIdx (i - skip), some id, mark, false⟩) }

theorem ready_one (p : Private T) (one : p.layout = none) (k : NodeKind) (j i id seq : Nat)
    (marks : List Nat) (r : T) (mark : Bool) (sent : List Seen) :
    p.free k j ∧ p.occupied = [] ∧ p.spend j = spent p ∧ p.engage j id = [id] ∧
    p.moveMark j marks id = remark marks id ∧
    p.launch r j i id seq mark sent = { started p r i seq with serving := sent } := by
  simp [free, occupied, spend, engage, moveMark, launch, one]

end Private

end DispatchProof.Model
