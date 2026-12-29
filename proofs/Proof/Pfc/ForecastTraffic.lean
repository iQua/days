import Proof.Pfc.ForecastInclude

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate
open Admission (Counters word packetClass)

abbrev Flags := Aeneas.Std.Array Bool 8#usize

def enabled (xoff : Counters) (p : Nat) : Bool := decide (word xoff p ≠ 0)
def flag (a : Flags) (p : Nat) : Bool := a.val[p]?.getD false

def charge (x : Counters) (traffic : List Traffic) : Nat :=
  (traffic.map fun e => e.monitored (enabled x)).sum

def touches (rows : List Traffic) (p : Nat) : Prop :=
  ∃ r ∈ rows, r.priority = p ∧ r.packets ≠ 0

/-- A partial traversal preserves earlier bits and sets exactly the
enabled classes represented by nonzero packet counts. -/
def Marked (x : Counters) (before after : Flags) (rows : List Traffic) : Prop :=
  ∀ p, p < 8 → (flag after p ↔ flag before p ∨ (enabled x p ∧ touches rows p))

@[simp] theorem charge_nil (x : Counters) : charge x [] = 0 := rfl

@[simp] theorem charge_cons (x : Counters) (r : Traffic) (rows : List Traffic) :
    charge x (r :: rows) = r.monitored (enabled x) + charge x rows := by simp [charge]

@[simp] theorem charge_append (x : Counters) (a b : List Traffic) :
    charge x (a ++ b) = charge x a + charge x b := by simp [charge]

@[simp] theorem marked_nil (x : Counters) (a : Flags) : Marked x a a [] := by
  intro p _
  simp [touches]

theorem Marked.append {x : Counters} {a b c : Flags} {left right : List Traffic}
    (h : Marked x a b left) (k : Marked x b c right) : Marked x a c (left ++ right) := by
  intro p hp
  rw [k p hp, h p hp]
  simp only [touches, List.mem_append, or_and_right, exists_or]
  rw [or_assoc, and_or_left]

theorem no_marks {x : Counters} {a : Flags} {rows : List Traffic}
    (off : ∀ e ∈ rows, enabled x e.priority = false ∨ e.packets = 0) :
    Marked x a a rows ∧ charge x rows = 0 := by
  constructor
  · intro p _
    refine ⟨.inl, ?_⟩
    rintro (set | ⟨on, e, mem, rfl, nonempty⟩)
    · exact set
    · exact ((Bool.eq_false_iff.mp ((off _ mem).resolve_right nonempty)) on).elim
  · induction rows with
    | nil => rfl
    | cons e tail ih =>
      rw [charge_cons, ih (fun r hr => off _ (.tail _ hr))]
      rcases off e (.head _) with disabled | zero <;> simp [Traffic.monitored, *]

theorem set_flag {a b : Flags} {i : Usize} (hi : i.val < 8)
    (write : a.update i true = ok b) (p : Nat) :
    flag b p ↔ flag a p ∨ i.val = p := by
  obtain ⟨_, done, rfl⟩ := Protocols.success (Array.update_spec a i true (by simpa using hi))
  rw [done, ok.injEq] at write
  rw [← write]
  by_cases same : i.val = p
  · subst p
    simp [flag, hi]
  · simp [flag, same]

theorem emit {x : Counters} {a b : Flags} {i : Usize} {n : Nat} (hi : i.val < 8)
    (on : enabled x i.val) (positive : n ≠ 0) (write : a.update i true = ok b) :
    Marked x a b [⟨i.val, n⟩] ∧ charge x [⟨i.val, n⟩] = n := by
  constructor
  · intro p _
    rw [set_flag hi write]
    by_cases same : i.val = p
    · subst p
      simp [touches, on, positive]
    · simp [touches, same]
  · simp [Traffic.monitored, on]

def dataKind : PacketKind → Bool
  | .Data | .TcpData _ | .RoceData _ | .SwiftData _ | .HpccData _ | .RoceTrimmed _ => true
  | _ => false

theorem data_kind (d : PacketDescriptor) : d.kind.is_data = ok (dataKind d.kind) := by
  cases d.kind <;> rfl

def upcoming (atHop : PayloadId → PacketPosition) (d : PacketDescriptor) (hop : Nat) : Bool :=
  let pos := atHop d.id
  pos.first_crossing == core.num.Usize.MAX || decide (pos.first_crossing.val ≤ hop)

theorem upcoming_iff (atHop : PayloadId → PacketPosition) (d : PacketDescriptor) (hop : Nat) :
    upcoming atHop d hop ↔ reaches (atHop d.id) hop := by simp [upcoming, reaches]

def directed (data : Bool) (pending : List PacketDescriptor) : List PacketDescriptor :=
  pending.filter fun d => dataKind d.kind == data

def passing (pos : PayloadId → PacketPosition) (f : FlowDescriptor) (data : Bool)
    (hop : Nat) (pending : List PacketDescriptor) : List Traffic :=
  ((directed data pending).filter fun d => upcoming pos d hop).map fun d =>
    ⟨packetClass f d.kind, 1⟩

def classFor (f : FlowDescriptor) (data : Bool) : U8 :=
  if data then f.priority else f.feedback_priority

def routeFor (f : FlowDescriptor) (data : Bool) : List LinkId :=
  if data then f.route.val else f.reverse_route.val

/-- For this direction, remove *all* residents from the transport count,
then put back only the ones that can still reach the controlled hop.
The two lists of direction indices are ordinary route facts. -/
def demand (pos : PayloadId → PacketPosition) (link : LinkId) (f : FlowDescriptor)
    (data : Bool) (total : U64) (pending : List PacketDescriptor) : List Traffic :=
  passing pos f data ((routeFor f data).idxOf link) pending ++
    [⟨(classFor f data).val, total.val - (directed data pending).length⟩]

theorem disabled {pos : PayloadId → PacketPosition} {x : Counters}
    {f : FlowDescriptor} {data : Bool} {before : Flags}
    (link : LinkId) (total : U64) (pending : List PacketDescriptor)
    (off : enabled x (classFor f data).val = false)
    (generic : enabled x f.priority.val = false) :
    Marked x before before (demand pos link f data total pending) ∧
    charge x (demand pos link f data total pending) = 0 := by
  apply no_marks
  intro e member
  left
  rcases List.mem_append.mp member with resident | generated
  · obtain ⟨d, eligible, rfl⟩ := List.mem_map.mp resident
    have direction := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp eligible).1).2
    change enabled x (packetClass f d.kind) = false
    subst data
    cases tag : d.kind <;> rw [tag] at off <;> first | exact generic | exact off
  · rw [List.mem_singleton.mp generated]
    exact off

end PfcControl.Validated.Forecast
