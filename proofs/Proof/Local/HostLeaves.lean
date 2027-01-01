import Proof.Local.HostSigns

/-! # The common part of a transmission start at a host -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (AfterStamp nsccAck nsccWrite nsccKind)
open DispatchProof.Completion (bound same)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l x y g' l' : State} {S C : Bool}
  {parent : event.Event} {children c c' : alloc.vec.Vec event.Event}

/-- The host of the worker's state has packet `q` in service. -/
def Serving (y : State) (q : Nat) : Prop := ∃ p, Serves y.hosts (some p) ∧ q = p.val

/-- The call owns no packet, and it may write the departure time into the packet that the host has in service after it. -/
def Owned.sends (y : State) : Owned := { has := fun _ => False, stamped := Serving y }

theorem whole_slot (whole : x.local_node = none) : scalar.TransitionState.local_state_slot x n = ok (.Ok (home n)) := by
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok]
theorem worker_slot (mine : x.local_node = some n) : scalar.TransitionState.local_state_slot x n = ok (.Ok 0#usize) := by
  unfold scalar.TransitionState.local_state_slot; rw [mine, local_slot_self]

theorem Serves.one {h : scalar.HostStore} {r r'} (S : Serves h r) (S' : Serves h r') : r = r' := by
  obtain ⟨_, _, a, x⟩ := S; obtain ⟨_, _, b, y⟩ := S'; cases a.symm.trans b; exact x.symm.trans y

/-- The serial state of the host has the same packet in service. -/
theorem Twin.serving {r} (T : Twin n A o g l) (S : Serves l.hosts r) : ∃ s, (HostArm.states g.hosts)[(home n).val]? = some s ∧ s.in_service = r := by
  obtain ⟨t, i, seat, is⟩ := S
  have there := T.hosts.mine _ seat
  simp only [seats, Option.bind_eq_some_iff] at there
  obtain ⟨s, at', there⟩ := there
  obtain ⟨_, _, there⟩ := Option.map_eq_some_iff.mp there
  exact ⟨s, at', (congrArg (fun x : Host => x.1.in_service) there).trans is⟩

/-- What leaves was waiting or was just made by this host. Both packet tables
    have it with exactly the same header. -/
def Sending (g l x y : State) (r : Option event.PayloadId) : Prop :=
  ∀ p, r = some p → (p.val ∈ waiting l ∨ packets g p.val = none ∧ packets l p.val = none) ∧
    ∃ e f, packets x p.val = some e ∧ packets y p.val = some f ∧ e.descriptor = f.descriptor

theorem sending (P : Part n g l) (T : Twin n nothing (g, l) x y) {r : Option event.PayloadId}
    (way : ∀ p, r = some p → packets y p.val ≠ none ∧
      (p.val ∈ waiting l ∨ packets g p.val = none ∧ packets l p.val = none)) :
    Sending g l x y r := by
  intro p is
  obtain ⟨here, from'⟩ := way p is
  obtain ⟨y, h'⟩ := Option.ne_none_iff_exists'.mp here
  obtain ⟨x, h, _⟩ := (T.held p.val).copy y h'
  have M := T.moved p.val
  refine ⟨from', x, y, h, h', ?_⟩
  rcases from' with wait | ⟨new, _⟩
  · obtain ⟨x₀, y₀, was', was, idle, _⟩ := (P.held p.val).waits wait
    obtain ⟨_, e, C⟩ := (P.held p.val).copy y₀ was
    cases was'.symm.trans e
    obtain ⟨_, e, d, _⟩ := (M.other id x₀ was').resolve_left fun no => no.1.elim
    cases h.symm.trans e
    obtain ⟨_, e, d'⟩ := M.stays id y₀ was idle
    cases h'.symm.trans e
    exact (d id).trans ((C.exact idle).1.trans (d' id).symm)
  · obtain ⟨_, e, d⟩ := M.comes id new x h
    cases h'.symm.trans e; exact d.symm

/-- Both engines start the same packet, with the same events and telemetry.
    Each may still have to write the NSCC departure time. The serial engine
    hands over the SACK blocks of the packet. -/
theorem host_starts {H : Bool} {out out' o₁ o₂ : Option Outgoing}
    (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (dry : Dry (g, l))
    (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (steered : S = true → DispatchProof.Completion.Steered g) (boxes : Boxes H out out')
    (off : H = true → g.has_selective_roce = false ∧ l.has_selective_roce = false)
    (serial : scalar.host.TransitionState.host_tx_ready H S C g n parent children out = ok (.Ok (), g', c, o₁))
    (local' : scalar.host.TransitionState.host_tx_ready H S C l n parent children out' = ok (.Ok (), l', c', o₂)) :
    c = c' ∧ Boxed H out out' o₁ o₂ ∧ ∃ z, HostHanding C n parent children c z g' ∧
      (H = true → Twin n nothing (g, l) z l') ∧
      (H = false → ∃ x y r, Twin n nothing (g, l) x y ∧ Serves y.hosts r ∧ Sending g l x y r ∧
        AfterStamp g.has_selective_roce parent.key.time_ns (r.map (·.val)) x z ∧
        AfterStamp l.has_selective_roce parent.key.time_ns (r.map (·.val)) y l') := by
  obtain ⟨z, one, -, over⟩ := host_start_over P.store serial
  obtain ⟨w, two, back, -⟩ := host_start_over P.lstore local'
  obtain ⟨x, one, fixed, first⟩ := start_before P.store (fun on => (off on).1) (whole_slot P.whole) one
  obtain ⟨y, two, kept, second⟩ := start_before P.lstore (fun on => (off on).2) (worker_slot P.mine) two
  obtain ⟨T, eq, boxed, r, serves, way⟩ := host_start_agree (P.twin nothing fun _ h => h.elim) host
    (fun _ => id) dry once roots ⟨rfl, rfl⟩ ready steered boxes _ _ one two _ _ rfl rfl
  refine ⟨eq, boxed, z, ?_⟩
  cases H with
  | true =>
    cases fixed rfl; cases kept rfl
    cases back.local T.mine
    exact ⟨over T.whole, fun _ => T, nofun⟩
  | false =>
    obtain ⟨s, there, is⟩ := T.serving serves
    have left := first rfl _ there
    rw [is] at left
    have leaves := sending P T way
    obtain ⟨t, i, seat, at'⟩ := serves
    have level : Level y.hosts := T.level
    have right := second rfl t (level.trans (by rw [seat]; rfl))
    rw [at'] at right
    have whole : z.local_node = none := by obtain ⟨_, _, rfl⟩ := left.alone; exact T.whole
    have mine : w.local_node = some n := by obtain ⟨_, _, rfl⟩ := right.alone; exact T.mine
    cases back.local mine
    exact ⟨over whole, nofun, fun _ => ⟨x, y, r, T, ⟨t, i, seat, at'⟩, leaves, left, right⟩⟩

end LocalProof
