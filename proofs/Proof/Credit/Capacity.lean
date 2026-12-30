import Proof.Credit.Conservation
import Proof.Nvlink.Delay
import Proof.Queue.Arrival

/-! Lossless credit admission. The sum is over incoming links, not flows.
Saturating the accumulator at 128 bits cannot disguise an excess over any
representable limit. The waiting packets for one queue can occupy only a
part of each grant: other queues and the network may own the rest. -/

namespace CreditSpec

def byteLimit (gs : List Grant) : Nat := (gs.map fun g => g.units * g.quantum).sum
def packetLimit (gs : List Grant) : Nat := (gs.map Grant.units).sum

/-- Each list is the physical queue projected onto a single input. Only
the two additive statistics are needed here: scheduling order is immaterial. -/
inductive Reserved : List Grant → Nat → Nat → Prop where
  | nil : Reserved [] 0 0
  | cons {g : Grant} {gs count depth} {waiting : List Nat} {p : Pool} {rest : Ledger} :
      0 < g.quantum → (∀ b ∈ waiting, 0 < b) →
      p.held = (waiting.map (cost g.quantum)).sum → (rest.withPool p).conserved g →
      Reserved gs count depth →
      Reserved (g :: gs) (waiting.length + count) (waiting.sum + depth)

theorem reserved_limits {gs : List Grant} {count depth : Nat}
    (h : Reserved gs count depth) :
    count ≤ packetLimit gs ∧ depth ≤ byteLimit gs ∧ count ≤ depth := by
  induction h with
  | nil => simp [byteLimit, packetLimit]
  | @cons g gs count depth waiting p rest q positive held whole _ ih =>
    have h := tracker_bound whole
    have packets := packets_bound q waiting positive
    have bytes := (reserved_bounds q waiting).1
    unfold reserved at bytes
    have cap := Nat.mul_le_mul_right g.quantum (show p.held ≤ g.units by omega)
    have length : waiting.length ≤ waiting.sum := by
      clear held whole h packets bytes cap
      induction waiting with
      | nil => simp
      | cons a xs ih =>
        simp only [List.forall_mem_cons, List.length_cons, List.sum_cons] at *
        have := ih positive.2
        omega
    simp only [packetLimit, byteLimit, List.map_cons, List.sum_cons] at *
    rw [← held] at bytes
    omega

/-- Move one charged packet from the network to its destination queue.
The partition is presented with the incoming link first. Both sums are
permutation invariant. -/
theorem reserve_arrival {g : Grant} {gs : List Grant} {p : Pool} {rest : Ledger}
    {waiting : List Nat} {bytes count depth : Nat}
    (q : 0 < g.quantum) (positive : ∀ b ∈ waiting, 0 < b) (size : 0 < bytes)
    (held : p.held = (waiting.map (cost g.quantum)).sum)
    (whole : (rest.withPool p).conserved g) (flight : cost g.quantum bytes ≤ rest.forward)
    (other : Reserved gs count depth) :
    Reserved (g :: gs) (waiting.length + count + 1) (waiting.sum + depth + bytes) ∧
    ((rest.withPool p).arrive (cost g.quantum bytes)).conserved g := by
  have conserved := arrive_conserved whole flight
  have charged :
      (({rest with forward := rest.forward - cost g.quantum bytes}).withPool
        (p.accept (cost g.quantum bytes))).conserved g := by
    simpa only [Ledger.arrive, Ledger.withPool, Pool.accept, Nat.add_assoc] using conserved
  have next := Reserved.cons (waiting := bytes :: waiting) q
    (List.forall_mem_cons.mpr ⟨size, positive⟩)
    (by simp [Pool.accept, held, Nat.add_comm]) charged other
  exact ⟨by simpa only [List.length_cons, List.sum_cons, Nat.add_comm, Nat.add_assoc,
    Nat.add_left_comm] using next, conserved⟩

theorem capacity_perm {gs gs' : List Grant} {bytes : Bool} {limit : Nat} (perm : gs.Perm gs') :
    capacity bytes limit gs ↔ capacity bytes limit gs' := by
  unfold capacity
  rw [(perm.map Grant.units).sum_eq, (perm.map fun g => g.units * g.quantum).sum_eq]

end CreditSpec

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate.credit
open CreditSpec

def Accounts (s : Reservation) (gs : List Grant) : Prop :=
  s.packets.val = min (2 ^ 128 - 1) (packetLimit gs) ∧
  s.bytes.val = min (2 ^ 128 - 1) (byteLimit gs)

theorem empty_reservation : Accounts ⟨0#u128, 0#u128⟩ [] := by
  simp [Accounts, packetLimit, byteLimit]

theorem include_grant {s : Reservation} {gs : List Grant} (h : Accounts s gs)
    (c : CreditEgressState) :
    ∃ t, s.include c = ok t ∧ Accounts t (grant c :: gs) := by
  obtain ⟨p, mul, value⟩ := EcnProof.wide_product c.initial_credits c.unit_bytes
  simp only [Reservation.include, lift, bind_ok, mul]
  refine ⟨_, rfl, ?_⟩
  simp only [Accounts, packetLimit, byteLimit, grant, List.map_cons, List.sum_cons,
    NvlinkProof.sat_add_val, core.convert.num.FromU128U64.from_val_eq, value] at *
  omega

def permitted (pol : model.DropMarkPolicy) (limit : U64) (gs : List Grant) : Prop :=
  match pol with
  | .TailDrop => capacity false limit.val gs
  | .EcnRamp p => capacity true p.capacity_bytes.val gs
  | .EcnRampAtDeparture _ => False

theorem fits_iff {s : Reservation} {gs : List Grant} (h : Accounts s gs)
    (pol : model.DropMarkPolicy) (limit : U64) :
    s.fits pol limit = ok true ↔ permitted pol limit gs := by
  cases pol with
  | EcnRampAtDeparture _ => simp [Reservation.fits, permitted]
  | TailDrop =>
    have := limit.hBounds
    simp only [permitted, capacity, Accounts, packetLimit, byteLimit, Reservation.fits, lift,
      bind_ok, Bool.false_eq_true, ↓reduceIte, UScalar.eq_equiv, UScalar.le_equiv,
      show (0#u64).val = 0 from rfl, core.convert.num.FromU128U64.from_val_eq,
      NvlinkProof.u64_MAX] at *
    split_ifs <;> simp_all; omega
  | EcnRamp p =>
    have : p.capacity_bytes.val ≤ 2 ^ 64 - 1 := U64.le_max _
    simp only [permitted, capacity, Accounts, byteLimit, Reservation.fits, lift, bind_ok,
      ↓reduceIte, UScalar.le_equiv, ok.injEq, decide_eq_true_eq,
      core.convert.num.FromU128U64.from_val_eq] at *
    omega

private theorem marked_or_enqueued (node : NodeId) (p : Prop) [Decidable p] :
    ok (QueueRole.verdict node (some (if p then .mark else .enqueue))) = ok (.Ok .Enqueue) ∨
    ok (QueueRole.verdict node (some (if p then .mark else .enqueue))) = ok (.Ok .Mark) := by
  by_cases h : p <;> simp [h, QueueRole.verdict, QueueProof.answer]

/-- The actual Q1 policy and packet, including the overflow and marking
branches. The last packet of a fully reserved queue is never dropped. -/
theorem lossless {pol : model.DropMarkPolicy} {cap count depth : U64} {gs : List Grant}
    {pkt : PacketDescriptor} (adm : QueueRole.Admitted pol) (limit : permitted pol cap gs)
    (line : Reserved gs (count.val + 1) (depth.val + pkt.size_bytes.val))
    (seed : U64) (e : Event) (slot : U64) :
    scalar.queue.decide pol cap count depth pkt seed e slot = ok (.Ok .Enqueue) ∨
    scalar.queue.decide pol cap count depth pkt seed e slot = ok (.Ok .Mark) := by
  rw [QueueRole.decide_spec pol adm]
  have bounds := reserved_limits line
  cases pol with
  | EcnRampAtDeparture _ => exact False.elim limit
  | TailDrop =>
    simp only [permitted, capacity, Bool.false_eq_true, ↓reduceIte] at limit
    simp only [packetLimit, byteLimit] at bounds
    have packets : ¬ QueueSpec.maxWord < count.val + 1 := by
      unfold QueueSpec.maxWord QueueSpec.word
      omega
    have bytes : ¬ QueueSpec.maxWord < depth.val + pkt.size_bytes.val := by
      unfold QueueSpec.maxWord QueueSpec.word
      omega
    have fits : ¬ (cap.val ≠ 0 ∧ cap.val < count.val + 1) := by omega
    left
    simp only [QueueRole.decision, QueueRole.onEntry, QueueRole.markPoint, QueueRole.policyOf, QueueSpec.Policy.decide, QueueSpec.tailDrop,
      QueueRole.packetOf, packets, bytes, fits, ↓reduceIte, QueueRole.verdict, QueueProof.answer]
  | EcnRamp p =>
    have cap64 : p.capacity_bytes.val ≤ QueueSpec.maxWord := by
      unfold QueueSpec.maxWord QueueSpec.word
      exact U64.le_max _
    simp only [permitted, capacity, ↓reduceIte] at limit
    simp only [byteLimit] at bounds
    have fits : ¬ (QueueSpec.maxWord < depth.val + pkt.size_bytes.val ∨
        p.capacity_bytes.val < depth.val + pkt.size_bytes.val) := by omega
    simp only [QueueRole.decision, QueueRole.onEntry, QueueRole.markPoint, QueueRole.policyOf, QueueSpec.Policy.decide,
      QueueRole.packetOf, QueueSpec.Ramp.decide, QueueProof.ramp, EcnProof.cfg, fits, ↓reduceIte]
    exact marked_or_enqueued _ _

end CreditProof
