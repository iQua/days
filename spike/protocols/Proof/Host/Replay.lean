import Proof.Host.Scan

namespace HostProof

open Aeneas Aeneas.Std Result RustHost.image RustHost.scalar
open LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.isControl LeanGuard.Days.LinkReplay.insertHost
  from LeanGuard.Days.LinkReplay

/-- One entry of the host queue with the corresponding witness fields. -/
structure Entry where
  resident : ResidentPacket
  packet : Packet
  hop : Nat

def Entry.pos (x : Entry) : Position := (x.resident.descriptor.id.val, x.hop)

def Present (packets : Packets) (t : Times) (x : Entry) : Prop :=
  lookup packets x.pos.1 "host packet" = .ok x.packet ∧
  Matches x.resident.descriptor x.packet ∧
  t.getD x.packet.payload 0 = (x.resident.source_time_ns.getD 0#u64).val

def flags (t : Times) (p : Packet) (xs : List Entry) : List Bool :=
  xs.map (fun x => before t p x.packet)

def position (d : PacketDescriptor) (now : U64) (xs : List ResidentPacket) : Result Nat := do
  let control ← d.kind.is_roce_control
  let tests ← xs.mapM (precedes d now)
  ok (choose control tests)

private def visit (packets : Packets) (t : Times) (p : Packet) (pos : Position)
    (i : Nat) : Except String (ForInStep Nat) := do
  let q ← lookup packets pos.1 "host packet"
  if compare (replayKey t p) (replayKey t q) == .lt then return .done i
  return .yield (i + 1)

variable {packets : Packets} {t : Times} {p : Packet} {xs : List Entry}

private theorem visits (i : Nat) (rows : ∀ x ∈ xs, Present packets t x) :
    forIn (xs.map Entry.pos) i (visit packets t p) = .ok (i + front (flags t p xs)) := by
  induction xs generalizing i with
  | nil => simp [front, flags]; rfl
  | cons x xs ih =>
    have found := (rows x (by simp)).1
    have rest := ih (i + 1) (fun y m => rows y (List.mem_cons_of_mem x m))
    rw [List.map_cons, List.forIn_cons]
    have one : visit packets t p x.pos i =
        .ok (if before t p x.packet then ForInStep.yield (i + 1) else .done i) := by
      simp [visit, found, before, Bind.bind, Except.bind, Pure.pure, Except.pure]
      split <;> simp_all
    rw [one]
    simp only [front, flags, List.map_cons, List.idxOf_cons, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    cases before t p x.packet
    · rfl
    · simpa [front, flags, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rest

/-- The loop in the original private checker, for arbitrary successful lookup
    rows. It scans from the front even for data. -/
theorem insert_host_refines (q : Queue) (waiting : q.waiting = xs.map Entry.pos)
    (rows : ∀ x ∈ xs, Present packets t x) :
    LeanGuard.Days.LinkReplay.insertHost packets t p q =
      .ok {q with waiting := q.waiting.insertIdx (front (flags t p xs)) (p.payload, 0)} := by
  change (do
    let i ← forIn q.waiting 0 (visit packets t p)
    pure {q with waiting := q.waiting.insertIdx i (p.payload, 0)}) = _
  rw [waiting, visits 0 rows, Nat.zero_add]
  rfl

private theorem flags_refines (d : PacketDescriptor) (now : U64) (fresh : Matches d p)
    (arrived : t.getD p.payload 0 = now.val) (rows : ∀ x ∈ xs, Present packets t x)
    (tie : ∀ x ∈ xs, Aligned now p x.packet x.resident) :
    (xs.map Entry.resident).mapM (precedes d now) = ok (flags t p xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have row := rows x (by simp)
    have atHead := (precedes_refines_iff d now x.resident t p x.packet
      fresh row.2.1 arrived row.2.2).mpr (tie x (by simp))
    have rest := ih (fun y m => rows y (List.mem_cons_of_mem x m))
      (fun y m => tie y (List.mem_cons_of_mem x m))
    rw [List.map_cons, List.mapM_cons, atHead, rest]
    simp only [bind_tc_ok]
    rfl

theorem position_refines_iff (d : PacketDescriptor) (now : U64) (fresh : Matches d p)
    (arrived : t.getD p.payload 0 = now.val) (rows : ∀ x ∈ xs, Present packets t x)
    (tie : ∀ x ∈ xs, Aligned now p x.packet x.resident) :
    position d now (xs.map Entry.resident) = ok (front (flags t p xs)) ↔
      LeanGuard.Days.LinkReplay.isControl p = true ∨
        (flags t p xs).Pairwise (fun x y => y = true → x = true) := by
  simp only [position, (control_refines d p fresh).2, flags_refines d now fresh arrived rows tie,
    bind_ok, Result.ok.injEq, choose_refines_iff]

end HostProof
