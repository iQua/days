import Proof.Dispatch.SwitchBare

/-! # The choice and the effect are not vacuous

Two packets of different classes wait at a port without PFC or credits. Under
WRR with the cursor at the second class, the packet behind the head leaves.
Under FIFO the head leaves. The start charges the bytes of the packet that
leaves, and no other. -/

namespace DispatchProof.SwitchReady.Witness

open Aeneas Aeneas.Std RustTime DaysExecutor FelProof.Live Model SwitchArm

/-- Packet 0 of flow 0 has 1500 bytes. Packet 10 of flow 1 has 64. -/
def big : RustTime.image.PacketDescriptor := ⟨0#u64, 0#u64, 1500#u64, false, .Data⟩
def small : RustTime.image.PacketDescriptor := ⟨10#u64, 1#u64, 64#u64, false, .Data⟩

def waiting : List Seen := [some (none, big), some (none, small)]

def second : RoundSpec.State := ⟨.wrr, [1, 1], 1, [0, 0]⟩

theorem behind {kept : Kept} {q : RustTime.image.SwitchQueueState} (one : kept.queues = [q])
    (round : roundOf q.scheduler = some second) : bare.pick kept [0, 10] waiting = some 1 := by
  have notHead : byHead kept = false := by
    simp only [byHead, one, servesHead]
    cases h : q.scheduler <;> simp [h, roundOf] at round ⊢
  have chosen : RoundSpec.choose second
      ((descriptors waiting).map RoundProof.packet) ((descriptors waiting).map RoundProof.packet) =
        .ok (some ⟨RoundProof.packet small, { second with counters := [0, 1] }, 0⟩) := by
    decide +kernel
  simp only [bare, notHead, Bool.false_eq_true, ite_false, rounds, turn, one, round, chosen]
  rfl

theorem head {kept : Kept} {q : RustTime.image.SwitchQueueState} (one : kept.queues = [q])
    (fifo : q.scheduler = .Fifo) : bare.pick kept [0, 10] waiting = some 0 := by
  simp [bare, byHead, one, servesHead, fifo, heads]

/-- The counter held both packets. Packet 10 takes its own 64 bytes with it. -/
theorem charges {v : alloc.vec.Vec U64} (both : v.val = [1564#u64]) :
    (charged (some v) waiting 1).map (·.val) = some [1500#u64] := by
  have less : U64.checked_sub 1564#u64 64#u64 = some 1500#u64 := by rfl
  simp [charged, waiting, both, small, less]

end DispatchProof.SwitchReady.Witness
