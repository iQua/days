import Proof.Dispatch.FalconWindowWrite
import Proof.Dispatch.FalconLoss

/-! # The maximum sender window on a successful call -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

variable {q q' : image.SwiftGenerator} {s : falcon.FalconSender}

/-- Bounds used by the choice of a new packet. The NIC window may
    reduce that choice further. -/
structure Capacity (q : image.SwiftGenerator) : Prop where
  pos : 1 ≤ q.max_cwnd_packets.val
  minimum : q.min_cwnd_q16.val ≤ q.max_cwnd_packets.val * SwiftSpec.Q16
  current : q.fcwnd_q16.val ≤ q.max_cwnd_packets.val * SwiftSpec.Q16

structure Bounded (s : falcon.FalconSender) (k : Nat) : Prop where
  window : Tracks s.window k
  capacity : Capacity s.control
  room : min s.packets.val (min s.control.max_cwnd_packets.val s.config.tx_window.val) ≤ 2 ^ k
  sent : s.window.next.val ≤ s.packets.val
  packets : s.packets.val ≤ 2 ^ 32

theorem Capacity.allowed (c : Capacity q) {n : U64} (run : swift.allowed_packets q.fcwnd_q16 = ok n) :
    n.val ≤ q.max_cwnd_packets.val := by
  obtain ⟨_, r, eq⟩ := SwiftProof.allowed_packets_refines q.fcwnd_q16
  rw [allowed_same] at r
  cases same (run.symm.trans r)
  rw [eq]
  exact limit_le c.current c.pos

private theorem capped (c : Capacity q) {most n : U64} {raw : U128}
    (value : q.max_cwnd_packets * swift.SWIFT_Q16 = ok most)
    (limited : swift.clamp_u128_to_u64 raw q.min_cwnd_q16 most = ok n) :
    n.val ≤ q.max_cwnd_packets.val * SwiftSpec.Q16 := by
  have eq := UScalar.mul_equiv q.max_cwnd_packets swift.SWIFT_Q16
  rw [show UScalar.mul _ _ = ok most from value] at eq
  have v : most.val = q.max_cwnd_packets.val * SwiftSpec.Q16 := by
    simpa [swift.SWIFT_Q16, SwiftSpec.Q16] using eq.2.1
  obtain ⟨_, step, result⟩ := SwiftProof.clamp_u128_to_u64_refines raw q.min_cwnd_q16 most (by rw [v]; exact c.minimum)
  rw [clamp_same] at step
  cases same (limited.symm.trans step)
  rw [result, ← v]
  exact Nat.min_le_left ..

theorem Capacity.reply (c : Capacity q) {table event}
    (run : falcon_cc.on_reply_event q table event = ok q') :
    Capacity q' ∧ q'.max_cwnd_packets = q.max_cwnd_packets := by
  unfold falcon_cc.on_reply_event at run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, fabric, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  cases same run
  refine ⟨⟨c.pos, c.minimum, ?_⟩, rfl⟩
  unfold swift.compute_fabric_window at fabric
  obtain ⟨_, count, fabric⟩ := ran fabric
  obtain ⟨_, _, fabric⟩ := ran fabric
  obtain ⟨_, _, fabric⟩ := ran fabric
  obtain ⟨_, limited, fabric⟩ := ran fabric
  split at fabric
  · cases same fabric; exact capped c count limited
  split at fabric
  · cases same fabric; exact capped c count limited
  obtain ⟨_, _, fabric⟩ := ran fabric
  cases same fabric; exact capped c count limited

theorem Capacity.lost (c : Capacity q) {count now} (run : falcon_cc.on_repeat q count now = ok q') :
    Capacity q' ∧ q'.max_cwnd_packets = q.max_cwnd_packets := by
  unfold falcon_cc.on_repeat at run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨⟨f, _⟩, branch, run⟩ := ran run
  have le : f.val ≤ q.max_cwnd_packets.val * SwiftSpec.Q16 := by
    simp only [lift, bind_ok] at branch
    split at branch
    · obtain ⟨_, _, branch⟩ := ran branch
      split at branch
      · obtain ⟨_, _, branch⟩ := ran branch
        obtain ⟨_, _, branch⟩ := ran branch
        obtain ⟨_, _, branch⟩ := ran branch
        obtain ⟨_, mul, branch⟩ := ran branch
        obtain ⟨_, limited, branch⟩ := ran branch
        cases same branch; exact capped c mul limited
      · split at branch
        · cases same branch; exact c.minimum
        · cases same branch; exact c.current
    · split at branch
      · cases same branch; exact c.minimum
      · cases same branch; exact c.current
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  split at run <;> cases same run <;> exact ⟨⟨c.pos, c.minimum, le⟩, rfl⟩

end DispatchProof.Window
