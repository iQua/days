import Proof.Tcp.Burst

/-! Execution of the maximal burst. When recovery is active the recursive
tail is disabled. The single emitted-byte counter stays equal to SND.NXT. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost
open Aeneas.Std.alloc.vec (Vec)

set_option maxHeartbeats 1200000

def fillCall (x : Source) (enable : Bool) (s : Sender) (cursor count : U64) (q : Packets) :=
  if enable then scalar.tcp.fill x s cursor count s.next_sequence q
  else ok (.Ok (), s, cursor, count, s.next_sequence, q)

theorem fill (x : Source) (enable : Bool) (s : Sender) (cursor count : U64) (q : Packets)
    (v : Valid s) (ids : Space x.node x.nodes cursor (chosen enable s).length)
    (cap : count.val + (chosen enable s).length ≤ word)
    (space : q.val.length + (chosen enable s).length ≤ Usize.max) :
    ∃ t c' a' q' ps, fillCall x enable s cursor count q =
      ok (.Ok (), t, c', a', t.next_sequence, q') ∧
      q'.val = q.val ++ ps ∧ Filled x s cursor count (chosen enable s) t c' a' ps := by
  cases enable with
  | false =>
    exact ⟨s, cursor, count, q, [], rfl, by simp, Filled.nil x s cursor count v⟩
  | true =>
    simp only [chosen, ↓reduceIte] at ids cap space ⊢
    obtain ⟨n, run, size⟩ := allowance s v
    simp only [fillCall, ↓reduceIte, scalar.tcp.fill]
    rw [scalar.tcp.fill_loop]
    simp only [run, bind_ok, UScalar.eq_equiv, zero_val]
    by_cases z : n.val = 0
    · rw [no_data (size.symm.trans z)]
      exact ⟨s, cursor, count, q, [], by simp only [z, ↓reduceIte], by simp, Filled.nil _ _ _ _ v⟩
    have pos := Nat.pos_of_ne_zero z
    have le : n.val ≤ left s := size ▸ (Window.amount_bounds _ _ _ _).2.1
    have stop : s.next_sequence.val + n.val ≤ s.total_bytes.val := by
      unfold left at le
      have := v.sent
      omega
    obtain ⟨seq, fly, up, move, seqv, flyv⟩ := advance_counters x.node v n stop
    have decr : s.total_bytes.val - seq.val < left s := by unfold left; omega
    have sizes' : 0 < (sizes s).length := by
      rw [more_data (id := 0#u64) size pos seqv flyv, List.length_cons]; omega
    have slots : Space x.node x.nodes cursor ((sizes s).length - 1 + 1) := by
      rw [Nat.sub_add_cancel sizes']; exact ids
    obtain ⟨id, c, alloc, label, cv, ids'⟩ := allocate x.node x.nodes cursor slots
    let u := advance s seq fly id
    let tail := chosen (!recovery s) u
    have parts : sizes s = n.val :: tail := more_data size pos seqv flyv
    rw [parts, List.length_cons] at ids' cap space
    rw [parts]
    rw [Nat.add_sub_cancel] at ids'
    obtain ⟨a, inc', av⟩ := inc x.node count (by omega)
    obtain ⟨q1, push, qv⟩ := Protocols.success
      (Vec.push_spec q (segment x id s.next_sequence n false)
        (show q.val.length < Usize.max by omega))
    have valid : Valid u := advanced_valid v _ _ _ _ stop seqv flyv
    have vec : q1.val.length + tail.length ≤ Usize.max := by
      rw [qv, List.length_append, List.length_singleton]
      omega
    obtain ⟨t, c', a', q', ps, next, out, more⟩ :=
      fill x (!recovery s) u c a q1 valid ids' (show a.val + tail.length ≤ word by omega) vec
    refine ⟨t, c', a', q', _, ?_, ?_, Filled.cons seqv flyv label cv av more⟩
    · obtain ⟨p, phase, pv⟩ := phase_get s.control
      simp only [z, ↓reduceIte, alloc, up, move, inc', core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, uncurry, (segment_eq x id s.next_sequence n false).1, push, phase, phase_eq_ok, pv,
        show phaseOf .FastRecovery = .recovery by rfl]
      change (if recovery s then ok (.Ok (), u, c, a, u.next_sequence, q1)
        else scalar.tcp.fill x u c a u.next_sequence q1) = _
      unfold fillCall at next
      cases r : recovery s <;> simpa only [r, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] using next
    · rw [out, qv, List.append_assoc, List.singleton_append]
termination_by left s
decreasing_by exact decr

end TcpProof.Host
