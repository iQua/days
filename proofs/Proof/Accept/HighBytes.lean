import Proof.Accept.ArrivalRows
import Proof.Dispatch.HighBytes
import Proof.Trim.Stored
import Proof.Dispatch.TrimStep

/-! # The high-priority byte counter follows from the saved queue check -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime Start

private def found (im : Image) (id : event.PayloadId) : Option validate.trim.HighPacket :=
  match (waiting im id).match with
  | .ok x => x
  | _ => none

private theorem waiting_ok (im : Image) (id : event.PayloadId) : waiting im id = ok (found im id) := by
  suffices total : ∃ x, waiting im id = ok x by
    obtain ⟨x, run⟩ := total
    simp [found, run]
  unfold waiting
  split
  · rename_i d _
    unfold validate.trim.waits validate.trim.is_trimmed
    cases d.kind <;> simp [image.PacketKind.is_feedback, image.PacketKind.is_control_frame]
  · exact ⟨_, rfl⟩

private theorem waiting_size {d : Packet} {w : validate.trim.HighPacket}
    (has : validate.trim.waits d = ok (some w)) : w.size_bytes = d.size_bytes := by
  unfold validate.trim.waits validate.trim.is_trimmed at has
  cases k : d.kind <;> rw [k] at has <;>
    simp [image.PacketKind.is_feedback, image.PacketKind.is_control_frame] at has <;> simp [← has]

theorem Queued.tallied {im : Image} (queued : Queued im) : Tallied im := by
  intro sw member q inside port trim
  have run := queued sw member q inside port (by rw [SwitchArrive.trim_read, trim])
  have short : port.high.contents.length ≤ Usize.max := by
    unfold validate.trim.high at run
    obtain ⟨_, slices, _⟩ := Completion.bound run
    unfold alloc.collections.vec_deque.VecDeque.as_slices at slices
    split at slices
    · assumption
    · simp at slices
  obtain ⟨_, same, result⟩ := TrimProof.high_refines (reader (waiting im)) () (found im) (waiting_ok im) port short
  obtain ⟨valid, total, _⟩ := result.mp (Completion.same (same.symm.trans run))
  refine ⟨fun id => ((found im id).map (fun w : validate.trim.HighPacket => w.size_bytes.val)).getD 0, total, ?_⟩
  intro id mem
  obtain ⟨w, at', _⟩ := valid _ mem
  have get := waiting_ok im id
  rw [at', waiting] at get
  split at get
  · rename_i d look
    refine ⟨d, List.mem_of_find?_eq_some look, by simpa using List.find?_some look, ?_⟩
    simp [at', waiting_size get]
  · cases Completion.same get

end DispatchProof.Accept
