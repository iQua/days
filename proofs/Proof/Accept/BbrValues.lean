import Proof.Accept.BbrStarted

/-! # Values of BBR in a run that is written out

Rules for `driver_step`, for the values that the handlers of BBR make: the filter with ten places, and the largest number of 64 bits. -/

namespace DispatchProof.Accept.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor

theorem repeat_ten {T : Type} (x : T) : Array.repeat 10#usize x = ten [x, x, x, x, x, x, x, x, x, x] := by
  rw [Array.eq_iff]
  simp [ten, Array.repeat]

theorem most_64 : core.num.U64.MAX = 18446744073709551615#u64 := rfl

/-- The first number in a loop over the cells of a ring. -/
theorem zero_cell : (UScalar.mk (BitVec.ofFin 0) : Usize) = 0#usize := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.val]

/-- The flags of a packet record are bits of one word. -/
simproc_decl closedAnd ((HAnd.hAnd _ _ : UScalar _)) := closed
simproc_decl closedOr ((HOr.hOr _ _ : UScalar _)) := closed

attribute [scoped simp] closedAnd closedOr TcpSpec.sat
attribute [scoped simp] freshPackets freshSender freshReceiver emptyRanges repeat_ten most_64 zero_cell
attribute [scoped simp] EventProof.key DaysExecutor.EventKey.mk.injEq List.resize
attribute [scoped simp] Aeneas.Std.Array.to_slice_mut Aeneas.Std.Array.to_slice Aeneas.Std.Array.empty Aeneas.Std.Array.from_slice

end DispatchProof.Accept.Bbr
