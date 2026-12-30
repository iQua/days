import Proof.Accept.Together
import Proof.Accept.Interpret
import Proof.Accept.NsccValidation
import Proof.Accept.Images.Nscc

/-! # The mixed selective table in the compiled image

Both flows end at host 2. Only the sender at host 1 and its peer
have an NSCC record. The first event of each flow is its tick at zero. -/

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective
open DispatchProof DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- The second source is the NSCC pair. -/
def source : NsccSource compiled :=
  ⟨nodes[1], hosts[1], 0, _, _, List.mem_of_getElem? (i := 1) rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fresh : source.generator.packets_emitted.val = 0 := rfl

/-- The generator's timer token is packet 1. Its retransmission timer has yet to start. -/
def inventory (p : RoceSelectiveReceiverState) : RoceProof.Inventory RoceSelectiveReceiverState where
  gated := false
  stop := compiled.stop_time_ns
  first := some 0#u64
  resident := some packets[1]
  ticks when' := if when'.getD 0#u64 = 0#u64 then 1#usize else 0#usize
  timers _ := 0#u64
  reverse := true
  peer := some p

/-- Both the scheduler and the validator test the first MTU against
    the initial window. -/
theorem first_mtu : 0#i64 + UScalar.hcast .I64 4000#u64 = ok 4000#i64 := rfl

/-- Check the plain lookup and the two NSCC lookups, then run the extracted validator. -/
theorem nscc_checked : NsccRows compiled := by
  unfold NsccRows
  each [List.zipIdx_cons, List.zipIdx_nil]
  · rfl
  refine ⟨_, _, by compute; rfl, rfl, hosts[2], List.mem_of_getElem? (i := 2) rfl,
    _, _, ⟨_, rfl, List.mem_of_getElem? (i := 1) rfl, rfl⟩, rfl,
    ⟨inventory _, 100000000000#u64, rfl, rfl, rfl, ?_⟩, ?_⟩
  · have low : (-.UScalar.hcast .I64 512255#u128) = ok (IScalar.ofInt (-512255)) := by rfl
    have sub : UScalar.hcast .I64 0#u64 - UScalar.hcast .I64 0#u64 = ok 0#i64 := by rfl
    have sub' : 0#i64 - UScalar.hcast .I64 0#u64 = ok 0#i64 := by rfl
    compute [low, sub, sub', first_mtu, inventory, packets, compiled, reads, no_bits, first_word, first_bit, one_tick, no_tick,
      core.cmp.impls.OrdU64.min, core.cmp.impls.OrdU64.max, I64.rMax, closedShl]
  · look [OnSpec.Nscc.Watched]

end DispatchProof.Accept.Nscc
