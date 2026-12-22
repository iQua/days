import Proof.Dispatch.SwitchPauseRound
import Proof.Dispatch.SwitchReadyWitness

/-! # A start under PFC is not vacuous

The big packet at the head waits for its paused class, so WRR serves the small
packet behind it. A start that empties a class above its XOFF threshold sends one
resume frame for that class. -/

namespace DispatchProof.SwitchReady.PauseWitness

open Aeneas Aeneas.Std RustTime DaysExecutor FelProof.Live Model Completion SwitchArm
open Witness (big small waiting second)

/-- WRR at the first class. That class is paused. -/
def first : RoundSpec.State := ⟨.wrr, [1, 1], 0, [0, 0]⟩

theorem passes {kept : Kept} {via : HostArm.Paths} {q : RustTime.image.SwitchQueueState} {p : RustTime.image.PfcQueueState}
    (one : kept.queues = [q]) (round : roundOf q.scheduler = some first) (which : pfcOf q.pfc = some p)
    (big' : (HostArm.flowOf kept.net 0#u64).map (fun f => openAt p.paused_by_controller
      (PfcControl.Admission.packetClass f .Data)) = some false)
    (small' : (HostArm.flowOf kept.net 1#u64).map (fun f => openAt p.paused_by_controller
      (PfcControl.Admission.packetClass f .Data)) = some true) :
    (openRounds via).pick kept [0, 10] waiting = some 1 := by
  obtain ⟨f, look, shut⟩ := Option.map_eq_some_iff.mp big'
  obtain ⟨g, look', free⟩ := Option.map_eq_some_iff.mp small'
  have left : contending kept.net p.paused_by_controller waiting = [{ small with ecn_marked := false }] := by
    change List.filter _ [big, small] = _
    rw [List.filter_cons_of_neg, List.filter_cons_of_pos]
    · rfl
    · change (HostArm.flowOf kept.net 1#u64).all _ = true
      rw [look']; exact free
    · change ¬(HostArm.flowOf kept.net 0#u64).all _ = true
      rw [look]; simp only [Option.all_some]; rw [show big.kind = .Data from rfl, shut]; simp
  have chosen : RoundSpec.choose first ((descriptors waiting).map RoundProof.packet)
      ([small].map RoundProof.packet) =
        .ok (some ⟨RoundProof.packet small, { first with cursor := 1, counters := [0, 1] }, 0⟩) := by
    decide +kernel
  have left' : contending kept.net p.paused_by_controller waiting = [small] := left
  simp only [openRounds, openTurn, one, round, which, left', chosen]
  rfl

/-- The monitor of link 7. Class 0 holds 1564 bytes and is asserted. -/
def held : RustTime.image.PfcIngressState where
  controlled_link := 7#u64
  control_channel_index := 3#u32
  buffer_capacity_bytes := Array.from [9000#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] rfl
  max_frame_bytes := Array.from [1500#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] rfl
  xoff_threshold_bytes := Array.from [1000#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] rfl
  xon_threshold_bytes := Array.from [100#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] rfl
  occupancy_bytes := Array.from [1564#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] rfl
  pause_asserted := Array.from [true, false, false, false, false, false, false, false] rfl

def ports : Slice RustTime.image.PfcIngressState := Slice.from [held] (by change 1 ≤ Usize.max; scalar_tac)

theorem ports_val : ports.val = [held] := Slice.from_val _ _

def monitored : RustTime.image.PfcQueueState where
  paused_by_controller := Array.from (List.replicate 8 ⟨[]⟩) rfl
  ingresses := ⟨ports⟩

def parent : event.Event := ⟨⟨5#u64, 2#u16, 4#u64, 9#u64⟩, 4#u64, .TxReady, 0#u64⟩

/-- **One resume frame.** The big packet leaves and class 0 falls below XON. -/
theorem resumes_once : (settle monitored parent big 0#usize (some 7#u64)).map (fun s => s.1.1) =
    some (some ⟨3#u32, 0#u64, ⟨7#u64, 0#u8, false⟩⟩) := by
  have len : (Slice.len ports).val = 1 := by rw [Slice.len_val]; simp [Slice.length, ports_val]
  have at' : Slice.index_usize ports 0#usize = Result.ok held := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, ports_val]; rfl
  have first : scalar.pfc.egress.locate_loop ports 7#u64 0#usize = Result.ok (some 0#usize) := by
    rw [scalar.pfc.egress.locate_loop.eq_def]
    dsimp only
    rw [if_pos (by rw [UScalar.lt_equiv, len]; decide), at', bind_ok]
    rfl
  have write : ∃ back, Slice.index_mut_usize ports 0#usize = Result.ok (held, back) := by
    simp only [Slice.index_mut_usize, at', bind_ok]
    exact ⟨ports.set 0#usize, bind_ok _ _⟩
  obtain ⟨back, write⟩ := write
  have found : scalar.pfc.egress.locate ports 7#u64 = Result.ok (some 0#usize) := first
  simp only [settle, monitored, alloc.vec.Vec.deref_mut, lift, bind_ok, scalar.pfc.egress.monitor, uncurry,
    found, write, scalar.pfc.egress.trigger]
  have less : U64.checked_sub 1564#u64 1500#u64 = some 64#u64 := by rfl
  have go : ∃ row after, scalar.pfc.threshold.drain (some held)
      ⟨parent.key, parent.target, 0#u64, 0#usize, big.flow, big.size_bytes⟩ =
      Result.ok (.Ok (some ⟨3#u32, 0#u64, ⟨7#u64, 0#u8, false⟩⟩, row), after) := by
    have xoff : Array.index_usize held.xoff_threshold_bytes 0#usize = Result.ok 1000#u64 := rfl
    have xon : Array.index_usize held.xon_threshold_bytes 0#usize = Result.ok 100#u64 := rfl
    have occ : Array.index_usize held.occupancy_bytes 0#usize = Result.ok 1564#u64 := rfl
    have hold : Array.index_usize held.pause_asserted 0#usize = Result.ok true := rfl
    have one : Array.update held.occupancy_bytes 0#usize 64#u64 = Result.ok (held.occupancy_bytes.set 0#usize 64#u64) := rfl
    have two : Array.update held.pause_asserted 0#usize false = Result.ok (held.pause_asserted.set 0#usize false) := rfl
    have cast : UScalar.cast .U8 0#usize = 0#u8 := UScalar.eq_of_val_eq (by simp)
    have size : big.size_bytes = 1500#u64 := rfl
    simp only [scalar.pfc.threshold.drain, scalar.pfc.threshold.change, xoff, xon, occ, hold, size, less, lift, bind_ok,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, one, two, cast]
    have some' : ¬(1000#u64 = 0#u64) := by decide
    have under : ¬(64#u64 > 100#u64) := by decide
    simp only [some', under, ite_false, bind_ok, Bool.false_eq_true]
    have cap : Array.index_usize held.buffer_capacity_bytes 0#usize = Result.ok 9000#u64 := rfl
    simp only [two, cap, bind_ok]
    exact ⟨_, _, bind_ok _ _⟩
  obtain ⟨row, after, go⟩ := go
  simp only [go, bind_ok, ControlFrame.result_ok]
  rfl

end DispatchProof.SwitchReady.PauseWitness
