import Proof.Dcqcn.CutWitness
import Proof.Dcqcn.LiveFlows
import Proof.Dcqcn.ReserveCut

/-! Two real checkpoints of the same 20-packet flow. The ignored Rust
test revalidates both cuts and checks the data, token and receiver. -/

namespace DcqcnWitness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open DcqcnProof DcqcnProof.Scan DcqcnProof.RateBounds

private theorem checked : source.rate_remaining generator (maximum initial) = ok (.Ok 20#u64) := by
  have mul : U128.checked_mul 0#u128 1000#u128 = some 0#u128 := by rfl
  simp only [source.rate_remaining, maximum, initial, generator,
    show ¬0#u64 > 20000#u64 from by decide, ↓reduceIte, lift, bind_ok,
    show core.convert.num.FromU128U64.from 0#u64 = 0#u128 from rfl,
    show core.convert.num.FromU128U64.from 1000#u64 = 1000#u128 from rfl, mul,
    core.option.Option.map,
    source.rate_remaining.closure.Insts.CoreOpsFunctionFnOnceTupleU128U128.call_once,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  simp [core.cmp.impls.OrdU128.min_val, core.num.U64.div_ceil,
    UScalar.div_ceil, show 20000#u64 - 0#u64 = ok 20000#u64 from rfl]
  apply UScalar.eq_of_val_eq
  decide +kernel

/-- At initialization the actual Rust forecasts agree with `forecast`. -/
theorem extracted_forecast :
    let r := maximum initial
    pacing.fastest initial = ok r ∧
    pacing.remaining_rate_pacing_ticks arithmetic generator r = ok 20 ∧
    pacing.rate_packets_within_ticks arithmetic generator r false 501 = ok (.Ok (some 20#u64)) ∧
    attempts generator initial 500000#u64 = ok (.Ok (some 20#u64)) ∧
    pacing.rate_payload_allocations arithmetic generator r 500000#u64 false =
      ok (.Ok (some 19#u64)) := by
  have admitted := initial_admitted.2.2.2.2.2.2.1
  have pos := maximum_positive admitted (by decide +kernel)
  obtain ⟨-, ⟨_, h, f⟩, _, j, e⟩ := forecast
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [RateBounds.remaining_eq pos admitted.bytes]
    exact congrArg ok (by decide +kernel)
  · obtain ⟨n, eq, _, t, a⟩ := within_ticks pos checked 501
    rw [remaining_unique t h] at a
    have val : n = 20#u64 := UScalar.eq_of_val_eq (Nat.add_left_cancel (a.symm.trans f))
    rw [eq, val]
  · obtain ⟨n, eq, _, t, a⟩ := generated_packets pos checked 500000#u64
    rw [remaining_unique t h] at a
    have val : n = 20#u64 := UScalar.eq_of_val_eq (Nat.add_left_cancel (a.symm.trans f))
    rw [val] at eq
    simp only [attempts, show DcqcnHostSpec.pending (SourceProof.next generator.next_emission) =
      true from rfl, ↓reduceIte, show pacing.fastest initial = ok (maximum initial) from rfl,
      bind_ok, eq]
  · obtain ⟨n, eq, _, t, a⟩ := allocations pos checked 500000#u64
    rw [remaining_unique t j] at a
    have val : n = 19#u64 := UScalar.eq_of_val_eq (Nat.add_left_cancel (a.symm.trans e))
    rw [eq, val]

private def dataPacket (id : PayloadId) (ce : Bool) : PacketDescriptor :=
  ⟨id, 0#u64, 1000#u64, ce, .Data⟩

private def early : Table :=
  Slice.from [dataPacket 0#u64 false, dataPacket 6#u64 false] (by scalar_tac)

private def scheduled : Membership := fun id => id == 6#u64

/-- At 1 ns the already issued packet counts. The token for the next
tick is in the same descriptor array and must not count twice. -/
theorem issued_only (live : Membership) :
    inventory.executable_resident_packets Scan.member Scan.member (append early) early
      scheduled live [] = ok [dataPacket 0#u64 false] := by
  rw [image_scan]
  rfl

private def latePacket := dataPacket 114#u64 true
private def late : Table := Slice.from [latePacket] (by scalar_tac)
private def nonePending : Membership := fun _ => false
private def cell (n : U64) : Counts := Slice.from [n] (by scalar_tac)
private def receivers : Receivers :=
  Slice.from [⟨0#u64, 10000#u64, 64#u64, some 10540#u64⟩] (by scalar_tac)

private def closing : DcqcnGenerator :=
  ⟨{initial.rate with
      rate_numerator_bits_per_second := 9080848693#u64
      credit_quanta := 31065940851000#u128},
    ⟨initial.controller.config, 18049582881570816#u64, 9080848693#u64, 10000000000#u64,
      19858#u64, 20859#u64, 112859#u64, 0#u32, true, false, false, true⟩, 64#u64⟩

private def stopped : FlowGeneratorState :=
  ⟨0#u64, 20#u64, 20000#u64, ⟨.Finished, 19000#u64, 114#u64⟩, 3396033057391328846#u64,
    ⟨2#u64, 0#u64, 0#u64⟩, .Dcqcn closing⟩

private theorem closing_admitted : Admitted stopped closing 500000#u64 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h; cases h
  · decide +kernel
  · intro h; cases h
  · unfold DcqcnHostSpec.Room
    decide +kernel

private theorem scanned :
    inventory.executable_resident_packets Scan.member Scan.member (append late) late
      nonePending nonePending [] = ok late.val := by
  rw [image_scan]
  rfl

private theorem zeroIndex : UScalar.cast .Usize 0#u64 = 0#usize :=
  UScalar.eq_of_val_eq (PfcControl.Validated.widen_link _ (by scalar_tac))

private theorem getCell (n : U64) : (cell n).index_usize 0#usize = ok n :=
  PfcControl.Validated.at_index rfl

private theorem putCell (n m : U64) : (cell n).set 0#usize m = cell m := by
  apply Slice.ext
  rw [Slice.set_val_eq]
  rfl

private theorem inc : 0#usize + 1#usize = ok 1#usize := by
  obtain ⟨x, eq, val⟩ := PfcControl.Validated.increment 0#usize (by scalar_tac)
  rw [eq, show x = 1#usize from UScalar.eq_of_val_eq val]

private def route : FlowDescriptor :=
  ⟨0#u64, 0#u64, 1#u64, 0#u8, 0#u8, false,
    alloc.vec.Vec.from [0#u64, 3#u64, 4#u64] (by scalar_tac),
    alloc.vec.Vec.from [1#u64, 5#u64, 2#u64] (by scalar_tac)⟩

/-- The last packet already has CE. Regardless of which egress remains,
the concrete scan inserts its flow into the live CNP set. -/
theorem marked_live (queues : LinkId → Option (Slice Scan.Queue)) (first : PayloadId → Usize) :
    let v : Snapshot := ⟨fun _ => some route, fun _ _ => some stopped, queues, first⟩
    ∃ final, inventory.live_dcqcn_cnp_flows imageOps Scan.read Scan.insert v late.len late
      (fun _ => false) = ok final ∧ final 0#u64 = true := by
  let v : Snapshot := ⟨fun _ => some route, fun _ _ => some stopped, queues, first⟩
  have src : Scan.Source v route stopped closing := ⟨rfl, rfl, rfl, rfl⟩
  have mark : inventory.dcqcn_data_can_still_emit_cnp imageOps v latePacket = ok true := by
    rw [possible src latePacket rfl]
    rfl
  have get : Scan.read.call late 0#usize = ok latePacket :=
    PfcControl.Validated.at_index (xs := late) (i := 0#usize) (a := latePacket) rfl
  dsimp only
  dsimp only [v] at mark
  rw [inventory.live_dcqcn_cnp_flows, inventory.live_dcqcn_cnp_flows_loop]
  simp only [show 0#usize < late.len from by change 0 < 1; decide, ↓reduceIte, get, bind_ok,
    mark, Scan.insert, uncurry, inc]
  rw [inventory.live_dcqcn_cnp_flows_loop]
  exact ⟨_, rfl, rfl⟩

private theorem writeCell (n : U64) :
    (cell n).index_mut_usize 0#usize = ok (n, (cell n).set 0#usize) := by
  rw [Slice.index_mut_usize, getCell]
  simp [Bind.bind]

private theorem addOne : add_packet_count 0#u64 1#u64 = ok (.Ok (), 1#u64) := by
  simp only [add_packet_count, lift, bind_ok, show U64.checked_add 0#u64 1#u64 =
    some 1#u64 from rfl, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

private theorem addZero : add_packet_count 1#u64 0#u64 = ok (.Ok (), 1#u64) := by
  simp only [add_packet_count, lift, bind_ok, show U64.checked_add 1#u64 0#u64 =
    some 1#u64 from rfl, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

private theorem counted : inventory.resident_counts Scan.read late.len late
    (cell 0#u64) (cell 0#u64) = ok (.Ok (), cell 1#u64, cell 0#u64) := by
  rw [inventory.resident_counts, inventory.resident_counts_loop]
  have get : Scan.read.call late 0#usize = ok latePacket :=
    PfcControl.Validated.at_index (xs := late) (i := 0#usize) (a := latePacket) rfl
  simp only [show 0#usize < late.len from by change 0 < 1; decide, ↓reduceIte, get, bind_ok,
    show latePacket.flow = 0#u64 from rfl, zeroIndex, lift,
    show latePacket.kind.is_data = ok true from rfl, writeCell,
    uncurry, addOne, core.result.Result.Insts.CoreOpsTry.branch, inc, putCell]
  rw [inventory.resident_counts_loop]
  rfl

private theorem charged : inventory.replies stopped.flow 0#u64 (cell 1#u64) (cell 0#u64) =
    ok (.Ok (), cell 1#u64, cell 1#u64) := by
  simp only [inventory.replies, show stopped.flow = 0#u64 from rfl, zeroIndex, lift,
    writeCell, getCell, bind_ok, uncurry, putCell, addZero, addOne,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem summed : inventory.cnp_allocations 0#u64 receivers (cell 1#u64) =
    ok (some 1#u64) := by
  rw [inventory.cnp_allocations, inventory.cnp_allocations_loop]
  let r : DcqcnReceiverState := ⟨0#u64, 10000#u64, 64#u64, some 10540#u64⟩
  have get : receivers.index_usize 0#usize = ok r := PfcControl.Validated.at_index rfl
  simp only [show 0#usize < receivers.len from by change 0 < 1; decide, ↓reduceIte, get, bind_ok,
    show r.flow = 0#u64 from rfl, zeroIndex, lift, getCell,
    show U64.checked_add 0#u64 1#u64 = some 1#u64 from rfl, inc]
  rw [inventory.cnp_allocations_loop]
  rfl

private def owned : Slice (U64 × PayloadId) := Slice.from [] (Nat.zero_le _)

private theorem space : pfc.reserve.payload 1#u64 6#u64 2#u64 0#u64 1#u64 owned = ok (.Ok ()) := by
  have h := EventProof.from_node_sequence_refines 1#u64 6#u64 2#u64
  rw [ite_eq_left (by rw [U64.max_eq]; decide)] at h
  obtain ⟨_, make, -⟩ := h
  rw [pfc.reserve.payload]
  simp only [show ¬2#u64 < 0#u64 from by decide, show ¬1#u64 = 0#u64 from by decide,
    ↓reduceIte, show U64.checked_add 2#u64 1#u64 = some 3#u64 from rfl, lift, bind_ok,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    show 3#u64 - 1#u64 = ok 2#u64 from rfl,
    make,
    core.option.Option.is_none]
  rw [pfc.reserve.payload_loop]
  rfl

/-- At 19200 ns the source has finished. There are no new sends.
The last marked data packet still has its own notification slot. -/
theorem late_reservation :
    SourceProof.sender stopped closing.rate = senderOf captured.steps[21].t ∧
    state closing.controller = stateOf captured.steps[21].record 16 ∧
    pending_emission_payload stopped = ok none ∧
    attempts stopped closing 500000#u64 = ok (.Ok (some 0#u64)) ∧
    ∃ id next, scalar.allocate_payload_id 1#u64 6#u64 2#u64 = ok (some id) ∧
      U64.checked_add 2#u64 1#u64 = some next ∧ next.val = 2 + 1 ∧
      id.val % 6 = 1 ∧ id.val / 6 = 2 ∧ ∀ old ∈ owned.val, old.1.val ≠ 2 := by
  refine ⟨?_, rfl, ?_, rfl, ?_⟩
  · simp only [SourceProof.sender, SourceProof.quanta, closing_admitted.den, Nat.cast_one, one_mul]
    rfl
  · rw [pending_payload _ closing rfl]
    rfl
  · apply reserved (current := latePacket) (sent := []) (seq := 2#u64)
      scanned _ _ counted rfl closing_admitted (by decide +kernel)
      Paced.initial (Nat.zero_le _) rfl charged rfl _ _ summed (Nat.le_refl _)
      (by decide +kernel) space Prefix.nil (Nat.zero_le _) rfl _ _
    all_goals simp [late, cell, receivers, flows, units, ids, residents, issued, latePacket,
      dataPacket, stopped, nonePending, Scan.data]

end DcqcnWitness
