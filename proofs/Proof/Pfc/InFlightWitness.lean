import Proof.Pfc.InFlightRefinement

/-! The first PAUSE at the 6001 ns FIFO cut. CI reconstructs this
projection with `tests/pfc_control.rs`, including the routed frame
already in transit and both completion times. -/

namespace PfcControl.InFlight.Witness

open Aeneas Aeneas.Std Result RustTime.image

structure Capture where
  link : List Nat
  channel : Nat
  delay : Nat
  down : Nat
  up : Nat
  priority : Nat
  xoff : Nat
  xon : Nat
  capacity : Nat
  depth : Nat
  maxFrame : Nat
  asserted : Bool
  wire : Wire
  start : Nat
  pause : List Nat
  cursor : Nat
  deriving Repr, DecidableEq

private def class3 (n : U64) : Aeneas.Std.Array U64 8#usize :=
  Aeneas.Std.Array.from [0#u64, 0#u64, 0#u64, n, 0#u64, 0#u64, 0#u64, 0#u64] rfl

private def ingress : PfcIngressState :=
  ⟨5#u64, 9#u32, class3 100000#u64, class3 1000#u64, class3 3000#u64,
    class3 1000#u64, class3 2000#u64,
    Aeneas.Std.Array.from [false, false, false, true, false, false, false, false] rfl⟩

private def controlled : LinkDescriptor := ⟨5#u64, 5#u64, 12#u64, 8000000000#u64, 0#u64⟩
private def prefixKey : RustTime.event.EventKey := ⟨6064#u64, 0#u16, 14#u64, 12#u64⟩
private def start := 6000#u64
private def bytes := 1000#u64
private def arrival := 7000#u64
private def inTransit := [(arrival, bytes)]
private def down := 7000#u64
private def up := 7000#u64
private def delay := 64#u64
private def p := 3#usize
private theorem bound : p.val < 8 := by decide
private def m := Threshold.monitor ingress p bound

def captured : Capture :=
  ⟨[controlled.id.val, controlled.source.val, controlled.target.val,
    controlled.rate_bps.val, controlled.propagation_ns.val], ingress.control_channel_index.val,
    delay.val, down.val, up.val, p.val, m.xoff, m.xon, m.capacity, m.occupancy, m.frame,
    m.asserted, wireView inTransit, start.val,
    [prefixKey.time_ns.val, prefixKey.phase.val,
    prefixKey.origin_node.val, prefixKey.origin_seq.val], 16⟩

private def gate (first last : U64) :=
  checkClass first last delay ingress p bound controlled down up inTransit

private theorem gate_result (first last : U64) :
    gate first last = ok (accepts (laneView first last delay m.asserted controlled down up)
      m (wireView inTransit)) :=
  checked_refines first last delay 3000#u64 2000#u64 controlled down up inTransit m
    rfl rfl (by decide)

/-- The start, payload size, arrival, physical link and completion all
come from the observed cut. Check both the extracted link calculation
and the service completion recovered by the sender. -/
def OnWire (c : Capture) : Prop :=
  c.start = start.val ∧ c.wire = [(arrival.val, bytes.val)] ∧
    controlled.arrival_time_ns start bytes = ok (.Ok arrival) ∧
    U64.checked_sub arrival controlled.propagation_ns = some up ∧
    c.up = c.start + DaysExecutor.serializationTimeNs bytes.val controlled.rate_bps.val

theorem onWire : OnWire captured := by
  have h := TimeProof.arrival_time_ns_refines controlled start bytes
  simp only [TimeProof.Refines, U64.max_eq] at h
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
  obtain ⟨a, run, time⟩ := h
  have eq : a = arrival := UScalar.eq_of_val_eq time
  subst a
  obtain ⟨d, done, depart, _⟩ := TimeProof.departure_refines controlled start bytes arrival run
  have equal : d = up := UScalar.eq_of_val_eq depart
  subst d
  exact ⟨rfl, rfl, run, done, depart⟩

/-- The unedited checkpoint is admitted. The same PAUSE may be
rescheduled until the first possible new delivery, inclusive. -/
def Realized (c : Capture) : Prop :=
  c = captured ∧ OnWire c ∧ Threshold.Valid m ∧ m.asserted ∧
    0 < controlled.rate_bps.val ∧
    prefixKey.origin_seq.val < c.cursor ∧
    gate prefixKey.time_ns prefixKey.time_ns = ok true ∧
    possible (laneView prefixKey.time_ns prefixKey.time_ns delay m.asserted controlled down up)
      m c.wire c.down ∧
    Ordered (laneView prefixKey.time_ns prefixKey.time_ns delay m.asserted controlled down up)
      m c.wire ∧
    gate 7000#u64 7064#u64 = ok true ∧ gate 7000#u64 7065#u64 = ok false

theorem applies : Realized captured := by
  have rate : 0 < controlled.rate_bps.val := by decide
  have run : gate prefixKey.time_ns prefixKey.time_ns = ok true := by
    rw [gate_result]; rfl
  exact ⟨rfl, onWire, by unfold Threshold.Valid; decide, rfl, rate, by decide, run, rfl,
    (checkClass_iff _ _ _ _ _ bound _ _ _ _ rate).mp run,
    by rw [gate_result]; rfl, by rw [gate_result]; rfl⟩

end PfcControl.InFlight.Witness
