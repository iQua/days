import Proof.Dispatch.SwitchArrive

/-! # The singleton case of admission at a selected switch port -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
  {good : Kept → Prop} {HPCC SPRAY TRIM : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- **An arrival at a port without link control does what `arrival` says**: at FIFO, strict
    priority, WFQ, DRR and WRR, with tail drop, with the ECN ramp and with trimming. -/
theorem bare_one (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (empty : before.val = []) (owner : node.id = a.target)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (bare : Bare R.rest) (steady : Steady HPCC R.rest)
    (suited : Suited image TRIM a.target.val R.rest) (goes : (factsOf e.descriptor).travels)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (fun kept => Bare kept ∧ Steady HPCC kept) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (arrival R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  have one := switch_layout real ordinary F.old
  obtain ⟨p, ps⟩ := R.singleton one
  obtain ⟨queue, busy, sent, wake, service, _⟩ := R.single ps
  have all : PerPort (fun k => Bare k ∧ Steady HPCC k) a.key.time_ns.val ((hostStorage fix.sent).table x) R := by
    intro i w at'
    rw [ps] at at'
    obtain rfl : w = p := List.mem_singleton.mp (List.mem_of_getElem? at')
    rw [atPort_one one]
    refine ⟨⟨bare, steady⟩, ?_, F.behind, ?_⟩
    · have clock := F.clock
      rw [Row.wire, queue, busy, service] at clock
      exact clock
    · have lines := F.lines
      rw [queue] at lines
      exact lines
  obtain ⟨_, j, w, N, l, seq, _, found, T, does⟩ :=
    bare_touched (course := course) (fits := fits) real empty owner F.toAtQueue all
      (fun _ => R.layout_length.mp one) (by intro i _ _; rw [atPort_one one]; exact suited.admitting) goes run
  have size := (List.getElem?_eq_some_iff.mp found).1
  rw [ps] at size found
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ size)
  obtain rfl : w = p := List.mem_singleton.mp (List.mem_of_getElem? found)
  rw [zero, atPort_one one] at does
  have effect := T.toArrivalEffect
  rw [atPort_one one, ← queue] at effect
  refine ⟨N, l, seq, { effect with row := ?_, good := T.good, clock := ?_, behind := T.behind, lines := ?_ },
    by rw [queue, busy, wake]; exact does⟩
  · have ports : N.ports = [l.enqueue a w] := by rw [T.ports, ps, zero]; rfl
    have row := (N.single ports).2.2.2.2.2.2
    rw [T.departed, T.cursor, T.rest, putPort_one one] at row
    rw [queue, busy, sent]
    exact row
  · rw [Row.wire, N.committed_eq, Row.queue, T.ports, ps, zero, queue, busy]
    exact T.clock
  · rw [queue]; exact T.lines

end DispatchProof.SwitchArrive
