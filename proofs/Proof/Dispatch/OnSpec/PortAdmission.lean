import Proof.Dispatch.OnSpec.PortLocal

/-! # Admission to a port of a shared switch

The policy uses the physical port number in its draw. The bytes and
length belong to the data class of that port. A retained header joins
the high FIFO, and only data is eligible for a new entry mark. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive

/-- The independent data decision in the gate, including the random variate. -/
theorem AdmissionAt.policy {j : Nat} {k : Kept} {q : image.SwitchQueueState} {bytes : U64}
    {n : Nat} {d : image.PacketDescriptor} {a : Raw} {mark : Bool} {out : Gate}
    (spec : AdmissionAt j k q bytes n d a mark out) :
    gate k.net q ((QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide n bytes.val
      (QueueRole.onEntry q.drop_mark d) (QueueSpec.variate k.net.seed.val a.target.val j a.payload.val)) d =
        some out := spec.1

/-- At a high admission the data counter stands still. Data joins in the
    discipline's order and is charged its full size. A drop has no place. -/
def GateEffect (a : Raw) (k : Kept) (line : List Seen) (q : image.SwitchQueueState)
    (v : alloc.vec.Vec U64) (bytes arrived : U64) (time : Option Nat) (d : image.PacketDescriptor)
    (out : Gate) (l : Landing Kept) : Prop :=
  match out with
  | .high port cut =>
      l.place = some (SwitchArm.headers k) ∧ l.mark = false ∧
      l.seen = some (time, { reshaped k.net q.egress_link d cut with ecn_marked := false }) ∧
      l.shortened = cut ∧ l.rest = { k with arrived := arrived, queues := [{ q with pfc := withPort q.pfc port }] }
  | .low act =>
    if QueueSpec.kept act = true then
      ∃ place after charged, Placed k.net q after line d a.key.time_ns place ∧
        charged.val = bytes.val + d.size_bytes.val ∧
        l.place = some (SwitchArm.headers k + place) ∧ l.mark = decide (act = .mark) ∧
        l.seen = some (time, { d with ecn_marked := false }) ∧ l.shortened = none ∧
        l.rest = { k with arrived := arrived, queues := [after], bytes := some (v.set 0#usize charged) }
    else ∃ dropped, dropped.val = k.dropped.val + 1 ∧ l.place = none ∧ l.mark = false ∧
      l.seen = none ∧ l.shortened = none ∧ l.rest = { k with arrived := arrived, dropped := dropped }

/-- What the discipline and the admission specification say about an arrival. -/
def Entry (j : Nat) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool)
    (view : RoleState Rows .switch) (l : Landing Kept) : Prop :=
  let k := view.privateState.rest
  let line := behind k view.privateState.waiting
  ∃ q time d v bytes arrived out, k.queues = [q] ∧ QueueRole.Admitted q.drop_mark ∧
    content a.payload.val a.target.val = some (time, d) ∧ k.bytes = some v ∧ v.val[0]? = some bytes ∧
    arrived.val = k.arrived.val + 1 ∧ AdmissionAt j k q bytes line.length d a mark out ∧
    GateEffect a k line q v bytes arrived time d out l

variable {j : Nat} {a : Raw} {content : Nat → Nat → Option Content} {view : RoleState Rows .switch}
    {seq : U64} {wake idle : Bool} {l : Landing Kept}

theorem entry_at (mark : Bool) (port : Port a.key.time_ns.val view)
    (admitted : ∀ q, view.privateState.rest.queues = [q] → QueueRole.Admitted q.drop_mark)
    (join : arrivalAt j view.privateState.rest wake idle view.privateState.waiting
      (content a.payload.val a.target.val) a seq = some l) :
    Entry j content a mark view l := by
  obtain ⟨q, one⟩ := port.single
  unfold arrivalAt at join
  rw [one] at join
  split at join
  rotate_left
  · cases join
  rename_i q' v time packet eq bytes came
  obtain rfl := List.singleton_inj.mp eq
  split at join
  rotate_left
  · cases join
  rename_i held arrived first count
  dsimp only at join
  split at join
  · cases join
  · rename_i control cut decided
    obtain rfl := Option.some.inj join
    exact ⟨q, time, packet, v, held, arrived, .high control cut, one, admitted _ one, came, bytes, first,
      sum_of count, admission_at mark decided, rfl, rfl, rfl, rfl, rfl⟩
  rename_i act decided
  refine ⟨q, time, packet, v, held, arrived, .low act, one, admitted _ one, came, bytes, first, sum_of count,
    admission_at mark decided, ?_⟩
  simp only [GateEffect]
  split at join
  · rename_i kept
    rw [ite_eq_left kept]
    split at join
    rotate_left
    · cases join
    rename_i place after charged joins charge
    obtain rfl := Option.some.inj join
    exact ⟨place, after, charged, placed one port.clock.valid joins, sum_of charge, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i dropped
    rw [ite_eq_right dropped]
    obtain ⟨dropped, counter, rfl⟩ := Option.map_eq_some_iff.mp join
    exact ⟨dropped, sum_of counter, rfl, rfl, rfl, rfl, by rw [one]⟩

end DispatchProof.OnSpec
