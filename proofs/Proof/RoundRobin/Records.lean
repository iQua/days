import Proof.RoundRobin.State
import Proof.Time.Key

/-! Ordered candidates and every field of the typed mechanism observation. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open Aeneas.Std.alloc.vec (Vec)
open RustTime.event RustTime.image RustTime.mechanism_trace RustTime.scalar

def logged (p : SchedulerPacket) : Packet :=
  ⟨p.payload.val, p.flow.val, p.size_bytes.val⟩

theorem packet_refines (x : PacketDescriptor) :
    ∃ p, scheduler_packet x = ok p ∧ logged p = packet x := ⟨_, rfl, rfl⟩

private theorem copyPackets (xs : Slice PacketDescriptor) (rows : Vec SchedulerPacket)
    (i : Usize) (bound : i.val ≤ xs.val.length)
    (done : rows.val.map logged = (xs.val.take i.val).map packet) :
    ∃ ps, round_robin.scheduler_packets_loop xs rows i = ok ps ∧
      ps.val.map logged = xs.val.map packet := by
  rw [round_robin.scheduler_packets_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    exact ⟨rows, rfl, by simpa [show i.val = xs.val.length by omega] using done⟩
  case isTrue =>
    rename_i lt
    have len : rows.val.length = i.val := by
      simpa [List.length_take, Nat.min_eq_left bound] using congrArg List.length done
    have room : rows.length < Usize.max := (len.trans_lt lt).trans_le xs.property
    obtain ⟨x, read, fields⟩ := packet_refines xs.val[i.val]
    obtain ⟨more, push, appended⟩ := Protocols.success (Vec.push_spec rows x room)
    obtain ⟨j, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt,
      bind_ok, read, push, add]
    apply copyPackets xs more j (by omega)
    rw [appended, step, List.take_succ_eq_append_getElem lt, List.map_append, done, List.map_append,
      List.map_singleton, fields, List.map_singleton]
termination_by xs.val.length - i.val
decreasing_by omega

theorem scheduler_packets_refines (xs : Slice PacketDescriptor) :
    ∃ ps, round_robin.scheduler_packets xs = ok ps ∧ ps.val.map logged = xs.val.map packet :=
  copyPackets xs (Vec.with_capacity SchedulerPacket xs.len) 0#usize (by simp) rfl

theorem copyWords (xs : Vec U64) :
    alloc.vec.CloneVec.clone core.clone.CloneU64 xs = ok xs := by
  obtain ⟨s, run, rfl⟩ := Protocols.success
    (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := xs.slice) (by intros; rfl))
  simp only [alloc.vec.CloneVec.clone, run, bind_tc_ok]

def before (full : Bool) (u : U64) (d : Vec U64) : Option round_robin.Before :=
  if full then some ⟨u, d⟩ else none

theorem snapshot_refines (Fair : Type) (kind : RoundSpec.Kind) (full : Bool)
    (q d : Vec U64) (u : U64) :
    round_robin.snapshot (wrap Fair kind q d u) full = ok (before full u d) := by
  cases full <;> cases kind <;> simp [before, round_robin.snapshot, wrap, copyWords]

def drrRow (r : DrrTransitionRecord) : RoundSpec.Row :=
  ⟨EventProof.key r.key, r.node.val, r.queue_id.val, r.class_count.val,
    profile .drr r.quanta_bytes r.before_deficits_bytes r.before_current_class,
    r.eligible_packets.val.map logged, r.selected_payload.val, r.after_current_class.val,
    values r.after_deficits_bytes, some r.scan_steps.val⟩

def wrrRow (r : WrrTransitionRecord) : RoundSpec.Row :=
  ⟨EventProof.key r.key, r.node.val, r.queue_id.val, r.class_count.val,
    profile .wrr r.weights r.before_packets_sent r.before_current_class,
    r.eligible_packets.val.map logged, r.selected_payload.val, r.after_current_class.val,
    values r.after_packets_sent, none⟩

/-- A wrong variant cannot match silence. -/
inductive Reports : Option MechanismTransitionRecord → Option RoundSpec.Row → Prop where
  | quiet : Reports none none
  | drr (r) : Reports (some (.Drr r)) (some (drrRow r))
  | wrr (r) : Reports (some (.Wrr r)) (some (wrrRow r))

theorem record_refines (Fair : Type) (kind : RoundSpec.Kind) (full : Bool)
    (e : Event) (queue : U64) (q d d' : Vec U64) (u u' : U64)
    (xs : Slice PacketDescriptor) (x : PacketDescriptor) (steps : U128) :
    ∃ row, round_robin.record e queue (before full u d) (wrap Fair kind q d' u')
        xs x.id steps = ok row ∧
      Reports row (RoundSpec.observation full (EventProof.key e.key) e.target.val queue.val
        (profile kind q d u) (xs.val.map packet) ⟨packet x, profile kind q d' u', steps.val⟩) := by
  cases full with
  | false => exact ⟨none, rfl, .quiet⟩
  | true =>
    obtain ⟨ps, copy, fields⟩ := scheduler_packets_refines xs
    cases kind <;>
      simp only [round_robin.record, before, wrap, copy, copyWords, lift, bind_ok, ↓reduceIte]
    · refine ⟨_, rfl, ?_⟩
      convert Reports.drr _ using 1
      simp [RoundSpec.observation, profile, drrRow, packet, fields, length_eq]
    · refine ⟨_, rfl, ?_⟩
      convert Reports.wrr _ using 1
      simp [RoundSpec.observation, profile, wrrRow, packet, fields, length_eq]

end RoundProof
