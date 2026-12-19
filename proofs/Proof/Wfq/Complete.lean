import Proof.Wfq.Step

/-! Complete the packet actually in service. The tag retires at
completion even when the class remains fluidly backlogged. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open alloc.vec

variable {A T : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {s : State T} {p : PacketDescriptor}

/-- The service callback looks up the winner, without consuming its tag. -/
theorem selected_refines (map : Table table get) {t : T} {id : PayloadId}
    (present : Bound get t id.val) (node : NodeId) :
    wfq.selected table t id node = ok (.Ok ()) := by
  obtain ⟨_, found, _⟩ := present
  simp [wfq.selected, map.read, found, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

private def remaining (s : State T) (p : PacketDescriptor) :=
  (clock s).activePackets.set (classId s p) (count s p - 1)

private def retired (s : State T) (p : PacketDescriptor) (now rate : U64) : Wfq.State :=
  let active := remaining s p
  if active.all (· = 0) then
    ⟨0, now.val, (clock s).finishTimes.set (classId s p) 0, active⟩
  else
    ⟨Wfq.advance rate.val (weights s) (clock s) now.val, now.val, (clock s).finishTimes, active⟩

private theorem reference (now rate : U64) (monotone : s.last_updated_ns.val ≤ now.val)
    (positive : 0 < count s p) :
    Wfq.complete 0 rate.val (weights s) (clock s) (classId s p) now.val =
      .ok (retired s p now rate) := by
  have time : (clock s).lastUpdatedNs ≤ now.val := monotone
  unfold count at positive
  simp only [Wfq.complete, LeanGuard.Shared.require, time, positive, decide_true, ite_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure, retired, remaining, count]
  split <;> rename_i h <;> simp only [h, ite_true]; rfl

set_option maxHeartbeats 800000 in
theorem complete_refines (ex : Exact a) (map : Table table get) (valid : Valid s)
    (now rate : U64) (node : NodeId) (waiting : List PayloadId)
    (monotone : s.last_updated_ns.val ≤ now.val) (positive : 0 < count s p)
    (present : Bound get s.packet_finish_times p.id.val) :
    ∃ out, wfq.complete a table s p now rate node = ok (.Ok (), out) ∧
      Valid out ∧ WfqSpec.complete (port get s waiting (some p.id)) rate.val now.val (packet p) =
        .ok (port get out waiting none) ∧
      ∀ id, get out.packet_finish_times id =
        if id = p.id.val then none else get s.packet_finish_times id := by
  obtain ⟨i, w, n, slot⟩ := valid.slot p
  have pos : 0 < n.val := slot.physical ▸ positive
  have nz : n ≠ 0#u64 := by intro h; simp [h] at pos
  obtain ⟨v, advance, gv, value⟩ := advance_refines ex valid now rate node monotone
  obtain ⟨tag, found, _⟩ := present
  obtain ⟨t, erase, change⟩ := map.erase s.packet_finish_times p.id
  rw [found] at erase
  have removed : tags get t = WfqSpec.put (tags get s.packet_finish_times) p.id.val none := by
    funext k
    unfold tags WfqSpec.put
    rw [change]
    split <;> rfl
  obtain ⟨m, subtract, mv, _⟩ := Protocols.success (U64.sub_spec (x := n) (y := 1#u64)
    (by change 1 ≤ n.val; omega))
  change m.val = n.val - 1 at mv
  have after : (s.active_packets.set i m).val.map UScalar.val = remaining s p := by
    simp only [Vec.set_val_eq, List.map_set, remaining, slot.value, slot.physical, mv, clock]
  have ref := reference now rate monotone positive
  have spec : WfqSpec.complete (port get s waiting (some p.id)) rate.val now.val (packet p) =
      .ok ⟨weights s, retired s p now rate, tags get t, waiting.map UScalar.val, none⟩ := by
    unfold classId at ref
    simp only [WfqSpec.complete, port, Option.map_some,
      show (packet p).id = p.id.val from rfl, beq_self_eq_true,
      ite_true, Pure.pure, Except.pure, Bind.bind, Except.bind, ref, removed]
  obtain ⟨same, counts⟩ := valid.lengths
  simp only [wfq.complete, slot.lookup, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, index slot.weight, slot.nonzero, ite_false,
    same, counts, bne_self_eq_false, Bool.false_eq_true, index slot.active, nz,
    advance, uncurry, erase, index_mut slot.active, spec]
  rw [subtract]
  simp only [bind_ok, idle_refines, after]
  split
  case isTrue =>
    rename_i idle
    obtain ⟨z, zero, gz, zv⟩ := ex.zero
    have h : i.val < s.finish_times.val.length := slot.bound.trans_eq valid.finishes.symm
    have entry : s.finish_times.val[i.val]? = some s.finish_times.val[i.val] :=
      List.getElem?_eq_getElem h
    simp only [zero, bind_ok, index_mut entry, uncurry]
    refine ⟨_, rfl, ⟨valid.classes, valid.positive, ?_, ?_, gz, ?_⟩, ?_, change⟩
    · simp [valid.finishes]
    · simp [valid.counts]
    · rw [Vec.set_val_eq]
      exact updated_good valid.good gz _
    · simp only [port, retired, idle, ite_true, weights, clock, Vec.set_val_eq, List.map_set, zv,
        slot.value, Option.map_none]
      simp [remaining, slot.value, slot.physical, mv, clock]
  case isFalse =>
    rename_i busy
    refine ⟨_, rfl, ⟨valid.classes, valid.positive, valid.finishes, ?_, gv, valid.good⟩, ?_, change⟩
    · simp [valid.counts]
    · simp only [port, retired, busy, weights, clock, Vec.set_val_eq, List.map_set,
        value, Option.map_none]
      simp [remaining, slot.value, slot.physical, mv, clock]

end WfqProof
