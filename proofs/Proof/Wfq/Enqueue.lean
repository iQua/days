import Proof.Wfq.Rank
import Proof.Wfq.Step
import Mathlib.Data.List.InsertIdx

/-! An arrival that passed queue admission. The first packet in a busy
period clears the old fluid history of *every* class. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open alloc.vec

variable {A T D : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {s : State T} {p : PacketDescriptor} {q : D}
  {read : pfc.host.Queue D} {write : queue.Waiting D} {values : D → List PayloadId}

private theorem successor {n : U64} (room : n.val < U64.max) :
    ∃ m, U64.checked_add n 1#u64 = some m ∧ m.val = n.val + 1 := by
  have h := U64.checked_add_bv_spec n 1#u64
  cases op : U64.checked_add n 1#u64 with
  | none =>
    rw [op] at h
    change U64.max < n.val + 1 at h
    omega
  | some m =>
    rw [op] at h
    exact ⟨m, rfl, h.2.1⟩

def service (s : State T) (p : PacketDescriptor) : Rat :=
  ((p.size_bytes.val * 8 : Nat) : Rat) / (weights s).getD (classId s p) 0

/-- The finish is stored under the admitted payload, regardless of its
rank. A later Full observation can recover the nonnegative start. -/
structure Tagged (get : Lookup T) (s out : State T) (p : PacketDescriptor)
    (start finish : Rat) : Prop where
  kept : Bound get out.packet_finish_times p.id.val
  tag : tags get out.packet_finish_times p.id.val = some finish
  nonnegative : 0 ≤ start
  service_eq : finish = start + service s p
  same : out.weights = s.weights
  other : ∀ k, k ≠ p.id.val → get out.packet_finish_times k = get s.packet_finish_times k

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2400 in
theorem enqueue_refines (ex : Exact a) (map : Table table get) (valid : Valid s)
    (now rate : U64) (node : NodeId) (busy : Option PayloadId)
    (monotone : s.last_updated_ns.val ≤ now.val) (room : count s p < U64.max)
    (line : QueueRole.Line write values) (deque : PfcControl.PortQueue.Deque read values q)
    (all : ∀ id ∈ values q, Bound get s.packet_finish_times id.val)
    (sorted : WfqSpec.Ordered (tags get s.packet_finish_times) ((values q).map UScalar.val))
    (fresh : get s.packet_finish_times p.id.val = none) :
    ∃ out q' start finish, wfq.enqueue a table read write s q p now rate node =
        ok (.Ok (), out, q') ∧ Valid out ∧
      WfqSpec.enqueue (port get s (values q) busy) rate.val now.val (packet p) =
        .ok (port get out (values q') busy, start, finish) ∧
      Tagged get s out p start finish := by
  obtain ⟨i, w, n, slot⟩ := valid.slot p
  obtain ⟨m, add, mv⟩ := successor (show n.val < U64.max by rwa [slot.physical] at room)
  obtain ⟨z, zero, gz, zv⟩ := ex.zero
  obtain ⟨blank, fill, zeros⟩ := ex.fill s.finish_times.slice z
  change blank.val = List.replicate s.finish_times.val.length z at zeros
  rw [valid.finishes] at zeros
  obtain ⟨v, advance, gv, vv⟩ := advance_refines ex valid now rate node monotone
  let idle := (clock s).activePackets.all (· = 0)
  let current := if idle then z else v
  let fs : Vec Q := if idle then ⟨blank⟩ else s.finish_times
  have time : Good current := by unfold current; split <;> assumption
  have length : fs.val.length = s.weights.val.length := by
    unfold fs
    split
    · change blank.val.length = _
      simp [zeros]
    · exact valid.finishes
  have good : ∀ x ∈ fs.val, Good x := by
    unfold fs
    split
    · intro x hx
      change x ∈ blank.val at hx
      rw [zeros] at hx
      rw [(List.mem_replicate.mp hx).2]
      exact gz
    · exact valid.good
  have h : i.val < fs.val.length := slot.bound.trans_eq length.symm
  let prev := fs.val[i.val]
  have entry : fs.val[i.val]? = some prev := List.getElem?_eq_getElem h
  have prevGood : Good prev := good _ (List.getElem_mem h)
  obtain ⟨f, stamp, gf, fv⟩ := stamp_refines ex time prevGood p.size_bytes w slot.positive
  obtain ⟨t, q', put, change, placed⟩ :=
    place_refines ex map gf node p.id fresh line deque all sorted
  let start := if rat current < rat prev then rat prev else rat current
  let out : State T := ⟨s.weights, current, now, fs.set i f, s.active_packets.set i m, t⟩
  refine ⟨out, q', start, rat f, ?_, ?_, ?_, ?_⟩
  · obtain ⟨same, counts⟩ := valid.lengths
    have later : ¬now < s.last_updated_ns := by rw [UScalar.lt_equiv]; omega
    have empty : wfq.idle s.active_packets.deref = ok idle := idle_refines _
    simp only [wfq.enqueue, slot.lookup, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, index slot.weight, slot.nonzero, ite_false,
      same, counts, bne_self_eq_false, Bool.false_eq_true, later, empty]
    have readPrev := index entry
    have writePrev := index_mut entry
    unfold out
    cases e : idle <;>
      simp only [fs, current, e, Bool.false_eq_true, ite_false, ite_true] at readPrev writePrev stamp ⊢ <;>
      simp only [advance, zero, lift, Vec.deref_mut, bind_ok, uncurry, fill, readPrev, stamp,
        ex.copy, writePrev, put, index slot.active,
        add, index_mut slot.active]
  · refine ⟨valid.classes, valid.positive, ?_, ?_, time, ?_⟩
    · simp [out, length]
    · simp [out, valid.counts]
    · simp only [out, Vec.set_val_eq]
      exact updated_good good gf _
  · have timeEq : (if idle then 0 else Wfq.advance rate.val (weights s) (clock s) now.val) =
        rat current := by simp only [current]; split <;> simp [zv, vv]
    have finishEq : (if idle then List.replicate (weights s).length (0 : Rat)
        else (clock s).finishTimes) = fs.val.map rat := by
      unfold fs
      split
      · change _ = blank.val.map rat
        simp [zeros, zv, weights]
      · rfl
    have prevEq : (fs.val.map rat).getD i.val 0 = rat prev := by
      simp [List.getD, entry]
    have wv := slot.get
    have nonzero : w.val > 0 := slot.positive
    have classEq : packetClass (packet p) (weights s).length = classId s p := rfl
    have ts : (clock s).lastUpdatedNs ≤ now.val := monotone
    have c : (clock s).activePackets.getD (classId s p) 0 = n.val := slot.physical
    rw [slot.value] at wv c
    have sTime : (clock s).activePackets.all (· = 0) = idle := rfl
    simp only [WfqSpec.enqueue, port, Wfq.enqueue, LeanGuard.Shared.require, ts, classEq,
      nonzero, decide_true, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure,
      sTime, timeEq, finishEq, c, wv, slot.value, prevEq, placed,
      List.map_insertIdx, show (packet p).id = p.id.val from rfl,
      show (packet p).sizeBytes = p.size_bytes.val from rfl]
    simp only [out, clock, weights, Vec.set_val_eq, List.map_set, mv,
      show tags get t = _ from change.tags_eq, start, ← fv]
  · have wrote : get t p.id.val = some f := by simp [change p.id.val]
    refine ⟨⟨f, wrote, gf⟩, ?_, ?_, ?_, rfl, ?_⟩
    · simp [out, tags, wrote]
    · unfold start; split <;> apply nonneg
    · rw [fv, service, slot.get]
    · intro k hk
      simp only [out, change k, hk, ite_false]

end WfqProof
