import Proof.Rendezvous.Append

/-! Turn a lowered stage into a flow. A grant reverses the data path,
a data chunk advances its message's cursor, and a copy advances only
the rank among the collective's consumption timers. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open RustEndpoints.scenario.compile
open CollectiveProof (Stamp Waits u32 u32_of_val)

def copying : Atom → Bool
  | .chunk _ (.copy _) => true
  | _ => false

def granting : Atom → Bool
  | .chunk _ (.cts _) => true
  | _ => false

/-- The same test counts consumption stages and selects the timer branch. -/
theorem is_copy_spec {c : Config} {D : Exchange} {s : RStage} {o : Out}
    (stage : Same c D s o) : rendezvous_join.is_copy s = ok (copying o.atom) := by
  rw [← stage.atom]
  unfold rendezvous_join.is_copy atomOf
  cases s.identity with
  | Message => rfl
  | Chunk p =>
    obtain ⟨t, _, _⟩ := p
    cases t <;> simp +decide [rendezvous.Task.Insts.CoreCmpPartialEqTask.eq,
      rendezvous.Task.read_discriminant, taskOf, copying]

theorem copy_flags {c : Config} {D : Exchange} {ss : List RStage} {os : List Out}
    (same : List.Forall₂ (Same c D) ss os) :
    ss.mapM rendezvous_join.is_copy = ok (os.map fun o => copying o.atom) := by
  induction same with
  | nil => rfl
  | cons first _ ih =>
    simp only [List.mapM_cons, List.map_cons, is_copy_spec first, ih, bind_tc_ok, pure]

/-- The reserved band comes from the executor's actual associated constant. -/
theorem consumption_base :
    ∃ base, days_executor.image.ComputeStage.CONSUMPTION = ok base ∧ base.val = 2 ^ 61 := by
  unfold days_executor.image.ComputeStage.CONSUMPTION
  exact ⟨UScalar.ofNatCore (2 ^ 61) (by scalar_tac), rfl, rfl⟩

private theorem copy_identity {s : RStage} {k i : Nat}
    (atom : atomOf s.message.val s.identity = .chunk k (.copy i)) :
    s.identity = .Chunk { task := .Copy, connection := u32 k, chunk := u32 i } := by
  cases h : s.identity with
  | Message => simp [h, atomOf] at atom
  | Chunk p =>
    cases p with
    | mk t n j =>
      cases t <;> simp only [h, atomOf, taskOf, Atom.chunk.injEq, Task.copy.injEq,
        reduceCtorEq, and_false] at atom
      obtain ⟨rfl, rfl⟩ := atom
      rw [u32_of_val, u32_of_val]

/-- For a copy of chunk i the timer runs at the receiver of its connection.
The cursor, task key and waits survive, and the next timer takes the next rank. -/
theorem consumption_spec (c : RConfig) (D : Exchange) (k i : Nat) (s : RStage)
    (stage : Same (configOf c) D s (D.task (configOf c) k (.copy i)))
    (key : CollectiveKey) (receiver : (D.line k).target < key.sources.val.length)
    (stamp : Stamp) (small : stamp.collective_id.val < 2 ^ 61)
    (row : CollectiveStageInput) (w : Waits) (count rank : U32) (number : rank.val < count.val) :
    ∃ base id next f, days_executor.image.ComputeStage.CONSUMPTION = ok base ∧
      base.val = 2 ^ 61 ∧ id.val = 2 ^ 61 + stamp.collective_id.val ∧
      2 ^ 61 ≤ id.val ∧ id.val < 2 ^ 62 ∧
      rendezvous_join.Stamp.flow stamp key c s row w (count, rank) = ok (f, row, next) ∧
      next.val = rank.val + 1 ∧
      f.key = .CollectiveStage stamp.collective stamp.duplicate_ordinal
        (.Chunk { task := .Copy, connection := u32 k, chunk := u32 i }) ∧
      f.source = key.sources.val[(D.line k).target]! ∧ f.target = f.source ∧
      f.priority = 0#u8 ∧ f.traffic = {
        initial_delay_ns := 0#u64, interval_ns := c.consume_ns, packet_size_bytes := 0#u64,
        termination := .Bytes 0#u64, kind := .Constant } ∧ f.collective = none ∧
      f.compute = some {
        compute_id := id, group_size := count, rank, duration_ns := c.consume_ns,
        «local» := w.1, inbound := w.2.1, inbound_predecessor_bytes := w.2.2 } := by
  have src := host_at key s.source _ stage.ends.1 receiver
  have task := copy_identity (k := k) (i := i) stage.atom
  have copy := is_copy_spec stage
  have test : rendezvous_join.is_copy { s with
      identity := .Chunk { task := .Copy, connection := u32 k, chunk := u32 i } } = ok true := by
    rw [← task]; exact copy
  obtain ⟨base, tag, bv⟩ := consumption_base
  obtain ⟨id, add, iv⟩ := success (U64.add_spec (x := base) (y := stamp.collective_id)
    (by rw [U64.max_eq]; omega))
  rw [bv] at iv
  obtain ⟨next, inc, nv⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by scalar_tac))
  obtain ⟨l, r, bytes⟩ := w
  simp only [rendezvous_join.Stamp.flow, lift, bind_ok, src, task, uncurry_apply_pair,
    stages.Stamp.key, StageKey.flow_key, test, ite_true, tag, add, inc, entries.timer]
  exact ⟨base, id, next, _, rfl, bv, iv, by omega, by omega, rfl, nv,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open CollectiveProof (PosIs policyOf specOf)

/-- The position is still that of the algorithm message, even on a
reverse flow whose physical sender is a different rank. -/
private theorem same_position {x y : CollectiveStagePosition} {p : CollectiveSpec.Position}
    (hx : PosIs x p) (hy : PosIs y p) : x = y := by
  obtain ⟨a, b, c, d⟩ := hx
  obtain ⟨e, f, g, h⟩ := hy
  have eq := a.trans e.symm
  have channel := u32_val (b.trans f.symm)
  have rank := u32_val (c.trans g.symm)
  have step := u32_val (d.trans h.symm)
  cases x; cases y
  simp_all

/-- The wire flow of a CTS, a data chunk or a local message. The grant
uses offset zero, the reverse endpoints from Exchange.ends and the CTS
class. All other traffic retains the data class and advances the cursor.
In particular the original initial delay survives at a host with no parent. -/
theorem flow_spec (c : RConfig) (D : Exchange) (s : RStage) (o : Out)
    (stage : Same (configOf c) D s o) (wire : copying o.atom = false)
    (key : CollectiveKey) (total : U64) (termination : key.traffic.termination = .Bytes total)
    (source : o.source < key.sources.val.length) (target : o.target < key.sources.val.length)
    (stamp : Stamp) (pos : Positions) (row : CollectiveStageInput)
    (position : row.position = pos o.message)
    (known : o.message < D.stages.length)
    (matchesRow : PosIs row.position D.stages[o.message].pos)
    (rank : D.stages[o.message].pos.rank < key.sources.val.length)
    (room : granting o.atom = false → row.chunk_offset_bytes.val + o.bytes ≤ U64.max)
    (w : Waits) (count number : U32) :
    let offset := if granting o.atom then 0#u64 else row.chunk_offset_bytes
    ∃ next f, rendezvous_join.Stamp.flow stamp key c s row w (count, number) =
        ok (f, { row with chunk_offset_bytes := next }, number) ∧
      next.val = row.chunk_offset_bytes.val + (if granting o.atom then 0 else o.bytes) ∧
      f.key = .CollectiveStage stamp.collective stamp.duplicate_ordinal (placeOf pos o.atom) ∧
      f.source = key.sources.val[o.source]! ∧ f.target = key.sources.val[o.target]! ∧
      f.priority.val = (if granting o.atom then (configOf c).priority key.priority.val
                       else key.priority.val) ∧
      f.traffic = { key.traffic with termination := .Bytes s.bytes } ∧ s.bytes.val = o.bytes ∧
      f.collective = some {
        collective_id := stamp.collective_id, algorithm := key.algorithm,
        group_size := stamp.group_size, declared_total_bytes := total, position := pos o.message,
        chunk_policy := key.chunk, channel_policy := policyOf (specOf key total.val []).pattern,
        chunk_offset_bytes := offset, chunk_bytes := s.bytes, «local» := w.1, inbound := w.2.1,
        inbound_predecessor_bytes := w.2.2, notify_delay_ns := none } ∧ f.compute = none := by
  intro offset
  have src := host_at key s.source _ stage.ends.1 source
  have dst := host_at key s.target _ stage.ends.2 target
  let part := { D.stages[o.message] with target := o.target, offset := offset.val, bytes := o.bytes }
  obtain ⟨f, build, p, off, b, hp, ho, hb, encoded⟩ := CollectiveProof.stage_spec key total
    termination [] stamp part row.position key.sources.val[o.target]! offset s.bytes w
    matchesRow rfl stage.bytes rfl rank
  have peq := same_position hp matchesRow
  have oeq : off = offset := UScalar.eq_of_val_eq ho
  have beq : b = s.bytes := UScalar.eq_of_val_eq (hb.trans stage.bytes.symm)
  subst p off b
  rw [encoded] at build
  have atMessage : pos s.message.val = row.position := by rw [stage.message, position]
  have bytes := stage.bytes
  have test : rendezvous_join.is_copy s = ok false := by rw [is_copy_spec stage, wire]
  have atom := stage.atom
  subst offset
  rw [← atom] at wire room build ⊢
  obtain ⟨priority, cls, level⟩ := cts_priority_refines c key.priority
  cases h : s.identity with
  | Message =>
    obtain ⟨next, add, v⟩ := success (U64.add_spec (x := row.chunk_offset_bytes) (y := s.bytes)
      (by rw [bytes]; exact room (by rw [h]; rfl)))
    simp only [h, atomOf, granting, Bool.false_eq_true, ite_false] at build
    simp only [rendezvous_join.Stamp.flow, src, dst, lift, bind_ok, uncurry_apply_pair, h,
      stages.Stamp.key, StageKey.flow_key, rendezvous_join.is_copy, Bool.false_eq_true, ite_false,
      build, add]
    refine ⟨next, _, rfl, ?_, ?_⟩
    · simpa only [atomOf, granting, Bool.false_eq_true, ite_false, bytes] using v
    · simp [atomOf, placeOf, granting, atMessage, position, part, bytes]
  | Chunk q =>
    obtain ⟨t, n, j⟩ := q
    have skip : rendezvous_join.is_copy { s with
        identity := .Chunk { task := t, chunk := n, connection := j } } = ok false := by
      rw [← h]; exact test
    cases t with
    | Copy => simp [h, atomOf, taskOf, copying] at wire
    | Cts =>
      simp only [h, atomOf, taskOf, granting, ite_true] at build
      have grant : rendezvous.Task.Insts.CoreCmpPartialEqTask.eq .Cts .Cts = ok true := by
        simp +decide [rendezvous.Task.Insts.CoreCmpPartialEqTask.eq, rendezvous.Task.read_discriminant]
      simp only [rendezvous_join.Stamp.flow, src, dst, h, stages.Stamp.key, StageKey.flow_key,
        skip, grant, uncurry_apply_pair, bind_ok, ite_true, ite_false, Bool.false_eq_true,
        build, cls, lift]
      refine ⟨row.chunk_offset_bytes, _, rfl, ?_, ?_⟩
      · simp [atomOf, taskOf, granting]
      · simp [atomOf, taskOf, placeOf, Task.index, u32_of_val, granting, level, position, part, bytes]
    | Data =>
      obtain ⟨next, add, v⟩ := success (U64.add_spec (x := row.chunk_offset_bytes) (y := s.bytes)
        (by rw [bytes]; exact room (by rw [h]; rfl)))
      simp only [h, atomOf, taskOf, granting, Bool.false_eq_true, ite_false] at build
      have grant : rendezvous.Task.Insts.CoreCmpPartialEqTask.eq .Data .Cts = ok false := by
        simp +decide [rendezvous.Task.Insts.CoreCmpPartialEqTask.eq, rendezvous.Task.read_discriminant]
      simp only [rendezvous_join.Stamp.flow, src, dst, h, stages.Stamp.key, StageKey.flow_key,
        skip, grant, uncurry_apply_pair, bind_ok, ite_false, Bool.false_eq_true, build, add, lift]
      refine ⟨next, _, rfl, ?_, ?_⟩
      · simpa only [atomOf, taskOf, granting, Bool.false_eq_true, ite_false, bytes] using v
      · simp [atomOf, taskOf, placeOf, Task.index, u32_of_val, granting, position, part, bytes]

end RendezvousProof
