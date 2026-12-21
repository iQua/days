import Proof.Stage.Admission

/-! The validator checks each predecessor against host-local facts, then
compares the checkpoint counters with the two folds. C5 identifies the
logical parents. The receiver contracts bound the individual frontiers. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.image

abbrev LocalRead := U64 × Option validate.stages.Local
abbrev RemoteRead := U64 × Option validate.stages.Inbound

def localInfo (p : validate.stages.Local) : StageSpec.Local :=
  ⟨p.flow.val, p.source.map UScalar.val, p.stage, p.finished⟩

def remoteInfo (p : validate.stages.Inbound) : StageSpec.Inbound :=
  ⟨p.target.map UScalar.val, p.collective, p.total.map UScalar.val, p.frontier.map UScalar.val⟩

def ValidLocal (flow host : U64) (row : LocalRead) : Prop :=
  ∃ p, row.2 = some p ∧ (localInfo p).Valid flow.val host.val

def ValidRemote (host : U64) (row : RemoteRead) : Prop :=
  ∃ p size delivered, row.2 = some p ∧ (remoteInfo p).Valid host.val size delivered

def doneBit (row : LocalRead) : Bool := row.2.any (·.finished)

def transfer (row : RemoteRead) : Nat × Nat :=
  (((row.2.bind (·.total)).map UScalar.val).getD 0,
   ((row.2.bind (·.frontier)).map UScalar.val).getD 0)

open DependencySpec CollectiveSpec in
/-- The compiler specifies which predecessors are entry waits. The two
list equalities state how the resolved physical rows map to those keys. -/
theorem admitted_entry (P : Plan) (g : Group) (host : Nat)
    (locals : List Key) (remote : List (Key × Nat)) (s : CollectiveStage)
    (done : Key → Bool) (front : Key → Nat)
    (waits : EntryWaits P g.after host locals remote s.dependencies.inbound_predecessor_bytes.val)
    (totals : StageSpec.Totals (locals.map done) (remote.map fun m => (m.2, front m.1))
      (required s.dependencies) (current s.dependencies) s.activated)
    (within : ∀ m, Inbound P g host m → front m.1 ≤ m.2) :
    s.activated = true ↔ (∀ k, Local P g host k → done k = true) ∧
      (∀ m, Inbound P g host m → front m.1 = m.2) := by
  obtain ⟨req, cur, flag⟩ := totals
  simp only [required, current, StageSpec.Counts.mk.injEq, List.length_map,
    List.map_map, Function.comp_def] at req cur
  have gate := entry_ready P g host locals remote s.dependencies done front waits req.1
    cur.1 cur.2 within
  rwa [prerequisites_refines, ok.injEq, ← flag] at gate

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  event.FlowId.Insts.CoreCmpPartialEqFlowId.eq event.NodeId.Insts.CoreCmpPartialEqNodeId.eq

private theorem local_sum {S : Type} (read : Feed S LocalRead) (flow host : U64)
    (completed : U32) (s : S) (acc : U32) (xs : List LocalRead) (feed : Reads read s xs)
    (room : acc.val + xs.length ≤ U32.max)
    (ran : validate.stages.locals_loop read flow host completed s acc = ok (.Ok ())) :
    (∀ row ∈ xs, ValidLocal flow host row) ∧
    completed.val = acc.val + (xs.map fun row => (doneBit row).toNat).sum := by
  induction xs generalizing s acc with
  | nil =>
    obtain ⟨t, step⟩ := feed
    rw [validate.stages.locals_loop.eq_def] at ran
    simp [step, bne_iff_ne, UScalar.eq_equiv] at ran
    simp [ran]
  | cons row xs ih =>
    obtain ⟨t, step, more⟩ := feed
    rw [validate.stages.locals_loop.eq_def] at ran
    rcases row with ⟨id, _ | p⟩
    · simp [step] at ran
    simp only [List.length_cons] at room
    by_cases stage : p.stage = true
    case neg => simp [step, stage] at ran
    by_cases same : p.flow = flow
    · simp [step, stage, same] at ran
    cases src : p.source with
    | none => simp [step, stage, same, src] at ran
    | some source =>
      by_cases eq : source = host
      case neg => simp [step, stage, same, src, eq] at ran
      subst source
      have valid : ValidLocal flow host (id, some p) :=
        ⟨p, rfl, stage, fun h => same ((UScalar.eq_equiv _ _).mpr h), by simp [localInfo, src]⟩
      simp only [List.forall_mem_cons, valid, true_and, List.map_cons, List.sum_cons]
      cases fin : p.finished with
      | false =>
        simp [step, stage, same, src, fin] at ran
        obtain ⟨all, sum⟩ := ih t acc more (by omega) ran
        exact ⟨all, by simpa [doneBit, fin] using sum⟩
      | true =>
        obtain ⟨n, add, val⟩ := Protocols.success
          (U32.add_spec (x := acc) (y := 1#u32) (by change acc.val + 1 ≤ U32.max; omega))
        have inc : n.val = acc.val + 1 := val
        simp [step, stage, same, src, fin, add] at ran
        obtain ⟨all, sum⟩ := ih t n more (by omega) ran
        exact ⟨all, by simpa [doneBit, fin, inc, Nat.add_assoc] using sum⟩

private theorem remote_sum {S : Type} (read : Feed S RemoteRead) (host : U64)
    (s : CollectiveStage) (state : S) (need got : U64) (xs : List RemoteRead)
    (feed : Reads read state xs)
    (ran : validate.stages.inbound_loop read host s state need got = ok (.Ok ())) :
    (∀ row ∈ xs, ValidRemote host row) ∧
    s.dependencies.inbound_predecessor_bytes.val =
      need.val + (xs.map fun row => (transfer row).1).sum ∧
    s.dependencies.inbound_bytes_received.val =
      got.val + (xs.map fun row => (transfer row).2).sum ∧
    s.activated = StageSpec.ready (required s.dependencies) (current s.dependencies) := by
  induction xs generalizing state need got with
  | nil =>
    obtain ⟨t, step⟩ := feed
    rw [validate.stages.inbound_loop.eq_def] at ran
    simp [step, prerequisites_refines, bne_iff_ne, UScalar.eq_equiv] at ran
    split_ifs at ran <;> simp_all
  | cons row xs ih =>
    obtain ⟨t, step, more⟩ := feed
    rw [validate.stages.inbound_loop.eq_def] at ran
    rcases row with ⟨id, _ | p⟩
    · simp [step] at ran
    by_cases collective : p.collective = true
    case neg => simp [step, collective] at ran
    cases dst : p.target with
    | none => simp [step, collective, dst] at ran
    | some target =>
      by_cases eq : target = host
      case neg => simp [step, collective, dst, eq] at ran
      subst target
      cases total : p.total with
      | none => simp [step, collective, dst, total] at ran
      | some bytes =>
        cases frontier : p.frontier with
        | none => simp [step, collective, dst, total, frontier] at ran
        | some done =>
          have size := checked_add need bytes
          split at size
          case isFalse => simp [step, collective, dst, total, frontier, size, lift] at ran
          obtain ⟨n, add, vn⟩ := size
          have sum := checked_add got done
          split at sum
          case isFalse => simp [step, collective, dst, total, frontier, add, sum, lift] at ran
          obtain ⟨m, inc, vm⟩ := sum
          simp [step, collective, dst, total, frontier, add, inc, lift] at ran
          obtain ⟨all, req, recvd, flag⟩ := ih t n m more ran
          refine ⟨List.forall_mem_cons.mpr ⟨?_, all⟩, ?_, ?_, flag⟩
          · exact ⟨p, bytes.val, done.val, rfl, by
              simp [StageSpec.Inbound.Valid, remoteInfo, dst, total, frontier, collective]⟩
          · simpa [transfer, total, vn, Nat.add_assoc] using req
          · simpa [transfer, frontier, vm, Nat.add_assoc] using recvd

/-- The inline cases are exactly the ids yielded by the predecessor
iterator. For a join, the same slice feeds the ordering test and the fold.
A range that cannot be sliced supplies the empty list. -/
def ParentRun (p : StagePredecessors) (ids : List Nat) : Prop :=
  match p with
  | .None => ids = []
  | .One id => ids = [id.val]
  | .Join _ n => ∃ (len : Usize) (ascending : Bool), len.val = ids.length ∧
      (ascending = true ↔ ids.Pairwise (· < ·)) ∧ validate.stages.join n len ascending = ok true

theorem parent_run (p : StagePredecessors) (ids : List Nat) (accepted : ParentRun p ids) :
    (count p).val = ids.length ∧ ids.Pairwise (· < ·) := by
  cases p with
  | None => change ids = [] at accepted; subst ids; exact ⟨rfl, .nil⟩
  | One id => change ids = [id.val] at accepted; subst ids; exact ⟨rfl, by simp⟩
  | Join first n =>
    obtain ⟨len, ascending, size, order, ran⟩ := accepted
    obtain ⟨_, length, sorted⟩ := stage_join n len ids ascending size order ran
    exact ⟨length.symm, sorted⟩

/-- Both successful folds supply S1's exact counter premises. A successful
join check or the inline representation provides the local list length. -/
theorem stage_dependencies {L R : Type} (readL : Feed L LocalRead) (readR : Feed R RemoteRead)
    (ls : L) (rs : R) (locals : List LocalRead) (remote : List RemoteRead)
    (flow host : U64) (s : CollectiveStage)
    (feedL : Reads readL ls locals) (feedR : Reads readR rs remote)
    (runL : ParentRun s.dependencies.local (locals.map fun row => row.1.val))
    (runR : ParentRun s.dependencies.inbound (remote.map fun row => row.1.val))
    (left : validate.stages.locals readL flow host s.dependencies.local_completed ls = ok (.Ok ()))
    (right : validate.stages.inbound readR host s rs = ok (.Ok ())) :
    (locals.map fun row => row.1.val).Pairwise (· < ·) ∧
    (remote.map fun row => row.1.val).Pairwise (· < ·) ∧
    (∀ row ∈ locals, ValidLocal flow host row) ∧ (∀ row ∈ remote, ValidRemote host row) ∧
    StageSpec.Totals (locals.map doneBit) (remote.map transfer)
      (required s.dependencies) (current s.dependencies) s.activated := by
  obtain ⟨length, orderL⟩ := parent_run _ _ runL
  obtain ⟨_, orderR⟩ := parent_run _ _ runR
  rw [List.length_map] at length
  have bound : (0#u32).val + locals.length ≤ U32.max := by
    rw [← length, U32.max_eq, show (0#u32).val = 0 from rfl, Nat.zero_add]
    exact U32.le_max _
  obtain ⟨validL, finished⟩ := local_sum readL flow host _ ls _ locals feedL bound left
  obtain ⟨validR, total, received, flag⟩ := remote_sum readR host s rs 0#u64 0#u64 remote feedR right
  refine ⟨orderL, orderR, validL, validR, ?_, ?_, flag⟩
  · simpa [required, length, Function.comp_def] using
      (show StageSpec.Counts.mk locals.length s.dependencies.inbound_predecessor_bytes.val =
        ⟨locals.length, (remote.map fun row => (transfer row).1).sum⟩ by simpa using total)
  · simp only [current, StageSpec.Counts.mk.injEq, List.map_map, Function.comp_def]
    exact ⟨by simpa using finished, by simpa using received⟩

end StageProof
