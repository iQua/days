import Proof.Stage.Batch
import Proof.Stage.Dependencies
import Proof.Stage.Witness

/-! The two-parent join of flow 2 in `tests/fixtures/stage_timers.toml`.
At the 91 ns cut only flow 3 has finished. Flow 5 finishes at 92 ns.
The frame instance projects the single ready slot to position zero.
It uses the source payload and origin cursors of this event. -/
namespace StageWitness.Join

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.scalar StageProof

def read {α : Type} : Feed (List α) α :=
  ⟨⟨fun xs _ => ok xs.head?⟩, fun xs _ => ok (xs.head?, xs.tail)⟩

def deps (n : U32) : StageDependencies := ⟨.Join 0#u32 2#u32, .None, 0#u64, 0#u64, n⟩
def timerGroup : ComputeStage := ⟨1#u64, 1#u32, 0#u32, 20#u64⟩
def slot (count : U32) (active : Bool) : CollectiveStage :=
  ⟨.Compute timerGroup, deps count, active⟩

def parents : List LocalRead :=
  [(3#u64, some ⟨3#u64, some 0#u64, true, true⟩),
   (5#u64, some ⟨5#u64, some 0#u64, true, false⟩)]

/-- Field order is time, flow, predecessor ids, completed count and
activation bit. The checker compares it to the actual progress CSV. -/
def cuts : List (List Nat) :=
  [[91, 2, 3, 5, 1, 0], [92, 2, 3, 5, 2, 1]]

theorem half_join :
    StageSpec.Totals [true, false] [] (required (deps 1#u32)) (current (deps 1#u32)) false := by
  have feed : Reads read parents parents := ⟨_, rfl, _, rfl, _, rfl⟩
  have runL : ParentRun (deps 1#u32).local (parents.map fun p => p.1.val) := by
    refine ⟨2#usize, true, rfl, ?_, ?_⟩
    · change true = true ↔ [3, 5].Pairwise (· < ·)
      simp
    · have size : UScalar.cast .Usize 2#u32 = 2#usize := by
        rw [UScalar.eq_equiv, UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
        change 2 % 2 ^ System.Platform.numBits = 2
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      simp [validate.stages.join, lift, size]
  have left : validate.stages.locals read 2#u64 0#u64 1#u32 parents = ok (.Ok ()) := by
    unfold validate.stages.locals
    obtain ⟨n, inc, val⟩ := Protocols.success (U32.add_spec (x := 0#u32) (y := 1#u32)
      (by rw [U32.max_eq]; decide))
    have one : n = 1#u32 := (UScalar.eq_equiv _ _).mpr val
    subst n
    rw [validate.stages.locals_loop.eq_def]
    simp [read, parents, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
      UScalar.eq_equiv, inc]
    rw [validate.stages.locals_loop.eq_def]
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
      UScalar.eq_equiv]
    rw [validate.stages.locals_loop.eq_def]
    simp
  have right : validate.stages.inbound read 0#u64 (slot 1#u32 false) [] = ok (.Ok ()) := by
    unfold validate.stages.inbound
    rw [validate.stages.inbound_loop.eq_def]
    simp [read, slot, deps, prerequisites_refines, required, current, count, StageSpec.ready]
  exact (stage_dependencies read read parents [] parents [] 2#u64 0#u64 (slot 1#u32 false)
    feed ⟨_, rfl⟩ runL rfl left right).2.2.2.2

def cause : Cause := localCause (deps 1#u32) 2#u64 5#u64 ⟨0#u64, 11#u64, 81#u64⟩
def parent : event.Event := ⟨⟨92#u64, 1#u16, 0#u64, 4#u64⟩, 0#u64, .PacingTimer, 96#u64⟩
def clock : ConstantGenerator := ⟨0#u64, 20#u64, 0#u64, .Bytes 0#u64⟩
def generator (next : ScheduledEmission) : FlowGeneratorState :=
  ⟨2#u64, 0#u64, 0#u64, next, 0#u64, ⟨0#u64, 0#u64, 0#u64⟩, .Constant clock⟩
def waiting := generator ⟨.Blocked, 0#u64, 0#u64⟩
def opened := generator ⟨.Scheduled, 112#u64, 128#u64⟩
def packet : PacketDescriptor := ⟨128#u64, 2#u64, 0#u64, false, .Data⟩
def child : ChildEmission := ⟨0#u64, .PacingTimer, 128#u64, 112#u64⟩
def plan : stage.Publication := .Timer (some (packet, child))

def one {α : Type} (x : α) : Slice α := .from [x] (by scalar_tac)
def table (active : Bool) := one (some (slot 2#u32 active))

private theorem scan : Scanned (one waiting) (view (table false)) (some 0) := by
  obtain ⟨o, n, call, first, _⟩ := first_blocked_refines (one waiting) ⟨[0#usize]⟩
    (by simp [one, Positions.list]) (by simp [Positions.list])
  refine ⟨⟨[0#usize]⟩, o, n, ?_, ?_, by simp [Positions.list], call, ?_⟩
  · intro i h
    cases i with
    | zero => simp [one] at h
    | succ => simp [view, table, one]
  · intro i
    cases i with
    | zero => simp [Positions.list, view, table, one, releasable_refines, StageSpec.member, StageSpec.ready,
        slot, required, current, count, deps]
    | succ => simp [Positions.list, view, table, one, releasable_refines]
  · cases o with
    | none => exact False.elim (first 0 ⟨by simp [Positions.list], rfl⟩)
    | some i =>
      have mem : i.val ∈ [0] := first.1.1
      simp [List.mem_singleton.mp mem]

private theorem stop_scan : Scanned (one opened) (view (table true)) none := by
  obtain ⟨o, n, call, first, _⟩ := first_blocked_refines (one opened) ⟨[]⟩
    (by simp [Positions.list]) (by simp [Positions.list])
  refine ⟨⟨[]⟩, o, n, ?_, ?_, by simp [Positions.list], call, ?_⟩
  · intro i h
    cases i with
    | zero => simp [one] at h
    | succ => simp [view, table, one]
  · intro i
    cases i <;> simp [Positions.list, view, table, one, releasable_refines, StageSpec.member, slot]
  · cases o with
    | none => rfl
    | some i => exact False.elim (List.not_mem_nil first.1.1)

/-- Finite playback of the four calls at the 92 ns release. A different
argument or order fails. The noncomputable equality tests compare whole
Rust structures in the kernel proof of this one trace. -/
inductive Point | initial | selected | prepared | recorded | sent

private def rejected {α : Type} (x : Point) (w : stage.Work) :
    Result (core.result.Result α ExecutionError × Point × stage.Work) :=
  ok (.Err (.CounterOverflow 0#u64), x, w)

noncomputable def replay : stage.Batch Point := by
  classical
  exact {
    ready := fun x w => match x with
      | .initial => ok (.Ok (some cause), .selected, w)
      | .sent => ok (.Ok none, .sent, w)
      | _ => rejected x w
    prepare := fun x w f => match x with
      | .selected => if f = cause.flow then ok (.Ok plan, .prepared, w) else rejected x w
      | _ => rejected x w
    record := fun x w c n active => match x with
      | .prepared =>
        if c = cause ∧ n = 0#u64 ∧ active then ok (.Ok (), .recorded, w) else rejected x w
      | _ => rejected x w
    publish := fun _ x w op => match x with
      | .recorded => if op = plan then ok (.Ok (), .sent, w) else rejected x w
      | _ => rejected x w }

/-- The event of this release. The recorded points hold the causes and children. -/
def work : stage.Work :=
  ⟨⟨0#u64, .Host, 0#u32⟩, parent, ⟨.new _, .new _, false⟩, .new _⟩

def emptyRows : Records := .new _
def emptyQueue : EventProof.Children := .new _

def capture (rows : Records) (seq : U64) (q : EventProof.Children) : Point → Host
  | .initial => ⟨one waiting, table false, one (some cause), emptyRows, emptyQueue, 5#u64⟩
  | .selected => ⟨one waiting, table true, one none, emptyRows, emptyQueue, 5#u64⟩
  | .prepared => ⟨one opened, table true, one none, emptyRows, emptyQueue, 5#u64⟩
  | .recorded => ⟨one opened, table true, one none, rows, emptyQueue, 5#u64⟩
  | .sent => ⟨one opened, table true, one none, rows, q, seq⟩

private theorem consume : Took (one (some cause)) (one none) 2#u64 cause := by
  let xs : List CauseKey := [(2#u64, 0#usize)]
  have feed : Reads read xs xs := ⟨[], rfl, [], rfl⟩
  have index : ∀ k ∈ xs, IndexedCause (one (some cause)) k := by
    intro k h
    have hk : k = (2#u64, 0#usize) := List.mem_singleton.mp h
    subst k
    refine ⟨by simp [one], ?_⟩
    intro c eq
    have h : cause = c := Option.some.inj (Option.some.inj eq)
    subst c; rfl
  have room : 1 + xs.length ≤ Usize.max := by simp [xs]; scalar_tac
  obtain ⟨o, n, after, ran, claim⟩ := take_cause read _ 2#u64 xs xs feed index room
  have hit : firstCause (one (some cause)) 2#u64 xs = some (0#usize, cause) := by
    simp [firstCause, xs, one]
  cases o with
  | none => simp [Claimed, hit] at claim
  | some c =>
    obtain ⟨⟨i, find, write⟩, _⟩ := claim
    rw [hit, Option.some.injEq, Prod.mk.injEq] at find
    obtain ⟨rfl, rfl⟩ := find
    have same : after = one none := by
      rw [write, Slice.eq_iff, Slice.set_val_eq]
      rfl
    exact ⟨_, read, xs, xs, n, feed, index, room, same ▸ ran⟩

private theorem slot_write :
    stage_index.mark_active (table false) 0#usize = ok (some (slot 2#u32 true), table true) := by
  obtain ⟨⟨_, _⟩, get, rfl, rfl⟩ :=
    Protocols.success (Slice.index_mut_usize_spec (table false) 0#usize (by simp [table, one]))
  simp only [stage_index.mark_active, get, bind_ok, uncurry]
  rfl

private theorem callbacks (rows : Records) (seq : U64) (q : EventProof.Children)
    (log : RecordedAt true emptyRows rows cause 0#u64 true)
    (send : Submitted parent 5#u64 seq emptyQueue q none plan) :
    Calls false replay (fun x _ => capture rows seq q x) parent true := by
  constructor
  · intro x v y w run
    cases x <;> simp [replay, rejected] at run
    obtain ⟨rfl, _⟩ := run
    exact ⟨stop_scan, rfl⟩
  · intro x v y w c run
    cases x <;> simp [replay, rejected] at run
    obtain ⟨rfl, rfl, _⟩ := run
    exact ⟨0#usize, waiting, slot 2#u32 false, slot 2#u32 true, table true, one none,
      scan, rfl, rfl, slot_write, consume, rfl⟩
  · intro x v y w flow op i g run get _
    cases x <;> simp [replay, rejected] at run
    split at run
    case isFalse => simp at run
    simp at run
    obtain ⟨rfl, rfl, _⟩ := run
    have iz : i = 0#usize := by
      have bound := (List.getElem?_eq_some_iff.mp get).1
      simp [capture, one] at bound
      rw [UScalar.eq_equiv]; change i.val = 0; omega
    subst i
    have same : waiting = g := Option.some.inj get
    subst g
    obtain ⟨⟨_, _⟩, borrow, rfl, rfl⟩ :=
      Protocols.success (Slice.index_mut_usize_spec (one waiting) 0#usize (by simp [one]))
    exact ⟨_, opened, borrow, rfl⟩
  · intro x v y w c n active run
    cases x <;> simp [replay, rejected] at run
    split at run
    case isFalse => simp at run
    rename_i eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    simp at run
    obtain ⟨rfl, _⟩ := run
    exact ⟨rows, log, rfl⟩
  · intro x v y w op run
    cases x <;> simp [replay, rejected] at run
    split at run
    case isFalse => simp at run
    rename_i eq
    subst op
    simp at run
    obtain ⟨rfl, _⟩ := run
    exact ⟨none, seq, q, send, rfl⟩

/-- Join release is the fourth start in the existing capture. -/
theorem actual_plan :
    (stage.Timer.Compute 20#u64).start 0#u64 2#u64 92#u64 stop width 4#u64 =
      ok (.Ok ⟨opened.next_emission, some (packet, child)⟩, 5#u64) := by
  let sample : Sample := ⟨2#u64, 0#u64, 92#u64, .Compute 20#u64, 4#u64, 0⟩
  have mem : sample ∈ samples := by
    simp only [samples, List.mem_cons]
    exact .inr (.inr (.inr (.inl rfl)))
  obtain ⟨_, ⟨ret, cursor⟩, start, rel⟩ := applies.2.2 sample mem
  obtain ⟨⟨⟨st, time, id⟩, request⟩, eq, cursorEq, statusEq, due, payloadEq, sent⟩ := rel
  have taken : cursor = 5#u64 := (UScalar.eq_equiv _ _).mpr cursorEq
  have deadline : time = 112#u64 := (UScalar.eq_equiv _ _).mpr due
  have token : id = 128#u64 := (UScalar.eq_equiv _ _).mpr payloadEq
  have scheduled : st = .Scheduled := by
    change status st = .scheduled at statusEq
    cases st <;> first | rfl | cases statusEq
  dsimp only at eq
  subst cursor time id st ret
  cases request with
  | none => change [StageSpec.Request.timer 0 128 112] = [] at sent; cases sent
  | some pair =>
    rcases pair with ⟨pk, ⟨host, kind, payload, now⟩⟩
    obtain ⟨when, rfl, same, desc⟩ := sent
    change [StageSpec.Request.timer 0 128 112] = [.timer host.val payload.val now.val] at when
    simp only [List.cons.injEq, StageSpec.Request.timer.injEq] at when
    have home : host = 0#u64 := (UScalar.eq_equiv _ _).mpr when.1.1.symm
    have tick : now = 112#u64 := (UScalar.eq_equiv _ _).mpr when.1.2.2.symm
    dsimp only at same desc
    subst host now payload pk
    exact start

private theorem replayed : stage.activate false replay .initial work = ok (.Ok 1#u64, .sent, work) := by
  have step : U64.checked_add 0#u64 1#u64 = some 1#u64 := by
    have inc := checked_add 0#u64 1#u64
    rw [ite_eq_left (by rw [U64.max_eq]; decide)] at inc
    obtain ⟨k, add, val⟩ := inc
    have one : k = 1#u64 := (UScalar.eq_equiv _ _).mpr val
    exact one ▸ add
  unfold stage.activate
  rw [stage.activate_loop.eq_def]
  simp [replay, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or, step, lift]
  rw [stage.activate_loop.eq_def]
  simp [core.result.Result.Insts.CoreOpsTry.branch]

/-- A nonempty instance of the complete batch theorem, checked against the
observed 92 ns row and start. It ends with no pending causes. -/
theorem live_batch :
    ∃ rows seq q, Calls false replay (fun x _ => capture rows seq q x) parent true ∧
      Moves parent true (capture rows seq q .initial) (capture rows seq q .sent)
        0 1 [0] [⟨cause, [issued parent 5#u64 child]⟩] ∧
      logRows rows = [((cause, true), 0)] ∧
      q.val.map TcpProof.Host.tagged = [issued parent 5#u64 child] ∧ seq.val = 6 := by
  let ctx : CollectiveProgressContext := ⟨parent.key, 0#u64, 0#u64, stop, true⟩
  obtain ⟨r, _, obs, _, _⟩ :=
    compute_record ctx cause opened (slot 2#u32 true) clock timerGroup rfl rfl
  have space : emptyRows.val.length < Usize.max := by
    change 0 < Usize.max
    scalar_tac
  obtain ⟨rows, wrote, _⟩ := append_progress emptyRows r space
  have log : RecordedAt true emptyRows rows cause 0#u64 true :=
    ⟨ctx, opened, _, r, rfl, rfl, rfl, obs, space, wrote⟩
  obtain ⟨seq, q, send, inc, children, _⟩ :=
    TcpProof.Host.issue_one parent .PacingTimer 128#u64 112#u64 5#u64 emptyQueue
      (by rw [U64.max_eq]; decide) space (.inl (by decide))
  have valid := callbacks rows seq q log send
  have feed : Reads read ([] : List Cause) (pending (capture rows seq q .sent).causes) :=
    ⟨[], rfl⟩
  have tailRun : stage.finish_progress replay read .sent work 1#u64 [] =
      ok (.Ok (), .sent, work) := by
    unfold stage.finish_progress
    rw [stage.finish_progress_loop.eq_def]
    simp [read]
  obtain ⟨is, rs, moves, _, _, _, num, _, _, row, emitted, _⟩ :=
    host_batch valid read [] .initial .sent .sent .sent work work work work 1#u64 replayed rfl feed tailRun
  have logEq : logRows rows = [((cause, true), 0)] := logged log
  have sentEq : q.val.map TcpProof.Host.tagged = [issued parent 5#u64 child] := children
  refine ⟨rows, seq, q, valid, ?_, logEq, sentEq, inc⟩
  obtain ⟨length, flows⟩ := moves.flows
  have size : rs.length = 1 := num.symm
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp size
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp length
  obtain ⟨g, get, _⟩ := flows 0 i r rfl rfl
  have bound := (List.getElem?_eq_some_iff.mp get).1
  simp [capture, one] at bound
  have pos : i = 0 := by omega
  have rc : r.cause = cause := by
    change logRows rows = [] ++ (StageSpec.batch [r] [] 0 true).1 at row
    simpa [logEq, StageSpec.batch, StageSpec.rows, List.zipIdx_cons, eq_comm] using row
  have sent : r.children = [issued parent 5#u64 child] := by
    change q.val.map TcpProof.Host.tagged = [] ++ (StageSpec.batch [r] [] 0 true).2 at emitted
    simpa [StageSpec.batch, sentEq] using emitted.symm
  have eq : r = ⟨cause, [issued parent 5#u64 child]⟩ := by rw [← rc, ← sent]
  subst i r
  exact moves

end StageWitness.Join
