import Proof.Pfc.Append

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open EventProof (wire Children)

/-- The timer follows the control arrival strictly in time. The ready
case uses the same emitter and follows by phase instead. -/
theorem append_timer (parent : Event) (f : Frame) (id : PayloadId) (tick seq : U64)
    (children : Children) (frame : wire parent false = f.event) (future : f.now < tick.val)
    (space : children.val.length < Usize.max) :
    ∃ status next out,
      RustTime.scalar.switch.ChildEmission.emit ⟨parent.target, .PacingTimer, id, tick⟩
        parent.target seq parent children = ok (status, next, out) ∧
      if seq.val = U64.max then
        status = .Err (.OriginSequenceOverflow parent.target) ∧ next = seq ∧ out = children
      else
        status = .Ok () ∧ next.val = seq.val + 1 ∧
        ∃ e, out.val = children.val ++ [e] ∧
          wire e false = child f seq.val (.timer tick.val id.val) := by
  let proposal := {parent with
    key := {parent.key with time_ns := tick}, kind := .PacingTimer, payload := id}
  rw [Switch.emit_eq parent proposal seq children]
  by_cases full : seq.val = U64.max
  · exact ⟨_, _, _, EventProof.overflow parent proposal seq children full, by simp [full]⟩
  have room : seq.val < U64.max := by
    rw [U64.max_eq] at full ⊢
    exact Nat.lt_of_le_of_ne (U64.le_max seq) full
  obtain ⟨next, phase, succ, _, hp, run⟩ := EventProof.emit_exact parent proposal seq children room
  have time : parent.key.time_ns.val = f.now := congrArg (fun e => e.key.timeNs) frame
  have later : EventProof.key parent.key <
      EventProof.key (EventProof.stamped parent proposal seq phase).key := Or.inl (time.trans_lt future)
  dsimp only at run
  rw [ite_eq_left later, ite_eq_left space] at run
  obtain ⟨out, done, val⟩ := run
  refine ⟨_, _, _, done, ?_⟩
  rw [ite_eq_right full]
  refine ⟨rfl, succ, _, val, ?_⟩
  have node : parent.target.val = f.node := congrArg DaysExecutor.Event.target frame
  simp only [wire, EventProof.stamped, EventProof.key, child, hp, proposal, EventProof.kind, node]

/-- The appended suffix has the requested order. An exhausted origin
cursor leaves exactly the successfully written prefix in the vector. -/
def Issued (parent : Event) (seq : U64) (children : Children) (expected : List DaysExecutor.Event)
    (status : core.result.Result Unit ExecutionError) (last : U64) (out : Children) : Prop :=
  if seq.val + expected.length ≤ maxWord then
    status = .Ok () ∧ last.val = seq.val + expected.length ∧
      ∃ es, out.val = children.val ++ es ∧ es.map (fun e => wire e false) = expected
  else
    status = .Err (.OriginSequenceOverflow parent.target) ∧ last.val = maxWord ∧
      ∃ es, out.val = children.val ++ es ∧
        es.map (fun e => wire e false) = expected.take (maxWord - seq.val)

private theorem empty (parent : Event) (seq : U64) (children : Children) :
    Issued parent seq children [] (.Ok ()) seq children := by
  have fits : seq.val ≤ maxWord := U64.le_max seq
  simp [Issued, fits]

private theorem full (parent : Event) (seq : U64) (children : Children)
    (e : DaysExecutor.Event) (es : List DaysExecutor.Event) (limit : seq.val = U64.max) :
    Issued parent seq children (e :: es)
      (.Err (.OriginSequenceOverflow parent.target)) seq children := by
  have eq : seq.val = maxWord := limit.trans U64.max_eq
  simp [Issued, eq]

private theorem prepend {parent : Event} {seq next last : U64} {children mid out : Children}
    {status : core.result.Result Unit ExecutionError}
    {e : Event} {head : DaysExecutor.Event} {tail : List DaysExecutor.Event}
    (succ : next.val = seq.val + 1) (append : mid.val = children.val ++ [e])
    (value : wire e false = head) (rest : Issued parent next mid tail status last out) :
    Issued parent seq children (head :: tail) status last out := by
  have eq : seq.val + (head :: tail).length = next.val + tail.length := by
    rw [List.length_cons, succ]
    omega
  unfold Issued at rest ⊢
  rw [eq]
  split at rest <;> rename_i fits
  · rw [ite_eq_left fits]
    obtain ⟨ok, count, es, add, view⟩ := rest
    exact ⟨ok, count, e :: es, by simp [add, append], by simp [value, view]⟩
  · rw [ite_eq_right fits]
    obtain ⟨err, limit, es, add, view⟩ := rest
    have capacity : next.val ≤ maxWord := U64.le_max next
    have room : maxWord - seq.val = maxWord - next.val + 1 := by omega
    exact ⟨err, limit, e :: es, by simp [add, append], by simp [room, value, view]⟩

private def timer (t : PayloadId × U64) : Request := .timer t.2.val t.1.val

/-- Aeneas gives the timer loop two entry points. After a ready write
the caller passes the individual parent fields. Both loops write the
same remaining timers, starting at the supplied cursor and buffer. -/
private theorem issue_timers (parent : Event) (f : Frame) (timers : Slice (PayloadId × U64))
    (frame : wire parent false = f.event) (later : ∀ t ∈ timers.val, f.now < t.2.val)
    (seq : U64) (children : Children) (i : Usize)
    (space : children.val.length + (timers.val.length - i.val) ≤ Usize.max) :
    ∃ status next out,
      pfc.resume.issue_loop0 parent seq timers children i = ok (status, next, out) ∧
      pfc.resume.issue_loop1 parent.key.time_ns parent.key.phase parent.key.origin_node
        parent.key.origin_seq parent.target parent.kind parent.payload seq timers children i =
          ok (status, next, out) ∧
      Issued parent seq children
        (issue f seq.val ((timers.val.drop i.val).map timer)) status next out := by
  rw [pfc.resume.issue_loop0.eq_def, pfc.resume.issue_loop1.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases h : i.val < timers.val.length
  · obtain ⟨id, tick, pair⟩ : ∃ id tick, timers.val[i.val] = (id, tick) := ⟨_, _, rfl⟩
    have read : timers.index_usize i = ok (id, tick) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem h, pair]
    simp only [h, ↓reduceIte, read, bind_ok]
    rw [List.drop_eq_getElem_cons h, pair, List.map_cons, issue]
    obtain ⟨status, next, mid, run, result⟩ := append_timer parent f id tick seq children frame
      (later (id, tick) (pair ▸ List.getElem_mem h)) (by omega)
    split at result
    · rename_i limit
      obtain ⟨status_eq, next_eq, mid_eq⟩ := result
      subst status next mid
      refine ⟨_, _, _, ?_, ?_, full parent seq children _ _ limit⟩ <;>
        simp [run, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · obtain ⟨rfl, succ, e, add, view⟩ := result
      obtain ⟨j, inc, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
        (Nat.le_trans h timers.length_ineq))
      change j.val = i.val + 1 at eq
      obtain ⟨status, last, out, run0, run1, rest⟩ :=
        issue_timers parent f timers frame later next mid j (by
          rw [add, List.length_append, List.length_singleton]; omega)
      refine ⟨status, last, out, ?_, ?_, ?_⟩
      · simp [run, core.result.Result.Insts.CoreOpsTry.branch, inc, run0]
      · simp [run, core.result.Result.Insts.CoreOpsTry.branch, inc, run1]
      · rw [eq, succ] at rest
        exact prepend succ add view rest
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]
    exact ⟨_, _, _, by simp [h], by simp [h], empty parent seq children⟩
termination_by timers.val.length - i.val
decreasing_by omega

/-- The live host writes the optional ready event first, then exactly the
armed restarts in row order. No assumption is made on the origin cursor. -/
theorem issue_refines (parent : Event) (f : Frame) (seq : U64) (ready : Option PayloadId)
    (timers : Slice (PayloadId × U64)) (children : Children) (r : Option Nat) (rows : List Restart)
    (frame : wire parent false = f.event) (wake : ready.map UScalar.val = r)
    (scheduled : timers.val.map (fun t => Request.timer t.2.val t.1.val) =
      (rows.filter Restart.armed).map (fun row => .timer row.tick row.pair.token))
    (later : ∀ row ∈ rows, row.armed → f.now < row.tick)
    (space : children.val.length + (requests r rows).length ≤ Usize.max) :
    ∃ status next out, pfc.resume.issue parent seq ready timers children = ok (status, next, out) ∧
      Issued parent seq children (issue f seq.val (requests r rows)) status next out := by
  have future (t) (ht : t ∈ timers.val) : f.now < t.2.val := by
    have present := List.mem_map_of_mem (f := fun t : PayloadId × U64 =>
      Request.timer t.2.val t.1.val) ht
    rw [scheduled, List.mem_map] at present
    obtain ⟨row, mem, eq⟩ := present
    obtain ⟨inside, armed⟩ := List.mem_filter.mp mem
    exact (later row inside armed).trans_eq (Request.timer.inj eq).1
  change timers.val.map timer = _ at scheduled
  subst r
  simp only [requests, ← scheduled, List.length_append, List.length_map] at space ⊢
  cases ready with
  | none =>
    obtain ⟨_, _, _, run, _, result⟩ := issue_timers parent f timers frame future seq children
      0#usize (by simpa using space)
    refine ⟨_, _, _, run, ?_⟩
    simpa using result
  | some id =>
    simp only [Option.map_some, Option.toList, List.length_cons, List.length_nil] at space
    simp only [Option.map_some, Option.toList, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, issue, pfc.resume.issue]
    obtain ⟨status, next, mid, run, result⟩ :=
      Switch.append_ready parent f id seq children frame (by omega)
    split at result
    · rename_i limit
      obtain ⟨status_eq, next_eq, mid_eq⟩ := result
      subst status next mid
      refine ⟨_, _, _, ?_, full parent seq children _ _ limit⟩
      simp [run, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · obtain ⟨rfl, succ, e, add, view⟩ := result
      obtain ⟨status, last, out, _, tail, rest⟩ :=
        issue_timers parent f timers frame future next mid 0#usize (by
          rw [add, List.length_append, List.length_singleton]
          omega)
      refine ⟨status, last, out, ?_, ?_⟩
      · simp [run, core.result.Result.Insts.CoreOpsTry.branch, tail]
      · rw [succ] at rest
        exact prepend succ add view (by simpa using rest)

end PfcControl.Host
