import Proof.Dispatch.Completion
import Proof.Dispatch.Ledger

/-! # What the shipped record functions write

`ledger x` is what the state `x` of the engine has recorded. `Wrote es x y` says that `y` has
recorded `es` after `x`. Each function of `executor/src/scalar/record.rs` writes one entry, and a
step that keeps the summary, the retained descriptors and the rows writes none. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime DaysExecutor QueueRecord Ledger

/-- The retained descriptor of a payload. -/
def retainedIn (m : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor
    alloc.alloc.Global) (i : event.PayloadId) : Option image.PacketDescriptor :=
  (m.entries.find? (·.1.val = i.val)).map (·.2)

/-- What a run has recorded in the state `x`. -/
def ledger (x : Rust) : Records Unit where
  full := match x.observation_mode with | .Full => true | _ => false
  totals := x.summary
  residents _ := none
  retained := retainedIn x.observed_packets
  arrivals := x.arrivals.val
  departures := x.departures.val
  scheduled := []
  rest := ()

/-- **The step from `x` to `y` records exactly `es`**, in this order. -/
def Wrote (es : List Entry) (x y : Rust) : Prop := Entries es (ledger x) (ledger y)

/-- A step that keeps the summary, the retained descriptors and the rows records nothing. -/
theorem Wrote.silent {x y : Rust} (same : ledger y = ledger x) : Wrote [] x y := by
  rw [Wrote, same]; exact .nil _

theorem Wrote.refl (x : Rust) : Wrote [] x x := .silent rfl

theorem Wrote.trans {es fs : List Entry} {x y z : Rust} (a : Wrote es x y) (b : Wrote fs y z) :
    Wrote (es ++ fs) x z := Entries.trans a b

/-- The same records, seen from states with the same ledger. -/
theorem Wrote.frame {es : List Entry} {x x' y y' : Rust} (wrote : Wrote es x y) (before : ledger x = ledger x')
    (after : ledger y' = ledger y) : Wrote es x' y' := by
  unfold Wrote; rw [← before, after]; exact wrote

theorem Rowed.ledger {x y : Rust} (h : Rowed x y) : ledger y = Completion.ledger x := by
  obtain ⟨_, rfl⟩ := h; rfl

/-! ## The shipped functions -/

private theorem full_iff (x : Rust) : sink.full x = ok (ledger x).full := by
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.full, ledger]
  cases x.observation_mode <;>
    simp [scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq,
      scalar.ObservationMode.read_discriminant]

/-- A successful observation checks both copies and prefers the original with their combined marks. -/
theorem observed_ledger {x y : Rust} {p : image.PacketDescriptor}
    (run : scalar.record.observe sink x p = ok (.Ok (), y)) :
    Compatible (ledger x) p ∧ ledger y = (ledger x).observe p := by
  unfold scalar.record.observe at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.retained,
    alloc.collections.btree.map.BTreeMap.get_mut] at read
  have put : ∀ m : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global,
      retainedIn m = merge (retainedIn x.observed_packets) p →
      ledger { x with observed_packets := m } = (ledger x).observe p := by
    intro m same; simp only [ledger, Records.observe, same]
  rcases Library.split p.id x.observed_packets.entries with ⟨look, absent⟩ | ⟨before, t, w, after, look, eq, hit, others⟩
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.PayloadId.Insts.CoreCmpOrd.cmp p.id
      x.observed_packets.entries = _ := look
    simp only [look, bind_ok] at read
    cases same read
    obtain ⟨z, add, run⟩ := bound run
    cases same run
    change scalar.TransitionState.Insts.Days_executorScalarRecordSink.retain x p = ok y at add
    unfold scalar.TransitionState.Insts.Days_executorScalarRecordSink.retain
      alloc.collections.btree.map.BTreeMap.insert RustTime.Entries.insert at add
    have look' : Entries.split (Q := event.PayloadId) ok event.PayloadId.Insts.CoreCmpOrd.cmp p.id
      x.observed_packets.entries = _ := look
    obtain ⟨out, placed, find⟩ := Library.place p.id p x.observed_packets.entries absent
    simp only [look', bind_ok, placed] at add
    simp at add
    subst add
    have none' : retainedIn x.observed_packets p.id = none := by
      simpa [retainedIn, List.find?_eq_none] using absent
    refine ⟨by simp [Compatible, ledger, none'], put ⟨out⟩ ?_⟩
    funext i
    simp only [merge, QueueRecord.put, none']
    simp only [retainedIn, find]
    split <;> simp
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.PayloadId.Insts.CoreCmpOrd.cmp p.id
      x.observed_packets.entries = _ := look
    simp only [look, bind_ok] at read
    cases same read
    by_cases valid : Copies w p
    case neg => simp [merge_conflict valid] at run
    simp [merge_observed valid] at run
    subst run
    have gone : before.find? (·.1.val = p.id.val) = none := by simpa [List.find?_eq_none] using others
    have some' : retainedIn x.observed_packets p.id = some w := by
      simp [retainedIn, eq, List.find?_append, gone, hit]
    refine ⟨by simpa [Compatible, ledger, some'] using valid, put _ ?_⟩
    funext i
    simp only [merge, QueueRecord.put, some']
    by_cases h : i.val = p.id.val
    · simp [retainedIn, h, gone, hit, List.find?_append]
    · simp [retainedIn, eq, h, hit, List.find?_append, Ne.symm h]

/-- **`record::observe` in Full observation writes one entry**, and nothing else does it in the other mode. -/
theorem noted_wrote {x y : Rust} {p : image.PacketDescriptor}
    (ledger' : ledger y = if (ledger x).full then (ledger x).observe p else ledger x)
    (valid : (ledger x).full → Compatible (ledger x) p) : Wrote [.noted p] x y := by
  refine .one (cast ?_ (Entry.Writes.noted valid))
  congr 1
  rw [ledger']
  unfold Records.counted Records.observe
  split <;> rfl

/-- `get_mut` of the retained packets reads one, and a write through it changes only this one. -/
theorem retained_mut {m : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global}
    {id : event.PayloadId} {o : Option image.PacketDescriptor}
    {back : Option image.PacketDescriptor →
      alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global}
    (read : alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket event.PayloadId) event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd
      m id = ok (o, back)) :
    o = retainedIn m id ∧ (o = none → retainedIn (back none) = retainedIn m) ∧
      ∀ w, o ≠ none → ∀ i, retainedIn (back (some w)) i = if i.val = id.val then some w else retainedIn m i := by
  simp only [alloc.collections.btree.map.BTreeMap.get_mut] at read
  rcases Library.split id m.entries with ⟨look, absent⟩ | ⟨before, t, w, after, look, eq, hit, others⟩
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.PayloadId.Insts.CoreCmpOrd.cmp id m.entries = _ := look
    simp only [look, bind_ok] at read
    cases same read
    have gone : retainedIn m id = none := by simpa [retainedIn, List.find?_eq_none] using absent
    exact ⟨gone.symm, fun _ => rfl, fun _ bad => absurd rfl bad⟩
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.PayloadId.Insts.CoreCmpOrd.cmp id m.entries = _ := look
    simp only [look, bind_ok] at read
    cases same read
    have gone : before.find? (·.1.val = id.val) = none := by simpa [List.find?_eq_none] using others
    refine ⟨by simp [retainedIn, eq, List.find?_append, gone, hit], nofun, fun w' _ i => ?_⟩
    by_cases h : i.val = id.val
    · simp [retainedIn, h, gone, hit, List.find?_append]
    · simp [retainedIn, eq, h, hit, List.find?_append, Ne.symm h]

/-- **The retained packet `p` becomes `d`, and keeps its CE bit.** The others stay. -/
def Restamped (old new : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global)
    (p : Nat) (d : image.PacketDescriptor) : Prop :=
  ∀ i, retainedIn new i = retainedIn old i ∨ i.val = p ∧ ∃ r, retainedIn old i = some r ∧
    retainedIn new i = some { d with ecn_marked := d.ecn_marked || r.ecn_marked }

private theorem noticed {x y : Rust} {p : image.PacketDescriptor}
    {next : Rust → Result (Status × Rust)}
    (run : (if (ledger x).full then do
        let (r, z) ← scalar.record.observe sink x p
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => next z
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame scalar.ExecutionError) residual
          ok (r1, z)
      else next x) = ok (.Ok (), y)) :
    ∃ z, ((ledger x).full → Compatible (ledger x) p) ∧
      (ledger z = if (ledger x).full then (ledger x).observe p else ledger x) ∧
      ((ledger x).full → scalar.record.observe sink x p = ok (.Ok (), z)) ∧
      ((ledger x).full = false → x = z) ∧ next z = ok (.Ok (), y) := by
  split at run
  · next h =>
    obtain ⟨⟨r, z⟩, obs, run⟩ := bound run
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      obtain ⟨valid, kept⟩ := observed_ledger obs
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      exact ⟨z, fun _ => valid, by rw [ite_eq_left h, kept], fun _ => obs, by simp [h], run⟩
  · next h =>
    exact ⟨x, fun full => (h full).elim, by rw [ite_eq_right h], fun full => (h full).elim,
      fun _ => rfl, run⟩

/-- The counters change after the descriptor is retained. -/
private theorem summed {x z : Rust} {p : image.PacketDescriptor} (s : scalar.RunSummary)
    (head : ledger z = if (ledger x).full then (ledger x).observe p else ledger x) :
    ledger { z with summary := s } = (ledger x).counted p s :=
  (show ledger { z with summary := s } = { ledger z with totals := s } from rfl).trans (by rw [head]; rfl)

private theorem totals_kept {x z : Rust} {p : image.PacketDescriptor}
    (head : ledger z = if (ledger x).full then (ledger x).observe p else ledger x) : z.summary = x.summary := by
  have := congrArg Records.totals head
  split at this <;> exact this

private theorem counted {p b i j : U128} {size : U64} {node : event.NodeId}
    (run : scalar.record.count p b size node = ok (.Ok (), i, j)) :
    QueueSpec.count (p.val, b.val) size.val = some (pair i j) := by
  have spec := count_spec p b size node
  cases c : QueueSpec.count (p.val, b.val) size.val with
  | none =>
    rw [c] at spec
    obtain ⟨_, _, ran⟩ := spec
    cases same (run.symm.trans ran)
  | some c' =>
    rw [c] at spec
    obtain ⟨_, _, rfl, ran⟩ := spec
    cases same (run.symm.trans ran); rfl

/-- **`record::sourced` writes one entry.** -/
theorem sourced_wrote {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor}
    (run : scalar.record.sourced sink x node p = ok (.Ok (), y)) : Wrote [.sourced p] x y := by
  unfold scalar.record.sourced at run
  rw [full_iff, bind_ok] at run
  obtain ⟨z, valid, head, _, _, run⟩ := noticed run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.totals, bind_ok] at run
  obtain ⟨⟨r, i, j⟩, count, run⟩ := bound run
  cases same run
  have count := counted count
  refine .one ((summed _ head) ▸ .sourced ?_ valid)
  rw [totals_kept head] at count ⊢
  simp only [ledger, QueueSpec.Totals.source, totalsOf, pair, QueueRole.packetOf]
  rw [count]; rfl

private theorem row_pushed {α : Type} {v w : alloc.vec.Vec α} {a : α} (run : alloc.vec.Vec.push v a = ok w) :
    w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

/-- The rows of a completion: the departure, then the scheduler's. -/
private theorem departed_row {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor} {key : event.EventKey}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.departed sink x node p key = ok (status, y)) : ledger y = (ledger x).departed p key := by
  unfold scalar.record.departed at run
  obtain ⟨z, push, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.departed] at push
  obtain ⟨rows, pushed, push⟩ := bound push
  cases same push
  rw [(completed run).ledger]
  simp only [ledger, Records.departed, row_pushed pushed]

/-- The rows of an arrival: its own, then the scheduler's if the queue took the packet. -/
private theorem arrived_row {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor} {key : event.EventKey}
    {d : scalar.ArrivalDisposition} {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.arrived sink x node p key d = ok (status, y)) : ledger y = (ledger x).arrived p key d := by
  unfold scalar.record.arrived at run
  obtain ⟨z, push, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.arrived] at push
  obtain ⟨rows, pushed, push⟩ := bound push
  cases same push
  have row : ledger { x with arrivals := rows } = (ledger x).arrived p key d := by
    simp only [ledger, Records.arrived, row_pushed pushed]
  cases d with
  | Admitted =>
    obtain ⟨⟨r, w⟩, log, run⟩ := bound run
    have log := (enqueued log).ledger.trans row
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Continue _ => cases same run; exact log
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact log
  | Dropped => cases same run; exact row
  | Delivered => cases same run; exact row
  | Feedback => cases same run; exact row
  | Trimmed => cases same run; exact row

/-- What follows the count: in Full observation the rows, else nothing. -/
private theorem finished {x y z : Rust} {status : core.result.Result Unit scalar.ExecutionError}
    {rows : Result (core.result.Result Unit scalar.ExecutionError × Rust)}
    (run : (if (ledger x).full then do
        let (r1, w) ← rows
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | .Continue _ => ok (core.result.Result.Ok (), w)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame scalar.ExecutionError) residual
          ok (r2, w)
      else ok (core.result.Result.Ok (), z)) = ok (status, y)) :
    if (ledger x).full then ∃ r, rows = ok (r, y) else y = z := by
  split at run
  · next h =>
    rw [ite_eq_left h]
    obtain ⟨⟨r, w⟩, ran, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Continue _ => cases same run; exact ⟨r, ran⟩
    | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨r, ran⟩
  · next h => rw [ite_eq_right h]; cases same run; rfl

/-- **`record::departure` writes one entry.** -/
theorem departure_wrote {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor} {key : event.EventKey}
    (run : scalar.record.departure sink x node p key = ok (.Ok (), y)) : Wrote [.departed p key] x y := by
  unfold scalar.record.departure at run
  rw [full_iff, bind_ok] at run
  obtain ⟨z, valid, head, _, _, run⟩ := noticed run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.totals, bind_ok] at run
  obtain ⟨⟨r, i, j⟩, count, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  have count := counted count
  have step : (totalsOf (ledger x).totals).depart (QueueRole.packetOf p) =
      some (totalsOf { z.summary with departed_packets := i, departed_bytes := j }) := by
    rw [totals_kept head] at count ⊢
    simp only [ledger, QueueSpec.Totals.depart, totalsOf, pair, QueueRole.packetOf]
    rw [count]; rfl
  have after := summed { z.summary with departed_packets := i, departed_bytes := j } head
  obtain ⟨cf, went, run⟩ := bound run
  obtain rfl : core.ops.control_flow.ControlFlow.Continue u = cf := same went
  have ends := finished run
  refine .one (cast ?_ (Entry.Writes.departed (k := key) step valid))
  congr 1
  split at ends
  · next full => rw [ite_eq_left full]; obtain ⟨_, ran⟩ := ends; rw [departed_row ran, after]
  · next full => rw [ite_eq_right full, ends, after]

/-- The header row itself is uncharged. The preceding count pays for its wire bytes. -/
private theorem header_row {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor} {key : event.EventKey}
    (call : scalar.record.arrival sink x node p key .Trimmed = ok (.Ok (), y)) :
    ((ledger x).full → Compatible (ledger x) p) ∧
    ledger y = if (ledger x).full then ((ledger x).counted p x.summary).arrived p key .Trimmed
      else (ledger x).counted p x.summary := by
  unfold scalar.record.arrival at call
  rw [full_iff, bind_ok] at call
  obtain ⟨z, valid, head, _, _, call⟩ := noticed call
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.totals, bind_ok, uncurry] at call
  have ends := finished (x := x) (z := z) (rows := scalar.record.arrived sink z node p key .Trimmed) call
  have after : ledger z = (ledger x).counted p x.summary := by
    rw [← totals_kept head]; exact summed _ head
  refine ⟨valid, ?_⟩
  split at ends
  · next full => rw [ite_eq_left full]; obtain ⟨_, ran⟩ := ends; rw [arrived_row ran, after]
  · next full => rw [ite_eq_right full, ends, after]

/-- **`record::arrival` writes one entry.** -/
theorem arrival_wrote {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor} {key : event.EventKey}
    {d : scalar.ArrivalDisposition}
    (run : scalar.record.arrival sink x node p key d = ok (.Ok (), y)) : Wrote [.arrived p key d] x y := by
  have kinds : d = .Trimmed ∨ ∃ a, d = toDisposition a := by
    cases d
    all_goals first | exact .inl rfl | exact .inr ⟨.admitted, rfl⟩ |
      exact .inr ⟨.dropped, rfl⟩ | exact .inr ⟨.feedback, rfl⟩ | exact .inr ⟨.delivered, rfl⟩
  rcases kinds with rfl | ⟨a, rfl⟩
  · obtain ⟨valid, after⟩ := header_row run
    exact .one (after.symm ▸ Entry.Writes.arrived (k := key) (d := .Trimmed) (s := x.summary) rfl valid)
  have call := run
  unfold scalar.record.arrival at call
  rw [full_iff, bind_ok] at call
  obtain ⟨z, valid, head, obs, bare, _⟩ := noticed call
  rw [arrival_eq _ _ _ _ _ _ _ (full_iff x) obs bare] at run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.totals, bind_ok] at run
  obtain ⟨⟨r, i, j⟩, count, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  have count := counted count
  have step : (totalsOf (ledger x).totals).receive a p.size_bytes.val =
      some (totalsOf (upd z.summary i j a)) := by
    rw [totals_kept head] at count ⊢
    exact receive_some _ _ _ _ _ count
  have after := summed (upd z.summary i j a) head
  obtain ⟨cf, went, run⟩ := bound run
  obtain rfl : core.ops.control_flow.ControlFlow.Continue u = cf := same went
  have ends := finished run
  have step : Trace.receive (totalsOf (ledger x).totals) (toDisposition a) p.size_bytes.val =
      some (totalsOf (upd z.summary i j a)) := by cases a <;> exact step
  refine .one (cast ?_ (Entry.Writes.arrived (k := key) step valid))
  congr 1
  split at ends
  · next full => rw [ite_eq_left full]; obtain ⟨_, ran⟩ := ends; rw [arrived_row ran, after]
  · next full => rw [ite_eq_right full, ends, after]

/-- At the cutting switch the counter uses the header size. The observation still
    names the incoming data packet. The final scheduler row leaves the ledger alone. -/
theorem trimmed_wrote {x y : Rust} {node : event.NodeId} {p : image.PacketDescriptor}
    {key : event.EventKey} {size : U64}
    (run : scalar.record.trimmed sink x node p key size = ok (.Ok (), y)) :
    Wrote [.cut p key size] x y := by
  unfold scalar.record.trimmed at run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.totals, bind_ok] at run
  obtain ⟨⟨r, i, j⟩, count, run⟩ := bound run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  let s := { x.summary with admitted_packets := i, admitted_bytes := j }
  have step : (totalsOf (ledger x).totals).receive .admitted size.val = some (totalsOf s) :=
    receive_some x.summary .admitted _ _ _ (counted count)
  obtain ⟨cf, went, run⟩ := bound run
  obtain rfl : core.ops.control_flow.ControlFlow.Continue u = cf := same went
  obtain ⟨⟨r, z⟩, arrival, run⟩ := bound run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
  obtain ⟨valid, after⟩ := header_row arrival
  obtain ⟨cf, went, run⟩ := bound run
  obtain rfl : core.ops.control_flow.ControlFlow.Continue v = cf := same went
  obtain ⟨_, _, run⟩ := bound run
  have sameLedger : ledger y = ledger z := by
    split at run
    · obtain ⟨⟨r, w⟩, log, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Continue _ => cases same run; exact (enqueued log).ledger
      | Break _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact (enqueued log).ledger
    · cases same run; rfl
  refine .one (cast ?_ (Entry.Writes.cut (k := key) (p := p) step valid))
  congr 1
  rw [sameLedger, after]
  cases mode : x.observation_mode <;> simp [s, Records.counted, ledger, mode, Records.observe, Records.arrived]

/-- **`record::decided` writes one entry**: the arrival with the mark that the queue gave it. -/
theorem decided_wrote {x y : Rust} {node : event.NodeId} {parent : event.Event} {p : image.PacketDescriptor}
    {kept mark : Bool} (run : scalar.record.decided sink x node parent p kept mark = ok (.Ok (), y)) :
    Wrote [.arrived (if mark then { p with ecn_marked := true } else p) parent.key (dispOfKept kept)] x y := by
  cases mark with
  | false => rw [decided_unmarked] at run; exact arrival_wrote run
  | true =>
  unfold scalar.record.decided at run
  simp only [ite_true] at run
  obtain ⟨⟨r, z⟩, marked, run⟩ := bound run
  unfold scalar.record.marked at marked
  obtain ⟨⟨o, back⟩, read, marked⟩ := bound marked
  have lens : ∀ v, ledger (back v) = ledger x := by
    intro v
    simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.resident] at read
    obtain ⟨_, _, read⟩ := bound read
    cases same read; rfl
  cases o with
  | none =>
    cases same marked
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some resident =>
    cases same marked
    obtain ⟨cf, went, run⟩ := bound run
    obtain rfl : core.ops.control_flow.ControlFlow.Continue _ = cf := same went
    obtain ⟨d, which, run⟩ := bound run
    obtain rfl : dispOfKept kept = d := by cases kept <;> exact same which
    have := arrival_wrote run
    unfold Wrote at this ⊢
    rwa [lens] at this

end DispatchProof.Completion
