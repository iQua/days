import Proof.Pfc.Resume

/-! The host's set iterator and mutable generator table. -/
namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.mechanism_trace

abbrev Table := Slice FlowGeneratorState
abbrev Timers := alloc.vec.Vec Timer
abbrev Positions (S : Type) := core.ops.function.FnMut S Unit (Option Usize)

/-- The set iterator enumerates just this class's parked positions in
order. No assumption is made about the work done at these positions. -/
def Enumerates {S : Type} (read : Positions S) : S → List Pair → Prop
  | ctx, [] => ∃ last, read.call_mut ctx () = ok (none, last)
  | ctx, q :: qs => ∃ i rest, read.call_mut ctx () = ok (some i, rest) ∧ i.val = q.position ∧
      Enumerates read rest qs

/-- A view of the generators at the positions selected for restart. -/
structure PairTable {T : Type} (read : Priority T) (ctx : T) (now : Nat) (s : Table)
    (qs : List Pair) : Prop where
  order : qs.Pairwise fun x y => x.position < y.position
  atIndex : ∀ q ∈ qs, ∃ g r, s.val[q.position]? = some g ∧ PairView g r q now ∧
    ∃ p, read.call ctx g.flow = ok (.Ok p) ∧ p.val = q.parked.priority

variable {S T : Type} {next : Positions S} {read : Priority T} {ctx : T}
  {before : Table} {q : Pair} {qs : List Pair} {now : Nat}

theorem PairTable.tail (view : PairTable read ctx now before (q :: qs))
    (i : Usize) (eq : i.val = q.position) (t : FlowGeneratorState) :
    PairTable read ctx now (before.set i t) qs := by
  have ⟨sorted, order⟩ := List.pairwise_cons.mp view.order
  refine ⟨order, ?_⟩
  intro y hy
  rw [Slice.set_val_eq, eq, List.getElem?_set_ne (Nat.ne_of_lt (sorted y hy))]
  exact view.atIndex y (.tail _ hy)

theorem PairTable.later (view : PairTable read ctx now before qs) (stop : Nat) :
    ∀ r ∈ qs.map (fun q => q.parked.restart now stop), now < r.tick := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨_, _, _, pair, _⟩ := view.atIndex q hq
  exact restart_later q.parked now stop pair.parked.positive

/-- Record each physical slot write, with its own row suffix. The list
ends before the first unrepresentable restart, if there is one. -/
inductive Applied (parent : event.Event) : List FlowGeneratorState → List Effect →
    List MechanismTransitionRecord → List FlowGeneratorState → Prop where
  | nil (s) : Applied parent s [] [] s
  | cons {s e g t rows es rest final}
    (entry : s[e.pair.position]? = some g)
    (write : Installed parent g t e rows)
    (tail : Applied parent (s.set e.pair.position t) es rest final) :
    Applied parent s (e :: es) (rows ++ rest) final

theorem Applied.untouched {parent : event.Event} {s es rows final} (done : Applied parent s es rows final)
    (i : Nat) (other : ∀ e ∈ es, i ≠ e.pair.position) : final[i]? = s[i]? := by
  induction done with
  | nil => rfl
  | cons entry write tail ih =>
    rw [ih (fun e h => other e (.tail _ h)), List.getElem?_set_ne (other _ (.head _)).symm]

/-- A failed grid stops the walk before emitting any child. On success
the returned rows and armed timers follow the supplied pair order. -/
def Batch (parent : event.Event) (s : Table) (records : Records) (timers : Timers)
    (es : List Effect) (status : core.result.Result Unit scalar.ExecutionError)
    (final : Table) (out : Records) (ts : Timers) : Prop :=
  let done := es.takeWhile fun e => decide (e.restart.tick ≤ maxWord)
  ∃ written, Applied parent s.val done written final.val ∧
    ts.val.map timerRequest = timers.val.map timerRequest ++
      (done.map Effect.restart).filterMap scheduled ∧
    match (es.map Effect.restart).find? (fun r => decide (maxWord < r.tick)) with
    | none => status = .Ok () ∧ out.val = records.val ++ written
    | some bad => ∃ id : event.FlowId, id.val = bad.pair.flow ∧
        status = .Err (.GeneratorTimeOverflow id)

theorem Batch.prepend {parent : event.Event} {s final : Table} {records mid out : Records}
    {timers carried ts : Timers} {es : List Effect} {status} {e : Effect}
    {g t : FlowGeneratorState} {rows} (i : Usize) (ix : i.val = e.pair.position)
    (entry : s.val[e.pair.position]? = some g) (fits : e.restart.tick ≤ maxWord)
    (step : Installed parent g t e rows) (recorded : mid.val = records.val ++ rows)
    (token : carried.val.map timerRequest =
      timers.val.map timerRequest ++ (scheduled e.restart).toList)
    (rest : Batch parent (s.set i t) mid carried es status final out ts) :
    Batch parent s records timers (e :: es) status final out ts := by
  obtain ⟨written, applied, emitted, result⟩ := rest
  rw [Slice.set_val_eq, ix] at applied
  simp only [Batch, List.takeWhile_cons, fits, decide_true, ↓reduceIte, List.map_cons,
    List.find?_cons, Nat.not_lt_of_ge fits, decide_false]
  refine ⟨rows ++ written, .cons entry step applied, ?_, ?_⟩
  · rw [emitted, token, List.append_assoc]
    cases h : scheduled e.restart <;> simp [h]
  · rw [recorded, List.append_assoc] at result
    exact result

end PfcControl.Host
