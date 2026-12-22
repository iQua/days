import Proof.Dispatch.Export

/-! # D1e contracts: export sort, physical word bound, partitioned slot, timer buffer

Statements only. The proofs are in `Sorted.lean`, `Space.lean`,
`Local.lean` and `Adapter.lean`.

* `SortContract` is the library contract of `into_sorted_vec`
  (`executor/src/fel.rs`, both variants) before its duplicate check.
  `Sorted.export_of_sort` derives D1c's `Export` from it.
* `Resident` is `StorageOK.fits` restated on physical containers.
* `LocalAgrees` is the one-slot arena of `TransitionState::new_local`.
* `TimerBuffer` is the reviewed adapter `take_timers_into`
  (`timers.clear()` then `Vec::append` of the state's own buffer).
  `Shown` is what one handler call must establish before the timers
  leave: in particular it pushes exactly `req.toList`, zero or one
  timer identity, onto an empty buffer. `Adapter.implements_of_handles`
  derives D1c's `Implements` from it. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}

/-- Bins visited by the radix drain: exactly the set bits of the word. -/
def occupied (r : Radix H M) : List Nat :=
  (List.range 64).filter fun i => r.non_empty.bv.getLsbD i

/-- What the collect, the `extend` calls and the reused largest bucket
    hand to the sort, in projected form. Order is irrelevant. -/
def drained (c : Containers H M A) : Queue H M → List Event
  | .Small s => (c.store.hs s.heap).map (project c.marks) ++
      (c.store.ts s.timers).map (project c.marks)
  | .Radix r => (c.store.hs r.current).map (project c.marks) ++
      (occupied r).flatMap (buffer c.marks r) ++ (c.store.ts r.timers).map (project c.marks)

/-- The library contract of `into_sorted_vec` before its duplicate check:
    a permutation of the drained containers with nondecreasing keys. -/
structure SortContract (c : Containers H M A) (q : Queue H M) (out : List Raw) : Prop where
  perm : (out.map (project c.marks)).Perm (drained c q)
  sorted : out.Pairwise fun a b => key a.key ≤ key b.key

/-- The word bound on the physical records only. -/
def Resident (c : Containers H M A) (q : Queue H M) (children : Children) : Prop :=
  (drained c q).length + children.val.length ≤ Usize.max

/-- A one-slot arena holding the local node's state. -/
def LocalAgrees (arena : StateArena S) (s : MachineState S) (l : Descriptor) : Prop :=
  (arena (descriptor l).kind)[0]? = some (s.localState (descriptor l))

/-- The state's own buffer of superseded timers and the reviewed
    `take_timers_into`: it hands over the buffer and leaves it empty,
    changing nothing else the view decodes. Validity is emptiness of
    the buffer together with an invariant on the other fields. -/
structure TimerBuffer (d : Driver A X Y) (v : View S X) where
  held : X → List scalar.SupersededTimer
  rest : X → MachineState S → Prop
  valid : ∀ y s, v.valid y s ↔ held y = [] ∧ rest y s
  take : ∀ {y : X} {prev next : Timers} {z : X}, d.ops.take_timers_into y prev = ok (z, next) →
    next.val = held y ∧ held z = [] ∧ v.arena z = v.arena y ∧ v.cursor z = v.cursor y ∧
      (∀ s, rest z s ↔ rest y s) ∧ ∀ s, v.sees z s ↔ v.sees y s

variable {d : Driver A X Y} {v : View S X}

/-- One handler call, observed on the state before `take_timers_into`.
    The timer buffer gains exactly the requested identity, if any. -/
structure Shown (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (before : MachineState S)
    (x shown : X) (n : NodeDescriptor) (h : model.TransitionHandler) (a : Raw)
    (children : Children) (seq : U64) (rows : List Recorded)
    (req : Option scalar.SupersededTimer) (r : TransitionResult S n.kind) : Prop where
  op : body h n a (marks a) (before.localState n) seq rows req r
  start : seq.val = v.cursor x n.id
  batch : children.val = rows.map Recorded.event
  marked : ∀ row ∈ rows, marks row.event = row.marked
  pushed : buf.held shown = buf.held x ++ req.toList
  write : v.arena shown = DispatchProof.write (v.arena x) n r.nextState
  cursor : v.cursor shown = fun id =>
    if id = n.id then seq.val + rows.length else v.cursor x id
  rest : buf.rest shown (materializeScalarResult image n (project marks a) r before)
  /-- The call records what its event records in the model. -/
  books : recording (handler h) = true → v.sees x before →
    v.sees shown (materializeScalarResult image n (project marks a) r before)

/-- `Implements` with the timer adapter factored out: the obligation
    ends at the handler's return, before `take_timers_into`. -/
def Handles (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) : Prop :=
  ∀ {x shown before n h a old children slot},
    Synced image v x before → MachineWellFormed image before →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending →
    descriptor n ∈ image.nodes → (descriptor n).id = a.target.val →
    handler h = ((descriptor n).kind, kind a.kind) →
    scalar.state_slot none n = ok (.Ok slot) →
    (v.arena x (descriptor n).kind)[slot.val]? = some (before.localState (descriptor n)) →
    d.ops.dispatch_into x n h a old = ok (.Ok (), shown, children) →
    ∃ seq rows req r, Shown buf image body marks before x shown (descriptor n) h a
      children seq rows req r

end DispatchProof
