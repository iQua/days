import Proof.Dispatch.Production
import Proof.Dispatch.Adapter
import Proof.Dispatch.Fresh

/-! # Facts of one run

An arm reads facts that its state alone does not determine, such as the CE bit
that an event carried when it was emitted. `Drive.recover` turns a successful
run into a log of its calls, without any premise on the handlers. `tag` reads a
value for each event from that log: from the state after the first call that
emits the event. The log holds Rust values only, so `tag` needs no arm.

`first` reads the value that the run stores first for a packet id, such as its
descriptor. It is the only value the run ever stores for that id, because a new
id is never one that was used before.

`Stage` says that a state occurs in the run, between two calls. Its results are
what an arm needs:

* `Stage.tagged`: the events that a call emits have the tags read after that
  call. It uses only facts of earlier calls, so an arm may use it before its own
  result is known.
* `Stage.known`: a stored packet has the value that the run stored first.
* `Stage.next`: the state after the call occurs in the run too. Here an arm owes
  `Stores`: it changes no stored value and makes new ids with its counter. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y T : Type} {S : StateFamily}

/-! ## Values read from the log -/

open Classical in
/-- `read y e` after the first call that emits `e`, and in the initial state `x`
    for an initial event. -/
noncomputable def tag (read : X → Raw → T) (x : X) (events : List Raw) (log : List (Visit H M X)) (e : Raw) : T :=
  if e ∈ events then read x e else
    ((log.find? fun v => decide (e ∈ v.children.val)).map fun v => read v.shown e).getD (read x e)

theorem tag_initial {read : X → Raw → T} {x : X} {events : List Raw} {log : List (Visit H M X)} {e : Raw}
    (initial : e ∈ events) : tag read x events log e = read x e := by
  simp [tag, initial]

theorem tag_first {read : X → Raw → T} {x : X} {events : List Raw} {done rest : List (Visit H M X)}
    {v : Visit H M X} {e : Raw} (new : e ∉ events) (first : ∀ u ∈ done, e ∉ u.children.val)
    (here : e ∈ v.children.val) : tag read x events (done ++ v :: rest) e = read v.shown e := by
  classical
  have none : done.find? (fun v => decide (e ∈ v.children.val)) = none :=
    List.find?_eq_none.mpr fun u mem => by simpa using first u mem
  simp [tag, new, List.find?_append, none, here]

/-- The first value that the run stores for the id `p`, from the initial state `x` on. -/
def first (read : X → Nat → Option T) (x : X) (log : List (Visit H M X)) (p : Nat) : Option T :=
  (x :: log.map Visit.shown).findSome? (read · p)

theorem first_new {read : X → Nat → Option T} {x : X} {done rest : List (Visit H M X)} {v : Visit H M X}
    {p : Nat} (new : ∀ z ∈ x :: done.map Visit.shown, read z p = none) {t : T} (here : read v.shown p = some t) :
    first read x (done ++ v :: rest) p = some t := by
  have split : x :: (done ++ v :: rest).map Visit.shown =
      (x :: done.map Visit.shown) ++ v.shown :: rest.map Visit.shown := by simp
  rw [first, split, List.findSome?_append, List.findSome?_eq_none_iff.mpr new]
  simp [here]

/-- **What each arm owes about the packet store**: a stored value was there before
    the call, or its id is new. An LP makes new ids with its `counter`. -/
structure Stores (image : SimulationImage S) (counter : Counter S) (read : X → Nat → Option T)
    (x y : X) (s : MachineState S) (n : NodeDescriptor) (after : RoleState S n.kind) : Prop where
  grows : counter (s.localState n) ≤ counter after
  kept : ∀ p t, read y p = some t → read x p = some t ∨
    p % image.nodes.length = n.id ∧ counter (s.localState n) ≤ p / image.nodes.length ∧
      p / image.nodes.length < counter after

/-! ## The events and the nodes -/

theorem kind_injective {a b : event.EventKind} (same : kind a = kind b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases same

theorem project_injective {m : Mark} {a b : Raw} (same : project m a = project m b) : a = b := by
  obtain ⟨⟨t, p, o, s⟩, g, k, i⟩ := a
  obtain ⟨⟨t', p', o', s'⟩, g', k', i'⟩ := b
  simp only [project, wire, key, DaysExecutor.Event.mk.injEq, DaysExecutor.EventKey.mk.injEq] at same
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, _⟩ := same
  cases UScalar.eq_of_val_eq h1
  cases UScalar.eq_of_val_eq h2
  cases UScalar.eq_of_val_eq h3
  cases UScalar.eq_of_val_eq h4
  cases UScalar.eq_of_val_eq h5
  cases UScalar.eq_of_val_eq h7
  cases kind_injective h6
  rfl

theorem descriptor_injective {m n : Descriptor} (same : descriptor m = descriptor n) : m = n := by
  obtain ⟨i, k, s⟩ := m
  obtain ⟨i', k', s'⟩ := n
  simp only [descriptor, NodeDescriptor.mk.injEq] at same
  obtain ⟨h1, h2, h3⟩ := same
  cases UScalar.eq_of_val_eq h1
  cases UScalar.eq_of_val_eq h3
  cases k <;> cases k' <;> first | rfl | cases h2

theorem handler_injective {h g : model.TransitionHandler} (same : handler h = handler g) : h = g := by
  cases h <;> cases g <;> first | rfl | cases same

/-- The queue holds one least eligible event. -/
theorem least_unique {eligible : Event → Prop} {pending : List Event} {a b : Event}
    (canonical : CanonicalPending pending) (left : IsLeastEligible eligible a pending)
    (right : IsLeastEligible eligible b pending) : a = b := by
  exact List.inj_on_of_nodup_map (keys_nodup canonical) left.1 right.1
    (EventKey.le_antisymm (left.2.2 b right.1 right.2.1) (right.2.2 a left.1 left.2.1))

/-! ## The driver's own operations -/

/-- **What the shipped driver does around a call.** `dispatch_into` clears the
    children buffer first, so its result does not depend on the old contents.
    `take_timers_into` hands over the timer buffer and leaves it empty. -/
structure Reuses (d : Driver A X Y) (held : X → List scalar.SupersededTimer) (clear : X → X) : Prop where
  dispatch : ∀ {x n h a old old' y y' out out'}, d.ops.dispatch_into x n h a old = ok (.Ok (), y, out) →
    d.ops.dispatch_into x n h a old' = ok (.Ok (), y', out') → y = y' ∧ out = out'
  take : ∀ {y prev z next}, d.ops.take_timers_into y prev = ok (z, next) → z = clear y ∧ next.val = held y
  idle : ∀ {x}, held x = [] → clear x = x
  cleared : ∀ y, held (clear y) = []

/-! ## One state of the run -/

/-- **The state occurs in the run.** The rest of the log starts here, the queue
    there represents the pending events, and each event that was emitted before
    has an allocated key. The ids of all packets stored so far are below the
    counters, and each packet stored now has the value stored first. -/
structure Stage (c : Containers H M A) (d : Driver A X Y) (image : SimulationImage S) (clear : X → X)
    (counter : Counter S) (read : X → Nat → Option T) (x₀ : X)
    (events : List Raw) (log : List (Visit H M X)) (x : X) (s : MachineState S) : Prop where
  here : ∃ done rest q y old ts last final, log = done ++ rest ∧
    Calls c d q (clear x) y old ts rest last final ∧ Represents c image q s ∧
    (∀ visit ∈ rest, StorageOK c visit) ∧
    (∀ visit ∈ done, ∀ e ∈ visit.children.val, key e.key ∈ s.allocatedKeys) ∧
    ∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, read z p ≠ none → Below image counter s p
  stored : ∀ p, read x p ≠ none → Below image counter s p
  known : ∀ p t, read x p = some t → first read x₀ log p = some t
  initial : ∀ e ∈ events, key e.key ∈ s.allocatedKeys

variable {c : Containers H M A} {d : Driver A X Y} {image : SimulationImage S} {clear : X → X}
  {counter : Counter S} {read : X → Nat → Option T} {x₀ : X}
  {held : X → List scalar.SupersededTimer} {events : List Raw} {log : List (Visit H M X)}
  {x y : X} {s : MachineState S} {n : Descriptor} {h : model.TransitionHandler} {a : Raw} {old out : Children}

/-- The hypotheses that every arm has about its own call. -/
structure Call (d : Driver A X Y) (image : SimulationImage S) (marks : Mark)
    (held : X → List scalar.SupersededTimer) (x y : X) (s : MachineState S) (n : Descriptor)
    (h : model.TransitionHandler) (a : Raw) (old out : Children) : Prop where
  wf : MachineWellFormed image s
  empty : held x = []
  least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) s.pending
  node : descriptor n ∈ image.nodes
  owner : (descriptor n).id = a.target.val
  role : handler h = ((descriptor n).kind, kind a.kind)
  ran : d.ops.dispatch_into x n h a old = ok (.Ok (), y, out)

/-- **The call is the next call of the log.** -/
theorem Stage.found (stage : Stage c d image clear counter read x₀ events log x s) (reuse : Reuses d held clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks held x y s n h a old out) :
    ∃ done rest q popped mid after' y' last final,
      log = done ++ (⟨q, mid, y, a, out⟩ : Visit H M X) :: rest ∧
      Check c q image.stopTimeNs d.cut true ∧ Pop c q a popped ∧
      (∃ requests, requests.val = held y ∧ Retirements c popped requests.val mid ∧
        Calls c d after' (clear y) y' out requests rest last final) ∧
      Drain c mid out.val after' ∧ Represents c image q s ∧
      StorageOK c (⟨q, mid, y, a, out⟩ : Visit H M X) ∧ (∀ visit ∈ rest, StorageOK c visit) ∧
      (∀ visit ∈ done, ∀ e ∈ visit.children.val, key e.key ∈ s.allocatedKeys) ∧
      ∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, read z p ≠ none → Below image counter s p := by
  obtain ⟨done, rest, q, y0, old0, ts, last, final, split, calls, start, memory, before⟩ := stage.here
  rw [reuse.idle call.empty] at calls
  cases calls with
  | done guard =>
    rw [stop] at guard
    exact absurd call.least.2.1 (stopped c start.model start.size guard _ call.least.1)
  | @step _ _ _ _ _ a' popped n' h' shown children y' next requests mid out' rest' _ _
      guard pop select invoke observe take retire insert tail =>
    rw [stop] at guard
    have storage := memory _ List.mem_cons_self
    obtain ⟨_, live, _⟩ := selected c storage.pull start.model start.size guard pop
    obtain rfl := project_injective (least_unique start.machine.1 call.least live)
    obtain ⟨member, owner, _, branch⟩ := dispatch_target select
    have same : descriptor n = descriptor n' :=
      List.inj_on_of_nodup_map ids call.node (nodes ▸ List.mem_map.mpr ⟨n', member, rfl⟩)
        (call.owner.trans owner.symm)
    obtain rfl := descriptor_injective same
    obtain rfl := handler_injective (call.role.trans branch.symm)
    obtain ⟨rfl, rfl⟩ := reuse.dispatch call.ran invoke
    obtain ⟨rfl, taken⟩ := reuse.take take
    exact ⟨done, rest', q, popped, mid, out', y', last, final, split, guard, pop, ⟨requests, taken, retire, tail⟩,
      insert, start, storage, fun v mem => memory v (List.mem_cons_of_mem _ mem), before⟩

/-- **The events that a call emits have the tags read after that call**, once
    their keys come from the LP's cursor. -/
theorem Stage.tagged (stage : Stage c d image clear counter read x₀ events log x s) (reuse : Reuses d held clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks held x y s n h a old out)
    (keys : ∀ e ∈ out.val, e.key.origin_node.val = (descriptor n).id ∧
      s.nextOriginSeq (descriptor n).id ≤ e.key.origin_seq.val) {B : Type} (value : X → Raw → B) :
    ∀ e ∈ out.val, tag value x₀ events log e = value y e := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, before, _⟩ :=
    stage.found reuse nodes stop ids call
  intro e mem
  have fresh : key e.key ∉ s.allocatedKeys := by
    intro old
    obtain ⟨owner, later⟩ := keys e mem
    have bound := (call.wf.2.2.1 _ old).1
    change e.key.origin_seq.val < s.nextOriginSeq e.key.origin_node.val at bound
    rw [owner] at bound
    omega
  exact tag_first (v := ⟨q, mid, y, a, out⟩) (fun old => fresh (stage.initial e old))
    (fun u inside old => fresh (before u inside e old)) mem

/-- **The state after the call occurs in the run.** The premises are the fields
    of `Shown` without `rest`. -/
theorem Stage.next {body : Body S} (stage : Stage c d image clear counter read x₀ events log x s)
    (reuse : Reuses d held clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (protocol : Protocol image body)
    (call : Call d image c.marks held x y s n h a old out) {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult S (descriptor n).kind}
    (op : body h (descriptor n) a (c.marks a) (s.localState (descriptor n)) seq rows req r)
    (start : seq.val = s.nextOriginSeq (descriptor n).id) (batch : out.val = rows.map Recorded.event)
    (marked : ∀ row ∈ rows, c.marks row.event = row.marked) (pushed : held y = req.toList)
    (stores : Stores image counter read x y s (descriptor n) r.nextState) :
    Stage c d image clear counter read x₀ events log y
      (materializeScalarResult image (descriptor n) (project c.marks a) r s) := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, split, guard, pop,
    ⟨requests, taken, retire, tail⟩, insert, rep, storage, memory, before, past⟩ :=
    stage.found reuse nodes stop protocol.laws.ids call
  obtain ⟨blank, stopSeq, output, ret⟩ := protocol.emit op
  let b : Reply :=
    { handler := h, start := seq, initial := blank, records := rows, last := stopSeq,
      output := output, request := req }
  let f : Frame S :=
    { node := descriptor n, parent := project c.marks a,
      input := s.localState (descriptor n), result := r }
  have called : Called image body c.marks s a b f := ⟨call.node, rfl, rfl, start, ret, marked⟩
  have effects : Effects image s f := protocol.effects called.transition s call.wf call.least.1 rfl
  obtain ⟨_, _, written⟩ := batch_result ret.batch
  have written : output.val = out.val := by
    change output.val = blank.val ++ rows.map Recorded.event at written
    have empty : blank.val = [] := ret.empty
    rw [written, empty, List.nil_append, batch]
  have removed : Retire c popped b.request mid := retire.one (taken.trans pushed)
  have tick : Dispatch c image body d.cut q s a popped b f :=
    ⟨guard, storage.pull, pop, called, effects,
      publication_space rep guard storage.pull pop called effects removed (by
        change ∀ layout, c.store.view c.marks mid layout → _ + output.val.length ≤ _
        rw [written]; exact storage.fits)⟩
  have insert : Drain c mid b.output.val after' := by change Drain c mid output.val after'; rw [written]; exact insert
  have model := (iteration protocol.laws rep tick removed insert).2
  rw [committed called] at model
  have keeps : ∀ k ∈ s.allocatedKeys,
      k ∈ (materializeScalarResult image (descriptor n) (project c.marks a) r s).allocatedKeys :=
    fun k mem => List.mem_append_left _ mem
  let s' := materializeScalarResult image (descriptor n) (project c.marks a) r s
  have here : s'.localState (descriptor n) = r.nextState := by simp [s', materializeScalarResult]
  have away : ∀ m, m ≠ descriptor n → s'.localState m = s.localState m :=
    fun m ne => by simp [s', materializeScalarResult, ne]
  have issued : ∀ p, Below image counter s p → Below image counter s' p := by
    intro p below m declared owner
    by_cases eq : m = descriptor n
    · subst eq; rw [here]; exact (below _ declared owner).trans_le stores.grows
    · rw [away m eq]; exact below m declared owner
  have stored : ∀ p, read y p ≠ none → Below image counter s' p := by
    intro p used
    obtain ⟨t, held⟩ := Option.ne_none_iff_exists'.mp used
    rcases stores.kept p t held with was | ⟨owner, _, new⟩
    · exact issued p (stage.stored p (by simp [was]))
    · intro m declared owner'
      obtain rfl : m = descriptor n :=
        List.inj_on_of_nodup_map protocol.laws.ids declared call.node (owner'.trans owner)
      rw [here]; exact new
  refine ⟨⟨done ++ [⟨q, mid, y, a, out⟩], rest, after', y', out, requests, last, final, by simp [split], tail,
    model, memory, ?_, ?_⟩, stored, ?_, fun e mem => keeps _ (stage.initial e mem)⟩
  · intro visit mem e inside
    rcases List.mem_append.mp mem with old | new
    · exact keeps _ (before visit old e inside)
    · obtain rfl := List.mem_singleton.mp new
      refine List.mem_append_right _ (List.mem_map.mpr ⟨project c.marks e, ?_, rfl⟩)
      have children : output.val.map (project c.marks) = r.children := called.output.1
      rw [← children, written]
      exact List.mem_map.mpr ⟨e, inside, rfl⟩
  · intro z inside p used
    simp only [List.map_append, List.map_cons, List.map_nil, ← List.cons_append, List.mem_append,
      List.mem_singleton] at inside
    rcases inside with old | rfl
    · exact issued p (past z old p used)
    · exact stored p used
  · intro p t held
    rcases stores.kept p t held with was | ⟨owner, new, _⟩
    · exact stage.known p t was
    · rw [split]
      refine first_new (v := ⟨q, mid, y, a, out⟩) (fun z inside => ?_) held
      by_contra used
      exact absurd (past z inside p used _ call.node owner.symm) (Nat.not_lt.mpr new)

/-- The view of the state before the call does not depend on the timer buffer. -/
theorem Stage.clear_iff (reuse : Reuses d held clear) (same : ∀ p, read (clear x) p = read x p) :
    Stage c d image clear counter read x₀ events log (clear x) s ↔
      Stage c d image clear counter read x₀ events log x s := by
  have twice : clear (clear x) = clear x := reuse.idle (reuse.cleared x)
  constructor <;> rintro ⟨here, stored, known, initial⟩
  · exact ⟨twice ▸ here, fun p => same p ▸ stored p, fun p t => same p ▸ known p t, initial⟩
  · exact ⟨twice.symm ▸ here, fun p => (same p).symm ▸ stored p,
      fun p t => (same p).symm ▸ known p t, initial⟩

/-- **The initial state occurs in the run.** -/
theorem Stage.start (reuse : Reuses d held clear) {q last : Queue H M} {y₀ : Y} {final : X}
    {old₀ : Children} {ts : Timers} (empty : held x = [])
    (calls : Calls c d q x y₀ old₀ ts log last final) (memory : ∀ visit ∈ log, StorageOK c visit)
    (init : InitialMachine image s) (rep : Represents c image q s)
    (same : events.map (project c.marks) = image.initialEvents)
    (below : ∀ p, read x p ≠ none → Below image counter s p) :
    Stage c d image clear counter read x events log x s := by
  refine ⟨⟨[], log, q, y₀, old₀, ts, last, final, rfl, ?_, rep, memory, by simp, by simpa using below⟩, below,
    fun p t held => by simp [first, held], ?_⟩
  · rwa [reuse.idle empty]
  · intro e mem
    rw [init.2.2.2.2.2.2.1, ← same, List.map_map]
    exact List.mem_map.mpr ⟨e, mem, rfl⟩

/-! ## What an arm takes from the run -/

/-- **The premise of each arm about the run.** `reached` says that a state
    occurs in the run, `bit y e` is the CE bit that `y` stores for the packet of
    `e`, and `read y p` is what `y` stores for the id `p`. No state alone
    determines these facts. `Stage.inRun` proves them for
    every successful run of the shipped driver. -/
structure InRun (d : Driver A X Y) (image : SimulationImage S) (marks : Mark)
    (held : X → List scalar.SupersededTimer) (bit : X → Raw → Bool) (arm : model.TransitionHandler)
    (body : Body S) (counter : Counter S) (read : X → Nat → Option T) (identity : Nat → Option T)
    (reached : X → MachineState S → Prop) : Prop where
  /-- A stored packet has the identity that the run fixed for its id. -/
  known : ∀ {x s}, reached x s → ∀ p t, read x p = some t → identity p = some t
  /-- An emitted event is marked as the state after the call stores its packet. -/
  marked : ∀ {x y s n a old out}, reached x s → Call d image marks held x y s n arm a old out →
    (∀ e ∈ out.val, e.key.origin_node.val = (descriptor n).id ∧
      s.nextOriginSeq (descriptor n).id ≤ e.key.origin_seq.val) → ∀ e ∈ out.val, marks e = bit y e
  /-- The premises after the call are the fields of `Shown` without `rest`. -/
  next : ∀ {x y s n a old out seq rows req r}, reached x s → Call d image marks held x y s n arm a old out →
    body arm (descriptor n) a (marks a) (s.localState (descriptor n)) seq rows req r →
    seq.val = s.nextOriginSeq (descriptor n).id → out.val = rows.map Recorded.event →
    (∀ row ∈ rows, marks row.event = row.marked) → held y = req.toList →
    Stores image counter read x y s (descriptor n) r.nextState →
    reached y (materializeScalarResult image (descriptor n) (project marks a) r s)

/-- **Every arm's premise holds in a real run**, if the marks and the packet
    identities are read from its log. -/
theorem Stage.inRun {body : Body S} {bit : X → Raw → Bool} (reuse : Reuses d held clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (protocol : Protocol image body) (marks : c.marks = tag bit x₀ events log) (arm : model.TransitionHandler) :
    InRun d image c.marks held bit arm body counter read (first read x₀ log)
      (Stage c d image clear counter read x₀ events log) where
  known stage := stage.known
  marked stage call keys e mem := by
    rw [congrFun marks e]
    exact stage.tagged reuse nodes stop protocol.laws.ids call keys bit e mem
  next stage call op start batch marked pushed stores :=
    stage.next reuse nodes stop protocol call op start batch marked pushed stores

/-! ## The log does not depend on the marks -/

/-- The same containers with other marks. -/
def Containers.remark (c : Containers H M A) (marks : Mark)
    (empty : Allocates c.store marks c.alloc c.env) : Containers H M A :=
  { c with marks := marks, empty := empty }

/-- The marks are bookkeeping of the proof: the shipped queue does not hold them.
    So the log of a run comes first, and the marks are defined from it. -/
theorem Calls.remark {c : Containers H M A} {marks : Mark} {empty : Allocates c.store marks c.alloc c.env}
    {q last : Queue H M} {x final : X} {y : Y} {old : Children} {ts : Timers}
    (calls : Calls c d q x y old ts log last final) :
    Calls (c.remark marks empty) d q x y old ts log last final := by
  have retired : ∀ {q ts out}, Retirements c q ts out → Retirements (c.remark marks empty) q ts out := by
    intro q ts out run
    induction run with
    | nil => exact .nil _
    | cons remove _ ih => exact .cons remove ih
  have drained : ∀ {q xs out}, Drain c q xs out → Drain (c.remark marks empty) q xs out := by
    intro q xs out run
    induction run with
    | nil => exact .nil _
    | cons add _ ih => exact .cons add ih
  induction calls with
  | done guard => exact .done guard
  | step guard pop target dispatch observe take retire insert _ ih =>
    exact .step guard pop target dispatch observe take (retired retire) (drained insert) ih

end DispatchProof
