import Proof.Dispatch.Production
import Proof.Dispatch.Adapter
import Proof.Dispatch.Once
import Proof.Dispatch.Model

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

variable {H M A X Y T V : Type} {S : StateFamily}

/-! ## Values read from the log -/

open Classical in
/-- `value` after the first call that emits an event with `P`, and in the initial
    state `x` if an initial event has `P`. -/
noncomputable def pick (P : Raw → Prop) (value : X → T) (x : X) (events : List Raw)
    (log : List (Visit H M X)) : T :=
  if ∃ e ∈ events, P e then value x else
    ((log.find? fun v => decide (∃ e ∈ v.children.val, P e)).map fun v => value v.shown).getD (value x)

theorem pick_first {P : Raw → Prop} {value : X → T} {x : X} {events : List Raw} {done rest : List (Visit H M X)}
    {v : Visit H M X} (new : ∀ e ∈ events, ¬P e) (first : ∀ u ∈ done, ∀ e ∈ u.children.val, ¬P e)
    {e : Raw} (here : e ∈ v.children.val) (holds : P e) :
    pick P value x events (done ++ v :: rest) = value v.shown := by
  classical
  have none : done.find? (fun v => decide (∃ e ∈ v.children.val, P e)) = none :=
    List.find?_eq_none.mpr fun u mem => by simpa using first u mem
  have no : ¬∃ e ∈ events, P e := fun ⟨e, mem, holds⟩ => new e mem holds
  have yes : ∃ e ∈ v.children.val, P e := ⟨e, here, holds⟩
  simp [pick, no, List.find?_append, none, yes]

theorem pick_const {P : Raw → Prop} {value : X → T} {x : X} {events : List Raw} {log : List (Visit H M X)} {t : T}
    (same : ∀ y, value y = t) : pick P value x events log = t := by
  unfold pick
  split
  · exact same x
  · cases log.find? _ <;> simp [same]

/-- `read y e` after the first call that emits `e`. -/
noncomputable def tag (read : X → Raw → T) (x : X) (events : List Raw) (log : List (Visit H M X)) (e : Raw) : T :=
  pick (· = e) (read · e) x events log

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

/-! ## What is read from the states of a run -/

/-- **What the run facts read from a Rust state**: the timer buffer, the CE bit
    and the identity of a stored packet, the record that an LP holds for a
    packet, and the counters of packet ids. -/
structure Reads (S : StateFamily) (X T V : Type) where
  timers : X → List scalar.SupersededTimer
  mark : X → Nat → Bool
  identity : X → Nat → Option T
  record : X → NodeDescriptor → Nat → V
  counter : ∀ {k : NodeKind}, RoleState S k → Nat

/-- The CE bit of an event: the bit that `y` stores for its packet, if the event
    carries one. -/
def Reads.bit (reads : Reads S X T V) (y : X) (e : Raw) : Bool :=
  match e.kind with
  | .TxComplete | .RemoteArrival | .PacketArrival => reads.mark y e.payload.val
  | _ => false

/-- **The values that a run fixes**: the mark of each event, the CE bit of a
    packet in service at an LP, the identity of a packet, and the record with
    which a packet arrives at an LP. -/
structure Fixed (T V : Type) where
  marks : Mark
  sent : Model.SentBits
  identity : Nat → Option T
  carried : Nat → Nat → V

def Leaving (m : NodeDescriptor) (p : Nat) (e : Raw) : Prop :=
  e.kind = .TxComplete ∧ e.target.val = m.id ∧ e.payload.val = p

def Coming (m : NodeDescriptor) (p : Nat) (e : Raw) : Prop :=
  (e.kind = .RemoteArrival ∨ e.kind = .PacketArrival) ∧ e.target.val = m.id ∧ e.payload.val = p

/-- **The values of one run**, read from its log. -/
noncomputable def valuesOf (reads : Reads S X T V) (image : SimulationImage S) (x : X) (events : List Raw)
    (log : List (Visit H M X)) : Fixed T V where
  marks := tag reads.bit x events log
  sent k i p :=
    let m := (image.nodes.find? fun m => m.kind = k ∧ m.stateSlot = i).getD ⟨0, k, i⟩
    pick (Leaving m p) (reads.mark · p) x events log
  identity := first reads.identity x log
  carried p id :=
    let m := (image.nodes.find? fun m => m.id = id).getD ⟨id, .host, 0⟩
    pick (Coming m p) (reads.record · m p) x events log

/-! ## One state of the run -/

/-- **The state occurs in the run.** The rest of the log starts here, the queue
    there represents the pending events, and each event that was emitted before
    has an allocated key. The ids of all packets stored so far are below the
    counters, and each packet stored now has the value stored first. Every event
    so far is `Gone`. -/
structure Stage (c : Containers H M A) (d : Driver A X Y) (image : SimulationImage S) (clear : X → X)
    (reads : Reads S X T V) (course : Course) (x₀ : X)
    (events : List Raw) (log : List (Visit H M X)) (x : X) (s : MachineState S) : Prop where
  here : ∃ done rest q y old ts last final, log = done ++ rest ∧
    Calls c d q (clear x) y old ts rest last final ∧ Represents c image q s ∧
    (∀ visit ∈ rest, StorageOK c visit) ∧
    (∀ visit ∈ done, ∀ e ∈ visit.children.val, key e.key ∈ s.allocatedKeys) ∧
    (∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, reads.identity z p ≠ none → Below image reads.counter s p) ∧
    ∀ e, (e ∈ events ∨ ∃ visit ∈ done, e ∈ visit.children.val) →
      Gone image reads.counter course s (wire e false)
  stored : ∀ p, reads.identity x p ≠ none → Below image reads.counter s p
  known : ∀ p t, reads.identity x p = some t → first reads.identity x₀ log p = some t
  initial : ∀ e ∈ events, key e.key ∈ s.allocatedKeys

variable {c : Containers H M A} {d : Driver A X Y} {image : SimulationImage S} {clear : X → X}
  {reads : Reads S X T V} {course : Course} {x₀ : X}
  {events : List Raw} {log : List (Visit H M X)}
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
theorem Stage.found (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks reads.timers x y s n h a old out) :
    ∃ done rest q popped mid after' y' last final,
      log = done ++ (⟨q, mid, y, a, out⟩ : Visit H M X) :: rest ∧
      Check c q image.stopTimeNs d.cut true ∧ Pop c q a popped ∧
      (∃ requests, requests.val = reads.timers y ∧ Retirements c popped requests.val mid ∧
        Calls c d after' (clear y) y' out requests rest last final) ∧
      Drain c mid out.val after' ∧ Represents c image q s ∧
      StorageOK c (⟨q, mid, y, a, out⟩ : Visit H M X) ∧ (∀ visit ∈ rest, StorageOK c visit) ∧
      (∀ visit ∈ done, ∀ e ∈ visit.children.val, key e.key ∈ s.allocatedKeys) ∧
      (∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, reads.identity z p ≠ none → Below image reads.counter s p) ∧
      ∀ e, (e ∈ events ∨ ∃ visit ∈ done, e ∈ visit.children.val) →
        Gone image reads.counter course s (wire e false) := by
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
theorem Stage.tagged (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks reads.timers x y s n h a old out)
    (keys : ∀ e ∈ out.val, e.key.origin_node.val = (descriptor n).id ∧
      s.nextOriginSeq (descriptor n).id ≤ e.key.origin_seq.val) {B : Type} (value : X → Raw → B) :
    ∀ e ∈ out.val, tag value x₀ events log e = value y e := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, before, _, _⟩ :=
    stage.found reuse nodes stop ids call
  intro e mem
  have fresh : key e.key ∉ s.allocatedKeys := by
    intro old
    obtain ⟨owner, later⟩ := keys e mem
    have bound := (call.wf.2.2.1 _ old).1
    change e.key.origin_seq.val < s.nextOriginSeq e.key.origin_node.val at bound
    rw [owner] at bound
    omega
  exact pick_first (P := (· = e)) (value := (value · e)) (v := ⟨q, mid, y, a, out⟩)
    (fun e' old eq => fresh (eq ▸ stage.initial e' old))
    (fun u inside e' old eq => fresh (eq ▸ before u inside e' old)) mem rfl

/-- **The CE bit of a started service**: the bit in the table after the call. -/
theorem Stage.sent (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image) (owned : ExactStateOwnership image)
    (call : Call d image c.marks reads.timers x y s n h a old out) {e : Raw} (mem : e ∈ out.val)
    (kind : e.kind = .TxComplete) (home : e.target.val = (descriptor n).id)
    (waits : e.payload.val ∈ (s.localState (descriptor n)).serviceQueue) :
    (valuesOf reads image x₀ events log).sent (descriptor n).kind (descriptor n).stateSlot e.payload.val =
      reads.mark y e.payload.val := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, _, gone⟩ :=
    stage.found reuse nodes stop ids call
  have self : image.nodes.find? (fun m => m.kind = (descriptor n).kind ∧ m.stateSlot = (descriptor n).stateSlot) =
      some (descriptor n) := by
    have found : ∃ m, image.nodes.find?
        (fun m => m.kind = (descriptor n).kind ∧ m.stateSlot = (descriptor n).stateSlot) = some m :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨descriptor n, call.node, by simp⟩)
    obtain ⟨m, hit⟩ := found
    have same : m.kind = (descriptor n).kind ∧ m.stateSlot = (descriptor n).stateSlot := by
      simpa using List.find?_some hit
    rw [hit, private_slot owned (List.mem_of_find?_eq_some hit) call.node same.1 same.2]
  have never : ∀ e', (e' ∈ events ∨ ∃ visit ∈ done, e' ∈ visit.children.val) →
      ¬Leaving (descriptor n) e.payload.val e' := fun e' was ⟨kind', home', same⟩ =>
    (gone e' was).not_served (congrArg EventProof.kind kind') call.node home'
      (show e'.payload.val ∈ _ from same ▸ waits)
  simp only [valuesOf, self, Option.getD_some]
  exact pick_first (P := Leaving (descriptor n) e.payload.val) (value := (reads.mark · e.payload.val))
    (v := ⟨q, mid, y, a, out⟩) (fun e' old => never e' (.inl old))
    (fun u inside e' old => never e' (.inr ⟨u, inside, old⟩)) mem ⟨kind, home, rfl⟩

/-- **The record of a packet that a call sends**: the one at its target after the
    call. -/
theorem Stage.hands (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (call : Call d image c.marks reads.timers x y s n h a old out) {e : Raw} (mem : e ∈ out.val)
    (kind : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival)
    (leaves : e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∧
      Next course e.payload.val (descriptor n).id e.target.val ∨ ¬Below image reads.counter s e.payload.val)
    {m : NodeDescriptor} (member : m ∈ image.nodes) (home : m.id = e.target.val) :
    (valuesOf reads image x₀ events log).carried e.payload.val m.id = reads.record y m e.payload.val := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, _, gone⟩ :=
    stage.found reuse nodes stop ids call
  have self : image.nodes.find? (fun k => k.id = m.id) = some m := by
    obtain ⟨k, hit⟩ : ∃ k, image.nodes.find? (fun k => k.id = m.id) = some k :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨m, member, by simp⟩)
    rw [hit, List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) member (by simpa using List.find?_some hit)]
  have never : ∀ e', (e' ∈ events ∨ ∃ visit ∈ done, e' ∈ visit.children.val) →
      ¬Coming m e.payload.val e' := by
    rintro e' was ⟨kind', home', same⟩
    have came : Arrives (wire e' false) := kind'.imp (congrArg EventProof.kind) (congrArg EventProof.kind)
    refine (gone e' was).not_sent came distinct call.node ?_
    change e'.payload.val ∈ _ ∧ Next course e'.payload.val _ e'.target.val ∨
      ¬Below image reads.counter s e'.payload.val
    rw [same, home', home]; exact leaves
  simp only [valuesOf, self, Option.getD_some]
  exact pick_first (P := Coming m e.payload.val) (value := (reads.record · m e.payload.val))
    (v := ⟨q, mid, y, a, out⟩) (fun e' old => never e' (.inl old))
    (fun u inside e' old => never e' (.inr ⟨u, inside, old⟩)) mem ⟨kind, home.symm, rfl⟩

/-- **The state after the call occurs in the run.** The premises are the fields
    of `Shown` without `rest`. -/
theorem Stage.next {body : Body S} (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (protocol : Protocol image body)
    (call : Call d image c.marks reads.timers x y s n h a old out) {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult S (descriptor n).kind}
    (op : body h (descriptor n) a (c.marks a) (s.localState (descriptor n)) seq rows req r)
    (start : seq.val = s.nextOriginSeq (descriptor n).id) (batch : out.val = rows.map Recorded.event)
    (marked : ∀ row ∈ rows, c.marks row.event = row.marked) (pushed : reads.timers y = req.toList)
    (stores : Stores image reads.counter reads.identity x y s (descriptor n) r.nextState)
    (distinct : ∀ p, (course p).Nodup)
    (moves : Moves image reads.counter course s (descriptor n) (project c.marks a) r) :
    Stage c d image clear reads course x₀ events log y
      (materializeScalarResult image (descriptor n) (project c.marks a) r s) := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, split, guard, pop,
    ⟨requests, taken, retire, tail⟩, insert, rep, storage, memory, before, past, gone⟩ :=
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
  have issued : ∀ p, Below image reads.counter s p → Below image reads.counter s' p := by
    intro p below m declared owner
    by_cases eq : m = descriptor n
    · subst eq; rw [here]; exact (below _ declared owner).trans_le stores.grows
    · rw [away m eq]; exact below m declared owner
  have stored : ∀ p, reads.identity y p ≠ none → Below image reads.counter s' p := by
    intro p used
    obtain ⟨t, held⟩ := Option.ne_none_iff_exists'.mp used
    rcases stores.kept p t held with was | ⟨owner, _, new⟩
    · exact issued p (stage.stored p (by simp [was]))
    · intro m declared owner'
      obtain rfl : m = descriptor n :=
        List.inj_on_of_nodup_map protocol.laws.ids declared call.node (owner'.trans owner)
      rw [here]; exact new
  refine ⟨⟨done ++ [⟨q, mid, y, a, out⟩], rest, after', y', out, requests, last, final, by simp [split], tail,
    model, memory, ?_, ?_, ?_⟩, stored, ?_, fun e mem => keeps _ (stage.initial e mem)⟩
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
  · intro e was
    have old : (e ∈ events ∨ ∃ visit ∈ done, e ∈ visit.children.val) ∨ e ∈ out.val := by
      rcases was with initial | ⟨visit, inside, child⟩
      · exact .inl (.inl initial)
      · rcases List.mem_append.mp inside with old | new
        · exact .inl (.inr ⟨visit, old, child⟩)
        · obtain rfl := List.mem_singleton.mp new; exact .inr child
    rcases old with old | child
    · exact (gone e old).step distinct call.wf.1 call.node call.least.1 call.owner moves
    · have children : output.val.map (project c.marks) = r.children := called.output.1
      have child' : project c.marks e ∈ r.children := by
        rw [← children, written]; exact List.mem_map.mpr ⟨e, child, rfl⟩
      have now := moves.emitted call.node child' ((mem_insertEvents_iff ..).mpr (.inl child'))
      exact ⟨now.served, now.came⟩
  · intro p t held
    rcases stores.kept p t held with was | ⟨owner, new, _⟩
    · exact stage.known p t was
    · rw [split]
      refine first_new (v := ⟨q, mid, y, a, out⟩) (fun z inside => ?_) held
      by_contra used
      exact absurd (past z inside p used _ call.node owner.symm) (Nat.not_lt.mpr new)

/-- The view of the state before the call does not depend on the timer buffer. -/
theorem Stage.clear_iff (reuse : Reuses d reads.timers clear)
    (same : ∀ p, reads.identity (clear x) p = reads.identity x p) :
    Stage c d image clear reads course x₀ events log (clear x) s ↔
      Stage c d image clear reads course x₀ events log x s := by
  have twice : clear (clear x) = clear x := reuse.idle (reuse.cleared x)
  constructor <;> rintro ⟨here, stored, known, initial⟩
  · exact ⟨twice ▸ here, fun p => same p ▸ stored p, fun p t => same p ▸ known p t, initial⟩
  · exact ⟨twice.symm ▸ here, fun p => (same p).symm ▸ stored p,
      fun p t => (same p).symm ▸ known p t, initial⟩

/-- **The initial state occurs in the run.** -/
theorem Stage.start (reuse : Reuses d reads.timers clear) {q last : Queue H M} {y₀ : Y} {final : X}
    {old₀ : Children} {ts : Timers} (empty : reads.timers x = [])
    (calls : Calls c d q x y₀ old₀ ts log last final) (memory : ∀ visit ∈ log, StorageOK c visit)
    (init : InitialMachine image s) (rep : Represents c image q s)
    (same : events.map (project c.marks) = image.initialEvents)
    (below : ∀ p, reads.identity x p ≠ none → Below image reads.counter s p)
    (gone : ∀ e ∈ events, Gone image reads.counter course s (wire e false)) :
    Stage c d image clear reads course x events log x s := by
  refine ⟨⟨[], log, q, y₀, old₀, ts, last, final, rfl, ?_, rep, memory, by simp, by simpa using below,
    by simpa using gone⟩, below,
    fun p t held => by simp [first, held], ?_⟩
  · rwa [reuse.idle empty]
  · intro e mem
    rw [init.2.2.2.2.2.2.1, ← same, List.map_map]
    exact List.mem_map.mpr ⟨e, mem, rfl⟩

/-! ## What an arm takes from the run -/

/-- **The premise of each arm about the run.** `reached` says that a state
    occurs in the run, and `fix` holds the values that the run fixes. No state
    alone determines these facts. `Stage.inRun` proves them for every
    successful run of the shipped driver. -/
structure InRun (d : Driver A X Y) (image : SimulationImage S) (reads : Reads S X T V) (course : Course)
    (fix : Fixed T V) (arm : model.TransitionHandler) (body : Body S)
    (reached : X → MachineState S → Prop) : Prop where
  /-- A stored packet has the identity that the run fixed for its id. -/
  known : ∀ {x s}, reached x s → ∀ p t, reads.identity x p = some t → fix.identity p = some t
  /-- An emitted event is marked as the state after the call stores its packet. -/
  marked : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    (∀ e ∈ out.val, e.key.origin_node.val = (descriptor n).id ∧
      s.nextOriginSeq (descriptor n).id ≤ e.key.origin_seq.val) → ∀ e ∈ out.val, fix.marks e = reads.bit y e
  /-- A ready token and a timer carry no mark. -/
  quiet : ∀ e : Raw, e.kind ≠ .TxComplete → e.kind ≠ .RemoteArrival → e.kind ≠ .PacketArrival →
    fix.marks e = false
  /-- A packet that waited here and goes into service keeps this bit until it completes. -/
  sent : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    ∀ e ∈ out.val, e.kind = .TxComplete → e.target.val = (descriptor n).id →
      e.payload.val ∈ (s.localState (descriptor n)).serviceQueue →
      fix.sent (descriptor n).kind (descriptor n).stateSlot e.payload.val = reads.mark y e.payload.val
  /-- A packet that waited here or is new arrives with the record at its target. -/
  hands : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    ∀ e ∈ out.val, e.kind = .RemoteArrival ∨ e.kind = .PacketArrival →
      (e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∧
        Next course e.payload.val (descriptor n).id e.target.val ∨ ¬Below image reads.counter s e.payload.val) →
      ∀ m ∈ image.nodes, m.id = e.target.val →
        fix.carried e.payload.val m.id = reads.record y m e.payload.val
  /-- The premises after the call are the fields of `Shown` without `rest`, and
      what the arm proved about the packet store and the packets' ways. -/
  next : ∀ {x y s n a old out seq rows req r}, reached x s →
    Call d image fix.marks reads.timers x y s n arm a old out →
    body arm (descriptor n) a (fix.marks a) (s.localState (descriptor n)) seq rows req r →
    seq.val = s.nextOriginSeq (descriptor n).id → out.val = rows.map Recorded.event →
    (∀ row ∈ rows, fix.marks row.event = row.marked) → reads.timers y = req.toList →
    Stores image reads.counter reads.identity x y s (descriptor n) r.nextState →
    Moves image reads.counter course s (descriptor n) (project fix.marks a) r →
    reached y (materializeScalarResult image (descriptor n) (project fix.marks a) r s)

/-- **Every arm's premise holds in a real run**, for the values read from its log. -/
theorem Stage.inRun {body : Body S} (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (protocol : Protocol image body) (owned : ExactStateOwnership image) (distinct : ∀ p, (course p).Nodup)
    (marks : c.marks = (valuesOf reads image x₀ events log).marks) (arm : model.TransitionHandler) :
    InRun d image reads course (valuesOf reads image x₀ events log) arm body
      (Stage c d image clear reads course x₀ events log) where
  known stage := stage.known
  marked stage call keys e mem := by
    rw [← marks] at call
    exact stage.tagged reuse nodes stop protocol.laws.ids call keys reads.bit e mem
  quiet e done came put := by
    refine pick_const (P := (· = e)) (value := (reads.bit · e)) fun y => ?_
    unfold Reads.bit; split <;> simp_all
  sent stage call e mem := by
    rw [← marks] at call
    exact stage.sent reuse nodes stop protocol.laws.ids owned call mem
  hands stage call e mem kind leaves m member home := by
    rw [← marks] at call
    exact stage.hands reuse nodes stop protocol.laws.ids distinct call mem kind leaves member home
  next stage call op start batch marked pushed stores moves := by
    rw [← marks] at call op marked moves ⊢
    exact stage.next reuse nodes stop protocol call op start batch marked pushed stores distinct moves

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
