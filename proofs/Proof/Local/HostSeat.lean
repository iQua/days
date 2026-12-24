import Proof.Local.SwitchState
import Proof.Dispatch.StageDone

/-! # The functions that lend a host

Four functions lend a part of a host and take it back: the port, the whole state, the sender of a
flow, and the view with the index. Both engines lend the same part, except for the packet table, and
store the same host. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open StoreProof (specOf storeView)

/-! ## The index finds the same flows during a run

The index lists the senders of a host by their flows. The other parts of the index change when stages
finish, but this list does not, so the flows that start at the host stay the same. -/

open DispatchProof.Completion (sink)

section index
variable {i j : stage_index.HostStageIndex} {f : event.FlowId}

theorem list_sender {r} (run : stage_index.HostStageIndex.first_generator i f = ok (r, j)) : j.generators_by_flow = i.generators_by_flow := by
  obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl

/-- A search changes nothing. -/
theorem index_same {r} (run : stage_index.HostStageIndex.first_generator i f = ok (r, j)) : j = i := by
  obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl

theorem list_receiver {r} (run : stage_index.HostStageIndex.first_receiver i f = ok (r, j)) : j.generators_by_flow = i.generators_by_flow := by
  obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl

theorem list_senders {r} (run : stage_index.HostStageIndex.generators_of i f = ok (r, j)) : j.generators_by_flow = i.generators_by_flow := by
  obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl

theorem list_ready {gens stages r} (run : stage_index.HostStageIndex.first_ready i gens stages = ok (r, j)) : j.generators_by_flow = i.generators_by_flow := by
  unfold stage_index.HostStageIndex.first_ready stage_index.HostStageIndex.first_ready_in at run
  obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run; rfl
  · obtain ⟨_, _, run⟩ := bound run; exact absurd run (by simp)

theorem list_done {gens gens' stages stages' signal causes causes'}
    (run : scalar.complete_local_successors gens stages i f signal causes = ok (gens', stages', j, causes')) : j.generators_by_flow = i.generators_by_flow :=
  (HostArm.locally_completed (fixed := HostArm.plannedOf) (fun _ _ => rfl) run).2.2.1

theorem list_received {gens gens' stages stages' progress node causes causes'}
    (run : scalar.record_inbound_progress gens stages i f progress node causes = ok (.Ok (), gens', stages', j, causes')) : j.generators_by_flow = i.generators_by_flow :=
  (HostArm.noted (fixed := HostArm.plannedOf) (fun _ _ => rfl) run).2.2.1

end index

/-- Follows the list of the senders back through the calls that returned the index. -/
macro "listed" : tactic => `(tactic| (
  show stage_index.HostStageIndex.generators_by_flow _ = _
  repeat first
    | rfl
    | refine (list_sender ‹_›).trans ?_
    | refine (list_receiver ‹_›).trans ?_
    | refine (list_senders ‹_›).trans ?_
    | refine (list_ready ‹_›).trans ?_
    | refine (HostArm.refresh_table ‹_›).trans ?_
    | refine (list_done ‹_›).trans ?_
    | refine (list_received ‹_›).trans ?_))

/-! ## A lent host -/

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State} {R : Type} {q : Library.Ids} {like : R → R → Prop} {queue : R → Library.Ids}
  {h h' : R → scalar.HostStore} {r r' : R}

/-- Both stores lent the host with the queue `q`. They store the same host when they take back two values
    that are `like`, and then `queue` is its queue. -/
def Borrow (n : Node) (gh lh : scalar.HostStore) (q : Library.Ids) (like : R → R → Prop) (queue : R → Library.Ids) (h h' : R → scalar.HostStore) : Prop :=
  ∃ s i b b', HostArm.Entered gh (home n) s i b ∧ HostArm.Entered lh 0#usize s i b' ∧ s.queue = q ∧
    ∀ r r', like r r' → ∃ v j, h r = b (some (v, j)) ∧ h' r' = b' (some (v, j)) ∧
      j.index.generators_by_flow = i.index.generators_by_flow ∧ v.queue = queue r

/-- The packet `id` joined the queue. -/
def Joined (old : Library.Ids) (id : event.PayloadId) (new : Library.Ids) : Prop := ∀ p ∈ new.contents, p ∈ old.contents ∨ p = id

/-- **Both engines store the same host, and a new packet joined its queue.** -/
@[write] theorem Twin.join {p : event.PayloadId} {t t'} (T : Twin n A o g l) (B : Borrow n g.hosts l.hosts q like queue h h') (alike : like r r')
    (join : Joined q p (queue r)) (new : New g.packets l.packets p) :
    Twin n A o { g with hosts := h r, mechanism_transitions := t } { l with hosts := h' r', mechanism_transitions := t' } := by
  obtain ⟨s, i, b, b', E, F, rfl, put⟩ := B
  obtain ⟨v, j, e, e', keep, now⟩ := put r r' alike
  rw [e, e']
  exact T.host E F keep fun x mem => (join x (now ▸ mem)).imp id fun h => by rw [h]; exact new

/-- **Both engines store the same host, with the same queue as before.** -/
@[write] theorem Twin.give {t t'} (T : Twin n A o g l) (B : Borrow n g.hosts l.hosts q like queue h h') (alike : like r r') (kept : queue r = q) :
    Twin n A o { g with hosts := h r, mechanism_transitions := t } { l with hosts := h' r', mechanism_transitions := t' } := by
  obtain ⟨s, i, b, b', E, F, rfl, put⟩ := B
  obtain ⟨v, j, e, e', keep, now⟩ := put r r' alike
  rw [e, e']
  exact T.host' E F keep (now.trans kept)

/-- A packet that does not wait does not wait after the host is stored. -/
theorem Borrow.out {x : Nat} {l' : State} {gh} (B : Borrow n gh l.hosts q like queue h h') (out : x ∉ waiting l) (put : l'.hosts = h' r)
    (alike : like r r) (kept : queue r = q) : x ∉ waiting l' := by
  obtain ⟨s, i, b, b', E, F, rfl, back⟩ := B
  obtain ⟨v, j, e, e', keep, now⟩ := back r r alike
  rw [waiting_entered F] at out
  unfold waiting
  rw [put, e', (seat_stored F v j 0).trans (ite_eq_left rfl)]
  show x ∉ v.queue.contents.map (·.val)
  rw [now, kept]; exact out

/-! ## The four functions -/

/-- `k` gives back only the host. -/
def Hosts (g : State) (k : R → State) : Prop := ∀ r, k r = { g with hosts := (k r).hosts }

theorem Hosts.eq {k : R → State} (K : Hosts g k) : k = fun r => { g with hosts := (k r).hosts } := funext K

abbrev Port := core.result.Result (scalar.HostPort × U64) scalar.ExecutionError
abbrev likePort : Port → Port → Prop
  | .Ok a, .Ok b => ∃ ps, b = ({ a.1 with packets := ps }, a.2)
  | _, _ => False
abbrev queuePort : Port → Library.Ids
  | .Ok a => a.1.queue
  | _ => ⟨[], 0⟩

inductive Ports (n : Node) (g l : State) : Port × (Port → State) → Port × (Port → State) → Prop
  | host {q serv pend seq sent h h'} : Borrow n g.hosts l.hosts q likePort queuePort h h' →
      Ports n g l (.Ok (⟨q, g.packets, serv, pend, seq⟩, sent), fun r => { g with hosts := h r }) (.Ok (⟨q, l.packets, serv, pend, seq⟩, sent), fun r => { l with hosts := h' r })
  | left {e k y} : Ports n g l (.Err e, k) y
  | right {e k x} : Ports n g l x (.Err e, k)

theorem Ports.of {q serv pend seq sent k k'} (K : Hosts g k) (K' : Hosts l k') (B : Borrow n g.hosts l.hosts q likePort queuePort (fun r => (k r).hosts) (fun r => (k' r).hosts)) :
    Ports n g l (.Ok (⟨q, g.packets, serv, pend, seq⟩, sent), k) (.Ok (⟨q, l.packets, serv, pend, seq⟩, sent), k') := by
  rw [K.eq, K'.eq]; exact .host B

@[agree] theorem lent_port_agree (T : Twin n A o g l) : Agree (Ports n g l) (scalar.TransitionState.port_mut g n) (scalar.TransitionState.port_mut l n) := by
  unfold scalar.TransitionState.port_mut
  walk
  · refine .of (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) ⟨_, _, _, _, ‹_›, ‹_›, rfl, ?_⟩
    rintro (_ | _) (_ | _) h <;> first | exact h.elim | (obtain ⟨_, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl, rfl⟩)

abbrev WholeHost := core.result.Result image.HostState scalar.ExecutionError
abbrev likeWhole : WholeHost → WholeHost → Prop
  | .Ok a, .Ok b => b = a
  | _, _ => False
abbrev queueWhole : WholeHost → Library.Ids
  | .Ok a => a.queue
  | _ => ⟨[], 0⟩

inductive Wholes (n : Node) (g l : State) : WholeHost × (WholeHost → State) → WholeHost × (WholeHost → State) → Prop
  | host {s h h'} : Borrow n g.hosts l.hosts s.queue likeWhole queueWhole h h' →
      Wholes n g l (.Ok s, fun r => { g with hosts := h r }) (.Ok s, fun r => { l with hosts := h' r })
  | left {e k y} : Wholes n g l (.Err e, k) y
  | right {e k x} : Wholes n g l x (.Err e, k)

theorem Wholes.of {s k k'} (K : Hosts g k) (K' : Hosts l k') (B : Borrow n g.hosts l.hosts s.queue likeWhole queueWhole (fun r => (k r).hosts) (fun r => (k' r).hosts)) :
    Wholes n g l (.Ok s, k) (.Ok s, k') := by
  rw [K.eq, K'.eq]; exact .host B

@[agree] theorem whole_agree (T : Twin n A o g l) : Agree (Wholes n g l) (scalar.TransitionState.host_state_mut g n) (scalar.TransitionState.host_state_mut l n) := by
  unfold scalar.TransitionState.host_state_mut
  walk
  · refine .of (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) ⟨_, _, _, _, ‹_›, ‹_›, rfl, ?_⟩
    rintro (_ | _) (_ | _) h <;> first | exact h.elim | (cases h; exact ⟨_, _, rfl, rfl, rfl, rfl⟩)

theorem state_found {h : scalar.HostStore} {k : Usize} {s} (run : scalar.HostStore.state h k = ok (some s)) : (HostArm.states h)[k.val]? = some s := by
  unfold scalar.HostStore.state at run
  have read : ∀ {v : alloc.vec.Vec image.HostState}, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice image.HostState) v.deref k = ok (some s) → v.val[k.val]? = some s := fun run => by
    simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get, alloc.vec.Vec.deref] using run
  cases h <;> dsimp only at run
  · cases same run
  · split at run <;> cases same run; subst k; rfl
  · exact read run
  · split at run <;> cases same run; subst k; rfl
  · exact read run

/-- Both engines read the same state of the host. -/
@[agree] theorem state_agree (T : Twin n A o g l) : Agree (Both Eq) (scalar.TransitionState.host_state g n) (scalar.TransitionState.host_state l n) := by
  have one : Agree (fun a b => ∀ s t, a = some s → b = some t → s = t) (scalar.HostStore.state g.hosts (home n)) (scalar.HostStore.state l.hosts 0#usize) := by
    rintro _ _ x y s t rfl rfl
    have here := T.level.symm.trans (state_found y)
    obtain ⟨⟨_, i⟩, seat, rfl⟩ := Option.map_eq_some_iff.mp here
    have there := T.hosts.mine _ seat
    simp only [seats, Option.bind_eq_some_iff, state_found x] at there
    obtain ⟨_, e, there⟩ := there
    cases e; obtain ⟨_, _, there⟩ := Option.map_eq_some_iff.mp there
    exact (congrArg Prod.fst there)
  unfold scalar.TransitionState.host_state
  walk; rename_i alike; exact alike _ _ rfl rfl

/-- A flow that the index finds starts at this host. -/
theorem owned {s i b j p flow} (T : Twin n A o g l) (F : HostArm.Entered l.hosts 0#usize s i b)
    (hit : stage_index.HostStageIndex.first_generator i.index flow = ok (some p, j)) : owns o.1.image n flow = true :=
  T.still.1 ▸ T.finds s i (seat_entered F) flow p (HostArm.first_position_of hit)

abbrev Sender := core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError
abbrev likeSender : Sender → Sender → Prop
  | .Ok (some a), .Ok (some b) => ∃ ps, b = (a.1, { a.2 with port := { a.2.port with packets := ps } })
  | _, _ => False
abbrev queueSender : Sender → Library.Ids
  | .Ok (some a) => a.2.port.queue
  | _ => ⟨[], 0⟩

inductive Senders (n : Node) (o : State × State) (flow : event.FlowId) (g l : State) : Sender × (Sender → State) → Sender × (Sender → State) → Prop
  | host {at' gen next sent pfc sel q serv pend seq h h'} : owns o.1.image n flow = true → Borrow n g.hosts l.hosts q likeSender queueSender h h' →
      Senders n o flow g l (.Ok (some (at', ⟨gen, next, sent, pfc, sel, ⟨q, g.packets, serv, pend, seq⟩⟩)), fun r => { g with hosts := h r })
        (.Ok (some (at', ⟨gen, next, sent, pfc, sel, ⟨q, l.packets, serv, pend, seq⟩⟩)), fun r => { l with hosts := h' r })
  | none : Senders n o flow g l (.Ok none, fun _ => g) (.Ok none, fun _ => l)
  | left {e k y} : Senders n o flow g l (.Err e, k) y
  | right {e k x} : Senders n o flow g l x (.Err e, k)

theorem Senders.of {flow at' gen next sent pfc sel q serv pend seq k k'} (own : owns o.1.image n flow = true) (K : Hosts g k) (K' : Hosts l k')
    (B : Borrow n g.hosts l.hosts q likeSender queueSender (fun r => (k r).hosts) (fun r => (k' r).hosts)) :
    Senders n o flow g l (.Ok (some (at', ⟨gen, next, sent, pfc, sel, ⟨q, g.packets, serv, pend, seq⟩⟩)), k)
      (.Ok (some (at', ⟨gen, next, sent, pfc, sel, ⟨q, l.packets, serv, pend, seq⟩⟩)), k') := by
  rw [K.eq, K'.eq]; exact .host own B

/-- A flow that the host does not send. The host is stored as it was read. -/
theorem Senders.missing {flow} {gh lh : scalar.HostStore} (one : gh = g.hosts) (two : lh = l.hosts) :
    Senders n o flow g l (.Ok .none, fun _ => { g with hosts := gh }) (.Ok .none, fun _ => { l with hosts := lh }) := by
  subst one two; exact .none

@[agree] theorem sender_agree {flow} (T : Twin n A o g l) :
    Agree (Senders n o flow g l) (scalar.TransitionState.flow_source_mut g n flow) (scalar.TransitionState.flow_source_mut l n flow) := by
  unfold scalar.TransitionState.flow_source_mut
  walk
  · obtain rfl := index_same ‹_›
    exact .missing ‹_› ‹_›
  · refine .of (owned ‹_› ‹_› ‹_›) (by rintro ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl) ⟨_, _, _, _, ‹_›, ‹_›, rfl, ?_⟩
    rintro ((_ | _) | _) ((_ | _) | _) h <;> first | exact h.elim | (obtain ⟨_, h⟩ := h; cases h; exact ⟨_, _, rfl, rfl, by listed, rfl⟩)

abbrev View := core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError
abbrev likeView (i : stage_index.HostStageIndex) : View → View → Prop
  | .Ok a, .Ok b => ∃ ps, b = ({ a.1 with packets := ps }, a.2) ∧ a.2.generators_by_flow = i.generators_by_flow
  | _, _ => False
abbrev queueView : View → Library.Ids
  | .Ok a => a.1.queue
  | _ => ⟨[], 0⟩

/-- Each flow that the index finds starts at `n`. -/
def Owned (n : Node) (o : State × State) (i : stage_index.HostStageIndex) : Prop :=
  ∀ f p j, stage_index.HostStageIndex.first_generator i f = ok (some p, j) → owns o.1.image n f = true

inductive Views (n : Node) (o : State × State) (g l : State) : View × (View → State) → View × (View → State) → Prop
  | host {gen st rec q serv pend next seq sent got link pfc rr rs sr i h h'} : Owned n o i → Borrow n g.hosts l.hosts q (likeView i) queueView h h' →
      Views n o g l (.Ok (⟨gen, st, rec, q, serv, pend, next, seq, g.packets, sent, got, link, pfc, rr, rs, sr⟩, i), fun r => { g with hosts := h r })
        (.Ok (⟨gen, st, rec, q, serv, pend, next, seq, l.packets, sent, got, link, pfc, rr, rs, sr⟩, i), fun r => { l with hosts := h' r })
  | left {e k y} : Views n o g l (.Err e, k) y
  | right {e k x} : Views n o g l x (.Err e, k)

theorem Views.of {gen st rec q serv pend next seq sent got link pfc rr rs sr i k k'} (own : Owned n o i) (K : Hosts g k) (K' : Hosts l k')
    (B : Borrow n g.hosts l.hosts q (likeView i) queueView (fun r => (k r).hosts) (fun r => (k' r).hosts)) :
    Views n o g l (.Ok (⟨gen, st, rec, q, serv, pend, next, seq, g.packets, sent, got, link, pfc, rr, rs, sr⟩, i), k)
      (.Ok (⟨gen, st, rec, q, serv, pend, next, seq, l.packets, sent, got, link, pfc, rr, rs, sr⟩, i), k') := by
  rw [K.eq, K'.eq]; exact .host own B

@[agree] theorem view_agree (T : Twin n A o g l) : Agree (Views n o g l) (scalar.TransitionState.host_parts_mut g n) (scalar.TransitionState.host_parts_mut l n) := by
  unfold scalar.TransitionState.host_parts_mut
  walk
  · refine .of (fun _ _ _ hit => owned ‹_› ‹_› hit) (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) ⟨_, _, _, _, ‹_›, ‹_›, rfl, ?_⟩
    rintro (_ | _) (_ | _) h <;> first | exact h.elim | (obtain ⟨_, h, keep⟩ := h; cases h; exact ⟨_, _, rfl, rfl, keep, rfl⟩)

end LocalProof
