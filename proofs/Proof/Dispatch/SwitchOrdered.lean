import Proof.Dispatch.SwitchOrder
import Proof.Sp.Order
import Proof.Wfq.Inventory

/-! # Every call keeps the service order of a switch queue

`InOrder` says that strict priority and WFQ keep their queue in service order. Here are the
three ways in which a call can change it: a packet joins at the place that the shipped bisection
finds, a packet leaves for the wire, and a WFQ completion deletes the tag of the finished
packet. `served` is the use of the order: the first packet that may leave is the one that the
specification of the discipline selects. Nothing here depends on PFC or credits. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime
open Model Completion

/-! ## The waiting packets -/

/-- Every packet of the queue is resident. -/
def Whole (waiting : List Seen) : Prop := ∀ x ∈ waiting, x ≠ none

theorem Whole.of {waiting : List Seen} {ids : List Nat}
    (named : waiting.map (fun x => x.map fun y => y.2.id.val) = ids.map some) : Whole waiting := by
  rintro x mem rfl
  have : (none : Option Nat) ∈ ids.map some := named ▸ List.mem_map.mpr ⟨none, mem, rfl⟩
  simp at this

/-- In a queue of resident packets each place holds one descriptor. -/
theorem descriptors_insert {waiting : List Seen} (whole : Whole waiting) (stamp : Option Nat)
    (d : image.PacketDescriptor) : ∀ i,
    descriptors (waiting.insertIdx i (some (stamp, d))) = (descriptors waiting).insertIdx i d := by
  induction waiting with
  | nil => intro i; cases i <;> rfl
  | cons x xs ih =>
    intro i
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.mp (whole x List.mem_cons_self)
    cases i with
    | zero => rfl
    | succ i =>
      have rest := ih (fun z mem => whole z (List.mem_cons_of_mem _ mem)) i
      simpa [descriptors, List.insertIdx_succ_cons] using rest

theorem descriptors_length {waiting : List Seen} (whole : Whole waiting) :
    (descriptors waiting).length = waiting.length := by
  induction waiting with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.mp (whole x List.mem_cons_self)
    simpa [descriptors] using ih fun z mem => whole z (List.mem_cons_of_mem _ mem)

/-- A packet that leaves the queue keeps the others in their order. -/
theorem descriptors_erase (waiting : List Seen) (i : Nat) :
    (descriptors (waiting.eraseIdx i)).Sublist (descriptors waiting) :=
  (List.eraseIdx_sublist waiting i).filterMap _

/-! ## A packet joins -/

/-- **Strict priority**: the new packet goes in front of the first packet of a lower priority. -/
theorem InOrder.join_priority {kept kept' : Kept} {q q' : image.SwitchQueueState}
    {table : alloc.vec.Vec U64} {waiting : List Seen} (order : InOrder kept waiting) (whole : Whole waiting)
    (one : kept.queues = [q]) (kind : q.scheduler = .StaticPriority table)
    (one' : kept'.queues = [q']) (kind' : q'.scheduler = .StaticPriority table)
    (stamp : Option Nat) (d : image.PacketDescriptor) :
    InOrder kept' (waiting.insertIdx
      (SpSpec.rank (levelOf table) (descriptors waiting) d) (some (stamp, d))) := by
  have sorted := order q one
  rw [kind] at sorted
  dsimp only at sorted
  have after := (sorted.insert d).2.1
  intro r at'
  obtain rfl : q' = r := by rw [one'] at at'; exact (List.cons.inj at').1
  rw [kind']
  dsimp only
  rw [descriptors_insert whole]
  exact after

/-- A packet without a finish tag does not wait, because each waiting packet has one. -/
theorem untagged {tags : WfqSpec.Tags} {waiting : List Seen} {id : Nat}
    (tagged : ∀ d ∈ descriptors waiting, (tags d.id.val).isSome = true) (none' : tags id = none) :
    id ∉ (descriptors waiting).map fun d => d.id.val := by
  intro mem
  obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
  simpa [none'] using tagged d inside

/-- **WFQ**: the new packet goes in front of the first packet with a larger finish tag. -/
theorem InOrder.join_tag {kept kept' : Kept} {q q' : image.SwitchQueueState}
    {wfq wfq' : WfqProof.State Library.Finish} {waiting : List Seen} (order : InOrder kept waiting)
    (whole : Whole waiting) (one : kept.queues = [q]) (kind : q.scheduler = .WeightedFairQueue wfq)
    (one' : kept'.queues = [q']) (kind' : q'.scheduler = .WeightedFairQueue wfq')
    (stamp : Option Nat) (d : image.PacketDescriptor) (finish : Rat)
    (fresh : d.id.val ∉ (descriptors waiting).map fun e => e.id.val)
    (tags : WfqProof.tags Library.tag wfq'.packet_finish_times =
      WfqSpec.put (WfqProof.tags Library.tag wfq.packet_finish_times) d.id.val (some finish)) :
    InOrder kept' (waiting.insertIdx (WfqSpec.rank (WfqProof.tags Library.tag wfq.packet_finish_times)
      ((descriptors waiting).map fun e => e.id.val) finish) (some (stamp, d))) := by
  have sorted := order q one
  rw [kind] at sorted
  dsimp only at sorted
  intro r at'
  obtain rfl : q' = r := by rw [one'] at at'; exact (List.cons.inj at').1
  rw [kind']
  dsimp only
  rw [descriptors_insert whole, tags, List.map_insertIdx]
  exact WfqProof.ordered_insert sorted fresh finish

/-! ## A packet leaves, or its tag -/

/-- What a call that adds no packet keeps of the service order: the priorities, and the tags of
    the packets that still wait. -/
def SameOrder (kept kept' : Kept) (waiting : List Seen) : Prop :=
  ∀ q', kept'.queues = [q'] → ∃ q, kept.queues = [q] ∧ match q'.scheduler with
    | .StaticPriority table => q.scheduler = .StaticPriority table
    | .WeightedFairQueue wfq' => ∃ wfq, q.scheduler = .WeightedFairQueue wfq ∧ ∀ d ∈ descriptors waiting,
        WfqProof.tags Library.tag wfq'.packet_finish_times d.id.val =
          WfqProof.tags Library.tag wfq.packet_finish_times d.id.val
    | _ => True

theorem SameOrder.of {kept kept' : Kept} (same : kept'.queues.map (·.scheduler) = kept.queues.map (·.scheduler))
    (waiting : List Seen) : SameOrder kept kept' waiting := by
  intro q' one'
  rw [one'] at same
  obtain ⟨q, one, eq⟩ := List.map_eq_singleton_iff.mp same.symm
  refine ⟨q, one, ?_⟩
  split
  · rename_i table kind; exact eq.trans kind
  · rename_i wfq kind; exact ⟨wfq, eq.trans kind, fun _ _ => rfl⟩
  · trivial

/-- A scheduler that does not keep its queue in service order: FIFO, DRR and WRR. -/
def Unsorted : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q) → Prop
  | .StaticPriority _ | .WeightedFairQueue _ => False
  | _ => True

/-- A round-robin service also stores its new round state. That order is no concern of `InOrder`. -/
theorem SameOrder.turn {kept kept' : Kept} (same : ∀ q', kept'.queues = [q'] →
      ∃ q, kept.queues = [q] ∧ (q'.scheduler = q.scheduler ∨ Unsorted q'.scheduler))
    (waiting : List Seen) : SameOrder kept kept' waiting := by
  intro q' one'
  obtain ⟨q, one, same⟩ := same q' one'
  refine ⟨q, one, ?_⟩
  split
  · rename_i table kind
    exact same.elim (fun eq => eq ▸ kind) fun free => by rw [kind] at free; exact free.elim
  · rename_i wfq kind
    exact ⟨wfq, same.elim (fun eq => eq ▸ kind) fun free => by rw [kind] at free; exact free.elim, fun _ _ => rfl⟩
  · trivial

/-- **A call that adds no packet keeps the order**: `waiting'` is what is left of the queue. -/
theorem InOrder.leave {kept kept' : Kept} {waiting waiting' : List Seen} (order : InOrder kept waiting)
    (less : waiting'.Sublist waiting) (same : SameOrder kept kept' waiting') : InOrder kept' waiting' := by
  intro q' one'
  obtain ⟨q, one, same⟩ := same q' one'
  have sorted := order q one
  have less : (descriptors waiting').Sublist (descriptors waiting) := less.filterMap _
  split
  · rename_i table kind
    rw [kind] at same
    rw [show q.scheduler = _ from same] at sorted
    exact List.Pairwise.sublist less sorted
  · rename_i wfq' kind
    rw [kind] at same
    obtain ⟨wfq, kind0, tags⟩ := same
    rw [kind0] at sorted
    refine (List.Pairwise.sublist (less.map _) sorted).imp_of_mem fun {a b} ha hb le => ?_
    obtain ⟨d, inD, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, inE, rfl⟩ := List.mem_map.mp hb
    rw [tags d inD, tags e inE]; exact le
  · trivial

/-- **The start of a service** takes one packet out and keeps the scheduler's order. -/
theorem InOrder.serve {kept kept' : Kept} {waiting : List Seen} (order : InOrder kept waiting) (i : Nat)
    (same : ∀ rest, SameOrder kept kept' rest) : InOrder kept' (waiting.eraseIdx i) :=
  order.leave (List.eraseIdx_sublist waiting i) (same _)

/-- **A completion keeps the order.** At a WFQ queue it deletes the tag of the packet that has
    left, which does not wait. -/
theorem InOrder.finish {kept : Kept} {waiting : List Seen} {stamp : Option Nat} {packet : image.PacketDescriptor}
    {parent : event.Event} (order : InOrder kept waiting)
    (valid : ∀ wfq, wfqOf kept = some wfq → WfqProof.Valid wfq)
    (monotone : ∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val)
    (positive : ∀ wfq, wfqOf kept = some wfq → 0 < WfqProof.count wfq packet)
    (present : ∀ wfq, wfqOf kept = some wfq → WfqProof.Bound Library.tag wfq.packet_finish_times packet.id.val)
    (gone : ∀ d ∈ descriptors waiting, d.id.val ≠ packet.id.val) :
    InOrder (stepped kept [some (stamp, packet)] parent) waiting := by
  cases which : wfqOf kept with
  | none =>
    have idle : stepped kept [some (stamp, packet)] parent = kept := by
      unfold wfqOf at which
      unfold stepped
      split
      · rename_i q _ _ queues seen
        rw [queues] at which
        split
        · rename_i w kind; simp [kind] at which
        · rfl
      · rfl
    rw [idle]; exact order
  | some wfq =>
    obtain ⟨q, queues, kind⟩ := wfqOf_some which
    obtain ⟨after, run, _, _, tags⟩ := WfqProof.complete_refines Rational.exact Library.table (valid wfq which)
      parent.key.time_ns (rateOf kept.net q.egress_link) parent.target [] (monotone wfq which)
      (positive wfq which) (present wfq which)
    have result : stepped kept [some (stamp, packet)] parent =
        { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] } := by
      simp only [stepped, queues, kind, run, Result.match.ok]
    refine order.leave (.refl _) ?_
    rw [result]
    intro q' one'
    obtain rfl := (List.cons.inj one').1
    refine ⟨q, queues, wfq, kind, fun d mem => ?_⟩
    unfold WfqProof.tags
    rw [tags, ite_eq_right (gone d mem)]

/-- The completion step at the interface of the arm: `last` was in service, and `Clock` gives
    what `finish` asks. -/
theorem InOrder.completed {kept : Kept} {ids : List Nat} {payload : Nat} {waiting : List Seen} {last : Seen}
    {parent : event.Event} (order : InOrder kept waiting) (clock : Clock kept (ids ++ [payload]) (waiting ++ [last]))
    (absent : payload ∉ ids)
    (time : ∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) :
    InOrder (stepped kept [last] parent) waiting := by
  have size : waiting.length = ids.length := by
    have := congrArg List.length clock.named; simpa using this
  have both := clock.named
  rw [List.map_append, List.map_append] at both
  obtain ⟨names, lastName⟩ := List.append_inj both (by simpa using size)
  obtain ⟨⟨stamp, packet⟩, rfl⟩ : ∃ y, last = some y := by
    cases last with
    | none => simp at lastName
    | some y => exact ⟨y, rfl⟩
  have ident : packet.id.val = payload := by simpa using lastName
  have mine : packet ∈ descriptors (waiting ++ [some (stamp, packet)]) := by simp [descriptors]
  refine order.finish clock.valid time (fun _ is => clock.positive is mine) (fun wfq is => clock.tagged wfq is packet mine)
    fun d mem same => absent ?_
  obtain ⟨x, inside, eq⟩ := List.mem_filterMap.mp mem
  have : some d.id.val ∈ waiting.map fun x => x.map fun y => y.2.id.val := by
    refine List.mem_map.mpr ⟨x, inside, ?_⟩
    cases x with
    | none => cases eq
    | some y => cases eq; rfl
  rw [names] at this
  simpa [same, ident] using this

/-! ## The choice -/

/-- The packet that the specification of the discipline selects among the packets that may
    leave. FIFO serves the first of them. The two round-robin disciplines have their own choice. -/
def selects (kept : Kept) (allowed : image.PacketDescriptor → Bool) (waiting : List Seen) : Option Nat :=
  match kept.queues with
  | [q] => match q.scheduler with
    | .StaticPriority table =>
      (SpSpec.select (levelOf table) allowed (descriptors waiting)).map fun d => d.id.val
    | .WeightedFairQueue wfq => WfqSpec.winner (WfqProof.tags Library.tag wfq.packet_finish_times)
        (((descriptors waiting).filter allowed).map fun d => d.id.val)
    | _ => ((descriptors waiting).find? allowed).map fun d => d.id.val
  | _ => none

/-- **On an ordered queue the first packet that may leave is the one that the specification
    selects**: the highest priority, or the smallest finish tag, and the oldest among equals. -/
theorem InOrder.served {kept : Kept} {q : image.SwitchQueueState} {waiting : List Seen}
    (order : InOrder kept waiting) (one : kept.queues = [q]) (allowed : image.PacketDescriptor → Bool) :
    ((descriptors waiting).find? allowed).map (fun d => d.id.val) = selects kept allowed waiting := by
  have sorted := order q one
  unfold selects
  rw [one]
  dsimp only
  split
  · rename_i table kind
    rw [kind] at sorted
    exact congrArg _ (SpSpec.Represents.first allowed ⟨sorted, fun _ => rfl⟩)
  · rename_i wfq kind
    rw [kind] at sorted
    have kept' : WfqSpec.Ordered (WfqProof.tags Library.tag wfq.packet_finish_times)
        (((descriptors waiting).filter allowed).map fun d => d.id.val) :=
      List.Pairwise.sublist (List.filter_sublist.map _) sorted
    have head := WfqProof.eligible_head kept' fun _ => true
    simp only [List.filter_true] at head
    rw [head, List.head?_map, List.head?_filter]
  · rfl

/-- Without pauses every packet may leave, and the head of the queue is the selected one. -/
theorem InOrder.head {kept : Kept} {q : image.SwitchQueueState} {waiting : List Seen}
    (order : InOrder kept waiting) (one : kept.queues = [q]) :
    (descriptors waiting).head?.map (fun d => d.id.val) = selects kept (fun _ => true) waiting := by
  rw [← order.served one]
  cases descriptors waiting <;> rfl

end DispatchProof.SwitchArm
