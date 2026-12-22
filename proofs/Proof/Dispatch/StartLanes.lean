import Proof.Dispatch.Restored
import Proof.Dispatch.SwitchMetered
import Proof.Dispatch.SwitchPaused
import Proof.Dispatch.Ticked
import Proof.Sp.Startup

/-! # The order of each switch queue at the start of a run

`Starts.ordered` ([Restored.lean](Restored.lean)) says that each class order at the start is
the one that `class_order` builds from the queue. `Starts.lining` proves `Lining` from it:
the class order has the packets of the queue, each in its class, and the queue is in the
service order of its discipline.

`Flowing` is what the validator checks of flows and packets. The text of `validate_flows`
and of `validate_packets_and_derive_delays` is not extracted. The order of the finish tags
under WFQ is in `Paced` ([Ticked.lean](Ticked.lean)). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model SwitchArm SwitchReady SwitchArrive

variable {im : Image} {via : Wiring.Choices} {bits : SentBits} {mode : scalar.ObservationMode} {x : State}
  {net : SimulationImage (family (Role HostArm.Kept))}
  {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}

/-- `validate::sp::ordered` accepted each static-priority queue. It reads the packets in queue order. -/
def Ranked (im : Image) : Prop :=
  ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ table, q.scheduler = .StaticPriority table →
    ∀ ds : List Packet, ds.map (·.id) = q.queue.contents → (∀ d ∈ ds, d ∈ im.initial_packets.val) →
      ∃ (T : Type) (next : core.ops.function.FnMut T Unit (Option (event.PayloadId × event.FlowId))) (it : T),
        PfcControl.Validated.Enumerates next it (ds.map fun d => (d.id, d.flow)) ∧
          validate.sp.ordered next table.deref it = ok (.Ok ())

/-- **Each packet of the image has a flow, each flow has two valid classes, and each
    static-priority queue is in the order of the priorities.** The first two are proved from returns of the
    validator (`Screened.flowing`). -/
structure Flowing (im : Image) : Prop where
  classed : Classed im
  known : ∀ q ∈ im.initial_packets.val, ∃ f, HostArm.flowOf im q.flow = some f
  ranked : Ranked im

/-- `class_order` reads the class of a packet from the packet table. -/
theorem orders_class (x : State) : Classes (scalar.class_order.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError)
    (x.packets, x.image) x := fun _ => rfl

/-- **Every switch queue of the first state is in the service order of its discipline, and its
    class order agrees with it.** -/
theorem Starts.lining (start : Starts im mode x) (h : Imports bits im (caches x) net) (owned : ExactStateOwnership net)
    (one : OneQueue im) (stands : Stands im via) (flowing : Flowing im) (paced : Paced im) : Lining net (prepared net fallback) := by
  intro n mem
  obtain ⟨s, here⟩ := declared_state owned mem
  have local' : (prepared net fallback).localState n = s := by simp [prepared, here]
  rw [local']
  obtain ⟨d, own, rfl, r, at', rfl⟩ := h.toProjects.state mem here
  have wires := row_at one at'
  obtain ⟨id, kind, slot⟩ := d
  cases kind with
  | Host => exact trivial
  | Switch =>
    obtain ⟨s, found, rfl⟩ := DispatchProof.Start.indexed (f := row bits (caches x).bytes (caches x).orders im) at'
    obtain ⟨q, lone⟩ := List.length_eq_one_iff.mp (one s (List.mem_of_getElem? found))
    have queue {i : Nat} : (row bits (caches x).bytes (caches x).orders im i s).queue = q.queue.contents.map (·.val) := by
      simp [row, lone]
    obtain ⟨ds, ids, known, sees⟩ := seen_packets (im := im) (ids := q.queue.contents) fun p waits => by
      obtain ⟨d, md, same', _⟩ := stands.held _ own (p.val, true) (by
        rw [wires, queue]
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem waits)))
      have same' : d.id = p := UScalar.eq_of_val_eq same'
      refine ⟨d, placed_import md (held_placed (d := ⟨id, .Switch, slot⟩) (w := true) ?_), same'⟩
      rw [same', wires, queue]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem waits))
    have table (p : Nat) : (packets x p).map resident = imageTable im p := congrFun (start.table' (bits := bits)) p
    have seen : seenOf x q.queue.contents = ds.map fun d => some (none, { d with ecn_marked := false }) := by
      rw [← sees]; exact List.map_congr_left fun p _ => by rw [table]
    have waiting {i : Nat} : (decode (k := .switch) (R := Role HostArm.Kept) (imageTable im)
        (row bits (caches x).bytes (caches x).orders im i s)).privateState.waiting = seenOf x q.queue.contents := by
      change ((row bits (caches x).bytes (caches x).orders im i s).queue.map fun p => (imageTable im p).map Resident.seen) = _
      rw [queue, List.map_map]
      exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, table]
    have packets' : descriptors (seenOf x q.queue.contents) = ds.map fun d => { d with ecn_marked := false } := by
      rw [seen]; clear seen sees known ids
      induction ds <;> simp_all [descriptors, List.filterMap_map]
    have flows : ∀ d ∈ descriptors (seenOf x q.queue.contents), ∃ f, flowAt x.image d.flow = some f ∧
        f.priority.val < 8 ∧ f.feedback_priority.val < 8 := by
      intro d md
      rw [packets'] at md
      obtain ⟨d', inside, rfl⟩ := List.mem_map.mp md
      obtain ⟨f, is⟩ := flowing.known d' (known d' inside)
      rw [start.image]
      exact ⟨f, is, flowing.classed _ f is⟩
    have named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) = (q.queue.contents.map (·.val)).map some := by
      rw [seen, ← ids]; simp
    constructor
    · intro q' control lone' which
      refine Eq.mpr (congrArg (Lined im _ _) (waiting (i := slot.val))) ?_
      rw [← start.image]
      refine ⟨flows, fun o has => ?_⟩
      have has : orderAt x.switch_pfc_orders slot.val = some o := has
      obtain ⟨s', q'', left, right, _, _, own', port, _, cut, made⟩ := start.ordered has
      obtain ⟨sizes, copies⟩ := List.forall₂_iff_get.mp start.switches
      obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp found
      obtain ⟨low', eq'⟩ := List.getElem?_eq_some_iff.mp own'
      have copy := (copies slot.val low low').2
      simp only [List.get_eq_getElem, eq, eq', lone] at copy
      have contents : q''.queue.contents = q.queue.contents := by
        generalize s'.queues.val = qs at copy port
        cases copy with
        | cons first rest => simp at port; subst port; exact first.2
      unfold scalar.class_order at made
      obtain ⟨empty, fresh, build⟩ := bound made
      have is := SwitchReady.built (orders_class x) start.store ((sliced cut).1.trans contents) fresh build
      exact (indexed_lined (old := none) (cursor := 0) s.next_origin_seq named ⟨flows, by simp⟩ is).table o rfl
    · refine Eq.mpr (congrArg (InOrder _) (waiting (i := slot.val))) ?_
      intro q' lone'
      have port : (row bits (caches x).bytes (caches x).orders im slot.val s).rest.queues = [erase q] := by simp [row, lone]
      obtain rfl := List.singleton_inj.mp (port.symm.trans lone')
      have inside : q ∈ s.queues.val := lone ▸ List.mem_singleton_self q
      have stored := List.mem_of_getElem? found
      have scheduler : (erase q).scheduler = q.scheduler := rfl
      rw [scheduler, packets']
      cases which : q.scheduler with
      | StaticPriority table =>
        obtain ⟨T, next, it, scan, run⟩ := flowing.ranked s stored q inside table which ds ids known
        have flow : ds = [] ∨ Nonempty image.FlowDescriptor := by
          cases all : ds with
          | nil => exact .inl rfl
          | cons d _ => exact .inr ⟨(flowing.known d (known d (by simp [all]))).choose⟩
        rcases flow with empty | ⟨⟨f⟩⟩
        · simp [empty, SpSpec.Ordered]
        have scan : PfcControl.Validated.Enumerates next it ((ds.map fun d => ((f, d) : SpProof.Entry)).map SpProof.waiting) := by
          simpa [SpProof.waiting, Function.comp_def] using scan
        obtain ⟨out, call, accepts⟩ := SpProof.startup_refines table.deref scan
        have order := (accepts.mp (same (call.symm.trans run))).2.1
        simpa [SpSpec.Ordered, List.pairwise_map, levelOf, SpProof.level, SpProof.table, slice_val] using order
      | WeightedFairQueue wfq =>
        have order := paced.ordered s stored q inside wfq which
        rw [← ids, List.map_map] at order
        dsimp only
        rw [List.map_map]
        exact order
      | _ => trivial

end DispatchProof.Start
