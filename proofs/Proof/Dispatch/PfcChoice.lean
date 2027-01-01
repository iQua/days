import Proof.Dispatch.SwitchOrdered
import Proof.Pfc.SwitchFirst

/-! # Which packet a PFC port wakes for

`pfc_first_eligible` (`executor/src/scalar/switch.rs`) asks the class order for
the first packet whose class is not paused. The order lives outside the queue,
in `switch_pfc_orders`. `Lined` says that the two agree. The PFC row's
`first_refines` then gives the choice, here over the shipped collections. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion PfcControl PfcControl.Switch PfcControl.Switch.Storage PfcControl.Reception

abbrev Ring := alloc.collections.vec_deque.VecDeque U64 alloc.alloc.Global
abbrev Paused := Aeneas.Std.Array
  (alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global) 8#usize

abbrev ringOps := alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane
abbrev setOps :=
  alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers

/-- The class rings meet the contract of the PFC row. -/
theorem rings : Rings ringOps (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) where
  append k key _ := ⟨_, rfl, rfl⟩
  pop k := ⟨_, rfl, rfl⟩
  slices k fits := by
    refine ⟨_, _, by
      simp only [alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane.slices,
        alloc.collections.vec_deque.VecDeque.as_slices, dite_eq_left fits]; rfl, ?_⟩
    simp [Slice.from_val]

/-! ## The specification -/

/-- The flow that a packet belongs to. -/
def flowAt (net : image.SimulationImage) (id : U64) : Option image.FlowDescriptor :=
  match (image_flow net id).match with
  | .ok (.Ok f) => some f
  | _ => none

/-- No controller has paused class `p`. -/
def openAt (sets : Paused) (p : Nat) : Bool := (sets.val[p]?).all (·.entries.isEmpty)

/-- **The first packet whose class is not paused.** -/
def firstOpen (net : image.SimulationImage) (sets : Paused) (seen : List Seen) : Option Nat :=
  ((descriptors seen).find? fun d => (flowAt net d.flow).all fun f =>
    openAt sets (Admission.packetClass f d.kind)).map (·.id.val)

/-- **The class order of an LP agrees with its queue** `seen`, and every queued
    packet has a flow with two valid classes. `cursor` pays for the numbers
    that the order hands out. -/
structure Lined (net : image.SimulationImage) (order : Option Order) (cursor : Nat)
    (seen : List Seen) : Prop where
  flows : ∀ d ∈ descriptors seen, ∃ f, flowAt net d.flow = some f ∧
    f.priority.val < 8 ∧ f.feedback_priority.val < 8
  table : ∀ o ∈ order, ∃ es c, c.val = cursor ∧
    Table (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) o es c ∧
    es.map (fun e => (e.2.payload, some e.2.priority)) = (descriptors seen).map fun d =>
      (d.id.val, (flowAt net d.flow).map fun f => Admission.packetClass f d.kind)

/-- `Lined` for the queue of one switch LP. A queue without PFC has no class order. -/
def Classes (kept : Kept) (cursor : Nat) (waiting : List Seen) : Prop :=
  ∀ q control, kept.queues = [q] → pfcOf q.pfc = some control →
    Lined kept.net kept.order cursor waiting

/-- The SACK validator excludes simultaneous trim and pause or telemetry
on one control. Changing the live tables preserves that choice. -/
def Compatible : Option image.SwitchLinkControl → Prop
  | some (.Sack ctl) => ctl.trim ≠ none → ctl.pfc = none ∧ ctl.int = none
  | _ => True

@[simp] theorem compatible_unrecorded (control : Option image.SwitchLinkControl) :
    Compatible (unrecorded control) ↔ Compatible control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | port) <;>
    simp [unrecorded, Compatible]

theorem no_high_pause {q : image.SwitchQueueState} {p : image.PfcQueueState}
    (mix : Compatible q.pfc) (paused : pfcOf q.pfc = some p) : waitingPackets q = q.queue.contents := by
  unfold waitingPackets
  cases ctl : q.pfc with
  | none => rfl
  | some c =>
    rw [ctl] at mix paused
    cases c with
    | Trim => cases paused
    | Sack port =>
      have plain : port.trim = none := by
        by_contra present
        have absent := (mix present).1
        change port.pfc = some p at paused
        rw [absent] at paused
        cases paused
      simp [high, plain]
    | _ => rfl

theorem no_high_credit {q : image.SwitchQueueState} {p : image.CreditQueueState}
    (paid : creditOf q.pfc = some p) : waitingPackets q = q.queue.contents := by
  unfold waitingPackets
  cases ctl : q.pfc with
  | none => rfl
  | some c =>
    rw [ctl] at paid
    cases c <;> first | rfl | cases paid

/-- **What the run knows of the order of one switch queue**: its class order under PFC, and
    the service order of its discipline behind the high FIFO. -/
structure Lines (kept : Kept) (cursor : Nat) (waiting : List Seen) : Prop where
  classes : Classes kept cursor waiting
  order : InOrder kept (behind kept waiting)
  controls : ∀ q, kept.queues = [q] → Compatible q.pfc

/-- An arm that keeps the queue and its class order keeps `Classes`, whatever ids it uses. -/
theorem Classes.later {kept kept' : Kept} {cursor : Nat} {later : U64} {waiting : List Seen}
    (lines : Classes kept cursor waiting) (le : cursor ≤ later.val)
    (queues : ∀ q', kept'.queues = [q'] → ∃ q, kept.queues = [q] ∧ q'.pfc = q.pfc)
    (net : kept'.net = kept.net) (order : kept'.order = kept.order) :
    Classes kept' later.val waiting := by
  intro q' control one which
  obtain ⟨q, old, same'⟩ := queues q' one
  obtain ⟨flows, table⟩ := lines q control old (same' ▸ which)
  rw [net, order]
  refine ⟨flows, fun o mem => ?_⟩
  obtain ⟨es, c, eq, rows, names⟩ := table o mem
  exact ⟨es, later, rfl, ⟨rows.valid.advance later (eq ▸ le), rows.read⟩, names⟩

variable {H : Type}

/-- `Lines` at a switch LP. A host's own row covers its queue. -/
def LinedAt : {k : DaysExecutor.NodeKind} → DaysExecutor.RoleState (family (Role H)) k → Prop
  | .host, _ => True
  | .switch, st => EachPort (fun k cursor _ w _ => Lines k cursor w) st

theorem LinedAt.one {st : DaysExecutor.RoleState (family (Role H)) .switch} (one : st.privateState.layout = none) :
    LinedAt st ↔ Lines st.privateState.rest st.privateState.cursor st.privateState.waiting :=
  EachPort.one (P := fun k cursor _ w _ => Lines k cursor w) one

theorem Lines.later {k : Kept} {cursor : Nat} {later : U64} {w : List Seen} (lined : Lines k cursor w)
    (le : cursor ≤ later.val) : Lines k later.val w :=
  ⟨lined.classes.later le (fun q eq => ⟨q, eq, rfl⟩) rfl rfl, lined.order, lined.controls⟩

/-- **Every switch LP's queue is in order, and its class order agrees with it.** Each arm owes
    `LinedAt` of its next state. -/
def Lining (image : DaysExecutor.SimulationImage (family (Role H)))
    (s : DaysExecutor.MachineState (family (Role H))) : Prop :=
  ∀ m ∈ image.nodes, LinedAt (s.localState m)

theorem Lining.step {image : DaysExecutor.SimulationImage (family (Role H))}
    {s : DaysExecutor.MachineState (family (Role H))} {n : DaysExecutor.NodeDescriptor}
    {e : DaysExecutor.Event} {r : DaysExecutor.TransitionResult (family (Role H)) n.kind}
    (lining : Lining image s) (lined : LinedAt r.nextState) :
    Lining image (DaysExecutor.materializeScalarResult image n e r s) := by
  intro m declared
  by_cases eq : m = n
  · subst eq; simpa [DaysExecutor.materializeScalarResult] using lined
  · simpa [DaysExecutor.materializeScalarResult, eq] using lining m declared

/-! ## The shipped reads -/

theorem flow_read {net : image.SimulationImage} {id : U64} {f : image.FlowDescriptor}
    (at' : flowAt net id = some f) : image_flow net id = ok (.Ok f) := by
  unfold flowAt at at'
  split at at'
  · rename_i g run
    cases at'
    cases whole : image_flow net id with
    | ret r => rw [whole] at run; simp only [Result.match.ok] at run; cases run; rfl
    | vis e k => rw [whole] at run; simp [Result.match.vis] at run
    | div => rw [whole] at run; simp [Result.match.div] at run
  · cases at'

theorem size_zero {s : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global} {n : Usize}
    (run : setOps.len s = ok n) : n.val = s.entries.length := by
  simp only [alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.len,
    alloc.collections.btree.set.BTreeSet.len] at run
  split at run
  · cases same run
    rename_i fits
    change (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by
      have := Usize.max_def
      have : 0 < 2 ^ Usize.numBits := Nat.two_pow_pos _
      have same : UScalarTy.Usize.numBits = Usize.numBits := by simp [Usize.numBits]
      rw [same]; omega)
  · simp at run

/-- The sizes of the controller sets, as the shared mask of the PFC row. -/
theorem sizes {sets : Paused}
    (read : ∀ i : Nat, i < 8 → ∃ s n, sets.val[i]? = some s ∧ setOps.len s = ok n) :
    ∃ m, Counts setOps sets m ∧
      ∀ i : Nat, i < 8 → LeanGuard.Days.Semantics.Pfc.eligible m i = openAt sets i := by
  let rows := (List.range 8).map fun i =>
    (i, ((sets.val[i]?).map fun s => s.entries.map (·.val)).getD [])
  have keys : rows.Pairwise fun a b => (a.1 == b.1) = false := by
    refine List.pairwise_map.mpr (List.nodup_range.imp fun ne => ?_)
    simpa using ne
  have look : ∀ i : Nat, i < 8 → (Std.HashMap.ofList rows).getD i [] =
      ((sets.val[i]?).map fun s => s.entries.map (·.val)).getD [] := by
    intro i small
    exact Std.HashMap.getD_ofList_of_mem (k := i) (k' := i) (by simp) keys
      (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩)
  refine ⟨Std.HashMap.ofList rows, ?_, ?_⟩
  · intro i small
    obtain ⟨s, n, at', len⟩ := read i small
    exact ⟨s, n, at', len, by rw [look i small, at', size_zero len]; simp⟩
  · intro i small
    obtain ⟨s, n, at', _⟩ := read i small
    simp [LeanGuard.Days.Semantics.Pfc.eligible, look i small, at', openAt]

theorem mask_reads {sets : Paused} {bits out : Aeneas.Std.Array Bool 8#usize} (p : Usize)
    (run : pfc.reception.mask_loop setOps sets bits p = ok out) :
    ∀ i : Nat, p.val ≤ i → i < 8 → ∃ s n, sets.val[i]? = some s ∧ setOps.len s = ok n := by
  rw [pfc.reception.mask_loop.eq_def] at run
  split at run
  · rename_i small
    have low8 : p.val < 8 := small
    obtain ⟨t, slot, run⟩ := bound run
    obtain ⟨n, len, run⟩ := bound run
    obtain ⟨a, _, run⟩ := bound run
    obtain ⟨p1, add, run⟩ := bound run
    have eq : p1.val = p.val + 1 := by
      obtain ⟨z, ran, val⟩ := Protocols.success (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      cases same (add.symm.trans ran); exact val
    have at' : sets.val[p.val]? = some t := by
      rw [Array.index_usize, Array.getElem?_Usize_eq] at slot
      cases h : sets.val[p.val]? <;> simp [h] at slot; rw [slot]
    intro i low high
    by_cases here : i = p.val
    · subst here; exact ⟨t, n, at', len⟩
    · exact mask_reads p1 run i (by omega) high
  · rename_i big
    intro i low high
    exact absurd (UScalar.lt_equiv .. |>.mpr (show p.val < (8#usize).val from (by
      have : (8#usize).val = 8 := rfl
      omega))) big
termination_by 8 - p.val
decreasing_by omega

theorem idle_reads {sets : Paused} (p : Usize)
    (run : pfc.order.any_paused_loop setOps sets p = ok false) :
    ∀ i : Nat, p.val ≤ i → i < 8 → openAt sets i = true := by
  rw [pfc.order.any_paused_loop.eq_def] at run
  split at run
  · rename_i small
    have low8 : p.val < 8 := small
    obtain ⟨t, slot, run⟩ := bound run
    obtain ⟨n, len, run⟩ := bound run
    split at run
    · cases same run
    rename_i none'
    obtain ⟨p1, add, run⟩ := bound run
    have eq : p1.val = p.val + 1 := by
      obtain ⟨z, ran, val⟩ := Protocols.success (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      cases same (add.symm.trans ran); exact val
    have at' : sets.val[p.val]? = some t := by
      rw [Array.index_usize, Array.getElem?_Usize_eq] at slot
      cases h : sets.val[p.val]? <;> simp [h] at slot; rw [slot]
    have empty : t.entries = [] := by
      have zero : n.val = 0 := by simpa using none'
      exact List.eq_nil_of_length_eq_zero ((size_zero len).symm.trans zero)
    intro i low high
    by_cases here : i = p.val
    · subst here; simp [openAt, at', empty]
    · exact idle_reads p1 run i (by omega) high
  · rename_i big
    intro i low high
    exact absurd (UScalar.lt_equiv .. |>.mpr (show p.val < (8#usize).val from (by
      have : (8#usize).val = 8 := rfl
      omega))) big
termination_by 8 - p.val
decreasing_by omega

/-! ## The choice -/

theorem order_read_at {x : Rust} {slot queue : Usize} {o}
    (run : TransitionState.pfc_order x slot queue = ok o) :
    o = orderAt x.switch_pfc_orders slot.val queue.val := by
  unfold TransitionState.pfc_order at run
  cases orders : x.switch_pfc_orders with
  | none => rw [orders] at run; cases same run; rfl
  | some map =>
    rw [orders] at run
    have find : ∀ es : List ((Usize × Usize) × Order),
        Entries.find (core.borrow.Borrow.Blanket (Usize × Usize)).borrow
          (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (slot, queue) es =
        ok ((es.find? fun e => e.1.1.val = slot.val ∧ e.1.2.val = queue.val).map (·.2)) := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih =>
        obtain ⟨⟨a, b⟩, v⟩ := e
        have step : (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (slot, queue) (a, b) =
            ok ((compare slot.val a.val).then (compare queue.val b.val)) := by
          simp only [Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, bind_ok]
          cases compare slot.val a.val <;> rfl
        rw [Entries.find, show (core.borrow.Borrow.Blanket (Usize × Usize)).borrow (a, b) =
          ok (a, b) from rfl, bind_ok, step, bind_ok]
        by_cases here : a.val = slot.val ∧ b.val = queue.val
        · obtain ⟨one, two⟩ := here
          simp [one, two]
        · have no : (compare slot.val a.val).then (compare queue.val b.val) ≠ .eq := by
            intro eq
            rw [Ordering.then_eq_eq, Nat.compare_eq_eq, Nat.compare_eq_eq] at eq
            exact here ⟨eq.1.symm, by omega⟩
          rw [List.find?_cons_of_neg (by simpa using here), ← ih]
          cases order : (compare slot.val a.val).then (compare queue.val b.val) <;> simp_all
    have run : Entries.find (core.borrow.Borrow.Blanket (Usize × Usize)).borrow
        (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (slot, queue) map.entries =
        ok o := run
    exact same (run.symm.trans (find _))

theorem order_read {x : Rust} {slot queue : Usize} {o} (zero : queue.val = 0)
    (run : TransitionState.pfc_order x slot queue = ok o) :
    o = orderAt x.switch_pfc_orders slot.val := by
  simpa only [zero] using order_read_at run


abbrev readOps :=
  switch.TransitionState.pfc_first_eligible.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultPacketDescriptorExecutionError
abbrev classOps :=
  switch.TransitionState.pfc_first_eligible.closure_1.Insts.CoreOpsFunctionFnPairFlowIdPacketKindResultUsizeExecutionError

/-- A successful decision is one call of `pfc::order::first`. It gets the class
    order only when a class is paused. -/
theorem asked {x : Rust} {node : image.NodeDescriptor} {slot queue : Usize}
    {q : image.SwitchQueueState} {control : image.PfcQueueState} {hit}
    (run : switch.TransitionState.pfc_first_eligible x node slot queue q control = ok (.Ok hit)) :
    ∃ order, (order = none ∨ TransitionState.pfc_order x slot queue = ok order) ∧
      pfc.order.first ringOps Library.queueOps setOps readOps classOps node.id q.queue
        control.paused_by_controller order x.packets x.image = ok (.Ok hit) := by
  unfold switch.TransitionState.pfc_first_eligible at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | false =>
    obtain ⟨result, first, run⟩ := bound run
    cases result with
    | Err e => cases same run
    | Ok p => cases same run; exact ⟨none, .inl rfl, first⟩
  | true =>
    obtain ⟨order, read, run⟩ := bound run
    refine ⟨order, .inr read, ?_⟩
    cases order with
    | none =>
      cases kind : q.scheduler <;> rw [kind] at run
      case Fifo =>
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        simp at run
      all_goals
        obtain ⟨result, first, run⟩ := bound run
        cases result with
        | Err e => cases same run
        | Ok p => cases same run; exact first
    | some order =>
      obtain ⟨result, first, run⟩ := bound run
      cases result with
      | Err e => cases same run
      | Ok p =>
        obtain ⟨⟨left, right⟩, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨r, _, run⟩ := bound run
        cases r with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok val =>
        obtain ⟨cf, again, run⟩ := bound run
        cases same again
        obtain ⟨agree, _, run⟩ := bound run
        cases agree with
        | true => cases same run; exact first
        | false => obtain ⟨_, _, run⟩ := bound run; simp at run

/-- Reading a flow from the image, as the PFC row takes it. -/
def flowOps : FlowRead image.SimulationImage :=
  { FnMutInst :=
      { FnOnceInst := { call_once := image_flow }
        call_mut := fun net id => do let r ← image_flow net id; ok (r, net) }
    call := image_flow }

/-- One queued packet: its payload, and its descriptor and flow. -/
structure Entry (x : Rust) (i : event.PayloadId) (p : image.FlowDescriptor × image.PacketDescriptor) :
    Prop where
  stored : ∃ e, packets x i.val = some e ∧ e.descriptor = p.2
  id : p.2.id = i
  flow : flowAt x.image p.2.flow = some p.1
  classes : p.1.priority.val < 8 ∧ p.1.feedback_priority.val < 8

private theorem each {α β : Type} {P : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, P a b) →
    ∃ out, List.Forall₂ P l out
  | [], _ => ⟨[], .nil⟩
  | a :: l, all => by
    obtain ⟨b, here⟩ := all a List.mem_cons_self
    obtain ⟨out, rest⟩ := each fun c mem => all c (List.mem_cons_of_mem _ mem)
    exact ⟨b :: out, .cons here rest⟩

/-- The seen packets of a queue. -/
def seenOf (x : Rust) (ids : List event.PayloadId) : List Seen :=
  ids.map fun i => ((packets x i.val).map resident).map Resident.seen

theorem entries {x : Rust} {ids : List event.PayloadId} {order : Option Order} {cursor : Nat}
    (named : (seenOf x ids).map (fun x => x.map fun y => y.2.id.val) = (ids.map (·.val)).map some)
    (lined : Lined x.image order cursor (seenOf x ids)) :
    ∃ xs, List.Forall₂ (Entry x) ids xs := by
  refine each fun i mem => ?_
  rw [seenOf, List.map_map, List.map_map] at named
  have here := List.map_inj_left.mp named i mem
  simp only [Function.comp_apply] at here
  cases stored : packets x i.val with
  | none => simp [stored] at here
  | some e =>
    have owned : e.descriptor.id.val = i.val := by simpa [stored, resident, Resident.seen] using here
    obtain ⟨f, look, small⟩ := lined.flows { e.descriptor with ecn_marked := false }
      (List.mem_filterMap.mpr ⟨some (resident e).seen,
        List.mem_map.mpr ⟨i, mem, by simp [stored]⟩, rfl⟩)
    exact ⟨(f, e.descriptor), ⟨e, stored, rfl⟩, UScalar.eq_of_val_eq owned, look, small⟩

theorem seen_packets {x : Rust} {ids : List event.PayloadId}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)} (all : List.Forall₂ (Entry x) ids xs) :
    descriptors (seenOf x ids) = xs.map fun p => { p.2 with ecn_marked := false } := by
  induction all with
  | nil => rfl
  | cons here _ ih =>
    obtain ⟨e, stored, eq⟩ := here.stored
    simp only [seenOf, List.map_cons, descriptors, stored, Option.map_some, List.filterMap_cons] at ih ⊢
    rw [ih, ← eq]; rfl

theorem entry_of {x : Rust} {ids : List event.PayloadId}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)} (all : List.Forall₂ (Entry x) ids xs) :
    ∀ p ∈ xs, ∃ i, Entry x i p := by
  induction all with
  | nil => simp
  | cons here _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, here⟩
    · exact ih p later

theorem described {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    {ids : List event.PayloadId} {xs : List (image.FlowDescriptor × image.PacketDescriptor)}
    (all : List.Forall₂ (Entry x) ids xs) :
    PortQueue.Descriptors readOps flowOps x.packets x.image ids xs := by
  refine ⟨?_, fun p mem => (entry_of all p mem).choose_spec.classes, ?_, ?_⟩
  · clear inv
    induction all with
    | nil => rfl
    | cons here _ ih => rw [List.map_cons, here.id, ih]
  · intro p mem
    obtain ⟨i, here⟩ := entry_of all p mem
    obtain ⟨e, stored, eq⟩ := here.stored
    change resident_packet x.packets p.2.id = _
    unfold resident_packet
    have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
      StoreProof.reads x.packets inv p.2.id
    rw [here.id] at get ⊢
    simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, Option.map_eq_some_iff] at stored
    obtain ⟨r, found, rfl⟩ := stored
    rw [found] at get
    rw [get, ← eq]
    have mapped : core.option.Option.map
        resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor
        (some r) () = ok (some r.descriptor) := by
      simp [core.option.Option.map,
        resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once]
    rw [bind_ok, mapped, bind_ok]
    rfl
  · intro p mem
    obtain ⟨i, here⟩ := entry_of all p mem
    exact flow_read here.flow

theorem classed {x : Rust} {ids : List event.PayloadId}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)} (all : List.Forall₂ (Entry x) ids xs) :
    Classified classOps x.image xs := by
  intro p mem
  obtain ⟨i, here⟩ := entry_of all p mem
  change flow_class x.image p.2.flow p.2.kind = _
  unfold flow_class
  rw [flow_read here.flow]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]

/-- A packet of the queue as the PFC row names it. -/
theorem label (net : image.SimulationImage) (p : image.FlowDescriptor × image.PacketDescriptor)
    (look : flowAt net p.2.flow = some p.1) :
    ((p.2.id.val, (flowAt net p.2.flow).map fun f => Admission.packetClass f p.2.kind) : Nat × Option Nat) =
      ((waiter p).payload, some (waiter p).priority) := by
  rw [look]; rfl

theorem stored {x : Rust} {ids : List event.PayloadId} {order : Option Order} {cursor : Nat}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)} (all : List.Forall₂ (Entry x) ids xs)
    (lined : Lined x.image order cursor (seenOf x ids)) :
    Stored (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) order xs := by
  intro o mem
  obtain ⟨es, c, _, table, same⟩ := lined.table o mem
  refine ⟨es, c, table, ?_⟩
  rw [seen_packets all, List.map_map] at same
  have labels : (xs.map ((fun d : image.PacketDescriptor =>
        (d.id.val, (flowAt x.image d.flow).map fun f => Admission.packetClass f d.kind)) ∘
        fun p => { p.2 with ecn_marked := false })) =
      (xs.map waiter).map fun w => (w.payload, some w.priority) := by
    rw [List.map_map]
    refine List.map_congr_left fun p mem => ?_
    obtain ⟨i, here⟩ := entry_of all p mem
    exact label x.image p here.flow
  rw [labels] at same
  have inj : Function.Injective fun w : Waiting => (w.payload, some w.priority) := by
    intro a b eq
    cases a; cases b; simp_all
  refine (List.map_injective_iff.mpr inj) ?_
  rw [List.map_map]; exact same

theorem class_small (p : image.FlowDescriptor × image.PacketDescriptor)
    (small : p.1.priority.val < 8 ∧ p.1.feedback_priority.val < 8) : (waiter p).priority < 8 := by
  obtain ⟨c, _, eq, _, which⟩ := Admission.packet_priority_refines p.1 p.2.kind
  change Admission.packetClass p.1 p.2.kind < 8
  rw [← eq]
  rcases which with rfl | rfl
  · exact small.1
  · exact small.2

theorem find_at {α : Type} {p : α → Bool} : ∀ {l : List α} {a : α}, l.find? p = some a →
    l[(l.takeWhile fun b => !p b).length]? = some a
  | [], _, found => by cases found
  | b :: l, a, found => by
    cases here : p b with
    | true => rw [List.find?_cons_of_pos here] at found; simpa [List.takeWhile, here] using found
    | false =>
      rw [List.find?_cons_of_neg (by simp [here])] at found
      simpa [List.takeWhile, here] using find_at found

/-- **The decision under PFC is the specification's**: the first queued packet
    whose class is not paused, with its position. -/
theorem first_open_at {x : Rust} {node : image.NodeDescriptor} {slot queue : Usize}
    {q : image.SwitchQueueState} {control : image.PfcQueueState} {first reads} {cursor : Nat}
    (run : switch.TransitionState.pfc_first_eligible x node slot queue q control =
      ok (.Ok (first, reads)))
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders slot.val queue.val) cursor (seenOf x q.queue.contents)) :
    first.map (·.2.val) =
      firstOpen x.image control.paused_by_controller (seenOf x q.queue.contents) ∧
      ∀ hit, first = some hit → q.queue.contents[hit.1.val]? = some hit.2 := by
  obtain ⟨order, which, run⟩ := asked run
  obtain ⟨xs, all⟩ := entries named lined
  have kept : Stored (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) order xs := by
    rcases which with rfl | read
    · intro v mem; cases mem
    · rw [order_read_at read]; exact stored all lined
  -- Read the queue's head, then the sizes of the controller sets.
  have ids := described inv all
  have looked := run
  simp only [pfc.order.first] at looked
  obtain ⟨head, front, looked⟩ := bound looked
  have front' : head = q.queue.contents.head? := by
    cases h : q.queue.contents.head? <;>
      simp_all [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head,
        alloc.collections.vec_deque.VecDeque.front, core.option.OptionShared0T.copied]
  cases content : q.queue.contents with
  | nil =>
    rw [front', content] at looked
    cases same looked
    exact ⟨rfl, fun _ no => by cases no⟩
  | cons i rest =>
    rw [front', content] at looked
    obtain ⟨blocked, any, looked⟩ := bound looked
    rw [← content]
    cases blocked with
    | false =>
      cases same looked
      have free := idle_reads 0#usize any
      refine ⟨?_, fun hit is => by cases is; rw [content]; rfl⟩
      rw [firstOpen, seen_packets all]
      rw [content] at all
      cases all with
      | cons here later =>
        rename_i p xs
        have clear : ((flowAt x.image p.2.flow).all fun f =>
            openAt control.paused_by_controller (Admission.packetClass f p.2.kind)) = true := by
          rw [here.flow]
          exact free _ (Nat.zero_le _) (class_small p here.classes)
        rw [List.map_cons, List.find?_cons_of_pos (by exact clear)]
        simp [here.id]
    | true =>
      have looked : pfc.order.paused ringOps Library.queueOps setOps readOps classOps node.id q.queue
          control.paused_by_controller order x.packets x.image = ok (.Ok (first, reads)) := looked
      unfold pfc.order.paused at looked
      obtain ⟨⟨left, right⟩, cut, looked⟩ := bound looked
      obtain ⟨_, _, looked⟩ := bound looked
      obtain ⟨bits, masked, _⟩ := bound looked
      have fits : q.queue.contents.length ≤ Usize.max := by
        by_contra long
        simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.slices,
          alloc.collections.vec_deque.VecDeque.as_slices, long] at cut
      obtain ⟨m, counts, gates⟩ := sizes fun i small => mask_reads 0#usize masked i (Nat.zero_le _) small
      obtain ⟨hit, reads', ran, choice, _⟩ :=
        first_refines (Library.deque q.queue fits) ids (classed all) counts rings kept node.id
      cases same (run.symm.trans ran)
      refine ⟨?_, fun hit is => ?_⟩
      swap
      · subst is
        have choice : some (hit.1.val, hit.2.val) = _ := choice
        obtain ⟨w, found, eq⟩ := Option.map_eq_some_iff.mp choice.symm
        have at' := find_at found
        obtain ⟨pos, same⟩ := Prod.mk.inj eq
        rw [Nat.zero_add] at pos
        rw [pos, List.getElem?_map] at at'
        obtain ⟨p, at2, rfl⟩ := Option.map_eq_some_iff.mp at'
        obtain ⟨fits', here⟩ := List.getElem?_eq_some_iff.mp at2
        have long := all.length_eq
        have entry := all.get (i := hit.1.val) (by omega) fits'
        rw [List.getElem?_eq_getElem (by omega)]
        have entry' := entry.id
        simp only [List.get_eq_getElem, here] at entry'
        exact congrArg some (entry'.symm.trans (UScalar.eq_of_val_eq same))
      have picked := congrArg (Option.map Prod.snd) choice
      rw [Option.map_map, Option.map_map] at picked
      rw [firstOpen, seen_packets all]
      refine Eq.trans (by simpa [Function.comp_def] using picked) ?_
      rw [List.find?_map, Option.map_map]
      have agree : ∀ p ∈ xs, LeanGuard.Days.Semantics.Pfc.eligible m (waiter p).priority =
          (flowAt x.image p.2.flow).all fun f =>
            openAt control.paused_by_controller (Admission.packetClass f p.2.kind) := by
        intro p mem
        obtain ⟨i, here⟩ := entry_of all p mem
        rw [here.flow, gates _ (class_small p here.classes)]
        rfl
      have found : xs.find? (fun p => LeanGuard.Days.Semantics.Pfc.eligible m (waiter p).priority) =
          xs.find? (fun p => (flowAt x.image p.2.flow).all fun f =>
            openAt control.paused_by_controller (Admission.packetClass f p.2.kind)) :=
        List.find?_congr agree
      rw [found]
      rfl



theorem first_open {x : Rust} {node : image.NodeDescriptor} {slot queue : Usize}
    {q : image.SwitchQueueState} {control : image.PfcQueueState} {first reads} {cursor : Nat}
    (run : switch.TransitionState.pfc_first_eligible x node slot queue q control =
      ok (.Ok (first, reads))) (zero : queue.val = 0)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders slot.val) cursor (seenOf x q.queue.contents)) :
    first.map (·.2.val) =
      firstOpen x.image control.paused_by_controller (seenOf x q.queue.contents) ∧
      ∀ hit, first = some hit → q.queue.contents[hit.1.val]? = some hit.2 := by
  apply first_open_at run inv named
  rw [zero]
  exact lined

theorem chosen {x : Rust} {node : image.NodeDescriptor} {slot queue : Usize}
    {q : image.SwitchQueueState} {control : image.PfcQueueState} {first reads} {cursor : Nat}
    (run : switch.TransitionState.pfc_first_eligible x node slot queue q control =
      ok (.Ok (first, reads))) (zero : queue.val = 0)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders slot.val) cursor (seenOf x q.queue.contents)) :
    first.map (·.2.val) = firstOpen x.image control.paused_by_controller (seenOf x q.queue.contents) :=
  (first_open run zero inv named lined).1

end DispatchProof.SwitchArm
