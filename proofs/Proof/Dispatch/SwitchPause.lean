import Proof.Dispatch.SwitchReady
import Proof.Dispatch.ControlFrame
import Proof.Dispatch.PfcChoice

/-! # What `switch_tx_ready` does at a PFC port that serves its head

A PFC port serves the first packet whose class is not paused. The start takes
the packet out of the monitor of its incoming link and out of the class order.
When the occupancy falls to the resume threshold, the port sends a resume frame. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf forward onward pathOf pathVia decodes Paths without shown_erase link_found flow_found
  forward_of positioned behind_found begun)
open PfcControl
open ControlFrame (result frameOf)

/-! ## The class order -/

private theorem compared (slot a queue b : Usize) :
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (slot, queue) (a, b) =
      ok ((compare slot.val a.val).then (compare queue.val b.val)) := by
  simp only [Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, bind_ok]
  cases compare slot.val a.val <;> rfl

/-- The entries around the one of `(slot, queue)`. -/
theorem split_at {slot queue : Usize} {es : List ((Usize × Usize) × Order)} {found}
    (run : Entries.split (core.borrow.Borrow.Blanket (Usize × Usize)).borrow
      (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (slot, queue) es = ok found) :
    match found with
    | none => ∀ e ∈ es, ¬(e.1.1.val = slot.val ∧ e.1.2.val = queue.val)
    | some (front, k, o, rest) => es = front ++ (k, o) :: rest ∧ k.1.val = slot.val ∧ k.2.val = queue.val ∧
        ∀ e ∈ front, ¬(e.1.1.val = slot.val ∧ e.1.2.val = queue.val) := by
  induction es generalizing found with
  | nil => cases same run; intro e mem; cases mem
  | cons e es ih =>
    obtain ⟨⟨a, b⟩, v⟩ := e
    rw [Entries.split, show (core.borrow.Borrow.Blanket (Usize × Usize)).borrow (a, b) =
      ok (a, b) from rfl, bind_ok, compared, bind_ok] at run
    have eq : (compare slot.val a.val).then (compare queue.val b.val) = .eq ↔
        a.val = slot.val ∧ b.val = queue.val := by
      rw [Ordering.then_eq_eq, Nat.compare_eq_eq, Nat.compare_eq_eq]
      exact and_congr eq_comm eq_comm
    cases order : (compare slot.val a.val).then (compare queue.val b.val)
    case eq =>
      rw [order] at run
      cases same run
      obtain ⟨one, two⟩ := eq.mp order
      exact ⟨rfl, one, two, fun _ mem => by cases mem⟩
    all_goals
      rw [order] at run
      have no : ¬(a.val = slot.val ∧ b.val = queue.val) := fun is => by rw [eq.mpr is] at order; cases order
      obtain ⟨f, step, run⟩ := bound run
      have := ih step
      cases f with
      | none =>
        cases same run
        exact List.forall_mem_cons.mpr ⟨no, this⟩
      | some g =>
        obtain ⟨front, k, o, rest⟩ := g
        cases same run
        obtain ⟨rfl, one, two, none'⟩ := this
        exact ⟨rfl, one, two, List.forall_mem_cons.mpr ⟨no, none'⟩⟩

/-- **`entry_mut` lends the order of one queue** and stores what comes back. -/
theorem lent {orders : Option scalar.PfcClassOrders} {slot queue : Usize} {o back}
    (zero : queue.val = 0) (run : scalar.PfcClassOrders.entry_mut orders slot queue = ok (o, back)) :
    o = orderAt orders slot.val ∧
      ∀ o', o'.isSome = o.isSome → orderAt (back o') slot.val = o' ∧
        ∀ i, i ≠ slot.val → orderAt (back o') i = orderAt orders i := by
  unfold scalar.PfcClassOrders.entry_mut at run
  cases orders with
  | none =>
    cases same run
    refine ⟨rfl, fun o' none' => ?_⟩
    cases o' with
    | none => exact ⟨rfl, fun _ _ => rfl⟩
    | some _ => cases none'
  | some map =>
    dsimp only at run
    obtain ⟨⟨o1, back1⟩, get, run⟩ := bound run
    cases same run
    unfold alloc.collections.btree.map.BTreeMap.get_mut at get
    obtain ⟨found, split, get⟩ := bound get
    have parts := split_at split
    cases found with
    | none =>
      cases same get
      have absent : orderAt (some map) slot.val = none := by
        simp only [orderAt, Option.bind_some, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
        intro e mem
        rw [← zero]; exact parts e mem
      refine ⟨absent.symm, fun o' none' => ?_⟩
      cases o' with
      | none => exact ⟨absent, fun _ _ => rfl⟩
      | some _ => cases none'
    | some g =>
      obtain ⟨front, k, v, rest⟩ := g
      cases same get
      obtain ⟨whole, one, two, skip⟩ := parts
      have find : ∀ (v' : Order) (i : Nat), (front ++ (k, v') :: rest).find?
          (fun e => decide (e.1.1.val = i ∧ e.1.2.val = 0)) =
          if i = slot.val then some (k, v') else
            (front.find? fun e => decide (e.1.1.val = i ∧ e.1.2.val = 0)).or
              (rest.find? fun e => decide (e.1.1.val = i ∧ e.1.2.val = 0)) := by
        intro v' i
        rw [List.find?_append]
        split
        · rename_i here; subst here
          rw [List.find?_eq_none.mpr (fun e mem => by simpa [zero] using skip e mem), Option.none_or,
            List.find?_cons_of_pos (by simp [one, two, zero])]
        · rename_i other
          rw [List.find?_cons_of_neg (by simp only [decide_eq_true_eq, one]; exact fun h => other h.1.symm)]
      refine ⟨?_, fun o' some' => ?_⟩
      · simp only [orderAt, Option.bind_some, whole, find, ite_true, Option.map_some]
      · cases o' with
        | none => cases some'
        | some v' =>
          refine ⟨by simp only [orderAt, Option.bind_some, find, ite_true, Option.map_some], fun i other => ?_⟩
          simp only [orderAt, Option.bind_some, whole, find, other, ite_false]

/-! ## The class and the incoming link -/

/-- The class of a packet, and the link over which it came to the port. -/
def laneOf (net : image.SimulationImage) (via : Option spray.DecodedPath) (egress : event.LinkId)
    (packet : image.PacketDescriptor) : Option (Usize × Option event.LinkId) :=
  (flowOf net packet.flow).bind fun f =>
    let route := match via with
      | some path => path.links.val.take path.len.val
      | none => if forward packet.kind then f.route.val else f.reverse_route.val
    let at' := route.idxOf egress
    (result do
      let i ← image.FlowDescriptor.packet_priority f packet.kind
      lift (core.convert.num.FromUsizeU8.from i)).map fun lane =>
      (lane, if 0 < at' ∧ at' < route.length then route[at' - 1]? else none)

theorem step_lane {SPRAY : Bool} {x : Rust} {packet : image.PacketDescriptor} {egress : event.LinkId}
    {step : scalar.PacketStep} {way : Option spray.DecodedPath}
    (run : scalar.TransitionState.packet_step SPRAY x packet egress = ok (.Ok step))
    (choice : decodes SPRAY x packet = ok way) :
    laneOf x.image way egress packet = some (step.class, step.incoming) := by
  unfold scalar.TransitionState.packet_step at run
  obtain ⟨r, look, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨f, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  dsimp only at run
  -- Every route runs the same text.
  have tail : ∀ {route : Slice event.LinkId} {j : Usize} {c : Usize},
      scalar.link_position route egress = ok j →
      Leads (do
        if j > 0#usize then
          let len := Slice.len route
          if j < len then
            let k ← j - 1#usize
            let before ← Slice.index_usize route k
            let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
            ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
              { «class» := c, incoming := some before, target := t })
          else
            let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
            ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
              { «class» := c, incoming := none, target := t })
        else
          let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
          ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
              { «class» := c, incoming := none, target := t }))
        fun out => out = .Ok step → step.class = c ∧ step.incoming =
          if 0 < route.val.idxOf egress ∧ route.val.idxOf egress < route.val.length then
            route.val[route.val.idxOf egress - 1]? else none := by
    intro route j c found out run same'
    subst same'
    have place := positioned found
    have last : ∀ {i : Option event.LinkId}, (do
        let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
        ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
          { «class» := c, incoming := i, target := t })) = ok (.Ok step) → step.class = c ∧ step.incoming = i := by
      intro i run
      obtain ⟨t', _, run⟩ := bound run
      cases same run
      exact ⟨rfl, rfl⟩
    rw [← place]
    dsimp only at run
    split at run
    · rename_i pos
      have pos : 0 < j.val := by simpa [UScalar.lt_equiv] using pos
      split at run
      · rename_i small
        have small : j.val < route.val.length := by simpa [UScalar.lt_equiv] using small
        obtain ⟨k, sub, run⟩ := bound run
        obtain ⟨before, read, run⟩ := bound run
        obtain ⟨cls, inc⟩ := last run
        refine ⟨cls, inc.trans ?_⟩
        rw [ite_eq_left ⟨pos, small⟩]
        have index : k.val = j.val - 1 := by
          obtain ⟨z, ran, val⟩ := Protocols.success (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
          cases same (sub.symm.trans ran); scalar_tac
        rw [← index]
        rw [Slice.index_usize, Slice.getElem?_Usize_eq] at read
        cases h : route.val[k.val]? <;> simp [h] at read; rw [read]
      · rename_i big
        have big : ¬j.val < route.val.length := by simpa [UScalar.lt_equiv] using big
        obtain ⟨cls, inc⟩ := last run
        exact ⟨cls, inc.trans (ite_eq_right fun h => big h.2).symm⟩
    · rename_i zero
      have zero : ¬0 < j.val := by simpa [UScalar.lt_equiv] using zero
      obtain ⟨cls, inc⟩ := last run
      exact ⟨cls, inc.trans (ite_eq_right fun h => zero h.1).symm⟩
  have whole : ∀ {path : alloc.vec.Vec event.LinkId} {route : Slice event.LinkId},
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice event.LinkId) path () = ok route →
      route.val = path.val := by
    intro path route read
    simp [alloc.vec.Vec.index] at read
    rw [← read]; rfl
  have plain : ∀ {b : Bool} {route : Slice event.LinkId} {i : U8} {c : Usize},
      image.PacketKind.travels_forward packet.kind = ok b →
      route.val = (if b then f.route.val else f.reverse_route.val) →
      image.FlowDescriptor.packet_priority f packet.kind = ok i →
      lift (core.convert.num.FromUsizeU8.from i) = ok c →
      (step.class = c ∧ step.incoming =
        if 0 < route.val.idxOf egress ∧ route.val.idxOf egress < route.val.length then
          route.val[route.val.idxOf egress - 1]? else none) →
      laneOf x.image none egress packet = some (step.class, step.incoming) := by
    rintro b route i c data which prio cast ⟨rfl, inc⟩
    simp only [laneOf, flow_found look, Option.bind_some, forward_of data, ← which, prio, bind_ok, cast,
      ControlFrame.result_ok, Option.map_some, inc]
  cases SPRAY with
  | false =>
    cases same choice
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b, data, run⟩ := bound run
    cases b with
    | true =>
      simp only [ite_true] at run
      obtain ⟨route, read, run⟩ := bound run
      obtain ⟨j, found, run⟩ := bound run
      obtain ⟨i, prio, run⟩ := bound run
      obtain ⟨c, cast, run⟩ := bound run
      exact plain data (by simpa using whole read) prio cast (tail found (c := c) _ run rfl)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨route, read, run⟩ := bound run
      obtain ⟨j, found, run⟩ := bound run
      obtain ⟨i, prio, run⟩ := bound run
      obtain ⟨c, cast, run⟩ := bound run
      exact plain data (by simpa using whole read) prio cast (tail found (c := c) _ run rfl)
  | true =>
    simp only [ite_true] at run
    obtain ⟨way', look', run⟩ := bound run
    obtain rfl : way' = way := by
      have : decodes true x packet = ok way' := by simpa only [decodes, ite_true] using look'
      exact same (this.symm.trans choice)
    cases way' with
    | none =>
      obtain ⟨b, data, run⟩ := bound run
      cases b with
      | true =>
        simp only [ite_true] at run
        obtain ⟨route, read, run⟩ := bound run
        obtain ⟨j, found, run⟩ := bound run
        obtain ⟨i, prio, run⟩ := bound run
        obtain ⟨c, cast, run⟩ := bound run
        exact plain data (by simpa using whole read) prio cast (tail found (c := c) _ run rfl)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨route, read, run⟩ := bound run
        obtain ⟨j, found, run⟩ := bound run
        obtain ⟨i, prio, run⟩ := bound run
        obtain ⟨c, cast, run⟩ := bound run
        exact plain data (by simpa using whole read) prio cast (tail found (c := c) _ run rfl)
    | some path =>
      obtain ⟨n, cut', run⟩ := bound run
      cases same cut'
      obtain ⟨route, cut, run⟩ := bound run
      have cut : route.val = path.links.val.take path.len.val := by
        change (if (UScalar.cast .Usize path.len).val ≤ path.links.to_slice.length then
          ok (Slice.from (path.links.to_slice.val.slice 0 (UScalar.cast .Usize path.len).val) _) else fail .panic) =
            ok route at cut
        split at cut
        · cases same cut; simp [List.slice, Array.to_slice, Slice.from_val]
        · simp at cut
      obtain ⟨j, found, run⟩ := bound run
      obtain ⟨i, prio, run⟩ := bound run
      obtain ⟨c, cast, run⟩ := bound run
      obtain ⟨rfl, inc⟩ := tail found (c := c) _ run rfl
      simp only [laneOf, flow_found look, Option.bind_some, ← cut, prio, bind_ok, cast,
        ControlFrame.result_ok, Option.map_some, inc]

/-! ## The monitor -/

abbrev Signals := PfcControl.Threshold.Signals

/-- **The monitor of the incoming link when a packet leaves the queue**: the
    shipped drain of its class. `none` if the packet's bytes are not there. -/
def settle (p : image.PfcQueueState) (parent : event.Event) (packet : image.PacketDescriptor)
    (lane : Usize) (incoming : Option event.LinkId) : Option (Signals × image.PfcQueueState) :=
  (result do
    let (ports, back) ← lift (alloc.vec.Vec.deref_mut p.ingresses)
    let (watch, write) ← scalar.pfc.egress.monitor ports incoming
    let t ← scalar.pfc.egress.trigger parent 0#u64 packet lane
    let (r, watch') ← scalar.pfc.threshold.drain watch t
    match r with
    | .Ok signals => ok (some (signals, { p with ingresses := back (write watch') }))
    | .Err _ => ok none).join

/-- The class order after the oldest packet of the class left. -/
def dequeued (order : Option Order) (lane : Usize) : Option Order :=
  order.map fun o => match result (scalar.pfc.order.PfcClassOrder.pop ringOps o lane) with
    | some (_, o') => o'
    | none => o

/-- **What the shipped start does to the queue and its monitor.** -/
theorem egress_started {T : Type} {work : core.ops.function.FnOnce T
      (Library.Ids × event.PayloadId) (core.result.Result Unit scalar.ExecutionError)}
    {p : image.PfcQueueState} {ports : Slice image.PfcIngressState} {back}
    {parent : event.Event} {slot : U64} {sel : scalar.PfcSelection} {order : Option Order} {bytes : U64}
    {b' : scalar.pfc.egress.Buffer Ring}
    {queue left : Library.Ids} {busy busy' : Option event.PayloadId} {payload : event.PayloadId} {update} {ctx : T}
    (open' : lift (alloc.vec.Vec.deref_mut p.ingresses) = ok (ports, back)) (zero : slot = 0#u64)
    (run : scalar.pfc.egress.start ringOps Library.queueOps work parent slot sel ⟨ports, order, bytes⟩
      queue busy ctx = ok (.Ok (payload, update), b', left, busy')) :
    queue.contents[sel.position.val]? = some payload ∧
      left.contents = queue.contents.eraseIdx sel.position.val ∧ busy' = some payload ∧
      settle p parent sel.packet sel.priority sel.incoming_link =
        some (update, { p with ingresses := back b'.ingresses }) ∧
      b'.order = dequeued order sel.priority ∧
      U64.checked_sub bytes sel.packet.size_bytes = some b'.bytes := by
  subst zero
  unfold scalar.pfc.egress.start at run
  obtain ⟨⟨o, q1⟩, take, run⟩ := bound run
  simp only [
    alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove,
    alloc.collections.vec_deque.VecDeque.remove] at take
  cases at' : queue.contents[sel.position.val]? with
  | none =>
    simp only [at'] at take
    cases same take
    obtain ⟨_, no, run⟩ := bound run
    cases same no
    stopped run
  | some first =>
  simp only [at'] at take
  cases same take
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  obtain ⟨r1, _, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨⟨o1, write⟩, watch, run⟩ := bound run
  obtain ⟨t, trig, run⟩ := bound run
  obtain ⟨⟨r2, o2⟩, drain, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨signals, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  have settled : settle p parent sel.packet sel.priority sel.incoming_link =
      some (signals, { p with ingresses := back (write o2) }) := by
    dsimp only at watch
    simp only [settle, open', bind_ok, uncurry, watch, trig, drain, ControlFrame.result_ok, Option.join_some]
  dsimp only at run
  simp only [lift, bind_ok] at run
  cases less : U64.checked_sub bytes sel.packet.size_bytes with
  | none => rw [less] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some n =>
  rw [less] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  cases order with
  | none =>
    cases same run
    exact ⟨rfl, rfl, rfl, settled, rfl, rfl⟩
  | some o =>
    dsimp only at run
    obtain ⟨⟨served, o'⟩, pop, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    exact ⟨rfl, rfl, rfl, settled, by simp [dequeued, pop], rfl⟩

/-! ## The discipline -/

/-- **What the monitors do when the packet at position `i` leaves**: its class, the
    frame to send, and the monitors after it. -/
def drained (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Option (Usize × Signals × image.PfcQueueState) :=
  match kept.queues with
  | [q] => do
    let p ← pfcOf q.pfc
    let (_, d) ← seen[i]?.join
    let egress ← q.egress_link
    let (lane, incoming) ← laneOf kept.net (via d.id) egress d
    let (u, p') ← settle p parent d lane incoming
    return (lane, u, p')
  | _ => none

/-- What a start changes at a PFC port, besides its own discipline. The second
    case does not arise in a call that returns. -/
def draining (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) : Kept :=
  match kept.queues, drained via kept seen i parent with
  | [q], some (lane, _, p) => { leaving kept seen i with
      queues := [{ q with pfc := withPfc q.pfc p }], order := dequeued kept.order lane }
  | _, _ => { leaving kept seen i with order := none }

/-- The frame that a start sends at a PFC port. -/
def resumes (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) (first : U64) :
    Option (Recorded × image.PacketDescriptor) :=
  (drained via kept seen i parent).bind fun d => frameOf kept.net d.2.1.1 parent first

/-- **A PFC port that serves its head**: the first packet whose class is not paused leaves. -/
def openHeads (via : Paths) : Policy where
  pick kept queue seen := match kept.queues with
    | [q] => (pfcOf q.pfc).bind fun p => (firstOpen kept.net p.paused_by_controller seen).map queue.idxOf
    | _ => none
  start := draining via
  sends := resumes via
  owes kept seen i parent := (drained via kept seen i parent).isSome = true

theorem step_way {SPRAY : Bool} {x : Rust} {packet : image.PacketDescriptor} {egress : event.LinkId}
    {step : scalar.PacketStep} (run : scalar.TransitionState.packet_step SPRAY x packet egress = ok (.Ok step)) :
    ∃ way, decodes SPRAY x packet = ok way := by
  cases SPRAY with
  | false => exact ⟨none, rfl⟩
  | true =>
    unfold scalar.TransitionState.packet_step at run
    obtain ⟨r, look, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨f, rfl, run⟩ | ⟨e, rfl, run⟩
    swap
    · failed run
    dsimp only at run
    simp only [ite_true] at run
    obtain ⟨way, look', run⟩ := bound run
    exact ⟨way, by simpa only [decodes, ite_true] using look'⟩

/-! A new PFC state changes no other part of the link control. -/

theorem high_withPfc {control : Option image.SwitchLinkControl} {p : image.PfcQueueState} (which : pfcOf control = some p)
    (p' : image.PfcQueueState) : high (withPfc control p') = high control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | cases which

theorem optionsOf_withPfc {control : Option image.SwitchLinkControl} {p : image.PfcQueueState} (which : pfcOf control = some p)
    (p' : image.PfcQueueState) : optionsOf (withPfc control p') = optionsOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | cases which

theorem tuningOf_withPfc {q q' : image.SwitchQueueState} {p : image.PfcQueueState} (which : pfcOf q.pfc = some p)
    (p' : image.PfcQueueState) (mark : q'.drop_mark = q.drop_mark := by rfl) (pfc : q'.pfc = withPfc q.pfc p' := by rfl) :
    tuningOf q' = tuningOf q := by
  unfold tuningOf
  rw [mark, pfc, pfcOf_with, which]
  revert which
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> intro which <;> first | rfl | cases which

theorem compatible_withPfc {control : Option image.SwitchLinkControl} {p : image.PfcQueueState} (mix : SwitchArm.Compatible control)
    (which : pfcOf control = some p) (p' : image.PfcQueueState) : SwitchArm.Compatible (withPfc control p') := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | port) <;> try exact trivial
  intro some'
  exact absurd ((mix some').1.symm.trans which) nofun

/-- PFC excludes a high FIFO. -/
theorem high_pause {control : Option image.SwitchLinkControl} {p : image.PfcQueueState} (mix : SwitchArm.Compatible control)
    (which : pfcOf control = some p) : high control = [] := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> try rfl
  · cases which
  · exact absurd ((mix nofun).1.symm.trans which) nofun

variable {H : Type} {sentBits : SentBits}

/-- **What `serve_first` does**: the call of `serve` at a PFC port that serves its head. -/
theorem served_first {HPCC SPRAY : Bool} {via : Paths} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
    {p : image.PfcQueueState} {served : Option scalar.switch.ServedPacket} {cursor : Nat}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (lone : s.queues.val = [q])
    (zero : port.queue_slot.val = 0) (egress : q.egress_link = some port.egress_link)
    (low : high q.pfc = []) (which : pfcOf q.pfc = some p) (known : Telemetric HPCC q.pfc) (unique : q.queue.contents.Nodup)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders port.state_slot.val) cursor (seenOf x q.queue.contents))
    (chose : Chosen SPRAY via x (q.queue.contents.map (·.val)))
    (run : scalar.switch.TransitionState.serve_first HPCC SPRAY x node parent port = ok (.Ok served, y)) :
    let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s
    q.in_service = none ∧ Serving SPRAY x y port.state_slot.val s q port.egress_link
      ((openHeads via).pick R.rest R.queue (seenIn x R.queue)) (fun i u q' =>
        (openHeads via).start R.rest (seenIn x R.queue) i parent =
          { leaving R.rest (seenIn x R.queue) i with
            queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val } ∧
        (∀ first, (openHeads via).sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) ∧
        (openHeads via).owes R.rest (seenIn x R.queue) i parent)
      served := by
  intro R
  have queueR : R.queue = q.queue.contents.map (·.val) := by simp [R, row, Row.queue, portRow, lone, waits_low low]
  have queues : R.rest.queues = [erase q] := by simp [R, row, lone]
  have control : pfcOf (erase q).pfc = some p := (pfcOf_unrecorded q.pfc).trans which
  have seen : seenIn x R.queue = seenOf x q.queue.contents := by
    rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  have choice : (openHeads via).pick R.rest R.queue (seenIn x R.queue) =
      (firstOpen x.image p.paused_by_controller (seenOf x q.queue.contents)).map R.queue.idxOf := by
    simp only [openHeads, queues, control, Option.bind_some, seen]; rfl
  rw [choice]
  unfold scalar.switch.TransitionState.serve_first at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  rw [pfc_read known, which, bind_ok] at run
  dsimp only at run
  obtain ⟨r, first, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨hit, reads⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨eligible, placed⟩ := first_open first zero store named lined
  obtain ⟨probe, _, run⟩ := bound run
  obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain rfl : q = q0 := by
    rw [lone, zero] at atQueue; simpa using atQueue
  have fresh : ∀ z, (putQueue z).val = [z] := by
    intro z; rw [writeQueue, lone, zero]; rfl
  obtain ⟨⟨r, wake⟩, claim, run⟩ := bound run
  unfold scalar.pfc.egress.claim at claim
  cases free : q.in_service with
  | some id =>
    simp only [free, core.option.Option.is_some, Option.isSome_some, ite_true] at claim
    cases same claim
    stopped run
  | none =>
  refine ⟨rfl, ?_⟩
  simp only [free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at claim
  cases same claim
  kept run
  cases hit with
  | none =>
    cases same run
    have eligible : none = firstOpen _ _ _ := eligible
    exact ⟨by rw [← eligible]; rfl, _, _, by rw [fresh, lone]; rfl, rfl, rfl, writeState _⟩
  | some hit =>
  obtain ⟨position, payload⟩ := hit
  have at' : q.queue.contents[position.val]? = some payload := placed _ rfl
  have eligible : some payload.val = firstOpen _ _ _ := eligible
  dsimp only at run
  obtain ⟨⟨r, ps⟩, start, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok packet =>
  have start' : scalar.TransitionState.start_transmission x parent.target payload =
      ok (.Ok packet, { x with packets := ps }) := by
    unfold scalar.TransitionState.start_transmission; rw [start, bind_ok]; rfl
  obtain ⟨e, stored, rfl, named', _, inv, table⟩ := begun store start'
  have lengths := HostArm.begun_saved store start'
  kept run
  obtain ⟨r, step, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok step' =>
  kept run
  dsimp only at run
  obtain ⟨way, decoded⟩ := step_way step
  have lane := step_lane step decoded
  obtain ⟨⟨s2, putState2⟩, readState2, run⟩ := bound run
  obtain ⟨⟨q2, putQueue2⟩, readQueue2, run⟩ := bound run
  obtain ⟨atState2, writeState2⟩ := taken readState2
  obtain ⟨atQueue2, writeQueue2⟩ := taken readQueue2
  have fits := (List.getElem?_eq_some_iff.mp read).1
  rw [writeState, List.getElem?_set_self fits] at atState2
  obtain rfl := Option.some.inj atState2
  rw [fresh, zero] at atQueue2
  obtain rfl : _ = q2 := by simpa using atQueue2
  have fresh2 : ∀ z, (putQueue2 z).val = [z] := by
    intro z; rw [writeQueue2, fresh, zero]; rfl
  obtain ⟨⟨o1, putPfc⟩, pfcOf', run⟩ := bound run
  dsimp only at pfcOf'
  obtain ⟨rfl, putPfc'⟩ := pfc_lent known which pfcOf'
  dsimp only at run
  obtain ⟨slot, cast, run⟩ := bound run
  obtain ⟨⟨ports, putPorts⟩, open', run⟩ := bound run
  obtain ⟨⟨o2, putOrder⟩, entry, run⟩ := bound run
  obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
  obtain ⟨⟨b, putByte⟩, readByte, run⟩ := bound run
  obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
  obtain ⟨atByte, writeByte⟩ := taken readByte
  obtain ⟨ordered, put⟩ := lent zero entry
  subst ordered
  obtain ⟨⟨r, b1, left, busy⟩, begin', run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨payload', update⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  have slot0 : slot = 0#u64 := by
    cases same cast
    exact UScalar.eq_of_val_eq (by simp [zero])
  obtain ⟨again, rest, busy', settled, order', less⟩ := egress_started open' slot0 begin'
  obtain rfl : payload = payload' := Option.some.inj (at'.symm.trans again)
  subst busy'
  cases same run
  have waits : R.queue[position.val]? = some payload.val := by rw [queueR, List.getElem?_map, at']; rfl
  have member : payload.val ∈ R.queue := List.mem_of_getElem? waits
  have way' : way = via e.descriptor.id := chose _ (queueR ▸ member) e stored way decoded
  have seenAt : (seenIn x R.queue)[position.val]? = some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
    simp only [seenIn, List.getElem?_map, waits, Option.map_some, stored]; rfl
  have out : drained via R.rest (seenIn x R.queue) position.val parent =
      some (step'.class, update, { p with ingresses := putPorts b1.ingresses }) := by
    have lane' : laneOf x.image (via e.descriptor.id) port.egress_link { e.descriptor with ecn_marked := false } =
        some (step'.class, step'.incoming) := way' ▸ lane
    have settled' : settle p parent { e.descriptor with ecn_marked := false } step'.class step'.incoming =
        some (update, { p with ingresses := putPorts b1.ingresses }) := settled
    have egress' : (erase q).egress_link = some port.egress_link := egress
    simp only [drained, queues, control, seenAt, Option.join_some, egress']
    change (laneOf x.image _ _ _).bind _ = _
    rw [lane']
    change (settle _ _ _ _ _).bind _ = _
    rw [settled']; rfl
  have kept' : b1.order.isSome = (orderAt x.switch_pfc_orders port.state_slot.val).isSome := by
    rw [order']; simp [dequeued]
  obtain ⟨here, others⟩ := put b1.order kept'
  refine ⟨position.val, { q with
    pfc := withPfc q.pfc { p with ingresses := putPorts b1.ingresses }, queue := left
    in_service := some payload, tx_ready_pending := false }, payload, e, ?_, ⟨?_, fun first => ?_, by change (drained via R.rest _ _ _).isSome = true; rw [out]; rfl⟩, rfl, ?_⟩
  · rw [← eligible]
    have nodup : R.queue.Nodup := by
      rw [queueR]; exact unique.map fun _ _ => UScalar.eq_of_val_eq
    obtain ⟨fits', at3⟩ := List.getElem?_eq_some_iff.mp waits
    simp only [Option.map_some, ← at3, nodup.idxOf_getElem]
  · change draining via R.rest _ _ _ = _
    have here' : orderAt (putOrder b1.order) port.state_slot.val = dequeued R.rest.order step'.class :=
      here.trans order'
    simp only [draining, queues, out, here']
    simp only [erase, unrecorded_withPfc]
  · change (drained via R.rest _ _ _).bind _ = _
    rw [out]; rfl
  · have stays : waitingPackets { q with
        pfc := withPfc q.pfc { p with ingresses := putPorts b1.ingresses }, queue := left
        in_service := some payload, tx_ready_pending := false } = left.contents :=
      waits_low ((high_withPfc which _).trans low)
    exact { at' := by rw [waits_low low]; exact at'
            fits := by scalar_tac
            left := by rw [stays, waits_low low]; exact rest
            options := optionsOf_withPfc which _, mark := rfl, tuned := tuningOf_withPfc which _, lengths := lengths
            busy := rfl, wake := rfl
            records := (withPfc_int which _).2, gauge := (withPfc_int which _).1
            states := by
              refine ⟨_, ?_, ?_, by rw [writeState2, writeState, List.set_set]⟩
              · rw [fresh2, putPfc', lone]; rfl
              · rfl
            bytes := .inl ⟨low, v, b, b1.bytes, putByte b1.bytes, atBytes, by rw [zero] at atByte; exact atByte, less,
              by rw [writeByte, zero], writeBytes _⟩
            frame := ⟨_, _, _, _, _, rfl⟩
            orders := others
            stored := stored, named := named', store := inv, table := table
            step := fun t l link aim => step_found step link aim }

end DispatchProof.SwitchReady
