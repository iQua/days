import Proof.Dispatch.Facts
import Proof.Dispatch.Imported
import Proof.Dispatch.TcpLedger
import Proof.Dispatch.SackSender

/-! # The facts of a run hold at its start

`Stage.start` asks what the first state of a run says about its packets. These
theorems read it from `Starts`, so from the image and the return of `new`. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (Resting decodes sprays)

variable {im : Image} {mode : scalar.ObservationMode} {x : State}

/-- The senders of the returned state are the image's. -/
theorem Starts.senders (h : Starts im mode x) :
    HostArm.senders x = im.host_states.val.map fun s => s.generators.val := by
  unfold HostArm.senders
  have copied := h.hosts
  generalize HostArm.states x.hosts = l at copied ⊢
  generalize im.host_states.val = k at copied ⊢
  induction copied with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1]

theorem Starts.choosing (h : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) : Completion.Choosing x := by
  have sprayed := h.sprayed few
  unfold Sprayed at sprayed
  cases plan : im.spray with
  | none =>
    rw [plan] at sprayed
    exact ⟨fun _ here => (Option.some_ne_none _ (here.symm.trans sprayed)).elim,
      fun _ _ _ here => (Option.some_ne_none _ (here.symm.trans sprayed)).elim,
      fun _ _ _ _ _ here => (Option.some_ne_none _ (here.symm.trans sprayed)).elim⟩
  | some p =>
    rw [plan] at sprayed
    obtain ⟨r, there, inv, _, _, rows, flows, caches, dense, size, aims, empty⟩ := sprayed
    refine ⟨fun _ here => by cases here.symm.trans there; exact inv, fun plan' _ is here => ?_,
      Completion.Remembers.start (by rw [h.image]; exact plan) there rows⟩
    cases here.symm.trans there
    rw [h.image, plan] at is
    cases is
    exact ⟨flows, caches, dense, size, aims, fun i _ c _ _ at' _ on => by
      rw [empty c (List.mem_of_getElem? at')] at on; cases on⟩

/-! ## The ledger of sent segments -/

section Ledger

open TcpLedger (Ordered)

/-- An acknowledgment keeps `P`. -/
def Acks (P : TcpLedger.Table → Prop) : Prop :=
  ∀ {l l' : TcpLedger.Table} {flow ack r}, P l →
    tcp_ledger.acknowledge_segments TcpSend.ledger l flow ack = ok (r, l') → P l'

variable {P : TcpLedger.Table → Prop}

theorem acknowledged_host (acks : Acks P) {senders : Slice image.FlowGeneratorState} (n : Nat) :
    ∀ {i : Usize} {l l' : TcpLedger.Table} {r}, senders.val.length - i.val = n → P l →
      tcp_ledger.acknowledge_host_loop TcpSend.ledger l senders i = ok (r, l') → P l' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l l' r left sorted run
    rw [tcp_ledger.acknowledge_host_loop] at run
    split at run
    · next more =>
      obtain ⟨g, read, run⟩ := bound run
      have inside := (List.getElem?_eq_some_iff.mp (slice_at read)).1
      split at run
      case h_2 =>
        obtain ⟨⟨r', m⟩, one, run⟩ := bound run
        simp only [uncurry] at run
        have sorted := acks sorted one
        obtain ⟨c, _, run⟩ := bound run
        cases c with
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact sorted
        | Continue u =>
          obtain ⟨j, step, run⟩ := bound run
          have step := next step
          exact ih _ (by omega) rfl sorted run
      all_goals
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        exact ih _ (by omega) rfl sorted run
    · cases same run; exact sorted

theorem normalized (acks : Acks P) {hosts : Slice image.HostState} (n : Nat) :
    ∀ {i : Usize} {l l' : TcpLedger.Table} {r}, hosts.val.length - i.val = n → P l →
      tcp_ledger.normalize_image_loop TcpSend.ledger l hosts i = ok (r, l') → P l' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l l' r left sorted run
    rw [tcp_ledger.normalize_image_loop] at run
    split at run
    · obtain ⟨h, read, run⟩ := bound run
      have inside := (List.getElem?_eq_some_iff.mp (slice_at read)).1
      obtain ⟨⟨r', m⟩, one, run⟩ := bound run
      simp only [uncurry] at run
      have sorted := acknowledged_host acks _ rfl sorted one
      obtain ⟨c, _, run⟩ := bound run
      cases c with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact sorted
      | Continue u =>
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        exact ih _ (by omega) rfl sorted run
    · cases same run; exact sorted

/-- The last step of a seeding: the acknowledged segments go. -/
theorem normalized_image (acks : Acks P) {hosts : Slice image.HostState} {l m : TcpLedger.Table} {r} (sorted : P l)
    (one : tcp_ledger.normalize_image TcpSend.ledger l hosts = ok (r, m)) : P m := by
  unfold tcp_ledger.normalize_image at one
  obtain ⟨b, _, one⟩ := bound one
  cases b with
  | true => cases same one; exact sorted
  | false => exact normalized acks _ rfl sorted one

/-- **What each packet and each acknowledgment keeps holds of the whole table.** -/
theorem seeded_loop (acks : Acks P) {seeds : Slice Packet} {hosts : Slice image.HostState}
    (seed : ∀ p ∈ seeds.val, ∀ {l l' : TcpLedger.Table} {r}, P l →
      tcp_ledger.seed_segment TcpSend.ledger l p = ok (r, l') → P l') (n : Nat) :
    ∀ {i : Usize} {l l' : TcpLedger.Table}, seeds.val.length - i.val = n → P l →
      tcp_ledger.seed_loop TcpSend.ledger seeds hosts l i = ok (.Ok l') → P l' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l l' left sorted run
    rw [tcp_ledger.seed_loop] at run
    split at run
    · obtain ⟨p, read, run⟩ := bound run
      have inside := (List.getElem?_eq_some_iff.mp (slice_at read)).1
      obtain ⟨⟨r', m⟩, one, run⟩ := bound run
      simp only [uncurry] at run
      have sorted := seed p (List.mem_of_getElem? (slice_at read)) sorted one
      obtain ⟨c, _, run⟩ := bound run
      cases c with
      | Break e =>
        cases e with
        | Ok none => cases none
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Continue u =>
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        exact ih _ (by omega) rfl sorted run
    · obtain ⟨⟨r', m⟩, one, run⟩ := bound run
      simp only [uncurry] at run
      have sorted := normalized_image acks sorted one
      obtain ⟨c, _, run⟩ := bound run
      cases c with
      | Break e =>
        cases e with
        | Ok none => cases none
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Continue u => cases same run; exact sorted

/-- **The same for an image with SACK rows.** The segments of a sender with such a row stay out of the table. -/
theorem seeded_beside (acks : Acks P)
    (seed : ∀ p ∈ im.initial_packets.val, ∀ {l l' : TcpLedger.Table} {r}, P l →
      tcp_ledger.seed_segment TcpSend.ledger l p = ok (r, l') → P l') (n : Nat) :
    ∀ {i : Usize} {l l' : TcpLedger.Table}, im.initial_packets.val.length - i.val = n → P l →
      tcp_ledger.seed_image_loop im l i = ok (.Ok l') → P l' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l l' left sorted run
    rw [tcp_ledger.seed_image_loop] at run
    split at run
    · obtain ⟨p, read, run⟩ := bound run
      have inside := (List.getElem?_eq_some_iff.mp (vec_at read)).1
      obtain ⟨⟨k, tcp⟩, kind, run⟩ := bound run
      obtain rfl : k = p.kind := by cases is : p.kind <;> rw [is] at kind <;> cases same kind <;> rfl
      dsimp only at run
      have on : ∀ {m : TcpLedger.Table}, P m → (do let j ← i + 1#usize; tcp_ledger.seed_image_loop im m j) = ok (.Ok l') → P l' := by
        intro m sorted run
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        exact ih _ (by omega) rfl sorted run
      cases tcp with
      | false => exact on sorted run
      | true =>
      obtain ⟨o, _, run⟩ := bound run
      split at run
      swap
      · exact on sorted run
      obtain ⟨⟨r', m⟩, one, run⟩ := bound run
      have sorted := seed p (List.mem_of_getElem? (vec_at read)) sorted one
      obtain ⟨c, _, run⟩ := bound run
      cases c with
      | Break e =>
        cases e with
        | Ok none => cases none
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Continue u => exact on sorted run
    · obtain ⟨⟨r', m⟩, one, run⟩ := bound run
      have sorted := normalized_image acks sorted one
      obtain ⟨c, _, run⟩ := bound run
      cases c with
      | Break e =>
        cases e with
        | Ok none => cases none
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Continue u => cases same run; exact sorted

/-- **A property of the table that `new` builds**, if each packet of the image and each
    acknowledgment keeps it. -/
theorem Starts.segmented (h : Starts im mode x) (acks : Acks P) (empty : ∀ l : TcpLedger.Table, l.entries = [] → P l)
    (seed : ∀ p ∈ im.initial_packets.val, ∀ {l l' : TcpLedger.Table} {r}, P l →
      tcp_ledger.seed_segment TcpSend.ledger l p = ok (r, l') → P l') : P x.tcp_sent_segments := by
  have run := h.ledger
  unfold tcp_ledger.seed_image at run
  obtain ⟨sack, _, run⟩ := bound run
  cases sack with
  | true =>
    obtain ⟨l, init, run⟩ := bound run
    have none' : l.entries = [] := by
      change ok _ = ok l at init
      rw [← same init]
    exact seeded_beside acks seed _ rfl (empty l none') run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run
  unfold tcp_ledger.seed_packets tcp_ledger.seed at run
  obtain ⟨l, init, run⟩ := bound run
  have none' : l.entries = [] := by
    change ok _ = ok l at init
    rw [← same init]
  exact seeded_loop acks (fun p mem => seed p (by simpa [alloc.vec.Vec.deref] using mem)) _ rfl (empty l none') run

/-- **The ledger that `new` builds is in the order of the flows.** -/
theorem Starts.sorted (h : Starts im mode x) : Ordered x.tcp_sent_segments.entries :=
  h.segmented (P := fun l => Ordered l.entries) (fun sorted run => (TcpLedger.acknowledged sorted run).2)
    (fun l none' => by rw [none']; exact .nil) fun _ _ _ _ _ sorted run => (TcpLedger.seeded sorted run).2

end Ledger

/-! ## The table that finds a sender -/

section Finds

theorem inserted {T : Type} {cmp : T → T → Result Ordering} {a : T} :
    ∀ {l m : List T}, Sorted.insert cmp a l = ok m → ∀ b ∈ m, b = a ∨ b ∈ l
  | [], _, run, b, mem => by cases same run; simpa using mem
  | c :: l, m, run, b, mem => by
    unfold Sorted.insert at run
    obtain ⟨order, _, run⟩ := bound run
    split at run
    · cases same run; simpa using mem
    · obtain ⟨tail, rest, run⟩ := bound run
      cases same run
      rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · rcases inserted rest b mem with rfl | old
        · simp
        · exact .inr (List.mem_cons_of_mem _ old)

theorem sorted_members {T : Type} {cmp : T → T → Result Ordering} :
    ∀ {l done m : List T}, Sorted.of cmp done l = ok m → ∀ b ∈ m, b ∈ done ∨ b ∈ l
  | [], _, _, run, b, mem => by cases same run; exact .inl mem
  | a :: l, done, m, run, b, mem => by
    unfold Sorted.of at run
    obtain ⟨next', one, run⟩ := bound run
    rcases sorted_members run b mem with old | new
    · rcases inserted one b old with rfl | old
      · simp
      · exact .inl old
    · exact .inr (List.mem_cons_of_mem _ new)

variable {F : Type} {inst : core.ops.function.Fn F Usize event.FlowId} {read : F}

theorem listed_loop {count : Usize} (n : Nat) :
    ∀ {i : Usize} {a b : alloc.vec.Vec (event.FlowId × Usize)}, count.val - i.val = n →
      (∀ e ∈ a.val, inst.call read e.2 = ok e.1) → stage_index.by_flow_loop inst count read a i = ok b →
      ∀ e ∈ b.val, inst.call read e.2 = ok e.1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left done run
    rw [stage_index.by_flow_loop] at run
    split at run
    · next more =>
      obtain ⟨flow, look, run⟩ := bound run
      obtain ⟨c, push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have grown : c.val = a.val ++ [(flow, i)] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases same push; simp
        · simp at push
      have less : i.val < count.val := more
      refine ih _ (by omega) rfl ?_ run
      intro e mem
      rw [grown] at mem
      rcases List.mem_append.mp mem with old | new
      · exact done e old
      · cases List.mem_singleton.mp new; exact look
    · cases same run; exact done

/-- **Each entry of a table names the flow at its position.** -/
theorem finds_flow {count : Usize} {table : stage_index.KeyedList} {flow : event.FlowId} {position : Usize}
    (build : stage_index.by_flow inst count read = ok table)
    (found : stage_index.KeyedList.first_position table flow = ok (some position)) :
    inst.call read position = ok flow := by
  have at' : ∀ {s : Slice (event.FlowId × Usize)} {i : Usize},
      (∀ e ∈ s.val, inst.call read e.2 = ok e.1) → stage_index.position_at s i flow = ok (some position) →
      inst.call read position = ok flow := by
    intro s i all look
    unfold stage_index.position_at at look
    dsimp only at look
    split at look
    · obtain ⟨⟨f, p⟩, entry, look⟩ := bound look
      simp only [uncurry] at look
      obtain ⟨b, test, look⟩ := bound look
      cases b with
      | false => simp at look
      | true =>
        simp only [ite_true] at look
        cases same look
        have eq : f = flow := by simpa [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] using test
        exact eq ▸ all _ (List.mem_of_getElem? (slice_at entry))
    · simp at look
  unfold stage_index.by_flow at build
  split at build
  · obtain ⟨f, look, build⟩ := bound build
    cases same build
    refine at' (s := Array.to_slice _) ?_ (by simpa [stage_index.KeyedList.first_position, lift] using found)
    intro e mem
    have : e = (f, 0#usize) := by simpa [Array.to_slice, Array.make] using mem
    subst this; exact look
  · obtain ⟨entries, list, build⟩ := bound build
    have all := listed_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) list
    obtain ⟨⟨s, back⟩, open', build⟩ := bound build
    simp only [uncurry] at build
    obtain ⟨sorted, sort, build⟩ := bound build
    cases same build
    have parts := same open'
    simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at parts
    obtain ⟨rfl, rfl⟩ := parts
    unfold core.slice.Slice.sort_unstable at sort
    obtain ⟨m, order, cut⟩ := bound sort
    have view : sorted.val = m := by
      unfold sliceOf at cut
      split at cut
      · cases same cut; simp
      · simp at cut
    unfold stage_index.KeyedList.first_position at found
    dsimp only at found
    obtain ⟨i, _, found⟩ := bound found
    refine at' ?_ found
    intro e mem
    have mem : e ∈ m := by
      rw [← view]; simp only [alloc.vec.Vec.deref, Slice.from_val] at mem; exact mem
    rcases sorted_members order e mem with none | old
    · simp at none
    · exact all e old

/-- **The index of a host finds a sender of the flow that it is asked for.** -/
theorem Starts.finds (h : Starts im mode x) {slot : Nat} {i : stage_index.HostStageSlot} {s : image.HostState}
    (index : (HostArm.indices x.hosts)[slot]? = some i) (host : (HostArm.states x.hosts)[slot]? = some s)
    {flow : event.FlowId} {position : Usize} {g : image.FlowGeneratorState}
    (found : stage_index.KeyedList.first_position i.index.generators_by_flow flow = ok (some position))
    (here : s.generators.val[position.val]? = some g) : g.flow = flow := by
  have build := h.built slot i s index host
  unfold stage_index.HostStageSlot.build stage_index.HostStageIndex.build at build
  obtain ⟨index', build', build⟩ := bound build
  obtain ⟨_, _, build⟩ := bound build
  cases same build
  obtain ⟨table, one, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  cases same build'
  have call := finds_flow one found
  change stage_index.HostStageIndex.build.closure.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call s position = _ at call
  unfold stage_index.HostStageIndex.build.closure.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call at call
  obtain ⟨g', read, call⟩ := bound call
  cases Option.some.inj ((vec_at read).symm.trans here)
  exact same call

/-- **The index of a host finds a TCP receiver of the flow that it is asked for.** -/
theorem Starts.hears (h : Starts im mode x) {slot : Nat} {i : stage_index.HostStageSlot} {s : image.HostState}
    (index : (HostArm.indices x.hosts)[slot]? = some i) (host : (HostArm.states x.hosts)[slot]? = some s)
    {flow : event.FlowId} {position : Usize} {r : image.TcpReceiverState}
    (found : stage_index.KeyedList.first_position i.index.receivers_by_flow flow = ok (some position))
    (here : (HostArm.tcpRows s.tcp_receivers).val[position.val]? = some r) : r.flow = flow := by
  have build := h.built slot i s index host
  unfold stage_index.HostStageSlot.build stage_index.HostStageIndex.build at build
  obtain ⟨index', build', build⟩ := bound build
  obtain ⟨_, _, build⟩ := bound build
  cases same build
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨table, one, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  cases same build'
  have call := finds_flow one found
  change stage_index.HostStageIndex.build.closure_1.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call s position = _ at call
  unfold stage_index.HostStageIndex.build.closure_1.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call
    image.TcpReceivers.Insts.CoreOpsDerefDerefSliceTcpReceiverState.deref at call
  obtain ⟨l, view, call⟩ := bound call
  have view : l = HostArm.tcpRows s.tcp_receivers := by
    unfold HostArm.tcpRows; cases table' : s.tcp_receivers <;> rw [table'] at view <;> exact (same view).symm
  subst view
  obtain ⟨r', read, call⟩ := bound call
  cases Option.some.inj ((slice_at read).symm.trans here)
  exact same call

end Finds

/-! ## The packets -/

/-! ## The facts of the run -/

/-- A host of the state is the image's. -/
theorem Starts.host (h : Starts im mode x) {slot : Nat} {s : image.HostState}
    (here : (HostArm.states x.hosts)[slot]? = some s) :
    ∃ H, im.host_states.val[slot]? = some H ∧ HostCopy H s := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
  have count := h.hosts.length_eq
  exact ⟨_, List.getElem?_eq_getElem (count ▸ inside), h.hosts.get (count ▸ inside) inside⟩

theorem recorded_states (x : State) : (HostArm.others x).map (HostArm.recorded ·.selective) =
    (HostArm.states x.hosts).map fun s => HostArm.recorded s.roce_selective := by
  unfold HostArm.others
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

/-- A copy of a port has the same policies. -/
theorem tuningOf_copied (q : image.SwitchQueueState) (r : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) :
    tuningOf { q with queue := r, pfc := q.pfc.map Cloned.copiedControl } = tuningOf q := by
  rcases q with ⟨_, _, _, _, _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩), _, _, _⟩ <;> rfl

private theorem Starts.scores_map (h : Starts im mode x) {α : Type} (f : HostArm.Scores → α) :
    (HostArm.others x).map (fun o => f o.boards) = im.host_states.val.map fun s => f (HostArm.scores s.tcp_receivers) := by
  rw [show (HostArm.others x).map (fun o => f o.boards) =
      (HostArm.states x.hosts).map fun s => f (HostArm.scores s.tcp_receivers) by
    unfold HostArm.others
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    rfl]
  have copied := h.hosts
  generalize HostArm.states x.hosts = l at copied ⊢
  generalize im.host_states.val = k at copied ⊢
  induction copied with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1]

/-- **The facts of the run hold at the start**, for an image whose senders the
    validator has counted. -/
theorem Starts.still (h : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30)
    (counted : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, HostArm.Counted s.roce_selective g)
    (received : ∀ s ∈ im.host_states.val, ∀ r ∈ (HostArm.receiversOf s).roce,
      HostArm.Edged im r.flow r.expected_psn.val)
    (unreleased : ∀ s ∈ im.host_states.val, HostArm.Unreleased (HostArm.scores s.tcp_receivers) s.generators.val s.stages.val)
    (attended : ∀ s ∈ im.host_states.val, HostArm.Attended im s.generators.val (HostArm.waitingOf s.pfc) ∧
      HostArm.turnsOf s.generators.val.length s.pfc = true)
    (issued : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, HostArm.IdsIssued im.nodes.val.length s.next_payload_seq.val g)
    (boarded : ∀ s ∈ im.host_states.val, HostArm.Boarded s.generators.val (HostArm.scores s.tcp_receivers))
    (sent : HostArm.Segments im x.tcp_sent_segments) :
    HostArm.Still im x where
  image := h.image
  sprays := by
    have run := h.sprayed few
    unfold Sprayed at run
    cases plan : im.spray with
    | none => rw [plan] at run; rw [run]; rfl
    | some _ => rw [plan] at run; obtain ⟨_, is, _⟩ := run; rw [is]; rfl
  planned := by
    rw [show (HostArm.others x).map (HostArm.planned ·.stages) =
        (HostArm.states x.hosts).map fun s => HostArm.planned s.stages.val by
      unfold HostArm.others
      refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
      rfl]
    have copied := h.hosts
    generalize HostArm.states x.hosts = l at copied ⊢
    generalize im.host_states.val = k at copied ⊢
    induction copied with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1]
  unreleased := by
    refine ⟨fun {slot l o} at' other => ?_⟩
    rw [h.senders, List.getElem?_map] at at'
    obtain ⟨H, here, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨H', here', copy⟩ := h.host there
    cases here.symm.trans here'
    rw [show s.stages = H.stages from congrArg (·.stages) copy.1]
    have same : HostArm.scores s.tcp_receivers = HostArm.scores H.tcp_receivers := by rw [show s.tcp_receivers = H.tcp_receivers from congrArg (·.tcp_receivers) copy.1]
    change HostArm.Unreleased (HostArm.scores s.tcp_receivers) _ _
    rw [same]; exact unreleased H (List.mem_of_getElem? here)
  tickers := h.scores_map HostArm.tickersOf
  sacks := h.scores_map Option.isSome
  attended := by
    refine ⟨fun {slot l o} at' other => ?_⟩
    rw [h.senders, List.getElem?_map] at at'
    obtain ⟨H, here, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨H', here', copy⟩ := h.host there
    cases here.symm.trans here'
    dsimp only
    rw [show s.pfc = H.pfc from congrArg (·.pfc) copy.1, show s.generators = H.generators from congrArg (·.generators) copy.1]
    exact attended H (List.mem_of_getElem? here)
  boarded := by
    refine ⟨fun {slot l o} at' other => ?_⟩
    rw [h.senders, List.getElem?_map] at at'
    obtain ⟨H, here, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨H', here', copy⟩ := h.host there
    cases here.symm.trans here'
    dsimp only
    rw [show s.tcp_receivers = H.tcp_receivers from congrArg (·.tcp_receivers) copy.1]
    exact boarded H (List.mem_of_getElem? here)
  form := h.form
  lists := h.lists
  issued := by
    refine ⟨fun {slot l o} at' other g mem => ?_⟩
    rw [h.senders, List.getElem?_map] at at'
    obtain ⟨H, here, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨H', here', copy⟩ := h.host there
    cases here.symm.trans here'
    rw [show s.next_payload_seq = H.next_payload_seq from congrArg (·.next_payload_seq) copy.1]
    exact issued H (List.mem_of_getElem? here) g mem
  choosing := h.choosing few
  resting := h.senders ▸ HostArm.Resting.refl _
  counted := by
    refine ⟨fun {slot l o} at' other g mem => ?_⟩
    rw [h.senders, List.getElem?_map] at at'
    obtain ⟨H, here, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨H', here', copy⟩ := h.host there
    cases here.symm.trans here'
    rw [show s.roce_selective = H.roce_selective from congrArg (·.roce_selective) copy.1]
    exact counted H (List.mem_of_getElem? here) g mem
  received := by
    refine ⟨fun {slot l o} _ other r mem => ?_⟩
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨H, here, copy⟩ := h.host there
    rw [copy.1] at mem
    exact received H (List.mem_of_getElem? here) r mem
  fixed := by rw [h.senders, List.map_map]; rfl
  records := by
    rw [recorded_states]
    have copied := h.hosts
    generalize HostArm.states x.hosts = l at copied ⊢
    generalize im.host_states.val = k at copied ⊢
    induction copied with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1]
  replies := by
    rw [show (HostArm.others x).map (·.receivers.fixed) =
        (HostArm.states x.hosts).map fun s => (HostArm.receiversOf s).fixed by
      unfold HostArm.others
      refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
      rfl]
    have copied := h.hosts
    generalize HostArm.states x.hosts = l at copied ⊢
    generalize im.host_states.val = k at copied ⊢
    induction copied with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1]; rfl
  finds := by
    refine ⟨fun {slot l o} at' other t flow position g is found here => ?_⟩
    unfold HostArm.senders at at'
    rw [List.getElem?_map] at at'
    obtain ⟨s, host, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s', _, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨i, index, rfl⟩ := Option.map_eq_some_iff.mp is
    exact h.finds index host found here
  indexed := by
    refine ⟨fun {slot l o} at' other v is => ?_⟩
    unfold HostArm.senders at at'
    rw [List.getElem?_map] at at'
    obtain ⟨s, host, rfl⟩ := Option.map_eq_some_iff.mp at'
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx, host] at other
    obtain rfl := Option.some.inj other
    obtain ⟨i, index, rfl⟩ := Option.map_eq_some_iff.mp is
    exact HostArm.built_indexed (h.built slot i s index host)
  heard := by
    refine ⟨fun {slot l o} _ other t flow position r is found here => ?_⟩
    unfold HostArm.others at other
    rw [List.getElem?_mapIdx] at other
    obtain ⟨s, host, rfl⟩ := Option.map_eq_some_iff.mp other
    obtain ⟨i, index, rfl⟩ := Option.map_eq_some_iff.mp is
    exact h.hears index host found here
  flag := h.flagged
  switches := by
    have copied := h.switches
    generalize x.switch_states.val = l at copied ⊢
    generalize im.switch_states.val = k at copied ⊢
    induction copied with
    | nil => rfl
    | @cons a b _ _ one _ ih =>
      have same : HostArm.wiresOf b.queues.val = HostArm.wiresOf a.queues.val := by
        have queues := one.2
        clear one ih
        generalize a.queues.val = l at queues ⊢
        generalize b.queues.val = k at queues ⊢
        induction queues with
        | nil => rfl
        | cons one _ ih => exact congrArg₂ List.cons (by
        rw [one.1]; exact Prod.ext rfl (Prod.ext (by simp) (tuningOf_copied _ _))) ih
      exact congrArg₂ List.cons same ih
  sent := sent


/-- A packet of the first state is a packet of the image, with the same facts. -/
theorem Starts.identity (h : Starts im mode x) {p : Nat} {t : SwitchArm.Facts}
    (held : (packets x p).map (fun e => factsOf e.descriptor) = some t) :
    ∃ d ∈ imported im, d.id.val = p ∧ factsOf d = t := by
  rw [h.table, initial, Option.map_map, Option.map_eq_some_iff] at held
  obtain ⟨d, found, rfl⟩ := held
  exact ⟨d, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, rfl⟩

/-- Without packet spraying a stored packet needs no choice of a path. -/
theorem chosen_plain {p : Nat} (stored : packets x p ≠ none) : chosenPath false x p ≠ none := by
  obtain ⟨e, here⟩ := Option.ne_none_iff_exists'.mp stored
  simp [chosenPath, here, decodes]

end DispatchProof.Start
