import Proof.Dispatch.HostState
import Proof.Dispatch.PfcChoice
import Proof.Dispatch.CreditChoice

/-! # Whether a host port wakes after a completion

`pfc.host.complete` (`executor/src/scalar/pfc/host.rs`) wakes the port if some
packet may follow. Every lemma here reads that off a successful call, so no
invariant about the host's flows or classes is needed. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion SwitchArm

/-! ## The specification -/

/-- What gates the port: nothing, the paused classes, or the credits. A run
    without HPCC has no HPCC state at its links. -/
def gate (HPCC : Bool) : Option image.HostPfcState → Option (Paused × Option image.CreditEgressState)
  | none => none
  | some link =>
    match link.extra with
    | none => some (link.paused_by_controller, none)
    | some (.Credit credit) => some (link.paused_by_controller, some credit)
    | some (.Hpcc hpcc) => if HPCC && hpcc.link_pfc then some (link.paused_by_controller, none) else none
    | some (.CreditHpcc credit _) => if HPCC then some (link.paused_by_controller, some credit) else none

/-- No controller has paused the packet's class. -/
def passes (net : image.SimulationImage) (sets : Paused) (packet : Seen) : Bool :=
  packet.all fun p => (flowAt net p.2.flow).all fun f => openAt sets (PfcControl.Admission.packetClass f p.2.kind)

/-- The credits pay for the whole packet. -/
def affords (credit : image.CreditEgressState) (packet : Seen) : Bool :=
  packet.all fun p => decide (p.2.size_bytes.val ≤ credit.available_credits.val * credit.unit_bytes.val)

/-- **Whether a packet may follow.** Under PFC any packet whose class is not
    paused may pass the others. With credits only the head may, if they pay
    for it. Otherwise the head follows. -/
def follows (HPCC : Bool) (kept : Kept) (queue : List Nat) (seen : List Seen) : Bool :=
  match gate HPCC kept.state.pfc with
  | none => !queue.isEmpty
  | some (sets, none) => seen.any (passes kept.net sets)
  | some (_, some credit) => seen.head?.any (affords credit)

/-! ## The scan -/

section Scan

variable {T : Type} {lookup : PfcControl.Switch.ClassRead T} {ctx : T}
  {bits : Aeneas.Std.Array Bool 8#usize} {hit : Option (Usize × event.PayloadId)} {reads : Usize}

/-- The class of the packet is read, and the gate bit of that class is `b`. -/
def Reads (lookup : PfcControl.Switch.ClassRead T) (ctx : T) (bits : Aeneas.Std.Array Bool 8#usize)
    (b : Bool) (id : event.PayloadId) : Prop :=
  ∃ p : Usize, lookup.call ctx id = ok (.Ok p) ∧ bits.val[p.val]? = some b

/-- A successful scan found an open packet, or read every packet as paused. -/
def Scanned (lookup : PfcControl.Switch.ClassRead T) (ctx : T) (bits : Aeneas.Std.Array Bool 8#usize)
    (ids : List event.PayloadId) (hit : Option (Usize × event.PayloadId)) : Prop :=
  match hit with
  | some _ => ∃ id ∈ ids, Reads lookup ctx bits false id
  | none => ∀ id ∈ ids, Reads lookup ctx bits true id

theorem scanned_slice (part : Slice event.PayloadId) (base i : Usize)
    (run : pfc.scan_slice_loop lookup part base bits ctx i = ok (.Ok (hit, reads))) :
    Scanned lookup ctx bits (part.val.drop i.val) hit := by
  rw [pfc.scan_slice_loop.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : i.val < part.val.length := by
      have := (UScalar.lt_equiv _ _).mp more; simpa using this
    obtain ⟨id, slot, run⟩ := bound run
    have here : part.val[i.val] = id := by
      rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside] at slot
      exact same slot
    obtain ⟨r, call, run⟩ := bound run
    rw [List.drop_eq_getElem_cons inside, here]
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok p =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    obtain ⟨b, bit, run⟩ := bound run
    have read : Reads lookup ctx bits b id := by
      refine ⟨p, call, ?_⟩
      rw [Array.index_usize, Array.getElem?_Usize_eq] at bit
      cases h : bits.val[p.val]? <;> simp [h] at bit; rw [bit]
    cases b with
    | true =>
      obtain ⟨next, add, run⟩ := bound run
      have eq : next.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [add] at this; simpa using this.2.1
      have rest := scanned_slice part base next run
      rw [eq] at rest
      cases hit with
      | some _ => obtain ⟨j, mem, r⟩ := rest; exact ⟨j, List.mem_cons_of_mem _ mem, r⟩
      | none => exact fun j mem => (List.mem_cons.mp mem).elim (fun e => e ▸ read) (rest j)
    | false =>
      obtain ⟨pos, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact ⟨id, List.mem_cons_self, read⟩
  · rename_i stop
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    have past : part.val.length ≤ i.val := by
      have := mt (UScalar.lt_equiv i (Slice.len part)).mpr stop
      simpa using this
    simp [Scanned, List.drop_eq_nil_of_le past]
termination_by part.val.length - i.val
decreasing_by omega

theorem scanned {left right : Slice event.PayloadId}
    (run : pfc.scan lookup left right bits ctx = ok (.Ok (hit, reads))) :
    Scanned lookup ctx bits (left.val ++ right.val) hit := by
  unfold pfc.scan at run
  obtain ⟨r, first, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨hit1, reads1⟩ := pair
  have one := scanned_slice left _ _ first
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at one
  cases hit1 with
  | some _ =>
    simp [core.option.Option.is_some] at run
    obtain ⟨rfl, _⟩ := run
    obtain ⟨j, mem, r⟩ := one
    exact ⟨j, List.mem_append_left _ mem, r⟩
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
    have two := scanned_slice right _ _ run
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at two
    cases hit with
    | some _ => obtain ⟨j, mem, r⟩ := two; exact ⟨j, List.mem_append_right _ mem, r⟩
    | none => exact fun j mem => (List.mem_append.mp mem).elim (one j) (two j)

end Scan

/-! ## The reads of the shipped run -/

variable {x : Rust}

abbrev Contents := alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global

theorem packet_read (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {id : event.PayloadId}
    {d : image.PacketDescriptor} (run : resident_packet x.packets id = ok (.Ok d)) :
    ∃ e, packets x id.val = some e ∧ e.descriptor = d := by
  unfold resident_packet at run
  obtain ⟨o, got, run⟩ := bound run
  have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
    StoreProof.reads x.packets inv id
  have eq := same (get.symm.trans got)
  cases o with
  | none => simp [core.option.Option.map, core.option.Option.ok_or] at run
  | some r =>
    have desc : r.descriptor = d := by
      simpa [core.option.Option.map,
        resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once,
        core.option.Option.ok_or] using run
    refine ⟨_, by simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, eq, Option.map_some]; rfl,
      desc⟩

theorem class_read {net : image.SimulationImage} {id : event.FlowId} {kind : image.PacketKind} {p : Usize}
    (run : flow_class net id kind = ok (.Ok p)) :
    ∃ f, flowAt net id = some f ∧ p.val = PfcControl.Admission.packetClass f kind := by
  unfold flow_class at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok f =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨c, value, eq, _⟩ := PfcControl.Admission.packet_priority_refines f kind
  obtain ⟨c', got, run⟩ := bound run
  obtain rfl := same (value.symm.trans got)
  obtain ⟨u, lifted, run⟩ := bound run
  have : u = p := by have := same run; injection this
  subst this
  refine ⟨f, by unfold flowAt; rw [read]; simp only [Result.match.ok], ?_⟩
  have := same lifted
  rw [← this, ← eq]
  exact core.convert.num.FromUsizeU8.from_val_eq c

/-- The gate bits of a run are the classes that no controller has paused. -/
theorem masked {sets : Paused} {bits : Aeneas.Std.Array Bool 8#usize}
    (run : pfc.reception.mask setOps sets = ok bits) :
    ∀ i : Nat, i < 8 → bits.val[i]? = some (!openAt sets i) := by
  obtain ⟨m, counts, eligible⟩ := sizes fun i small => mask_reads _ run i (Nat.zero_le _) small
  obtain ⟨bits', run', mask⟩ := PfcControl.Reception.mask_refines counts
  obtain rfl := same (run.symm.trans run')
  exact fun i small => by rw [mask i small, eligible i small]

abbrev hostQueue :=
  alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue

variable {HPCC : Bool} {q : Contents} {sets : Paused}

theorem head_read (q : Contents) : hostQueue.head q = ok q.contents.head? := by
  change (do let o ← alloc.collections.vec_deque.VecDeque.front q; _) = _
  cases h : q.contents.head? <;>
    simp [alloc.collections.vec_deque.VecDeque.front, h, core.option.OptionShared0T.copied]

theorem idle_any {sets : Paused} (run : pfc.order.any_paused setOps sets = ok false) (net)
    (seen : List Seen) : seen.any (passes net sets) = !seen.isEmpty := by
  have free := idle_reads _ run
  have opens : ∀ i, openAt sets i = true := by
    intro i
    by_cases small : i < 8
    · exact free i (Nat.zero_le _) small
    · have : sets.val[i]? = none := List.getElem?_eq_none (by simpa using small)
      simp [openAt, this]
  have : passes net sets = fun _ => true := by
    funext s; simp [passes, opens]
  rw [this]; cases seen <;> rfl

end DispatchProof.HostArm
