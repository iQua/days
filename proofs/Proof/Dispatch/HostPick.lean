import Proof.Dispatch.HostChoice

/-! # Which packet a host port serves

`pfc.host.ready` (`executor/src/scalar/pfc/host.rs`) spends the ready token.
Under PFC it serves the first packet whose class is not paused. With credits
it serves the head if they pay for all of it. Every lemma here reads that off
a successful call. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion SwitchArm

/-! ## The specification -/

/-- The queue position that leaves, for given pause sets and credits. -/
def choice (net : image.SimulationImage) (sets : Option Paused) (credit : Option image.CreditEgressState)
    (seen : List Seen) : Option Nat :=
  match credit, sets with
  | some credit, _ => if seen.head?.any (affords credit) then some 0 else none
  | none, some sets => seen.findIdx? (passes net sets)
  | none, none => if seen.isEmpty then none else some 0

/-- **The packet that a host port serves**, by its queue position. -/
def serves (HPCC : Bool) (net : image.SimulationImage) (port : Option image.HostPfcState)
    (seen : List Seen) : Option Nat :=
  match gate HPCC port with
  | none => choice net none none seen
  | some (sets, credit) => choice net (some sets) credit seen

/-- The credits left after a packet: a partly used unit is spent whole. -/
def pay (credit : image.CreditEgressState) (packet : Seen) : image.CreditEgressState :=
  match packet with
  | none => credit
  | some p => { credit with available_credits :=
      ⟨BitVec.ofNat _ (credit.available_credits.val - CreditSpec.cost credit.unit_bytes.val p.2.size_bytes.val)⟩ }

/-- The link's flow control after a packet leaves: only credits change. -/
def bill (HPCC : Bool) (packet : Seen) : Option image.HostLinkExtra → Option image.HostLinkExtra
  | some (.Credit credit) => some (.Credit (pay credit packet))
  | some (.CreditHpcc credit hpcc) =>
    if HPCC then some (.CreditHpcc (pay credit packet) hpcc) else some (.CreditHpcc credit hpcc)
  | extra => extra

def billed (HPCC : Bool) (packet : Seen) (port : Option image.HostPfcState) : Option image.HostPfcState :=
  port.map fun link => { link with extra := bill HPCC packet link.extra }

/-- HPCC's records do not matter for the choice, and paying keeps them. -/
theorem serves_unrecorded (HPCC : Bool) (net : image.SimulationImage) (port : Option image.HostPfcState)
    (seen : List Seen) : serves HPCC net (unrecorded port) seen = serves HPCC net port seen := by
  simp only [serves, gate_unrecorded]

theorem billed_unrecorded (HPCC : Bool) (packet : Seen) (port : Option image.HostPfcState) :
    billed HPCC packet (unrecorded port) = unrecorded (billed HPCC packet port) := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _)⟩ <;> cases HPCC <;> rfl

theorem billed_records (HPCC : Bool) (packet : Seen) (port : Option image.HostPfcState) :
    recordsOf (billed HPCC packet port) = recordsOf port := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _)⟩ <;> cases HPCC <;> rfl

/-! ## The scan and its position -/

section Scan

variable {T : Type} {lookup : PfcControl.Switch.ClassRead T} {ctx : T}
  {bits : Aeneas.Std.Array Bool 8#usize} {hit : Option (Usize × event.PayloadId)} {reads : Usize}
  {may : event.PayloadId → Bool}

theorem position_slice (agree : ∀ {b id}, Reads lookup ctx bits b id → may id = !b)
    (part : Slice event.PayloadId) (base i : Usize)
    (run : pfc.scan_slice_loop lookup part base bits ctx i = ok (.Ok (hit, reads))) :
    hit.map (·.1.val) = ((part.val.drop i.val).findIdx? may).map (· + (base.val + i.val)) := by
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
    rw [List.drop_eq_getElem_cons inside, here, List.findIdx?_cons]
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok p =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    obtain ⟨b, bit, run⟩ := bound run
    have read : may id = !b := by
      refine agree ⟨p, call, ?_⟩
      rw [Array.index_usize, Array.getElem?_Usize_eq] at bit
      cases h : bits.val[p.val]? <;> simp [h] at bit; rw [bit]
    rw [read]
    cases b with
    | true =>
      obtain ⟨next, add, run⟩ := bound run
      have eq : next.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [add] at this; simpa using this.2.1
      rw [position_slice agree part base next run, eq]
      cases (part.val.drop (i.val + 1)).findIdx? may <;> simp; omega
    | false =>
      obtain ⟨pos, add, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      have := UScalar.add_equiv base i
      rw [add] at this; simpa using this.2.1
  · rename_i stop
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    have past : part.val.length ≤ i.val := by
      have := mt (UScalar.lt_equiv i (Slice.len part)).mpr stop
      simpa using this
    simp [List.drop_eq_nil_of_le past]
termination_by part.val.length - i.val
decreasing_by omega

/-- **The scan finds the first open packet of the whole ring.** -/
theorem position (agree : ∀ {b id}, Reads lookup ctx bits b id → may id = !b)
    {left right : Slice event.PayloadId}
    (run : pfc.scan lookup left right bits ctx = ok (.Ok (hit, reads))) :
    hit.map (·.1.val) = (left.val ++ right.val).findIdx? may := by
  unfold pfc.scan at run
  obtain ⟨r, first, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨hit1, reads1⟩ := pair
  have one := position_slice agree left _ _ first
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.add_zero, Option.map_id'] at one
  rw [List.findIdx?_append, ← one]
  cases hit1 with
  | some _ =>
    simp [core.option.Option.is_some] at run
    obtain ⟨rfl, _⟩ := run
    simp
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
    have two := position_slice agree right _ _ run
    simpa [show (0#usize).val = 0 from rfl] using two

end Scan

/-! ## The choice of the shipped run -/

variable {x : Rust} {q : Contents} {sets : Paused}
  {packetOps : core.ops.function.Fn (packet_store.PacketStore ResidentPacket) event.PayloadId
    (core.result.Result image.PacketDescriptor ExecutionError)}
  {classOps : PfcControl.Switch.KindRead image.SimulationImage}

/-- What the queue shows of one packet. -/
def seenAt (x : Rust) (id : event.PayloadId) : Seen := ((packets x id.val).map resident).map Resident.seen

theorem first_position (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {hit : Option Usize}
    (reads : packetOps.call x.packets = resident_packet x.packets)
    (classes : ∀ f k, classOps.call x.image (f, k) = flow_class x.image f k)
    (run : pfc.host.first hostQueue setOps packetOps classOps q sets x.packets x.image =
      ok (.Ok hit)) :
    hit.map (·.val) = (seenOf x q.contents).findIdx? (passes x.image sets) := by
  unfold pfc.host.first at run
  obtain ⟨⟨left, right⟩, cut, run⟩ := bound run
  have whole : left.val ++ right.val = q.contents := by
    change alloc.collections.vec_deque.VecDeque.as_slices q = _ at cut
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · cases same cut; simp [Slice.from_val]
    · simp at cut
  obtain ⟨bits, mask, run⟩ := bound run
  obtain ⟨r, scan, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨found, count⟩ := pair
  have hit' : hit.map (·.val) = found.map (·.1.val) := by
    cases found with
    | none => cases same run; rfl
    | some p => cases same run; rfl
  have open' : ∀ {b id}, Reads (pfc.host.first.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
      hostQueue setOps packetOps classOps) (x.packets, x.image) bits b id →
      passes x.image sets (seenAt x id) = !b := by
    rintro b id ⟨p, call, bit⟩
    change (do let r ← packetOps.call x.packets id; _) = _ at call
    rw [reads] at call
    obtain ⟨r, read, call⟩ := bound call
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
    | Ok d =>
    obtain ⟨cf, again, call⟩ := bound call
    cases same again
    obtain ⟨e, stored, rfl⟩ := packet_read inv read
    obtain ⟨f, flow, value⟩ := class_read ((classes _ _).symm.trans call)
    have small : p.val < 8 := by
      have := (List.getElem?_eq_some_iff.mp bit).1
      simpa using this
    have gate := masked mask p.val small
    rw [bit] at gate
    have gate : b = !openAt sets p.val := Option.some.inj gate
    simp only [passes, seenAt, stored, Option.map_some, Option.all_some, Resident.seen, resident, flow,
      ← value, gate, Bool.not_not]
  rw [hit', position (may := fun id => passes x.image sets (seenAt x id)) open' scan, whole, seenOf,
    List.findIdx?_map]
  rfl

/-- With no class paused, the head is the first open packet. -/
theorem idle_position (run : pfc.order.any_paused setOps sets = ok false) (net) (seen : List Seen) :
    seen.findIdx? (passes net sets) = if seen.isEmpty then none else some 0 := by
  cases seen with
  | nil => rfl
  | cons s rest =>
    have := idle_any run net [s]
    simp only [List.any_cons, List.any_nil, Bool.or_false, List.isEmpty_cons, Bool.not_false] at this
    simp [List.findIdx?_cons, this]

/-- A packet costs its bytes in units, rounded up. -/
theorem cost_of {credit : image.CreditEgressState} {size n : U64}
    (units : credit.packet_units size = ok n) : n.val = CreditSpec.cost credit.unit_bytes.val size.val := by
  rcases Nat.eq_zero_or_pos credit.unit_bytes.val with none' | unit
  · have zero : size = 0#u64 := by
      by_contra a
      have b : credit.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using none')
      simp [image.CreditEgressState.packet_units, a, b, core.num.U64.div_ceil, UScalar.div_ceil] at units
    simp only [image.CreditEgressState.packet_units, zero, ↓reduceIte] at units
    cases same units
    simp [CreditSpec.cost, DaysExecutor.ceilDiv, none', zero]
  · obtain ⟨m, run, value⟩ := CreditProof.egress_units credit size unit
    cases same (units.symm.trans run)
    exact value

/-- What one token does to the queue, the wire and the credits. -/
def Readied (x : Rust) (link : event.LinkId) (sets : Option Paused) (credit : Option image.CreditEgressState)
    (q : Contents) (chosen : Option (event.LinkId × event.PayloadId)) (q' : Contents)
    (busy : Option event.PayloadId) (credit' : Option image.CreditEgressState) : Prop :=
  match choice x.image sets credit (seenOf x q.contents) with
  | none => chosen = none ∧ q'.contents = q.contents ∧ busy = none ∧ credit' = credit
  | some i => ∃ id, q.contents[i]? = some id ∧ q'.contents = q.contents.eraseIdx i ∧ busy = some id ∧
      chosen = some (link, id) ∧ credit' = credit.map (pay · (seenAt x id))

/-- **One token at a host port**, from the call's success alone. -/
theorem readied {node : event.NodeId} {link : event.LinkId} {busy busy' : Option event.PayloadId}
    {pending token : Bool} {sets : Option Paused} {credit credit' : Option image.CreditEgressState}
    {chosen : Option (event.LinkId × event.PayloadId)} {q' : Contents}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (reads : packetOps.call x.packets = resident_packet x.packets)
    (classes : ∀ f k, classOps.call x.image (f, k) = flow_class x.image f k)
    (run : pfc.host.ready hostQueue setOps packetOps classOps node link q busy pending sets credit
      x.packets x.image = ok (.Ok chosen, q', busy', token, credit')) :
    busy = none ∧ token = false ∧ Readied x link sets credit q chosen q' busy' credit' := by
  cases busy with
  | some id => simp [pfc.host.ready, core.option.Option.is_some] at run
  | none =>
  simp only [pfc.host.ready, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ite_false] at run
  have popped : ∀ {o : Option event.PayloadId} {q1 : Contents}, hostQueue.pop q = ok (o, q1) →
      q.contents.head? = o ∧ q1.contents = q.contents.tail := by
    intro o q1 pop
    simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue,
      alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.pop,
      alloc.collections.vec_deque.VecDeque.pop_front] at pop
    exact ⟨pop.1, by rw [← pop.2]⟩
  -- Without a paused class the head leaves.
  have head : ∀ {sets}, choice x.image sets none (seenOf x q.contents) =
        (if (seenOf x q.contents).isEmpty then none else some 0) →
      (do let (o, q1) ← hostQueue.pop q
          match o with
          | none => ok (core.result.Result.Ok (E := ExecutionError) none, q1, none, false, none)
          | some id => ok (core.result.Result.Ok (some (link, id)), q1, o, false, none)) =
        ok (.Ok chosen, q', busy', token, credit') →
      (none : Option event.PayloadId) = none ∧ token = false ∧
        Readied x link sets none q chosen q' busy' credit' := by
    intro sets which run
    obtain ⟨⟨o, q1⟩, pop, run⟩ := bound run
    obtain ⟨front, tail⟩ := popped pop
    rw [Readied, which]
    cases content : q.contents with
    | nil =>
      rw [content] at front tail
      subst front
      cases same run
      exact ⟨rfl, rfl, rfl, tail, rfl, rfl⟩
    | cons id rest =>
      rw [content] at front tail
      subst front
      cases same run
      exact ⟨rfl, rfl, id, rfl, tail, rfl, rfl, rfl⟩
  cases credit with
  | none =>
    cases sets with
    | none => exact head rfl run
    | some sets =>
      obtain ⟨blocked, any, run⟩ := bound run
      cases blocked with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        exact head (idle_position any _ _) run
      | true =>
      simp only [ite_true] at run
      obtain ⟨r, first, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok hit =>
      obtain ⟨cf, again, run⟩ := bound run
      cases same again
      have which : choice x.image (some sets) none (seenOf x q.contents) = hit.map (·.val) :=
        (first_position inv reads classes first).symm
      rw [Readied, which]
      cases hit with
      | none => cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some place =>
        dsimp only at run
        obtain ⟨⟨o, q1⟩, take, run⟩ := bound run
        change alloc.collections.vec_deque.VecDeque.remove q place = _ at take
        cases found : q.contents[place.val]? with
        | none =>
          simp only [alloc.collections.vec_deque.VecDeque.remove, found] at take
          cases same take
          obtain ⟨_, made, run⟩ := bound run
          cases same made
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | some id =>
          simp only [alloc.collections.vec_deque.VecDeque.remove, found] at take
          cases same take
          obtain ⟨_, made, run⟩ := bound run
          cases same made
          obtain ⟨_, again, run⟩ := bound run
          cases same again
          cases same run
          exact ⟨rfl, rfl, id, found, rfl, rfl, rfl, rfl⟩
  | some credit =>
    obtain ⟨r, first, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok hit =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    unfold pfc.host.credit_head at first
    rw [head_read, bind_ok] at first
    have at' : choice x.image sets (some credit) (seenOf x q.contents) =
        if (q.contents.head?.map (seenAt x)).any (affords credit) then some 0 else none := by
      simp only [choice, seenOf, List.head?_map]; rfl
    rw [Readied, at']
    cases content : q.contents with
    | nil =>
      rw [content] at first
      cases same first
      cases same run
      exact ⟨rfl, rfl, rfl, content, rfl, rfl⟩
    | cons id rest =>
    rw [content] at first
    simp only [List.head?_cons] at first
    rw [reads] at first
    obtain ⟨r, read, first⟩ := bound first
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at first
    | Ok d =>
    obtain ⟨cf, again, first⟩ := bound first
    cases same again
    obtain ⟨e, stored, rfl⟩ := packet_read inv read
    obtain ⟨n, units, first⟩ := bound first
    obtain ⟨o, fit, first⟩ := bound first
    cases same first
    have paid := paid_iff units
    have seen : seenAt x id = some (e.sourceTime, { e.descriptor with ecn_marked := false }) := by
      simp [seenAt, stored, resident, Resident.seen]
    have test : (Option.map (seenAt x) (id :: rest).head?).any (affords credit) =
        decide (n.val ≤ credit.available_credits.val) := by
      simp only [List.head?_cons, Option.map_some, Option.any_some, affords, seen, Option.all_some, ← paid]
    rw [test]
    simp only [core.bool.Bool.then_some] at fit
    split at fit
    · rename_i enough
      have enough : n.val ≤ credit.available_credits.val := by simpa [UScalar.le_equiv] using enough
      cases same fit
      obtain ⟨_, lifted, run⟩ := bound run
      cases same lifted
      obtain ⟨r1, made, run⟩ := bound run
      have made : core.option.Option.ok_or (U64.checked_sub credit.available_credits n)
        (ExecutionError.InvalidSchedulerState node) = ok r1 := made
      have sub := U64.checked_sub_bv_spec credit.available_credits n
      cases left : U64.checked_sub credit.available_credits n with
      | none => rw [left] at sub; simp at sub; omega
      | some new =>
      rw [left] at sub made
      cases same made
      obtain ⟨_, again, run⟩ := bound run
      cases same again
      obtain ⟨⟨o, q1⟩, pop, run⟩ := bound run
      obtain ⟨front, tail⟩ := popped pop
      rw [content] at front tail
      subst front
      obtain ⟨_, made, run⟩ := bound run
      cases same made
      obtain ⟨_, again, run⟩ := bound run
      cases same again
      cases same run
      rw [decide_eq_true enough]
      refine ⟨rfl, rfl, id, rfl, tail, rfl, rfl, ?_⟩
      simp only [Option.map_some, pay, seen, Option.some.injEq]
      congr 1
      refine UScalar.eq_of_val_eq ?_
      have value := cost_of units
      have less := credit.available_credits.hBounds
      change new.val = (BitVec.ofNat _ _).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at less ⊢; omega), ← value]
      exact sub.2.1
    · rename_i short
      have short : ¬ n.val ≤ credit.available_credits.val := by simpa [UScalar.le_equiv] using short
      cases same fit
      cases same run
      rw [decide_eq_false short]
      exact ⟨rfl, rfl, rfl, content, rfl, rfl⟩

/-! ## The link's flow control around the call -/

/-- The two reads of the link, and the write-back of its credits. -/
theorem controlled {HPCC : Bool} {link : image.HostPfcState} {sets : Option Paused}
    {credit : Option image.CreditEgressState} {back}
    (paused : image.HostPfcState.paused_in HPCC link.paused_by_controller link.extra = ok sets)
    (lent : image.HostPfcState.credit_in_mut HPCC link.extra = ok (credit, back)) (net) (seen : List Seen) :
    serves HPCC net (some link) seen = choice net sets credit seen ∧
      some { link with extra := back credit } = some link ∧
      ∀ packet, some { link with extra := back (credit.map (pay · packet)) } =
        billed HPCC packet (some link) := by
  obtain ⟨a, b, extra⟩ := link
  cases extra with
  | none => cases same paused; cases same lent; exact ⟨rfl, rfl, fun _ => rfl⟩
  | some extra =>
    cases extra with
    | Credit credit => cases same paused; cases same lent; exact ⟨rfl, rfl, fun _ => rfl⟩
    | Hpcc hpcc =>
      cases same lent
      unfold image.HostPfcState.paused_in at paused
      refine ⟨?_, rfl, fun _ => rfl⟩
      cases HPCC <;> cases on : hpcc.link_pfc <;> simp [on] at paused <;> subst paused <;>
        simp [serves, gate, on]
    | CreditHpcc credit hpcc =>
      cases same paused
      cases HPCC <;> cases same lent <;> exact ⟨rfl, rfl, fun _ => rfl⟩

end DispatchProof.HostArm
