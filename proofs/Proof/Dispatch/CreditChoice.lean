import Proof.Dispatch.PfcChoice
import Proof.Credit.Next
import Proof.RoundRobin.Choice

/-! # Which packet a credited port wakes for

`switch_credit_next_eligible` (`executor/src/scalar/switch.rs`) lets the
discipline choose the winner first, on a copy of the scheduler, and tests the
credits on that winner only. The round-robin row proves the choice, the credit
row the test. Here they meet the shipped collections. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion CreditProof

/-! ## The specification -/

/-- The round-robin state of a scheduler, if it has one. -/
def roundOf : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q) → Option RoundSpec.State
  | .DeficitRoundRobin s => some (RoundProof.drrState s)
  | .WeightedRoundRobin s => some (RoundProof.wrrState s)
  | _ => none

/-- The packet that the discipline serves next. FIFO, strict priority and WFQ
    keep their queue in service order. -/
def winner (kind : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q))
    (waiting : List LeanGuard.Days.Semantics.Packet) : Option LeanGuard.Days.Semantics.Packet :=
  match roundOf kind with
  | none => waiting.head?
  | some state =>
    match RoundSpec.choose state waiting waiting with
    | .ok (some service) => some service.selected
    | _ => none

/-- **A credited port wakes for the discipline's winner if the credits pay for
    all of it.** Without credits of its own the port wakes for its head. A port
    whose credits are used up wakes for nothing. -/
def afforded (control : image.CreditQueueState)
    (kind : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q))
    (seen : List Seen) : Option Nat :=
  match control.egress with
  | none => (descriptors seen).head?.map (·.id.val)
  | some credit =>
    if credit.available_credits.val = 0 then none
    else CreditSpec.eligible (balance credit)
      ((winner kind ((descriptors seen).map RoundProof.packet)).map fun p => (p.id, p.sizeBytes))

/-! ## The shipped reads -/

/-- The credits cover the packet's units exactly when they cover its bytes. -/
theorem paid_iff {credit : image.CreditEgressState} {size n : U64}
    (units : credit.packet_units size = ok n) : n.val ≤ credit.available_credits.val ↔
      size.val ≤ credit.available_credits.val * credit.unit_bytes.val := by
  rcases Nat.eq_zero_or_pos size.val with zero | some'
  · have : size = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
    simp only [image.CreditEgressState.packet_units, this, ↓reduceIte] at units
    cases same units
    simp [zero]
  · rcases Nat.eq_zero_or_pos credit.unit_bytes.val with none' | unit
    · exfalso
      have a : ¬size = 0#u64 := by intro eq; simp [eq] at some'
      have b : credit.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using none')
      simp [image.CreditEgressState.packet_units, a, b, core.num.U64.div_ceil, UScalar.div_ceil] at units
    · obtain ⟨m, run, value⟩ := egress_units credit size unit
      cases same (units.symm.trans run)
      rw [value]; exact CreditSpec.cost_le unit _ _

/-- The test of the credits on one packet. -/
theorem tested {credit : image.CreditEgressState} {p : image.PacketDescriptor} {n : U64} {r}
    (units : credit.packet_units p.size_bytes = ok n)
    (fit : core.bool.Bool.then_some (credit.available_credits >= n) p.id = ok r) :
    r.map (·.val) = CreditSpec.eligible (balance credit) (some (p.id.val, p.size_bytes.val)) := by
  have answer : r = if credit.available_credits >= n then some p.id else none := by
    simp only [core.bool.Bool.then_some] at fit
    split at fit <;> simp_all
  have paid := paid_iff units
  rw [answer]
  simp only [ge_iff_le, UScalar.le_equiv, CreditSpec.eligible, balance, Option.bind_some, ← paid]
  split_ifs <;> simp

/-- A queued packet and its descriptor. -/
def Stands (x : Rust) (i : event.PayloadId) (d : image.PacketDescriptor) : Prop :=
  d.id = i ∧ ∃ r, packet_store.PacketStore.get StoreProof.residentInst StoreProof.copyInst x.packets i =
    ok (some r) ∧ r.descriptor = d

theorem Stands.queued {x : Rust} {ids : List event.PayloadId} {ds : List image.PacketDescriptor}
    {d : image.PacketDescriptor} (all : List.Forall₂ (Stands x) ids ds)
    (mem : d ∈ ds) : d.id ∈ ids := by
  induction all with
  | nil => cases mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_cons.mpr (.inl head.1)
    · exact List.mem_cons.mpr (.inr (ih rest))

theorem standing {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    {ids : List event.PayloadId}
    (named : (seenOf x ids).map (fun x => x.map fun y => y.2.id.val) = (ids.map (·.val)).map some) :
    ∃ ds, List.Forall₂ (Stands x) ids ds ∧
      descriptors (seenOf x ids) = ds.map fun d => { d with ecn_marked := false } := by
  induction ids with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons i ids ih =>
    simp only [seenOf, List.map_cons, List.cons.injEq] at named
    obtain ⟨ds, all, eq⟩ := ih named.2
    cases stored : packets x i.val with
    | none => simp [stored] at named
    | some e =>
      have owned : e.descriptor.id = i :=
        UScalar.eq_of_val_eq (by simpa [stored, resident, Resident.seen] using named.1)
      have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
        StoreProof.reads x.packets inv i
      have there := stored
      simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, Option.map_eq_some_iff] at there
      obtain ⟨r, found, rfl⟩ := there
      rw [found] at get
      refine ⟨r.descriptor :: ds, .cons ⟨owned, r, get, rfl⟩ all, ?_⟩
      simp only [seenOf, descriptors] at eq
      simp only [seenOf, List.map_cons, descriptors, stored, Option.map_some, List.filterMap_cons, eq]
      rfl

theorem collected {x : Rust} {left right : Slice event.PayloadId} {ds : List image.PacketDescriptor}
    (all : List.Forall₂ (Stands x) (left.val ++ right.val) ds) {before out : alloc.vec.Vec image.PacketDescriptor}
    {missing} (i : Usize)
    (run : switch.waiting_packets_loop x.packets left right before i = ok (out, missing)) :
    missing = none ∧ out.val = before.val ++ ds.drop i.val := by
  have size := all.length_eq
  rw [switch.waiting_packets_loop.eq_def] at run
  obtain ⟨total, add, run⟩ := bound run
  have sum : total.val = left.val.length + right.val.length := by
    have := UScalar.add_equiv (Slice.len left) (Slice.len right)
    rw [add] at this
    simpa using this.2.1
  split at run
  · rename_i more
    have inside : i.val < (left.val ++ right.val).length := by
      rw [List.length_append, ← sum]; exact more
    rw [PfcControl.Switch.at_refines _ _ _ i inside, bind_ok] at run
    have here := (List.forall₂_iff_get.mp all).2 i.val inside (size ▸ inside)
    obtain ⟨_, r, get, eq⟩ := here
    simp only [List.get_eq_getElem] at get eq
    rw [show packet_store.PacketStore.get ResidentPacket.Insts.Days_executorPacket_storeResident
      ResidentPacket.Insts.CoreMarkerCopy x.packets _ = ok (some r) from get, bind_ok] at run
    obtain ⟨next, push, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have pushed : next.val = before.val ++ [r.descriptor] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · cases same push; simp
      · simp at push
    have moved : j.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [step] at this
      simpa using this.2.1
    obtain ⟨done, rest⟩ := collected all j run
    refine ⟨done, ?_⟩
    rw [rest, pushed, moved, eq, List.append_assoc]
    congr 1
    exact (List.drop_eq_getElem_cons (size ▸ inside)).symm
  · rename_i less
    cases same run
    refine ⟨rfl, ?_⟩
    have : ds.length ≤ i.val := by
      rw [← size, List.length_append, ← sum]
      exact Nat.le_of_not_lt less
    rw [List.drop_eq_nil_of_le this, List.append_nil]
termination_by (left.val ++ right.val).length - i.val
decreasing_by omega

theorem copied (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := by
  obtain ⟨l, run, val, _⟩ := Protocols.success (List.clone_spec (clone := core.clone.CloneU64.clone)
    (l := v.slice.val) fun _ _ => rfl)
  have whole : Slice.clone core.clone.CloneU64.clone v.slice = ok v.slice := by
    simp only [Slice.clone, run, bind_tc_ok, ok.injEq]
    exact (Slice.eq_iff _ _).mpr (by rw [Slice.from_val]; exact val)
  simp only [alloc.vec.CloneVec.clone, whole, bind_tc_ok]

/-- The descriptors of the queue, in queue order. -/
theorem gathered {x : Rust} {q : image.SwitchQueueState} {ds : List image.PacketDescriptor} {r}
    (all : List.Forall₂ (Stands x) q.queue.contents ds)
    (run : switch.waiting_packets x.packets q = ok r) : ∃ packets, r = .Ok packets ∧ packets.val = ds := by
  unfold switch.waiting_packets at run
  obtain ⟨⟨left, right⟩, cut, run⟩ := bound run
  have ring : left.val ++ right.val = q.queue.contents := by
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · cases same cut; simp [Slice.from_val]
    · simp at cut
  obtain ⟨⟨packets, missing⟩, gather, run⟩ := bound run
  obtain ⟨rfl, listed⟩ := collected (ring ▸ all) 0#usize gather
  cases same run
  exact ⟨packets, rfl, by simpa using listed⟩

/-- The trial's winner is the round-robin specification's. -/
theorem tried {x : Rust} {q : image.SwitchQueueState} {node : event.NodeId} {w}
    {ds : List image.PacketDescriptor} {state : RoundSpec.State}
    (run : switch.credit_trial x.packets q node = ok (.Ok w))
    (all : List.Forall₂ (Stands x) q.queue.contents ds) (some' : ds ≠ [])
    (round : roundOf q.scheduler = some state) :
    ∃ d service, w = some d ∧ d ∈ ds ∧ service.selected = RoundProof.packet d ∧
      RoundSpec.choose state (ds.map RoundProof.packet) (ds.map RoundProof.packet) = .ok (some service) := by
  unfold switch.credit_trial at run
  obtain ⟨_, gather, run⟩ := bound run
  obtain ⟨packets, rfl, listed⟩ := gathered all gather
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨kind, clone, run⟩ := bound run
  have view : packets.deref.val = ds := by
    rw [← listed]; unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  have live : packets.deref.val ≠ [] := by rw [view]; exact some'
  obtain ⟨⟨r, after⟩, select, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok out =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  have settle : ∀ (which : RoundSpec.Kind) (a b : alloc.vec.Vec U64) (u : U64),
      kind = RoundProof.wrap _ which a b u → state = RoundProof.profile which a b u →
      ∃ d service, w = some d ∧ d ∈ ds ∧ service.selected = RoundProof.packet d ∧
        RoundSpec.choose state (ds.map RoundProof.packet) (ds.map RoundProof.packet) =
          .ok (some service) := by
    intro which a b u eq st
    rw [eq] at select
    obtain ⟨rank, steps, d, rfl, at', spec⟩ := RoundProof.scheduler_select_position_ran live select
    obtain ⟨next, skipped, chosen⟩ := spec (ds.map RoundProof.packet)
    rw [view] at chosen
    obtain ⟨got, index, run⟩ := bound run
    cases same run
    have : got = d := by
      have at' : packets.val[rank.val]? = some d := by rw [listed, ← view]; exact at'
      rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
        at'] at index
      exact (same index).symm
    exact ⟨d, _, by rw [this], view ▸ List.mem_of_getElem? at', rfl, st ▸ chosen⟩
  cases which : q.scheduler with
  | Fifo => simp [which, roundOf] at round
  | StaticPriority _ => simp [which, roundOf] at round
  | WeightedFairQueue _ => simp [which, roundOf] at round
  | DeficitRoundRobin s =>
    rw [which] at clone round
    simp only [model.SchedulerKind.Insts.CoreCloneClone.clone,
      model.DrrSchedulerState.Insts.CoreCloneClone.clone, copied, bind_ok, lift] at clone
    cases same clone
    exact settle .drr s.quanta_bytes s.deficits_bytes s.current_class rfl (Option.some.inj round).symm
  | WeightedRoundRobin s =>
    rw [which] at clone round
    simp only [model.SchedulerKind.Insts.CoreCloneClone.clone,
      model.WrrSchedulerState.Insts.CoreCloneClone.clone, copied, bind_ok, lift] at clone
    cases same clone
    exact settle .wrr s.weights s.packets_sent_in_round s.current_class rfl (Option.some.inj round).symm

/-- Marks play no part in the discipline. -/
theorem erased (ds : List image.PacketDescriptor) :
    ((ds.map fun d => ({ d with ecn_marked := false } : image.PacketDescriptor)).map RoundProof.packet) =
      ds.map RoundProof.packet := by
  rw [List.map_map]; rfl

/-- A wake under credit names the selected packet, which is still queued. -/
theorem paid_queued {x : Rust} {node : image.NodeDescriptor} {q : image.SwitchQueueState}
    {control : image.CreditQueueState} {next}
    (run : switch.TransitionState.switch_credit_next_eligible x node q control = ok (.Ok next))
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some) :
    next.map (·.val) = afforded control q.scheduler (seenOf x q.queue.contents) ∧
      ∀ id, next = some id → id ∈ q.queue.contents := by
  obtain ⟨ds, all, seen⟩ := standing inv named
  unfold switch.TransitionState.switch_credit_next_eligible at run
  obtain ⟨head, front, run⟩ := bound run
  have front' : head = q.queue.contents.head? := by
    cases h : q.queue.contents.head? <;>
      simp_all [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head,
        alloc.collections.vec_deque.VecDeque.front, core.option.OptionShared0T.copied]
  subst front'
  rw [afforded, seen, erased]
  cases content : q.queue.contents with
  | nil =>
    rw [content] at all run
    cases all
    cases same run
    cases control.egress with
    | none => simp
    | some credit =>
      have idle : winner q.scheduler [] = none := by
        unfold winner
        cases roundOf q.scheduler <;> rfl
      simp [idle, CreditSpec.eligible]
  | cons i rest =>
    have whole := all
    rw [content] at all run
    cases all with
    | cons here later =>
    rename_i d ds
    simp only [List.head?_cons, credit.next] at run
    cases egress : control.egress with
    | none =>
      rw [egress] at run
      cases same run
      simp [here.1]
    | some credit =>
      rw [egress] at run
      simp only at run ⊢
      split at run
      · rename_i zero
        cases same run
        simp [zero]
      rename_i more
      have more' : ¬credit.available_credits.val = 0 := fun eq =>
        more (UScalar.eq_of_val_eq (by simpa using eq))
      rw [ite_eq_right more']
      obtain ⟨serves, asks, run⟩ := bound run
      have final : ∀ p : image.PacketDescriptor, p.id ∈ i :: rest →
          (do let n ← credit.packet_units p.size_bytes
              let r ← core.bool.Bool.then_some (credit.available_credits >= n) p.id
              ok (core.result.Result.Ok (E := ExecutionError) r)) = ok (.Ok next) →
          next.map (·.val) = CreditSpec.eligible (balance credit) (some (p.id.val, p.size_bytes.val)) ∧
            ∀ id, next = some id → id ∈ i :: rest := by
        intro p mem run
        obtain ⟨n, units, run⟩ := bound run
        obtain ⟨r, fit, run⟩ := bound run
        cases same run
        refine ⟨tested units fit, ?_⟩
        simp only [core.bool.Bool.then_some] at fit
        split at fit <;> cases same fit <;> simp
        exact List.mem_cons.mp mem
      cases serves with
      | true =>
        have plain : winner q.scheduler ((d :: ds).map RoundProof.packet) = some (RoundProof.packet d) := by
          unfold winner
          cases kind : q.scheduler <;> simp [kind, scheduler_serves_head] at asks <;> rfl
        rw [plain]
        obtain ⟨r, read, run⟩ := bound run
        have read : resident_packet x.packets i = ok r := read
        have whole : resident_packet x.packets i = ok (.Ok d) := by
          obtain ⟨_, r, get, eq⟩ := here
          unfold resident_packet
          rw [show packet_store.PacketStore.get ResidentPacket.Insts.Days_executorPacket_storeResident
            ResidentPacket.Insts.CoreMarkerCopy x.packets i = ok (some r) from get, ← eq]
          simp [core.option.Option.map, core.option.Option.ok_or,
            resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once]
        cases same (read.symm.trans whole)
        obtain ⟨cf, again, run⟩ := bound run
        cases same again
        exact final d (by rw [here.1]; simp) run
      | false =>
        obtain ⟨state, round⟩ : ∃ state, roundOf q.scheduler = some state := by
          cases kind : q.scheduler <;> simp [kind, scheduler_serves_head] at asks <;> exact ⟨_, rfl⟩
        obtain ⟨r, trial, run⟩ := bound run
        cases r with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok w =>
        obtain ⟨cf, again, run⟩ := bound run
        cases same again
        obtain ⟨p, service, rfl, mem, which, choice⟩ := tried trial whole (by simp) round
        have named : winner q.scheduler ((d :: ds).map RoundProof.packet) = some (RoundProof.packet p) := by
          unfold winner
          rw [round]
          simp only [choice, which]
        rw [named]
        exact final p (content ▸ Stands.queued whole mem) run

/-- **The decision of a credited port is the specification's.** -/
theorem paid {x : Rust} {node : image.NodeDescriptor} {q : image.SwitchQueueState}
    {control : image.CreditQueueState} {next}
    (run : switch.TransitionState.switch_credit_next_eligible x node q control = ok (.Ok next))
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some) :
    next.map (·.val) = afforded control q.scheduler (seenOf x q.queue.contents) :=
  (paid_queued run inv named).1

end DispatchProof.SwitchArm
