import Proof.Dispatch.HostState
import Proof.Dispatch.PfcChoice
import Proof.Dispatch.CreditChoice
import Proof.Dispatch.HostCard
import Proof.Credit.HostReady

/-! # Whom the network card of a host takes

`takes` is the choice of the card (`Proof.Card.Spec`), if the credit covers for the packet. It is a function of the
state of the host and of the packets in its queue. `sends_refines`: `card::sends`
(`executor/src/scalar/card.rs`) returns this choice. Every lemma here reads that off a successful call. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion SwitchArm
open CardSpec (Choice Packet Card Class)

/-! ## The specification -/

/-- No controller has paused the class of the packet. -/
def passes (net : image.SimulationImage) (sets : Paused) (packet : Seen) : Bool :=
  packet.all fun p => (flowAt net p.2.flow).all fun f => openAt sets (PfcControl.Admission.packetClass f p.2.kind)

/-- The credits pay for the whole packet. -/
def affords (credit : image.CreditEgressState) (packet : Seen) : Bool :=
  packet.all fun p => decide (p.2.size_bytes.val ≤ credit.available_credits.val * credit.unit_bytes.val)

/-- An ACK, a NACK or a CNP. -/
def control (kind : image.PacketKind) : Bool :=
  match (image.PacketKind.is_roce_control kind).match with
  | .ok b => b
  | _ => false

/-- The credits at the link out of a host, if it has any. -/
def creditOf (port : Option image.HostPfcState) : Option image.CreditEgressState :=
  match port.bind (·.extra) with
  | some (.Credit credit) | some (.CreditHpcc credit _) => some credit
  | _ => none

/-- **The packet of the queue that may leave**, by its position: the first whose class is not paused. A host without
    link control serves its queue in order. -/
def firstOf (net : image.SimulationImage) (port : Option image.HostPfcState) (seen : List Seen) : Option Nat :=
  match port with
  | none => if seen.isEmpty then none else some 0
  | some link => seen.findIdx? (passes net link.paused_by_controller)

/-- What the card reads of this packet. -/
def frontOf (seen : List Seen) (first : Option Nat) : Option Packet :=
  first.map fun i => if seen[i]?.join.any (control ·.2.kind) then .control else .plain

/-- The credits that the next packet of a sender needs. -/
def needs (credit : image.CreditEgressState) (sender : image.FlowGeneratorState)
    (pairs : Option roce_selective.HostSelectiveRoceState) : Option Nat :=
  match (scalar.credit.next_units 0#u64 credit sender pairs).match with
  | .ok (.Ok n) => some n.val
  | _ => none

/-- The credits suffice for the packet of this choice. -/
def covers (s : image.HostState) (seen : List Seen) (first : Option Nat) (choice : Choice) : Bool :=
  (creditOf s.pfc).all fun credit => match choice with
    | .queue => (first.bind (seen[·]?)).any (affords credit)
    | .sender p => (s.generators.val[p]?).any fun g => (needs credit g s.roce_selective).any (· ≤ credit.available_credits.val)

/-- The card of a host. Without link control nobody waits at it. -/
def cardOf (port : Option image.HostPfcState) : Card := (port.map card).getD {}

/-- The classes that are paused. -/
def pausedOf (port : Option image.HostPfcState) : Class → Bool := (port.map paused).getD fun _ => false

/-- **Whom the card of a host takes now.** -/
def takes (net : image.SimulationImage) (s : image.HostState) (seen : List Seen) : Option Choice :=
  let first := firstOf net s.pfc seen
  (cardOf s.pfc).sends s.generators.val.length (pausedOf s.pfc) (frontOf seen first) (covers s seen first)

/-! ## The scan of the queue -/

section Scan

variable {T : Type} {lookup : PfcControl.Switch.ClassRead T} {ctx : T}
  {bits : Aeneas.Std.Array Bool 8#usize} {hit : Option (Usize × event.PayloadId)} {reads : Usize}
  {may : event.PayloadId → Bool}

/-- The class of the packet is read, and the gate bit of that class is `b`. -/
def Reads (lookup : PfcControl.Switch.ClassRead T) (ctx : T) (bits : Aeneas.Std.Array Bool 8#usize)
    (b : Bool) (id : event.PayloadId) : Prop :=
  ∃ p : Usize, lookup.call ctx id = ok (.Ok p) ∧ bits.val[p.val]? = some b

private theorem position_slice (agree : ∀ {b id}, Reads lookup ctx bits b id → may id = !b)
    (part : Slice event.PayloadId) (base i : Usize)
    (run : pfc.scan_slice_loop lookup part base bits ctx i = ok (.Ok (hit, reads))) :
    hit.map (fun p => (p.1.val, some p.2)) =
      ((part.val.drop i.val).findIdx? may).map fun n => (base.val + (n + i.val), part.val[n + i.val]?) := by
  rw [pfc.scan_slice_loop.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : i.val < part.val.length := by
      have := (UScalar.lt_equiv _ _).mp more; simpa using this
    obtain ⟨id, slot, run⟩ := bound run
    have here : part.val[i.val]? = some id := by
      rw [Slice.index_usize, Slice.getElem?_Usize_eq] at slot
      cases h : part.val[i.val]? <;> simp [h] at slot; rw [slot]
    obtain ⟨r, call, run⟩ := bound run
    rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp here).2, List.findIdx?_cons]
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
      cases (part.val.drop (i.val + 1)).findIdx? may <;> simp [Nat.add_assoc, Nat.add_comm 1 i.val]
    | false =>
      obtain ⟨pos, add, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      have := UScalar.add_equiv base i
      rw [add] at this; simp [this.2.1, here]
  · rename_i stop
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    have past : part.val.length ≤ i.val := by
      have := mt (UScalar.lt_equiv i (Slice.len part)).mpr stop
      simpa using this
    simp [List.drop_eq_nil_of_le past]
termination_by part.val.length - i.val
decreasing_by omega

/-- **The scan finds the first open packet of the whole queue**, with its position. -/
theorem position (agree : ∀ {b id}, Reads lookup ctx bits b id → may id = !b)
    {left right : Slice event.PayloadId}
    (run : pfc.scan lookup left right bits ctx = ok (.Ok (hit, reads))) :
    hit.map (fun p => (p.1.val, some p.2)) =
      ((left.val ++ right.val).findIdx? may).map fun n => (n, (left.val ++ right.val)[n]?) := by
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
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add, Nat.add_zero] at one
  rw [List.findIdx?_append]
  cases found : left.val.findIdx? may with
  | some n =>
    rw [found] at one
    cases hit1 with
    | none => cases one
    | some p =>
    simp [core.option.Option.is_some] at run
    obtain ⟨rfl, _⟩ := run
    rw [one]
    have inside : n < left.val.length := (List.findIdx?_eq_some_iff_getElem.mp found).1
    simp [List.getElem?_append_left inside]
  | none =>
    rw [found] at one
    cases hit1 with
    | some p => cases one
    | none =>
    simp only [core.option.Option.is_some] at run
    have two := position_slice agree right _ _ run
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.add_zero, Slice.len_val, Slice.length] at two
    rw [two]
    cases right.val.findIdx? may with
    | none => rfl
    | some m => simp [Nat.add_comm m, List.getElem?_append_right]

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

variable {q : Contents} {sets : Paused}
  {packetOps : core.ops.function.Fn (packet_store.PacketStore ResidentPacket) event.PayloadId
    (core.result.Result image.PacketDescriptor ExecutionError)}
  {classOps : PfcControl.Switch.KindRead image.SimulationImage}

/-- What the queue shows of one packet. -/
def seenAt (x : Rust) (id : event.PayloadId) : Seen := ((packets x id.val).map resident).map Resident.seen

/-- With no class paused, the head is the first open packet. -/
theorem idle_position (run : pfc.order.any_paused setOps sets = ok false) (net) (seen : List Seen) :
    seen.findIdx? (passes net sets) = if seen.isEmpty then none else some 0 := by
  have free := idle_reads _ run
  have opens : ∀ i, openAt sets i = true := by
    intro i
    by_cases small : i < 8
    · exact free i (Nat.zero_le _) small
    · have : sets.val[i]? = none := List.getElem?_eq_none (by simpa using small)
      simp [openAt, this]
  have : passes net sets = fun _ => true := by
    funext s; simp [passes, opens]
  rw [this]; cases seen <;> simp [List.findIdx?_cons]

/-- The head of the queue, from its two slices. -/
private theorem head_of {left right : Slice event.PayloadId} {o : Option (Usize × event.PayloadId)}
    (run : card.first_packet left right = ok o) : o = (left.val ++ right.val).head?.map (0#usize, ·) := by
  unfold card.first_packet at run
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq, Slice.length] at run
  have front : ∀ (inside : 0 < (left.val ++ right.val).length) {o},
      (do let pi ← pfc.at event.PayloadId.Insts.CoreMarkerCopy left right 0#usize; ok (some (0#usize, pi))) = ok o →
        o = (left.val ++ right.val).head?.map (0#usize, ·) := by
    intro inside o run
    rw [PfcControl.Switch.at_refines _ _ _ _ (by simpa using inside), bind_ok] at run
    rw [← same run, List.head?_eq_getElem?, List.getElem?_eq_getElem inside]; rfl
  split at run
  · next left0 =>
    split at run
    · next right0 =>
      cases same run
      rw [List.eq_nil_of_length_eq_zero left0, List.eq_nil_of_length_eq_zero right0]; rfl
    · next more => exact front (by simp only [List.length_append]; omega) run
  · next more => exact front (by simp only [List.length_append]; omega) run

/-- **`card::head` finds the packet of `firstOf`.** -/
theorem head_refines (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {left right : Slice event.PayloadId}
    {link : image.HostPfcState} {first : Option (Usize × event.PayloadId)}
    (reads : packetOps.call x.packets = resident_packet x.packets)
    (classes : ∀ f k, classOps.call x.image (f, k) = flow_class x.image f k)
    (run : card.head packetOps classOps (left, right) link x.packets x.image = ok (.Ok first)) :
    first.map (fun p => (p.1.val, some p.2)) =
      (firstOf x.image (some link) (seenOf x (left.val ++ right.val))).map fun n => (n, (left.val ++ right.val)[n]?) := by
  unfold card.head at run
  obtain ⟨blocked, any, run⟩ := bound run
  cases blocked with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨o, look, run⟩ := bound run
    cases same run
    rw [head_of look, firstOf, idle_position any]
    cases content : left.val ++ right.val <;> simp [seenOf]
  | true =>
  simp only [ite_true] at run
  obtain ⟨bits, mask, run⟩ := bound run
  obtain ⟨r, scan, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
  obtain ⟨found, count⟩ := pair
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  cases same run
  have open' : ∀ {b id}, Reads (card.head.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
      packetOps classOps) (x.packets, x.image) bits b id →
      passes x.image link.paused_by_controller (seenAt x id) = !b := by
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
    have gate : b = !openAt link.paused_by_controller p.val := Option.some.inj gate
    simp only [passes, seenAt, stored, Option.map_some, Option.all_some, Resident.seen, resident, flow,
      ← value, gate, Bool.not_not]
  rw [position (may := fun id => passes x.image link.paused_by_controller (seenAt x id)) open' scan, firstOf, seenOf,
    List.findIdx?_map]
  rfl

/-! ## The choice -/

theorem control_kind {kind : image.PacketKind} {b : Bool} (run : image.PacketKind.is_roce_control kind = ok b) :
    control kind = b := by simp only [control, run, Result.match.ok]

/-- The node of `credit::next_units` is only for its error. -/
theorem needs_read {node : event.NodeId} {credit : image.CreditEgressState} {g : image.FlowGeneratorState}
    {pairs : Option roce_selective.HostSelectiveRoceState} {n : U64}
    (run : scalar.credit.next_units node credit g pairs = ok (.Ok n)) : needs credit g pairs = some n.val := by
  have same' : scalar.credit.next_units 0#u64 credit g pairs = ok (.Ok n) := by
    unfold scalar.credit.next_units at run ⊢
    cases kind : g.kind <;> simp only [kind] at run ⊢ <;> first | exact run | cases same run
  simp only [needs, same', Result.match.ok]

/-- **`card::sends` returns the choice of `takes`.** For the queue it names the position of the packet and the packet.
    For a sender it names a class in which the sender waits. -/
theorem sends_refines (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {node : event.NodeId}
    {s : image.HostState} {o : Option card.Choice}
    (reads : packetOps.call x.packets = resident_packet x.packets)
    (classes : ∀ f k, classOps.call x.image (f, k) = flow_class x.image f k)
    (seats : ∀ link, s.pfc = some link → Orderly link s.generators.val.length)
    (run : card.sends packetOps classOps node s x.packets x.image = ok (.Ok o)) :
    o.map choice = takes x.image s (seenOf x s.queue.contents) ∧
      (∀ i id, o = some (.Queue i id) → firstOf x.image s.pfc (seenOf x s.queue.contents) = some i.val ∧
        s.queue.contents[i.val]? = some id) ∧
      ∀ place c, o = some (.Sender place c) → ∃ link, s.pfc = some link ∧ ∃ k : Class, c.val = k.val ∧
        place.val ∈ (card link).waiting k := by
  unfold card.sends at run
  obtain ⟨⟨left, right⟩, cut, run⟩ := bound run
  have whole : left.val ++ right.val = s.queue.contents := by
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · cases same cut; simp [Slice.from_val]
    · simp at cut
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok o' =>
  -- The choice without the credit.
  have chosen : o'.map choice = (cardOf s.pfc).choose s.generators.val.length (pausedOf s.pfc)
        (frontOf (seenOf x s.queue.contents) (firstOf x.image s.pfc (seenOf x s.queue.contents))) ∧
      (∀ i id, o' = some (.Queue i id) → firstOf x.image s.pfc (seenOf x s.queue.contents) = some i.val ∧
        s.queue.contents[i.val]? = some id) ∧
      ∀ place c, o' = some (.Sender place c) → ∃ link, s.pfc = some link ∧ ∃ k : Class, c.val = k.val ∧
        place.val ∈ (card link).waiting k := by
    cases port : s.pfc with
    | none =>
      rw [port] at look
      unfold card.choose at look
      dsimp only at look
      obtain ⟨first, head, look⟩ := bound look
      have empty : ∀ from', ({} : Card).Scanned (fun _ => false) from' none := fun _ k _ q waits => absurd waits (by simp)
      have all : ∀ front, (cardOf none).choose s.generators.val.length (pausedOf none) front = _ := fun front =>
        CardSpec.Card.choose_scanned (c := {}) (front := front) (senders := s.generators.val.length) (by simp) (Nat.zero_le _)
          (empty _) (empty _)
      rw [head_of head, whole] at look
      rw [all]
      cases content : s.queue.contents with
      | nil =>
        rw [content] at look
        obtain ⟨_, queued, look⟩ := bound look
        cases same look; cases same queued
        exact ⟨rfl, by simp, by simp⟩
      | cons id rest =>
        rw [content] at look
        obtain ⟨_, queued, look⟩ := bound look
        cases same look; cases same queued
        exact ⟨rfl, fun i id eq => (by cases eq; exact ⟨rfl, rfl⟩), fun _ _ eq => (by cases eq)⟩
    | some link =>
      rw [port] at look
      obtain ⟨sorted, host, round⟩ := seats link port
      obtain ⟨first, head, agree, queue, sender⟩ := choose_refines packetOps classOps sorted host round look
      have found := head_refines inv reads classes head
      rw [whole] at found
      refine ⟨agree _ ?_ ?_, ?_, ?_⟩
      · cases first with
        | none => cases which : firstOf x.image (some link) (seenOf x s.queue.contents) <;> simp [which, frontOf] at found ⊢
        | some p => cases which : firstOf x.image (some link) (seenOf x s.queue.contents) <;> simp [which, frontOf] at found ⊢
      · rintro i id d rfl asked
        rw [reads] at asked
        obtain ⟨e, stored, rfl⟩ := packet_read inv asked
        cases which : firstOf x.image (some link) (seenOf x s.queue.contents) with
        | none => simp [which] at found
        | some n =>
          simp only [which, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, at'⟩ := found
          have shown : (seenOf x s.queue.contents)[i.val]? = some (some (resident e).seen) := by
            simp [seenOf, ← at', stored]
          simp only [frontOf, Option.map_some, shown, Option.join_some, Option.any_some]
          obtain ⟨b, kind⟩ : ∃ b, image.PacketKind.is_roce_control e.descriptor.kind = ok b := by
            cases e.descriptor.kind <;> exact ⟨_, rfl⟩
          rw [show control (resident e).seen.2.kind = b from control_kind kind, kind]
          cases b <;> simp
      · intro i id eq
        rw [queue i id eq] at found
        cases which : firstOf x.image (some link) (seenOf x s.queue.contents) with
        | none => simp [which] at found
        | some n =>
          simp only [which, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
          exact ⟨by rw [found.1], by rw [found.1]; exact found.2.symm⟩
      · intro place c eq
        obtain ⟨k, is, _, waits⟩ := sender place c eq
        exact ⟨link, rfl, k, is, waits⟩
  obtain ⟨agree, queue, sender⟩ := chosen
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  -- With no credit, or none chosen, this is the result.
  have done : ok (core.result.Result.Ok (E := ExecutionError) o') = ok (.Ok o) →
      (∀ c, o'.map choice = some c → covers s (seenOf x s.queue.contents) (firstOf x.image s.pfc (seenOf x s.queue.contents)) c = true) →
      o.map choice = takes x.image s (seenOf x s.queue.contents) ∧
      (∀ i id, o = some (.Queue i id) → firstOf x.image s.pfc (seenOf x s.queue.contents) = some i.val ∧
        s.queue.contents[i.val]? = some id) ∧
      ∀ place c, o = some (.Sender place c) → ∃ link, s.pfc = some link ∧ ∃ k : Class, c.val = k.val ∧
        place.val ∈ (card link).waiting k := by
    intro eq enough
    cases same eq
    refine ⟨?_, queue, sender⟩
    unfold takes CardSpec.Card.sends
    dsimp only
    rw [← agree]
    cases some' : o.map choice with
    | none => rfl
    | some c => rw [Option.filter_some, ite_eq_left (enough c some')]
  -- The credit does not suffice.
  have short : ∀ c, o'.map choice = some c → covers s (seenOf x s.queue.contents) (firstOf x.image s.pfc (seenOf x s.queue.contents)) c = false →
      ok (core.result.Result.Ok (E := ExecutionError) (none : Option card.Choice)) = ok (.Ok o) →
      o.map choice = takes x.image s (seenOf x s.queue.contents) ∧
      (∀ i id, o = some (.Queue i id) → firstOf x.image s.pfc (seenOf x s.queue.contents) = some i.val ∧
        s.queue.contents[i.val]? = some id) ∧
      ∀ place c, o = some (.Sender place c) → ∃ link, s.pfc = some link ∧ ∃ k : Class, c.val = k.val ∧
        place.val ∈ (card link).waiting k := by
    intro c some' enough eq
    cases same eq
    refine ⟨?_, fun _ _ eq => (by cases eq), fun _ _ eq => (by cases eq)⟩
    unfold takes CardSpec.Card.sends
    dsimp only
    rw [← agree, some', Option.filter_some, enough]; rfl
  cases o' with
  | none => exact done run (by simp)
  | some c =>
  dsimp only at run
  obtain ⟨p, port⟩ : ∃ p, s.pfc = p := ⟨_, rfl⟩
  cases p with
  | none => rw [port] at run; exact done run fun _ _ => by simp [covers, creditOf, port]
  | some link =>
  rw [port] at run
  dsimp only at run
  have credited : image.HostPfcState.credit_state link = ok (creditOf (some link)) := by
    unfold image.HostPfcState.credit_state creditOf
    rcases link with ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl
  rw [credited, bind_ok] at run
  cases credit : creditOf (some link) with
  | none => rw [credit] at run; exact done run fun _ _ => by simp [covers, port, credit]
  | some money =>
  rw [credit] at run
  dsimp only at run
  cases c with
  | Queue i id =>
    dsimp only at run
    rw [reads] at run
    obtain ⟨r, asked, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok d =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    obtain ⟨e, stored, rfl⟩ := packet_read inv asked
    obtain ⟨n, units, run⟩ := bound run
    obtain ⟨first, at'⟩ := queue i id rfl
    have test : covers s (seenOf x s.queue.contents) (firstOf x.image s.pfc (seenOf x s.queue.contents)) (choice (.Queue i id)) =
        decide (n.val ≤ money.available_credits.val) := by
      have shown : (seenOf x s.queue.contents)[i.val]? = some (some (resident e).seen) := by simp [seenOf, at', stored]
      simp only [covers, choice, port, credit, Option.all_some]
      rw [← port, first]
      simp only [Option.bind_some, shown, Option.any_some, affords, Option.all_some, Resident.seen, resident, ← paid_iff units]
    split at run
    · next enough =>
      exact done run fun c eq => by cases eq; rw [test]; simpa [UScalar.le_equiv] using enough
    · next less => exact short _ rfl (by rw [test]; simpa [UScalar.le_equiv] using less) run
  | Sender place class' =>
    dsimp only at run
    obtain ⟨g, look, run⟩ := bound run
    have at' := looked look
    obtain ⟨r, asked, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok n =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    have test : covers s (seenOf x s.queue.contents) (firstOf x.image s.pfc (seenOf x s.queue.contents)) (choice (.Sender place class')) =
        decide (n.val ≤ money.available_credits.val) := by
      simp only [covers, choice, port, credit, Option.all_some, at', Option.any_some, needs_read asked]
    dsimp only at run
    split at run
    · next enough =>
      exact done run fun c eq => by cases eq; rw [test]; simpa [UScalar.le_equiv] using enough
    · next less => exact short _ rfl (by rw [test]; simpa [UScalar.le_equiv] using less) run

/-! ## What does not matter for the choice -/

/-- The choice reads neither the queue of the state nor what `erase` takes away. -/
theorem takes_erase (net : image.SimulationImage) (s : image.HostState) (seen : List Seen) :
    takes net (erase s) seen = takes net s seen := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pfc, _, _, _, _, _⟩ := s
  rcases pfc with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

end DispatchProof.HostArm
