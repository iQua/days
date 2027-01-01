import Proof.Dispatch.SwitchEnds
import Proof.Dispatch.SourceStore
import Proof.Credit.Refund
import Proof.Dispatch.SwitchCredit
import Proof.Dispatch.ControlFrame

/-! # A credit return arrives at a switch

The credits go back to the output port that the frame names. If its transmitter is idle and
no wake-up is pending, the port wakes for the packet that its discipline picks next, if the
credits pay for it. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm
open ControlFrame (result)


/-- The credits of a port after a return: the shipped refund, or nothing if it refuses. -/
def repaid (node : event.NodeId) (header : image.CreditReturnHeader) (egress : image.CreditEgressState) :
    Option image.CreditEgressState :=
  match result (scalar.credit.refund node header.controlled_link egress header) with
  | some (.Ok (), after) => some after
  | _ => none

/-- **The refund is the credit specification's**: the counter grows by the credits of the
    frame, and stays within the grant of the port. -/
theorem repaid_spec {node : event.NodeId} {header : image.CreditReturnHeader} {egress after : image.CreditEgressState}
    (run : repaid node header egress = some after) :
    CreditProof.grant after = CreditProof.grant egress ∧
      CreditSpec.refund (CreditProof.grant egress) header.controlled_link.val header.controlled_link.val
        egress.available_credits.val header.credits.val = some after.available_credits.val := by
  have spec := CreditProof.refund_refines node header.controlled_link egress header
  unfold repaid at run
  split at spec
  · rw [spec] at run; cases run
  · rename_i value is
    obtain ⟨free, rfl, does⟩ := spec
    rw [does] at run
    cases run
    exact ⟨rfl, is⟩

/-- The control of a port after a credit return: the frame must name the link of the port,
    and the port must have credits of its own. -/
def repay (a : Raw) (header : image.CreditReturnHeader) (q : image.SwitchQueueState) : Option image.CreditQueueState :=
  if q.egress_link = some header.controlled_link then
    (creditOf q.pfc).bind fun c => c.egress.bind fun egress =>
      (repaid a.target header egress).map fun after => { c with egress := some after }
  else none

/-- **What a credit return does at a switch.** `none` if the packet is no credit return, or
    if the port has no credits of this link. -/
def repays (content : Nat → Nat → Option Content) : Landings (Role H)
  | .host, _, _, _ => none
  | .switch, input, a, seq =>
    match content a.payload.val a.target.val, input.privateState.rest.queues with
    | some (_, packet), [q] =>
      match packet.kind with
      | .CreditReturn header => (repay a header q).map fun c =>
        let next := if input.committedService = [] ∧ input.privateState.wake = false
          then (afforded c q.scheduler input.privateState.waiting).map tokenOf else none
        rung { input.privateState.rest with queues := [{ q with pfc := withCredit q.pfc c }] }
          (input.privateState.wake || next.isSome) next a seq
      | _ => none
    | _, _ => none

/-- The port with one queue that carries the link of the frame. -/
theorem slot_found {queues : Slice image.SwitchQueueState} {q : image.SwitchQueueState} {link : event.LinkId}
    {slot : Usize} (one : queues.val = [q]) (run : scalar.egress_slot queues link = ok slot)
    (inside : slot.val < 1) : slot.val = 0 ∧ q.egress_link = some link := by
  have zero : slot.val = 0 := by omega
  refine ⟨zero, ?_⟩
  unfold scalar.egress_slot at run
  rw [scalar.egress_slot_loop.eq_def] at run
  have more : 0#usize < Slice.len queues := by
    rw [UScalar.lt_equiv]; simp [one]
  rw [ite_eq_left more] at run
  obtain ⟨q', look, run⟩ := bound run
  have here : q' = q := by
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, one] at look
    exact (same look).symm
  subst here
  obtain ⟨b, test, run⟩ := bound run
  cases b with
  | true =>
    simp only [ite_true] at run
    obtain ⟨next, step, run⟩ := bound run
    have eq : next.val = 1 := by
      have := UScalar.add_equiv 0#usize 1#usize
      rw [step] at this; simpa using this.2.1
    rw [scalar.egress_slot_loop.eq_def] at run
    have stop : ¬next < Slice.len queues := by
      rw [UScalar.lt_equiv]; simp [one, eq]
    rw [ite_eq_right stop] at run
    cases same run; omega
  | false =>
    cases h : q'.egress_link <;>
      simp [h, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.LinkId.Insts.CoreCmpPartialEqLinkId,
        event.LinkId.Insts.CoreCmpPartialEqLinkId.eq] at test ⊢
    exact test

/-- The credits of a port, lent and given back. -/
theorem credit_borrowed {q : image.SwitchQueueState} {o back} (run : image.SwitchQueueState.credit_state_mut q = ok (o, back)) :
    o = creditOf q.pfc ∧ ∀ c, o.isSome → back (some c) = { q with pfc := withCredit q.pfc c } := by
  unfold image.SwitchQueueState.credit_state_mut image.SwitchLinkControl.credit_in_mut at run
  rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, bind_ok, uncurry, ite_true] at run <;> cases same run <;>
    refine ⟨rfl, fun c is => ?_⟩ <;> first | rfl | (cases is)

/-- **A credit return at a switch**, on the shipped handler. `stays` says that the facts
    about a port do not read its number of credits. -/
theorem repaid_took {SPRAY : Bool} {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
    {good : Kept → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    (stays : ∀ (rest : Kept) q (c c' : RustTime.image.CreditQueueState), good rest → rest.queues = [q] →
      creditOf q.pfc = some c → c'.ingresses = c.ingresses → good { rest with queues := [{ q with pfc := withCredit q.pfc c' }] })
    {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {R : Row Kept}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {header : RustTime.image.CreditReturnHeader}
    {blank out : Children} (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (owner : node.id = a.target)
    (faces : Facing SPRAY x.image good fix x a node.state_slot.val R e) (is : e.descriptor.kind = .CreditReturn header)
    (run : scalar.switch.TransitionState.switch_credit_return_arrival x node a header blank = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent good x y ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq
      blank out ∧ repays fix.content .switch (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq
        = some l := by
  by_contra no
  unfold scalar.switch.TransitionState.switch_credit_return_arrival at run
  split at run
  · cases same run
  obtain ⟨r, home, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, real.whole, lift, bind_ok] at home
  obtain rfl := same home
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨s, putState⟩, readState, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  have cast : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [cast] at atState writeState
  obtain ⟨q, one⟩ := List.length_eq_one_iff.mp (real.one ordinary s (List.mem_of_getElem? atState))
  try simp only [uncurry] at run
  obtain ⟨slot, find, run⟩ := bound run
  split at run
  · cases same run
  rename_i inside
  have inside : slot.val < 1 := by
    have : slot.val < s.queues.val.length := by simpa [UScalar.le_equiv] using inside
    rw [one] at this; exact this
  obtain ⟨zero, link⟩ := slot_found (by unfold alloc.vec.Vec.deref; exact (Slice.from_val _ _).trans one) find inside
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : q0 = q := by rw [one, zero] at atQueue; simpa using atQueue.symm
  obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
  obtain ⟨which, gives⟩ := credit_borrowed lend
  cases o with
  | none => cases same run
  | some c =>
  try simp only [uncurry] at run
  cases grant : c.egress with
  | none => rw [grant] at run; cases same run
  | some egress =>
  rw [grant] at run
  try simp only at run
  obtain ⟨⟨r1, egress1⟩, refund, run⟩ := bound run
  cases r1 with
  | Err e => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  try simp only [bind_ok, uncurry] at run
  try simp only [gives _ rfl] at run
  let c' : RustTime.image.CreditQueueState := { c with egress := some egress1 }
  let q1 : RustTime.image.SwitchQueueState := { q0 with pfc := withCredit q0.pfc c' }
  let states1 := putState { s with queues := putQueue q1 }
  have states1V : states1.val = x.switch_states.val.set node.state_slot.val { s with queues := putQueue q1 } := writeState _
  have queue1V : (putQueue q1).val = [q1] := by rw [writeQueue, one, zero]; rfl
  obtain ⟨⟨r2, x1⟩, mark, run⟩ := bound run
  cases r2 with
  | Err e => simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  have mark' : scalar.TransitionState.mark_terminal_mode false { x with switch_states := states1 } a.payload = ok (.Ok (), x1) := by
    have mark1 : scalar.TransitionState.mark_terminal { x with switch_states := states1 } a.payload = ok (.Ok (), x1) := mark
    simp only [scalar.TransitionState.mark_terminal_mode, mark1, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      Bool.false_eq_true, ite_false]
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired (x := { x with switch_states := states1 }) real.store mark'
  have lengths := SwitchArrive.retired_lengths (x := { x with switch_states := states1 }) real.store mark'
  simp only [bind_ok, uncurry] at run
  -- The wake-up.
  let x1 : Rust := { x with switch_states := states1, packets := ps }
  have R1 : R = row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image node.state_slot.val s :=
    Option.some.inj (faces.old.symm.trans (row_at (sentBits := fix.sent) (hosts := HostArm.hosts fix.sent) atState))
  have flat : waitingPackets q0 = q0.queue.contents := no_high_credit which.symm
  have queueR : R.queue = q0.queue.contents.map (·.val) := by rw [← flat, R1]; simp only [row, one]; rfl
  have busyR : R.busy = q0.in_service.map (·.val) := by rw [R1]; simp only [row, one]; rfl
  have wakeR : R.wake = q0.tx_ready_pending := by rw [R1]; simp only [row, one, Row.wake, portRow, List.map_cons, List.head?_cons, Option.any_some]
  have away : a.payload.val ∉ R.queue := fun mem => faces.absent (List.mem_append_left _ mem)
  have seen1 : seenOf x1 q0.queue.contents = seenIn x R.queue := by
    rw [queueR]; simp only [seenIn, seenOf, List.map_map]
    refine List.map_congr_left fun i mem => ?_
    have other : i.val ≠ a.payload.val := fun eq => away (by rw [queueR, ← eq]; exact List.mem_map_of_mem mem)
    have eq : packets x1 i.val = packets x i.val := SwitchArrive.drop_other ends other
    simp only [Function.comp, eq]
  have names : (seenOf x1 q0.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q0.queue.contents.map (·.val)).map some := by
    rw [seen1, ← queueR]
    have c := faces.named
    unfold Named at c
    rw [Row.wire, Row.committed_one _ (switch_layout real ordinary faces.old), show seenIn x (_ ++ _) = seenIn x _ ++ seenIn x _ from List.map_append, List.map_append, List.map_append] at c
    exact (List.append_inj c (by simp [seenIn])).1
  -- The end of the proof, from the wake-up as it was sent.
  have close : ∀ (next : Option event.PayloadId) (last : U64) (s' : RustTime.image.SwitchState),
      next.map (·.val) = (if q0.in_service = none ∧ q0.tx_ready_pending = false
        then afforded c' q0.scheduler (seenIn x R.queue) else none) →
      scalar.pfc.egress.Suffix.emit (.Wake next) a s.next_origin_seq blank = ok (.Ok (), last, out) →
      y.switch_states.val = x.switch_states.val.set node.state_slot.val s' →
      s' = { s with queues := s'.queues, next_origin_seq := last } →
      s'.queues.val = [{ q1 with tx_ready_pending := q0.tx_ready_pending || next.isSome }] →
      (∀ id, next = some id → id ∈ q0.queue.contents) →
      y = { x1 with switch_states := y.switch_states } → ∃ N l seq, Touched image course fits fix.sent good x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq blank out ∧
        repays fix.content .switch (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq = some l := by
    intro next last s' chosen sends states shape one' waits whole
    have orderR : R.rest.order = orderAt x.switch_pfc_orders node.state_slot.val := by rw [R1]; rfl
    have queuesR : R.rest.queues = [erase q0] := by rw [R1]; simp only [row, one]; rfl
    have control : unrecorded (withCredit q0.pfc c') = withCredit (unrecorded q0.pfc) c' := by
      rcases h : q0.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, creditOf] at which <;> first | rfl | cases which
    have records : recordsOf (withCredit q0.pfc c') = recordsOf q0.pfc := by
      rcases h : q0.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, creditOf] at which <;> first | rfl | cases which
    have options : optionsOf (withCredit q0.pfc c') = optionsOf q0.pfc := optionsOf_withCredit which.symm c'
    have plain : pfcOf (withCredit q0.pfc c') = none := by
      rcases h : q0.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, creditOf] at which <;> first | rfl | cases which
    have stay : (withCredit q0.pfc c').isSome = q0.pfc.isSome := by
      rcases h : q0.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, creditOf] at which <;> first | rfl | cases which
    have order' : orderAt y.switch_pfc_orders node.state_slot.val = R.rest.order := by rw [whole, orderR]
    obtain ⟨N, touched⟩ := ended (y := y) (s' := s') (next := next) rfl faces real.single ordinary atState one states shape one' rfl
      records options ((high_paid (creditOf_with _ _)).trans (high_paid which.symm).symm)
      (tuningOf_withCredit which.symm c' rfl rfl) (compatible_withCredit _ _)
      (fun id is => by rw [queueR]; exact List.mem_map_of_mem (waits id is)) stay (by rw [whole]) (fun i _ => by rw [whole]) (by rw [whole]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [whole]; exact store1) (by rw [whole]; exact lengths)
      (by rw [whole]; exact ends) sends
      ⟨_, by rw [is]; rfl⟩ (by rw [whole]; rfl)
      (by
        have := stays R.rest (erase q0) c c' faces.good queuesR (by simp only [erase, creditOf_unrecorded]; exact which.symm) rfl
        rw [order', control]; exact this)
      (by
        intro q control' is pfc
        obtain rfl := List.singleton_inj.mp is
        simp only [pfcOf_unrecorded, q1, plain] at pfc
        cases pfc)
    refine ⟨N, _, _, touched, ?_⟩
    have content : fix.content a.payload.val a.target.val = some (e.sourceTime, e.descriptor) := faces.sent
    have pays : repay a header (erase q0) = some c' := by
      have back : repaid a.target header egress = some egress1 := by
        unfold repaid
        rw [← owner, refund]; rfl
      simp only [repay, erase, link, ite_true, creditOf_unrecorded, ← which, Option.bind_some, grant, back, Option.map_some, c']
    have token : next = if q0.in_service = none ∧ q0.tx_ready_pending = false
        then (afforded c' q0.scheduler (seenIn x R.queue)).map tokenOf else none := by
      have := congrArg (Option.map tokenOf) chosen
      rw [Option.map_map, show tokenOf ∘ UScalar.val = id from funext token_val, Option.map_id, id_eq] at this
      rw [this]; split <;> rfl
    have idle : (R.busy.toList = [] ∧ q0.tx_ready_pending = false) ↔ (q0.in_service = none ∧ q0.tx_ready_pending = false) := by
      rw [busyR]; cases q0.in_service <;> simp
    simp only [← idle] at token
    simp only [repays, content, switch_decode (switch_layout real ordinary faces.old), queuesR, is, pays]
    have waiting : R.queue.map (fun p => ((hostStorage fix.sent).table x p).map Resident.seen) = seenIn x R.queue := rfl
    simp only [waiting, erase, wakeR, order', rung]
    rw [show unrecorded q1.pfc = _ from control]
    refine congrArg some ?_
    beta_reduce
    by_cases go : R.busy.toList = [] ∧ q0.tx_ready_pending = false
    · rw [ite_eq_left go] at token
      rw [token, ite_eq_left go]
    · rw [ite_eq_right go] at token
      rw [token, ite_eq_right go]
  unfold scalar.switch.TransitionState.switch_credit_claim_and_emit at run
  obtain ⟨s1, look, run⟩ := bound run
  have look := looked look
  rw [states1V, List.getElem?_set, cast] at look
  simp only [ite_true, (List.getElem?_eq_some_iff.mp atState).1] at look
  obtain rfl := Option.some.inj look
  obtain ⟨q2, look, run⟩ := bound run
  have look := looked look
  try dsimp only at look
  rw [queue1V, zero] at look
  obtain rfl : q1 = q2 := by simpa using look
  have full : { q1 with tx_ready_pending := q0.tx_ready_pending || (none : Option event.PayloadId).isSome } = q1 := by
    simp [q1]
  try simp only at run
  cases busy : q0.in_service with
  | some id =>
    simp only [q1, busy, core.option.Option.is_some, Option.isSome_some, ite_true] at run
    cases same run
    exact no <| close none _ _ (by simp [busy]) rfl states1V rfl (by rw [queue1V, full]) nofun rfl
  | none =>
  cases pending : q0.tx_ready_pending with
  | true =>
    simp only [q1, busy, pending, core.option.Option.is_some, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false] at run
    cases same run
    exact no <| close none _ _ (by simp [pending]) rfl states1V rfl (by rw [queue1V, full]) nofun rfl
  | false =>
  simp only [q1, busy, pending, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  obtain ⟨o, lend', run⟩ := bound run
  have grants : o = some c' := by
    unfold RustTime.image.SwitchQueueState.credit_state RustTime.image.SwitchLinkControl.credit_in at lend'
    rcases h : q0.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, creditOf] at which <;> try cases which
    all_goals simp only [h, withCredit, bind_ok] at lend'; exact (same lend').symm
  subst grants
  try simp only [uncurry] at run
  obtain ⟨r3, choose, run⟩ := bound run
  cases r3 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok next =>
  obtain ⟨which', waits⟩ := paid_queued (x := x1) choose store1 names
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨s2, putState'⟩, readState', run⟩ := bound run
  obtain ⟨atState', writeState'⟩ := taken readState'
  rw [states1V, List.getElem?_set, cast] at atState'
  simp only [ite_true, (List.getElem?_eq_some_iff.mp atState).1] at atState'
  obtain rfl := Option.some.inj atState'
  try simp only [uncurry] at run
  obtain ⟨⟨q3, putQueue'⟩, readQueue', run⟩ := bound run
  obtain ⟨atQueue', writeQueue'⟩ := taken readQueue'
  rw [queue1V, zero] at atQueue'
  obtain rfl : q1 = q3 := by simpa using atQueue'
  obtain ⟨q4, raise, run⟩ := bound run
  obtain rfl : q4 = { q1 with tx_ready_pending := next.isSome } := by
    cases next with
    | none => simpa [q1, pending, core.option.Option.is_some] using (same raise).symm
    | some _ => simpa [core.option.Option.is_some] using (same raise).symm
  try simp only [uncurry] at run
  obtain ⟨⟨r4, last, out'⟩, sends, run⟩ := bound run
  try simp only [uncurry] at run
  have run := same run
  simp only [Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  refine no <| close next last { s with queues := putQueue' { q1 with tx_ready_pending := next.isSome }, next_origin_seq := last } (by rw [which', seen1]; simp [busy, pending, q1]) sends ?_ ?_ ?_ waits rfl
  rotate_left
  · exact rfl
  · try dsimp only
    rw [writeQueue', queue1V, zero]
    simp [pending, q1]
  · try dsimp only
    rw [writeState', states1V, cast, List.set_set]

end DispatchProof.SwitchReady
