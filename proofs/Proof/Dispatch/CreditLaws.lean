import Proof.Dispatch.CreditArrival
import Proof.Credit.Refund
import Proof.Credit.Wake
import Proof.Pfc.Traversal

/-! # What the scheduling theorems and the specification take from a credit return

`credit_once` says that the state and the event fix the step. `credit_spec` says that the
counter and the claim of the transmitter are those of the credit specification, in every run.
`Unparks.spec` and `restart_spec` say which pairs start again and how, for a host of Go-back-N
pairs. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem ids_once {a b : Option event.PayloadId} (same' : a.map UScalar.val = b.map UScalar.val) : a = b := by
  cases a <;> cases b <;> simp_all [UScalar.eq_equiv]

/-- **The state and the event fix the step of a credit return.** -/
theorem credit_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : creditReplies sent k input a plan timer)
    (two : creditReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, header, link, credit, link1, candidate, busy, ready, wake, positions, left, after, records, timers,
    came, kind, port, refund, first, serving, claim, unparks, restarts, rfl, rfl⟩ := one
  obtain ⟨p', header', link', credit', link1', candidate', busy', ready', wake', positions', left', after', records',
    timers', came', kind', port', refund', first', serving', claim', unparks', restarts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : header = header' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (port.symm.trans port')
  obtain ⟨rfl, rfl⟩ : credit = credit' ∧ link1 = link1' := by simpa using refund.symm.trans refund'
  obtain rfl := ids_once (first.trans first'.symm)
  obtain rfl := ids_once (serving.trans serving'.symm)
  obtain ⟨rfl, rfl⟩ : ready = ready' ∧ wake = wake' := by simpa using claim.symm.trans claim'
  obtain ⟨waits, able, sorted, parked, wakes, sort, take⟩ := unparks
  obtain ⟨waits', able', sorted', parked', wakes', sort', take'⟩ := unparks'
  obtain rfl : waits = waits' := by simpa using parked.symm.trans parked'
  obtain rfl : able = able' := by simpa using wakes.symm.trans wakes'
  obtain rfl : sorted = sorted' := by simpa using sort.symm.trans sort'
  obtain ⟨rfl, rfl⟩ : positions = positions' ∧ left = left' := by simpa using take.symm.trans take'
  obtain ⟨rfl, -, rfl⟩ : after = after' ∧ records = records' ∧ timers = timers' := by
    simpa using restarts.symm.trans restarts'
  exact ⟨rfl, rfl⟩

/-- The credit counter of a host's link. -/
def counterOf (link : image.HostPfcState) : Option image.CreditEgressState :=
  match link.extra with
  | some (.Credit credit) => some credit
  | some (.CreditHpcc credit _) => some credit
  | _ => none

/-- The link with the credit counter `credit`. With HPCC the link also has the telemetry of its senders, which stays. -/
def withBalance (link : image.HostPfcState) (credit : image.CreditEgressState) : image.HostPfcState :=
  { link with extra := match link.extra with
      | some (.CreditHpcc _ kept) => some (.CreditHpcc credit kept)
      | _ => some (.Credit credit) }

/-- **A successful refund is the one of the credit specification.** Only the balance of the counter changes. -/
theorem refund_spec {link link1 : image.HostPfcState} {node : event.NodeId} {egress : event.LinkId}
    {header : image.CreditReturnHeader} {credit : image.CreditEgressState}
    (run : scalar.host.refund link node egress header = ok (.Ok credit, link1)) :
    ∃ old, counterOf link = some old ∧ counterOf link1 = some credit ∧ CreditProof.grant credit = CreditProof.grant old ∧
      CreditSpec.refund (CreditProof.grant old) egress.val header.controlled_link.val old.available_credits.val
        header.credits.val = some credit.available_credits.val ∧
      link1 = withBalance link credit ∧ credit = { old with available_credits := credit.available_credits } := by
  obtain ⟨paused, parked, extra⟩ := link
  unfold scalar.host.refund image.HostPfcState.credit_state_mut at run
  have pays : ∀ {c c1 : image.CreditEgressState}, scalar.credit.refund node egress c header = ok (.Ok (), c1) →
      CreditProof.grant c1 = CreditProof.grant c ∧ CreditSpec.refund (CreditProof.grant c) egress.val
        header.controlled_link.val c.available_credits.val header.credits.val = some c1.available_credits.val ∧
        c1 = { c with available_credits := c1.available_credits } := by
    intro c c1 pay
    have spec := CreditProof.refund_refines node egress c header
    split at spec
    · cases same (pay.symm.trans spec)
    · rename_i value is
      obtain ⟨free, rfl, does⟩ := spec
      cases same (pay.symm.trans does)
      exact ⟨rfl, is, rfl⟩
  cases extra with
  | none => simp at run
  | some extra =>
  cases extra with
  | Hpcc _ => simp at run
  | Credit c =>
    simp only [bind_ok] at run
    obtain ⟨⟨r, c1⟩, pay, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    cases same run
    obtain ⟨grants, value, rest⟩ := pays pay
    exact ⟨c, rfl, rfl, grants, value, rfl, rest⟩
  | CreditHpcc c h =>
    simp only [bind_ok] at run
    obtain ⟨⟨r, c1⟩, pay, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    cases same run
    obtain ⟨grants, value, rest⟩ := pays pay
    exact ⟨c, rfl, rfl, grants, value, rfl, rest⟩

/-- **A credit return follows the credit specification**, in every run. The counter takes the
    credits of its own link and never goes beyond the grant. The host claims the wake-up for
    the first packet if the new balance covers its bytes, the transmitter is idle and no
    wake-up is pending. No packet moves. -/
theorem credit_spec {sent : Sent} {input : RoleState (family (Role Kept)) .host} {a : Raw} {plan : Plan (Role Kept .host)}
    {timer : Option ArmedTimer} (step : creditReplies sent .host input a plan timer) :
    ∃ packet header link old credit after ready, Brings sent a packet ∧ packet.kind = .CreditReturn header ∧
      input.privateState.rest.state.pfc = some link ∧ counterOf link = some old ∧
      plan.rest.state.pfc.bind counterOf = some credit ∧ CreditProof.grant credit = CreditProof.grant old ∧
      CreditSpec.refund (CreditProof.grant old) input.privateState.rest.state.egress_link.val header.controlled_link.val
        old.available_credits.val header.credits.val = some credit.available_credits.val ∧
      ready.map UScalar.val = CreditSpec.claim input.committedService.head?.isSome input.privateState.wake
        (if input.privateState.waiting.head?.any fun p => p.all fun d =>
            decide (d.2.size_bytes.val ≤ credit.available_credits.val * credit.unit_bytes.val)
          then input.serviceQueue.head? else none) ∧
      plan.wake = (input.privateState.wake || ready.isSome) ∧
      plan.ops = restartOps a.target a.key.time_ns ready after ∧
      plan.join.queue = input.serviceQueue ∧ timer = none := by
  obtain ⟨p, header, link, credit, link1, candidate, busy, ready, wake, positions, left, after, records, timers,
    came, kind, port, refund, first, serving, claim, unparks, restarts, rfl, rfl⟩ := step
  obtain ⟨old, was, now, grants, value, _⟩ := refund_spec refund
  obtain ⟨issued, run, spec⟩ := CreditProof.claim_refines candidate busy input.privateState.wake
  obtain ⟨rfl, rfl⟩ : ready = issued ∧ wake = _ := by simpa using claim.symm.trans run
  have idle : busy.isSome = input.committedService.head?.isSome := by rw [← serving]; cases busy <;> rfl
  exact ⟨p, header, link, old, credit, timers.val, ready, came, kind, port, was, now, grants, value,
    by rw [spec, first, idle]; rfl, rfl, rfl, rfl, rfl⟩

/-! ## Which pairs start again -/

theorem insert_perm {T : Type} {cmp : T → T → Result Ordering} {x : T} : ∀ {l r : List T},
    Sorted.insert cmp x l = ok r → r.Perm (x :: l)
  | [], r, run => by cases same run; exact .refl _
  | y :: rest, r, run => by
    unfold Sorted.insert at run
    obtain ⟨order, _, run⟩ := bound run
    split at run
    · cases same run; exact .refl _
    · obtain ⟨tail, insert, run⟩ := bound run
      cases same run
      exact ((insert_perm insert).cons y).trans (.swap x y rest)

private theorem of_perm {T : Type} {cmp : T → T → Result Ordering} : ∀ {l done r : List T},
    Sorted.of cmp done l = ok r → r.Perm (done ++ l)
  | [], done, r, run => by cases same run; simp
  | x :: rest, done, r, run => by
    unfold Sorted.of at run
    obtain ⟨next, insert, run⟩ := bound run
    exact (of_perm run).trans (((insert_perm insert).append_right rest).trans List.perm_middle.symm)

/-- Sorting keeps the elements. -/
theorem sorted_perm {T : Type} {ord : core.cmp.Ord T} {s r : Slice T}
    (run : core.slice.Slice.sort_unstable ord s = ok r) : r.val.Perm s.val := by
  unfold core.slice.Slice.sort_unstable at run
  obtain ⟨l, sort, run⟩ := bound run
  unfold sliceOf at run
  split at run
  · cases same run; simpa using of_perm sort
  · simp at run

theorem taken_all {selected : Slice (Usize × Usize)} : ∀ (rest : List (Usize × Usize)) {i sets positions out left},
    selected.val.drop i.val = rest →
    scalar.credit.take_all_loop selected sets positions i = ok (out, left) → out.val = positions.val ++ rest.map (·.1) := by
  intro rest
  induction rest with
  | nil =>
    intro i sets positions out left none' run
    rw [scalar.credit.take_all_loop] at run
    have done : ¬i < Slice.len selected := by
      have := List.drop_eq_nil_iff.mp none'
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    rw [if_neg done] at run
    cases same run; simp
  | cons t rest ih =>
    intro i sets positions out left some' run
    rw [scalar.credit.take_all_loop] at run
    have at' : selected.val[i.val]? = some t := by
      have := congrArg (·[0]?) some'
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have more : i < Slice.len selected := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length] using this
    rw [if_pos more] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain rfl : p = t := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, at'] at read
      exact (same read).symm
    obtain ⟨⟨q, sets1⟩, take, run⟩ := bound run
    obtain rfl : q = p.1 := by
      unfold scalar.credit.take at take
      obtain ⟨_, _, take⟩ := bound take
      obtain ⟨_, _, take⟩ := bound take
      cases same take; rfl
    simp only [uncurry] at run
    obtain ⟨positions1, push, run⟩ := bound run
    obtain ⟨i2, inc, run⟩ := bound run
    have inc : i2.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [inc] at this
      simpa using this.2.1
    rw [ih (by rw [inc, ← List.drop_drop, some']; rfl) run, DispatchProof.Route.pushed push]
    simp

/-- **The pairs that leave the parked sets**, for a host of Go-back-N pairs: those whose
    next packet the new balance pays for, each tested against the whole balance. `senders`
    says that a parked pair is a RoCE pair (`rs`). -/
theorem Unparks.spec {node : event.NodeId} {credit : image.CreditEgressState}
    {parked left : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize}
    {gens : stage_index.ProbedTable image.FlowGeneratorState} {positions : alloc.vec.Vec Usize}
    {rs : Nat → image.RoceGenerator} (step : Unparks node credit parked gens none positions left)
    (unit : 0 < credit.unit_bytes.val)
    (senders : ∀ waits, scalar.credit.parked parked = ok waits → CreditProof.Senders gens.items rs waits.val) :
    ∃ waits, scalar.credit.parked parked = ok waits ∧
      positions.val.Perm ((waits.val.filter fun e => CreditProof.restartable credit (rs e.1.val)).map (·.1)) := by
  obtain ⟨waits, able, sorted, enumerate, wakes, sort, take⟩ := step
  have list : (alloc.vec.Vec.deref waits).val = waits.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨able', run, chosen⟩ := CreditProof.wakeups_refines node credit unit rs (alloc.vec.Vec.deref waits) gens
    (list ▸ senders waits enumerate)
  obtain rfl : able = able' := by simpa using wakes.symm.trans run
  refine ⟨waits, enumerate, ?_⟩
  have all := taken_all (i := 0#usize) _ rfl take
  rw [list] at chosen
  rw [← chosen]
  simp only [alloc.vec.Vec.deref_mut] at sort all
  have order : (sorted.val.map (·.1)).Perm (able.val.map (·.1)) := (sorted_perm sort).map (·.1)
  have same' : positions.val = sorted.val.map (·.1) := by
    rw [all]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.with_capacity]; rfl
  rw [same']; exact order

/-- A closure that walks a list of positions hands out the pairs at them. -/
theorem listed_from {turn : PfcControl.Host.Positions (alloc.vec.Vec Usize × Usize)} {positions : alloc.vec.Vec Usize}
    (next : ∀ i, turn.call_mut (positions, i) () = (do
      let (o, at1) ← scalar.pfc.resume.next (alloc.vec.Vec.deref positions) i
      ok (o, (positions, at1)))) :
    ∀ (qs : List PfcControl.Host.Pair) (i : Usize),
      qs.map (·.position) = (positions.val.drop i.val).map UScalar.val →
        PfcControl.Host.Enumerates turn (positions, i) qs := by
  intro qs
  have list : (alloc.vec.Vec.deref positions).val = positions.val := by simp [alloc.vec.Vec.deref]
  induction qs with
  | nil =>
    intro i none'
    have done : ¬i < Slice.len (alloc.vec.Vec.deref positions) := by
      have := List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp none'.symm)
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length, list]; omega
    refine ⟨(positions, i), ?_⟩
    change turn.call_mut (positions, i) () = _
    rw [next, scalar.pfc.resume.next]; simp only [done, ite_false, bind_ok, uncurry]
  | cons q qs ih =>
    intro i some'
    cases left : positions.val.drop i.val with
    | nil => rw [left] at some'; cases some'
    | cons p rest =>
    rw [left, List.map_cons, List.map_cons, List.cons.injEq] at some'
    have at' : positions.val[i.val]? = some p := by
      have := congrArg (·[0]?) left
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using this
    have inside := (List.getElem?_eq_some_iff.mp at').1
    have more : i < Slice.len (alloc.vec.Vec.deref positions) := by
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length, list] using inside
    have bound' : positions.val.length ≤ Usize.max := positions.property
    obtain ⟨j, step, jv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jv : j.val = i.val + 1 := by simpa using jv
    have read : Slice.index_usize (alloc.vec.Vec.deref positions) i = ok p := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, list, at']
    refine ⟨p, (positions, j), ?_, some'.1.symm, ih j ?_⟩
    · change turn.call_mut (positions, i) () = _
      rw [next, scalar.pfc.resume.next]; simp only [more, ite_true, step, read, bind_ok, uncurry]
    · rw [jv, ← List.drop_drop, left]; exact some'.2

/-- **How the pairs start again**, for a host of Go-back-N pairs: `Batch` says that each pair
    of `qs`, in this order, takes the resume step of the PFC specification, and that the
    timers are those of the restarts. `view` relates the pairs to the senders of the host. -/
theorem restart_spec {a : Raw} {net : image.SimulationImage} {gens after : stage_index.ProbedTable image.FlowGeneratorState}
    {positions : alloc.vec.Vec Usize} {records : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    {timers : alloc.vec.Vec (event.PayloadId × U64)} {qs : List PfcControl.Host.Pair}
    (run : restartListed a net gens none positions = ok (.Ok (), after, records, timers))
    (which : qs.map (·.position) = positions.val.map UScalar.val)
    (view : PfcControl.Host.PairTable
      scalar.host.TransitionState.restart_parked.closure_1.Insts.CoreOpsFunctionFnTupleFlowIdResultU8ExecutionError net
      a.key.time_ns.val gens.items qs) (room : 2 * qs.length ≤ Usize.max) :
    PfcControl.Host.Batch a gens.items (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (qs.map fun q => q.resume a.key.time_ns.val net.stop_time_ns.val) (.Ok ()) after.items records timers := by
  obtain ⟨status, final, out, timers', ran, batch⟩ := PfcControl.Host.restart_all_refines (parent := a) gens net.stop_time_ns
    (listed_from (turn := scalar.host.TransitionState.restart_parked.closure.Insts.CoreOpsFunctionFnMutTupleOptionUsize)
      (fun _ => rfl) qs 0#usize (by simpa using which)) view room
  obtain ⟨rfl, rfl, rfl, rfl⟩ : core.result.Result.Ok () = status ∧ after = final ∧ records = out ∧ timers = timers' := by
    simpa using run.symm.trans ran
  exact batch

end DispatchProof.HostArm
