import Proof.Dispatch.PortSchedule

/-! # The selected service, including a monitored port

The scheduler works on one queue. This step settles that queue's
monitor and class order and returns a candidate control frame. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame (frameOf)
open scoped HostArm

variable {x y : Rust} {s : image.SwitchState} {q : image.SwitchQueueState}
    {parent : Raw} {port : scalar.switch.SwitchPort} {served : Option scalar.switch.ServedPacket}
    {k : Kept} {node : image.NodeDescriptor} {policy : Policy}

def ScheduledAt (via : HostArm.Paths) (policy : Policy) (x y : Rust) (port : scalar.switch.SwitchPort) (parent : Raw)
    (s : image.SwitchState) (q : image.SwitchQueueState) (k : Kept) (served : Option scalar.switch.ServedPacket) : Prop :=
  let seen := seenIn x (lineOf q)
  q.in_service = none ∧ ServingAt port.queue_slot.val true x y port.state_slot.val s q port.egress_link
    (policy.pick k (lineOf q) seen)
    (fun i u q' => q'.egress_link = q.egress_link ∧ OtherOrders x y port.state_slot.val port.queue_slot.val ∧
      policy.start k seen i parent = { leaving k seen i with
        bytes := counter s port.queue_slot.val y.switch_queue_bytes.val[port.state_slot.val]?
        queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val port.queue_slot.val } ∧
      (∀ first, policy.sends k seen i parent first = frameOf x.image u.1 parent first) ∧
      policy.owes k seen i parent ∧ proposal via k seen i parent = u.1) served

theorem proposal_off {via : HostArm.Paths} {seen : List Seen} {i : Nat} (off : paused k = false) :
    proposal via k seen i parent = none := by
  unfold proposal drained
  split
  · rename_i q one
    simp only [paused, one, Option.isSome_eq_false_iff] at off
    rw [Option.isNone_iff_eq_none] at off
    simp [off]
  · rfl

theorem Scheduled.extend {via : HostArm.Paths} (run : Scheduled policy x y port parent s q k served) (off : paused k = false)
    (order : k.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val) :
    ScheduledAt via policy x y port parent s q k served := by
  obtain ⟨free, run⟩ := run
  refine ⟨free, ?_⟩
  cases served with
  | none => exact run
  | some v =>
    obtain ⟨i, q', payload, e, picked, ⟨silent, fixed, link, start, sends, owes⟩, packet, F⟩ := run
    refine ⟨i, q', payload, e, picked, ⟨link, ?_, ?_, ?_, owes, ?_⟩, packet, F⟩
    · intro _ _ _; rw [fixed]
    · rw [start, fixed, ← order]; rfl
    · intro first; rw [sends, silent]; rfl
    · rw [proposal_off off, silent]

private theorem scheduled_metered {via : HostArm.Paths}
    (found : s.queues.val[port.queue_slot.val]? = some q) (low : high q.pfc = [])
    (old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]?)
    (run : let ids := q.queue.contents.map (·.val)
      let seen := seenIn x ids
      q.in_service = none ∧ ServingAt port.queue_slot.val true x y port.state_slot.val s q port.egress_link
        (policy.pick k ids seen) (fun i u q' =>
          q'.egress_link = q.egress_link ∧ OtherOrders x y port.state_slot.val port.queue_slot.val ∧
          policy.start k seen i parent = { leaving k seen i with
            queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val port.queue_slot.val } ∧
          (∀ first, policy.sends k seen i parent first = frameOf x.image u.1 parent first) ∧
          policy.owes k seen i parent ∧ proposal via k seen i parent = u.1) served) :
    ScheduledAt via policy x y port parent s q k served := by
  obtain ⟨free, run⟩ := run
  refine ⟨free, ?_⟩
  simp only [lineOf, waits_low low]
  cases served with
  | none => exact run
  | some v =>
    obtain ⟨i, q', payload, e, picked, ⟨link, orders, start, sends, owes, request⟩, packet, F⟩ := run
    refine ⟨i, q', payload, e, picked, ⟨link, orders, ?_, sends, owes, request⟩, packet, F⟩
    rw [start, F.debit found low old, lineOf, waits_low low]
    rfl

theorem scheduled_controlled {trim : Bool} {via : HostArm.Paths}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (found : s.queues.val[port.queue_slot.val]? = some q)
    (egress : q.egress_link = some port.egress_link)
    (queues : k.queues = [erase q]) (net : k.net = x.image)
    (old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]?)
    (order : k.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val)
    (credit : onCredit k = false) (fitted : Fitted trim k)
    (watched : Watched false (erase q).pfc)
    (unique : (lineOf q).Nodup) (named : Named x (lineOf q)) (lines : Lines k s.next_origin_seq.val (seenIn x (lineOf q)))
    (chose : LaneChosen true via x (lineOf q) port.egress_link)
    (run : scalar.switch.TransitionState.serve false true trim x node parent port = ok (.Ok served, y)) :
    ScheduledAt via (disciplined via) x y port parent s q k served := by
  obtain ⟨⟨p, is⟩, told⟩ := watched
  have which : pfcOf q.pfc = some p := (pfcOf_unrecorded _).symm.trans is
  have known : Telemetric false q.pfc := telemetric_unrecorded.mp told
  have low := high_pause ((compatible_unrecorded _).mp (fitted.mix _ queues)) which
  have line : lineOf q = q.queue.contents.map (·.val) := by rw [lineOf, waits_low low]
  have seen : seenIn x (lineOf q) = seenOf x q.queue.contents := by
    rw [line]; simp only [seenIn, seenOf, List.map_map]; rfl
  have lined := lines.classes _ p queues is
  rw [order, net, seen] at lined
  have paused' : paused k = true := by simp only [paused, queues, is]; rfl
  have choice := disciplined_pick via lines.order lines.controls (show
    (seenIn x (lineOf q)).map (fun x => x.map fun y => y.2.id.val) = (lineOf q).map some from named)
  have byHead' : byHead k = servesHead q := by rw [byHead, queues]; rfl
  have scheduler : scalar.scheduler_serves_head q.scheduler = ok (servesHead q) := by
    unfold servesHead; cases q.scheduler <;> rfl
  have names : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some := by rw [← seen, ← line]; exact named
  rw [line] at unique chose
  rcases serve_split read found (fun _ => low) run with ⟨_, run⟩ | ⟨_, _, _, more, _⟩
  swap
  · rw [low] at more; cases more
  dsimp only [ScheduledAt]
  rw [← choice]
  simp only [disciplined, switched, controlled, Policy.by, credit, Bool.false_eq_true, ite_false, paused', ite_true, byHead']
  cases fair : servesHead q with
  | true =>
    simp only [scheduler, bind_ok, fair, ite_true, pfc_read known, which, core.option.Option.is_some,
      Option.isSome_some] at run
    simp only [ite_true]
    exact scheduled_metered (policy := openHeads via) found low old
      (served_first_at store read found queues net order egress low which known (List.Nodup.of_map _ unique) names lined chose run)
  | false =>
    simp only [scheduler, bind_ok, fair, Bool.false_eq_true, ite_false] at run
    simp only [Bool.false_eq_true, ite_false]
    exact scheduled_metered (policy := openRounds via) found low old
      (served_open_at store read found queues net order egress low which known fair unique names lined chose run)

end DispatchProof.SwitchReady
