import Proof.Round.Code.Images
import Proof.Round.Straight
import Proof.Dispatch.SwitchReady
import Proof.Local.Carried
import Proof.Local.SwitchHandover

/-! # What a call puts into the outbox

A call puts at most one telemetry record into the outbox. It also schedules the arrival of the packet at the same LP. This is not the LP of the
call, because no route of an accepted image visits an LP twice. So the record can always travel with the message of this arrival. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof RoundProof
open DispatchProof.Sizes (Holds)
open DispatchProof.HostArm (linkOf target_via link_found)
open DispatchProof.Wiring (link_known)
open DispatchProof.SwitchReady (step_found)
open DispatchProof.Completion (bound same)

variable {H S : Bool} {im : image.SimulationImage} {x : State} {n : Node} {a : event.Event} {port : scalar.switch.SwitchPort} {p : Packet}
  {target : core.result.Result event.NodeId scalar.ExecutionError} {out : Outgoing} {children : alloc.vec.Vec event.Event}

/-- `unwind`, also through the names that the code gives to values. -/
local macro "follow" : tactic => `(tactic| repeat' first
  | refine Holds.back fun _ => ?_
  | refine Holds.back' fun _ => ?_
  | refine Holds.bind fun _ _ => ?_
  | refine Holds.pair ?_
  | exact Holds.fail
  | refine Holds.pure ?_
  | split
  | dsimp only)

/-! ## The target of a call -/

/-- The target is behind the link `egress`, and it is not the LP before the link. -/
def Aims (im : image.SimulationImage) (egress : event.LinkId) (target : core.result.Result event.NodeId scalar.ExecutionError) : Prop :=
  ∀ t l, target = .Ok t → linkOf im egress = some l → t ≠ l.source

theorem step_aims (T : Straight im) (is : x.image = im) {egress : event.LinkId} {s : scalar.PacketStep} (run : scalar.TransitionState.packet_step false x p egress = ok (.Ok s)) :
    Aims im egress s.target := fun t l eq here => by
  subst is
  obtain ⟨way, via, path⟩ := step_found run here eq
  cases same via
  exact T.away path

theorem step_went (T : Straight im) {egress : event.LinkId} {s : scalar.PacketStep} {r} (run : scalar.TransitionState.packet_step false x p egress = ok r) (is : x.image = im)
    (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue s)) : Aims im egress s.target := step_aims T is (Sizes.went went ▸ run)

theorem remote_aims (T : Straight im) (is : x.image = im) {egress : event.LinkId} (run : scalar.TransitionState.packet_remote_target_for_mode false x p egress = ok target) :
    Aims im egress target := fun t l eq here => by
  subst is eq
  obtain ⟨-, rfl⟩ := link_known here
  exact T.away (target_via here (via := none) rfl run)

theorem Aims.apart {egress : event.LinkId} {t : event.NodeId} {r l} {b : Bool} (aims : Aims x.image egress (.Ok t)) (look : scalar.TransitionState.link x egress = ok r)
    (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue l))
    (test : core.cmp.PartialEq.ne.trait_default event.NodeId.Insts.CoreCmpPartialEqNodeId l.source n.id = ok b) (no : ¬b = true) : t ≠ n.id := by
  cases Sizes.went went
  have eq : l.source = n.id := Route.same_node (by rw [test, Bool.eq_false_of_not_eq_true no])
  rw [← eq]
  exact aims t l rfl (link_found look)

/-! ## The record -/

/-- The call added at most one record, and this record is as `one` says. -/
def Posts (out : Outgoing) (o : Option Outgoing) (one : scalar.hpcc.OutboundHpccInt → Prop) : Prop :=
  ∃ v rs, o = some v ∧ v.val = out.val ++ rs ∧ (rs = [] ∨ ∃ r, rs = [r] ∧ one r)

theorem Posts.none {one} : Posts out (some out) one := ⟨out, [], rfl, by simp, .inl rfl⟩

theorem delivered {t : event.NodeId} {r : hpcc.HpccPacketInt} :
    Holds (scalar.TransitionState.deliver_hpcc_int x t p r (some out)) fun v => Posts out v.2.2 fun m => m.target = t := by
  unfold scalar.TransitionState.deliver_hpcc_int
  refine Holds.bind fun v push => Holds.pure ⟨v, _, rfl, Route.pushed push, .inr ⟨_, rfl, rfl⟩⟩

theorem dequeued {t : event.NodeId} {now : U64} :
    Holds (scalar.switch.TransitionState.switch_hpcc_dequeue x n.id port t p now (some out)) fun v => Posts out v.2.2 fun m => m.target = t := by
  unfold scalar.switch.TransitionState.switch_hpcc_dequeue
  unwind <;> first
    | exact .none
    | (have := delivered _ ‹scalar.TransitionState.deliver_hpcc_int _ _ _ _ _ = ok _›; exact this)

/-- `s` sends a packet to the target of the record `m`, and `n` is not this target. -/
def Sends (n : Node) (s : scalar.pfc.egress.Suffix) (m : scalar.hpcc.OutboundHpccInt) : Prop :=
  m.target ≠ n.id ∧ ∃ q d a, s = .Service q d a (.Ok m.target)

theorem launched (aims : Aims x.image port.egress_link target) :
    Holds (scalar.switch.TransitionState.launch H x n a port p target (some out)) fun v => ∀ s, v.1 = .Ok s → Posts out v.2.2 (Sends n s) := by
  unfold scalar.switch.TransitionState.launch
  cases target <;> dsimp only <;> unwind <;> first
    | (intro _ no; cases no; done)
    | (intro _ is; cases is; exact .none)
    | (intro s is
       cases is
       obtain ⟨v, rs, eq, val, some'⟩ := dequeued _ ‹scalar.switch.TransitionState.switch_hpcc_dequeue _ _ _ _ _ _ _ = ok _›
       refine ⟨v, rs, eq, val, some'.imp_right fun ⟨r, eq, there⟩ => ⟨r, eq, ?_, _, _, _, by rw [there]⟩⟩
       rw [there]
       exact aims.apart ‹_› ‹_› ‹_› ‹_›)

/-! ## The two calls that send -/

/-- The record `m` goes to an LP other than `n`, and one of the events `c` does too. -/
def Escorted (n : Node) (c : alloc.vec.Vec event.Event) (m : scalar.hpcc.OutboundHpccInt) : Prop :=
  m.target ≠ n.id ∧ ∃ e ∈ c.val, e.kind = .RemoteArrival ∧ e.target = m.target

theorem Posts.told {o : Option Outgoing} {s : scalar.pfc.egress.Suffix} {c : alloc.vec.Vec event.Event} (sent : Posts out o (Sends n s)) (carries : Announces s c) :
    Posts out o (Escorted n c) :=
  have ⟨v, rs, eq, val, some'⟩ := sent
  ⟨v, rs, eq, val, some'.imp_right fun ⟨r, eq, apart, _, _, _, is⟩ => ⟨r, eq, apart, have ⟨e, mem, kind, there, _⟩ := carries _ _ _ _ is; ⟨e, mem, kind, there⟩⟩⟩

theorem host_int {t : core.result.Result event.NodeId scalar.ExecutionError} :
    Holds (scalar.host.TransitionState.send_host_int H x n t p (some out)) fun v => Posts out v.2.2 fun m => t = .Ok m.target := by
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  unwind <;> first
    | exact .none
    | exact ⟨_, _, rfl, Route.pushed ‹alloc.vec.Vec.push _ _ = ok _›, .inr ⟨_, rfl, rfl⟩⟩

theorem host_sent {y z z' : State} {t : core.result.Result event.NodeId scalar.ExecutionError} {q : event.PayloadId} {e : event.LinkId} {r l v w} {b : Bool} {cursor d a' : U64}
    (T : Straight x.image) (look : scalar.TransitionState.link y e = ok r) (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue l))
    (test : core.cmp.PartialEq.ne.trait_default event.NodeId.Insts.CoreCmpPartialEqNodeId l.source n.id = ok b) (no : ¬b = true)
    (aimed : scalar.TransitionState.packet_remote_target_for_mode false z p l.id = ok t) (is : y.image = x.image) (is' : z.image = x.image)
    (int : scalar.host.TransitionState.send_host_int H z' n t p (some out) = ok v)
    (emit : scalar.pfc.egress.Suffix.emit (.Service q d a' t) a cursor children = ok w) (done : w.1 = .Ok ()) : Posts out v.2.2 (Escorted n w.2.2) := by
  obtain ⟨o, rs, eq, val, some'⟩ := host_int _ int
  refine ⟨o, rs, eq, val, some'.imp_right fun ⟨m, eq, there⟩ => ⟨m, eq, ?_, ?_⟩⟩
  · obtain ⟨-, same'⟩ := link_known (link_found (Sizes.went went ▸ look))
    have aims := remote_aims T is' aimed
    rw [same', there, ← is] at aims
    exact aims.apart look went test no
  · obtain ⟨_, _, c⟩ := w
    cases done
    have ⟨e, mem, kind, at', _⟩ := emit_carries emit q d a' m.target (by rw [there])
    exact ⟨e, mem, kind, at'⟩

theorem host_posts {C : Bool} (T : Straight x.image) : Holds (scalar.host.TransitionState.host_tx_ready H false C x n a children (some out)) fun v => v.1 = .Ok () → Posts out v.2.2.2 (Escorted n v.2.2.1) := by
  unfold scalar.host.TransitionState.host_tx_ready
  unwind <;> first
    | (intro no; cases no; done)
    | exact fun _ => .none
    | (intro done
       have chose := (Image.scalar.host.TransitionState.host_choice _ _ _ x.image rfl _ ‹scalar.host.TransitionState.host_choice _ _ _ = ok _›).2
       first
         | have took := (Image.scalar.host.TransitionState.next_round _ _ _ _ x.image chose _ ‹scalar.host.TransitionState.next_round _ _ _ _ = ok _›).2
         | have took := (Image.scalar.host.pair.TransitionState.host_frame _ _ _ _ _ _ _ x.image chose _ ‹scalar.host.pair.TransitionState.host_frame _ _ _ _ _ _ _ = ok _›).2.1
       have one := (Image.scalar.host.TransitionState.host_service _ _ _ _ x.image took _ ‹scalar.host.TransitionState.host_service _ _ _ _ = ok _›).2
       have two := (Image.scalar.host.TransitionState.start_host_transmission _ _ _ _ x.image one _ ‹scalar.host.TransitionState.start_host_transmission _ _ _ _ = ok _›).2
       exact host_sent T ‹_› ‹_› ‹_› ‹_› ‹_› one two ‹_› ‹_› done)

theorem children_carry {slot : Usize} {plan : Option scalar.PfcFramePlan} {s : scalar.pfc.egress.Suffix} {v}
    (run : scalar.switch.TransitionState.publish_switch_children x slot a plan s children = ok v) (done : v.1 = .Ok ()) : Announces s v.2.2 := by
  unfold scalar.switch.TransitionState.publish_switch_children at run
  obtain ⟨selected, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, _, _, _⟩, one, run⟩ := bound run
  cases same run; cases done; exact publish_carries one

theorem return_carry {slot : Usize} {plan : Option scalar.CreditReturnPlan} {s : scalar.pfc.egress.Suffix} {v}
    (run : scalar.switch.TransitionState.emit_credit_return x slot a plan s children = ok v) (done : v.1 = .Ok ()) : Announces s v.2.2 := by
  unfold scalar.switch.TransitionState.emit_credit_return at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, _, _, _⟩, one, run⟩ := bound run
  cases same run; cases done; exact return_carries one

theorem high_served (T : Straight x.image) {head : event.PayloadId} : Holds (scalar.switch.TransitionState.serve_high false x a port head) fun v =>
    ∀ s, v.1 = .Ok s → Aims x.image port.egress_link s.target := by
  unfold scalar.switch.TransitionState.serve_high
  follow <;> first
    | (intro _ no; cases no; done)
    | (intro s is
       cases is
       exact step_went T ‹scalar.TransitionState.packet_step _ _ _ _ = ok _› rfl ‹_›)

theorem served {C : Bool} (T : Straight x.image) : Holds (scalar.switch.TransitionState.serve H false C x n a port) fun v =>
    v.2.image = x.image ∧ ∀ s, v.1 = .Ok (some s) → Aims x.image port.egress_link s.target := by
  refine fun v run => ⟨(Image.scalar.switch.TransitionState.serve _ _ _ _ _ _ _ x.image rfl _ run).2, ?_⟩
  revert v
  change Holds _ _
  unfold scalar.switch.TransitionState.serve scalar.switch.TransitionState.serve_first scalar.switch.TransitionState.serve_head scalar.switch.TransitionState.serve_round_robin
  follow <;> first
    | (intro _ no; cases no; done)
    | (intro s is
       cases is
       exact high_served T _ ‹scalar.switch.TransitionState.serve_high _ _ _ _ _ = ok _› _ (Sizes.went ‹_›))
    | (intro s is
       cases is
       refine step_went T ‹scalar.TransitionState.packet_step _ _ _ _ = ok _› ?_ ‹_›
       first
         | rfl
         | exact (Image.scalar.switch.TransitionState.eligible_packets _ _ _ x.image rfl _ ‹scalar.switch.TransitionState.eligible_packets _ _ _ = ok _›).2)

theorem observed {y : State} {q r u v w} (run : scalar.switch.TransitionState.observe_service y n a q r u v = ok w) (is : y.image = im) : w.2.image = im :=
  (Image.scalar.switch.TransitionState.observe_service _ _ _ _ _ _ _ im is _ run).2

theorem credit_posts (T : Straight x.image) : Holds (scalar.switch.TransitionState.switch_credit_tx_ready H false x n a port children (some out)) fun v => v.1 = .Ok () → Posts out v.2.2.2 (Escorted n v.2.2.1) := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  follow <;> first
    | (intro no; cases no; done)
    | exact fun _ => .none
    | (intro done
       have one := observed ‹scalar.switch.TransitionState.observe_service _ _ _ _ _ _ _ = ok _› rfl
       have two := (Image.scalar.TransitionState.start_transmission _ _ _ x.image one _ ‹scalar.TransitionState.start_transmission _ _ _ = ok _›).2
       have aims := remote_aims T two ‹_›
       rw [← two] at aims
       exact (launched aims _ ‹scalar.switch.TransitionState.launch _ _ _ _ _ _ _ _ = ok _› _ (Sizes.went ‹_›)).told (return_carry ‹_› done))

theorem switch_posts {C : Bool} (T : Straight x.image) : Holds (scalar.switch.TransitionState.switch_tx_ready_with H false C x n a children (some out)) fun v => ∀ r, v.1 = .Ok r → Posts out v.2.2.2 (Escorted n v.2.2.1) := by
  rw [switches_as]
  unfold switchOf closes
  simp only [HostArm.SackTable.carries_eq, bind_ok]
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  split
  swap
  · follow; intro _ no; cases no
  refine Holds.pair ?_
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  split
  · exact Holds.pure nofun
  refine Holds.bind fun _ _ => ?_
  split
  · refine Holds.bind fun v run => Holds.pair ?_
    have sent := credit_posts T v run
    follow <;> first
      | (intro _ no; cases no; done)
      | exact fun _ _ => sent (Sizes.went ‹_›)
  refine Holds.bind fun v run => Holds.pair ?_
  have ⟨one, aims⟩ := served T v run
  follow <;> first
    | (intro _ no; cases no; done)
    | exact fun _ _ => .none
    | (intro _ done
       cases done
       have aims := aims _ (Sizes.went ‹_›)
       try have one := (Image.scalar.switch.TransitionState.mark_leaving _ _ _ _ _ x.image one _ ‹scalar.switch.TransitionState.mark_leaving _ _ _ _ _ = ok _›).2.1
       have two := (Image.scalar.switch.TransitionState.observe_service _ _ _ _ _ _ _ x.image one _ ‹scalar.switch.TransitionState.observe_service _ _ _ _ _ _ _ = ok _›).2
       try have two := (Image.scalar.sack.TransitionState.forward_sack _ _ _ _ x.image two _ ‹scalar.sack.TransitionState.forward_sack _ _ _ _ = ok _›).2
       rw [← two] at aims
       exact (launched aims _ ‹scalar.switch.TransitionState.launch _ _ _ _ _ _ _ _ = ok _› _ (Sizes.went ‹_›)).told (children_carry ‹_› (Sizes.went ‹_›)))

/-- **A call puts at most one record into the outbox, and an arrival at the same LP is among its events.** -/
theorem posted {C : Bool} (T : Straight x.image) {h : model.TransitionHandler} {y c o}
    (run : scalar.TransitionState.dispatch_selected H false C x n h a children (some out) = ok (.Ok (), y, c, o)) : Posts out o (Escorted n c) := by
  cases h <;> simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  case HostTxReady => exact host_posts T _ run rfl
  case SwitchTxReady =>
    obtain ⟨⟨r, _, _, _⟩, call, run⟩ := bound run
    cases r with
    | Err _ => simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok b =>
    dsimp only [uncurry] at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    exact switch_posts T _ call b rfl
  all_goals (obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run; cases same run; exact .none)

end RoundCode
