import Proof.Dispatch.Controls

/-! # The arrival of a credit return, as a case of `host_remote_arrival`

The credits go back to the counter of the host's link. Then the host asks its card, because the counter may now pay for a
packet that it could not pay for before. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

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

/-- **What a credit return does to the link control**: it refunds the credit counter. The host always asks its card. -/
def creditControls : Controls := fun packet a egress link link' asks =>
  ∃ header old credit, packet.kind = .CreditReturn header ∧ counterOf link = some old ∧
    scalar.credit.refund a.target egress old header = ok (.Ok (), credit) ∧ link' = withBalance link credit ∧ asks = true

/-- **What a credit return does to its host.** -/
abbrev creditReplies (sent : Sent) : Replies (Role Kept) := controlReplies sent creditControls

/-- **The state and the event fix the step of a credit return.** -/
theorem credit_once {sent : Sent} {k input a plan plan' timer timer'} (one : creditReplies sent k input a plan timer)
    (two : creditReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' :=
  controlReplies_once (fun one two => by
    obtain ⟨header, old, credit, kind, counter, refund, rfl, rfl⟩ := one
    obtain ⟨header', old', credit', kind', counter', refund', rfl, rfl⟩ := two
    obtain rfl : header = header' := by simpa using kind.symm.trans kind'
    obtain rfl := Option.some.inj (counter.symm.trans counter')
    cases same (refund.symm.trans refund')
    exact ⟨rfl, rfl⟩) one two

theorem credit_fair : creditControls.Fair where
  keeps := by
    rintro packet a egress ⟨sets, waiting, extra, next⟩ link' asks ⟨header, old, credit, _, counter, _, rfl, _⟩
    rcases extra with _ | (_ | _ | _) <;> first | (cases counter; done) | exact ⟨rfl, fun _ => rfl, rfl⟩
  bare := by
    rintro packet a egress ⟨sets, waiting, extra, next⟩ link' asks ⟨header, old, credit, kind, counter, refund, rfl, rfl⟩
    rcases extra with _ | (_ | _ | _) <;> first
      | (cases counter; done)
      | exact ⟨_, _, rfl, rfl, header, old, credit, kind, counter, refund, rfl, rfl⟩
  plain := by
    rintro packet a egress link link' asks ⟨header, old, credit, kind, _⟩
    rw [kind]; simp [kindOf]

/-! ## The shipped dispatch -/

/-- **`host_remote_arrival` sends a credit return to its handler.** -/
theorem credit_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.CreditReturnHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (credits : e.descriptor.kind = .CreditReturn header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_credit_return_arrival x node a header blank = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [credits] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, credits] at run
    exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, credits] at run
    exact run

/-! ## The handler -/

/-- The borrow of the counter. -/
theorem counter_lent {s : image.HostState} {credit : image.CreditEgressState} {back : Option image.CreditEgressState → image.HostState}
    (run : image.HostState.credit_state_mut s = ok (some credit, back)) :
    ∃ link, s.pfc = some link ∧ counterOf link = some credit ∧
      ∀ new, back (some new) = { s with pfc := some (withBalance link new) } := by
  unfold image.HostState.credit_state_mut at run
  cases port : s.pfc with
  | none => rw [port] at run; cases (Prod.mk.inj (same run)).1
  | some link =>
  rw [port] at run
  obtain ⟨sets, waiting, extra, next⟩ := link
  rcases extra with _ | (_ | _ | _) <;> simp only [image.HostPfcState.credit_state_mut, bind_ok] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (cases same run; exact ⟨_, rfl, rfl, fun _ => rfl⟩)

/-- **`host_credit_return_arrival` on the shipped code.** -/
theorem repaid {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.CreditReturnHeader} {blank out : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : node.id = a.target)
    (kind : packet.kind = .CreditReturn header)
    (run : scalar.host.TransitionState.host_credit_return_arrival x node a header blank = ok (.Ok (), y, out)) :
    ∃ z s link link' asks, LinkMoved creditControls x y z node a packet s link link' asks blank out := by
  unfold scalar.host.TransitionState.host_credit_return_arrival at run
  obtain ⟨⟨r, x1⟩, mark, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have mark' : scalar.TransitionState.mark_terminal_mode false x a.payload = ok (.Ok (), x1) := by
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨⟨ps, rfl⟩, store', ends⟩ := SourceTick.retired store mark'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok s =>
  obtain ⟨host, put⟩ := state_lent (x := { x with packets := ps }) whole lend
  simp only [uncurry] at run
  obtain ⟨⟨o, restore⟩, lend1, run⟩ := bound run
  cases o with
  | none => cases same run
  | some old =>
  obtain ⟨link, port, counter, restored⟩ := counter_lent lend1
  obtain ⟨⟨r, credit⟩, refund, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  rw [restored] at run
  obtain ⟨hs, eq, slots, own⟩ := put { s with pfc := some (withBalance link credit) }
  rw [eq] at run
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  exact ⟨({ x with packets := ps, hosts := hs } : Rust), s, link, _, true, port, ⟨header, old, credit, kind, counter, by rw [← owner]; exact refund, rfl, rfl⟩,
    ⟨by rw [slotted]; exact host, by rw [slotted]; exact own, slots, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, congrArg Prod.snd slots⟩, rfl⟩, store', ends, run⟩

/-! ## The case -/

/-- The packet of the event is a credit return. -/
def Repays (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .CreditReturn header

/-- **A credit return at a host** is the step `creditReplies`, on the shipped `host_remote_arrival`, in every run. `replies` is
    the step of the whole arm. -/
theorem credit_return {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, creditReplies fix.content .host input a plan timer → replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Repays := by
  refine control_arrival owned ids distinct listed includes run given credit_fair (fun real is own ran => ?_) buf held rest'
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, kind⟩ := is
  obtain ⟨z, s, link, link', asks, C⟩ := repaid real.whole real.store own kind (credit_routed real.store stored kind ran)
  exact ⟨blank, e, z, s, link, link', asks, empty, stored, C⟩

end DispatchProof.HostArm
