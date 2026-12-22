import Proof.Dispatch.HostArm
import Proof.Dispatch.HpccTimeout
import Proof.Dispatch.SelectiveTimeout
import Proof.Dispatch.SwiftTimeout

/-! # The arm of the queue pairs' timeouts

One body covers four transports: Go-back-N, selective repeat, HPCC and Swift.
`anyQp` chooses by the pair's own kind and by whether the host holds a selective
record for the flow. The TCP timeout is not covered. `Ran` names the handler
that ran. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## One arm from one handler theorem -/

/-- What a handler theorem gives: the call in rows, with its step. -/
abbrev Does (sentBits : SentBits) (flowOf : Raw → Nat) (qp : Qp) (x y : Rust) (node : image.NodeDescriptor) (a : Raw)
    (blank out : Children) : Prop :=
  ∃ R N ops seq, Rung sentBits x y node.state_slot.val a R N ops seq blank out ∧
    Renews flowOf qp .host R.rest a N.rest ops

/-- **The timeout arm**, from the handler's row theorem. -/
theorem timeout_arm {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {flowOf : Raw → Nat} {qp : Qp}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (does : ∀ {x y s node a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = .RetransmissionTimeout → Real (hostStorage sentBits) x → node.id = a.target →
      d.ops.dispatch_into x node .HostRetransmissionTimeout a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧ Does sentBits flowOf qp x y node a blank out)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout
      (Alarms image (Renews flowOf qp)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Alarms image (Renews flowOf qp)) fix.marks .HostRetransmissionTimeout := by
  refine ⟨Alarms.protocol ids oracle, ?_⟩
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have quiet : ∀ e : Raw, e.kind = .PacingTimer ∨ e.kind = .RetransmissionTimeout → fix.marks e = false := by
    rintro e (kind | kind) <;> exact run.quiet e (by simp [kind]) (by simp [kind]) (by simp [kind])
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have shape : handler .HostRetransmissionTimeout = (.host, .retransmissionTimeout) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RetransmissionTimeout := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  obtain ⟨blank, empty, R, N, ops, seq, E, step⟩ := does there live kindA sync.valid.2.2.1 own ran
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  rw [slotted] at read
  exact E.shown owned ids distinct quiet buf held rest' sync wf live mem owner rfl kindA
    (input read E.old) empty step (run.still there) stays

/-! ## The four transports together -/

/-- The host holds no selective record for the flow. -/
def plain (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∀ state, sel = some state → scalar.selective.sender_position state.senders flow = ok none

/-- **The timeout of a pair of any of the four transports.** -/
def anyQp : Qp := fun net flow pfc sel position g a out =>
  (plain sel flow ∧ roceQp net flow pfc sel position g a out) ∨
    selectiveQp net flow pfc sel position g a out ∨ hpccQp net flow pfc sel position g a out ∨
    swiftQp net flow pfc sel position g a out

private theorem not_both {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out : Option Renewal}
    (none' : plain sel flow) (step : selectiveQp net flow pfc sel position g a out) : False := by
  obtain ⟨_, _, _, _, found, _⟩ := step
  unfold scalar.selective.find_sender_mut at found
  cases sel with
  | none => simp at found
  | some state =>
    dsimp only at found
    rw [none' state rfl, bind_ok] at found
    simp at found

theorem anyQp_unique {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : anyQp net flow pfc sel position g a out)
    (right : anyQp net flow pfc sel position g a out') : out = out' := by
  have kinds : ∀ {j k : image.FlowGeneratorKind}, g.kind = j → g.kind = k → j = k :=
    fun h1 h2 => h1.symm.trans h2
  rcases left with ⟨p, left⟩ | left | left | left <;> rcases right with ⟨p', right⟩ | right | right | right
  · exact roceQp_unique left right
  · exact (not_both p right).elim
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · exact (not_both p' left).elim
  · exact selectiveQp_unique left right
  · obtain ⟨_, _, _, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, _, _, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, _, _, k', _⟩ := right; cases kinds k k'
  · exact hpccQp_unique left right
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, _, _, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · exact swiftQp_unique left right

/-- **Which handler ran.** The dispatcher picks one of the four by the token's
    packet and, for RoCE, by the host's selective records. -/
inductive Ran (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank out : Children) : Prop
  | goBackN (alone : ∀ s e, (states x.hosts)[node.state_slot.val]? = some s →
        packets x a.payload.val = some e → plain s.roce_selective e.descriptor.flow)
      (run : scalar.host.timeout.TransitionState.host_roce_timeout x node a blank = ok (.Ok (), y, out))
  | selective (e : StoreSpec.Entry image.PacketDescriptor) (read : packets x a.payload.val = some e)
      (run : scalar.host.timeout.TransitionState.host_roce_selective_timeout x node a e.descriptor.flow
        blank = ok (.Ok (), y, out))
  | hpcc (run : scalar.host.timeout.TransitionState.host_hpcc_timeout x node a blank = ok (.Ok (), y, out))
  | swift (run : scalar.host.timeout.TransitionState.host_swift_timeout x node a blank = ok (.Ok (), y, out))

/-- The same run, up to the shape of its host store. A borrow of a pair that is
    only read gives this. -/
structure SameRun (sentBits : SentBits) (x z : Rust) : Prop where
  rows : hosts sentBits z = hosts sentBits x
  stored : states z.hosts = states x.hosts
  rest : ∃ store, z = { x with hosts := store }

theorem SameRun.refl (x : Rust) : SameRun sentBits x x := ⟨rfl, rfl, x.hosts, rfl⟩

theorem SameRun.real {x z : Rust} (same : SameRun sentBits x z) (real : Real (hostStorage sentBits) x) :
    Real (hostStorage sentBits) z := by
  obtain ⟨rows, _, store, rfl⟩ := same
  have all : ∀ k, (hostStorage sentBits).rows { x with hosts := store } k = (hostStorage sentBits).rows x k := by
    intro k; cases k with
    | host => exact rows
    | switch => rfl
  refine ⟨real.whole, real.single, real.store, fun p e stored => ?_, fun p e stored gone k r mem => ?_⟩
  · have := real.counted p e stored
    simp only [serving, all] at this ⊢
    exact this
  · exact real.idle p e stored gone k r (all k ▸ mem)

/-- A call after such a borrow is a call of the first run. -/
theorem SameRun.does {flowOf : Raw → Nat} {qp : Qp} {x z y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (same : SameRun sentBits x z) (run : Does sentBits flowOf qp z y node a blank out) :
    Does sentBits flowOf qp x y node a blank out := by
  obtain ⟨rows, stored, store, rfl⟩ := same
  obtain ⟨R, N, ops, seq, E, step⟩ := run
  have rows' : (hostStorage sentBits).rows { x with hosts := store } .host = (hostStorage sentBits).rows x .host := rows
  exact ⟨R, N, ops, seq, ⟨rows' ▸ E.old, rows' ▸ E.own, E.switches, E.same, E.ids, E.start, E.sent,
    E.stored, E.whole, E.single, E.timers, E.net, E.choices,
    fun n p => (E.records n p).trans (by simp only [HostArm.held, stored])⟩, step⟩

/-- A step of one protocol is a step of the four. -/
private theorem widen {flowOf : Raw → Nat} {qp : Qp} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (run : Does sentBits flowOf qp x y node a blank out)
    (into : ∀ {flow position g res} {s : image.HostState}, flow.val = flowOf a →
      (states x.hosts)[node.state_slot.val]? = some s →
      qp x.image flow (unrecorded s.pfc) s.roce_selective position g a res →
      anyQp x.image flow (unrecorded s.pfc) s.roce_selective position g a res) :
    Does sentBits flowOf anyQp x y node a blank out := by
  obtain ⟨R, N, ops, seq, E, flow, position, i, g, res, token, index, first, at', step, result⟩ := run
  refine ⟨R, N, ops, seq, E, flow, position, i, g, res, token, index, first, at', ?_, result⟩
  have old := E.old
  change (hosts sentBits x)[node.state_slot.val]? = some R at old
  rw [hosts, List.getElem?_mapIdx] at old
  cases here : (states x.hosts)[node.state_slot.val]? with
  | none => rw [here] at old; cases old
  | some s =>
    rw [here] at old
    obtain rfl := Option.some.inj old
    exact into token here step

/-- **Every handler of the four takes the common step.** -/
theorem Ran.does {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (ran : Ran x y node a blank out) (real : Real (hostStorage sentBits) x)
    (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a) :
    Does sentBits flowOf anyQp x y node a blank out := by
  cases ran with
  | goBackN alone run =>
    obtain ⟨e, stored⟩ : ∃ e, packets x a.payload.val = some e := by
      unfold scalar.host.timeout.TransitionState.host_roce_timeout at run
      obtain ⟨⟨r, _, _, _⟩, expire, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok armed =>
      unfold scalar.host.timeout.TransitionState.roce_expire at expire
      obtain ⟨p, read, expire⟩ := bound expire
      cases p with
      | Ok p => obtain ⟨e, stored, _⟩ := packet_read real.store read; exact ⟨e, stored⟩
      | Err e => simp at expire
    refine widen (roce_rung real owner known run) fun {flow _ _ _ _} token here step => .inl ⟨?_, step⟩
    obtain rfl : flow = e.descriptor.flow := UScalar.eq_of_val_eq (token.trans (known e stored).symm)
    exact alone _ e here stored
  | selective e read run =>
    exact widen (selective_rung real owner (known e read) run) fun _ _ step => .inr (.inl step)
  | hpcc run => exact widen (hpcc_rung real owner known run) fun _ _ step => .inr (.inr (.inl step))
  | swift run => exact widen (swift_rung real owner known run) fun _ _ step => .inr (.inr (.inr step))

/-- The flow of the token, from the image's packet table. -/
def tokenFlow (image : SimulationImage (family (Role Kept))) (a : Raw) : Nat :=
  (image.packetIdentity a.payload.val).flow

/-- **The timeouts of the four transports.** `routed` is the only premise about
    the code in front of the handlers. `TimeoutRoute.lean` proves it for the
    shipped dispatcher. `listed` says
    that the image's packet table holds what the run fixed, so a stored token has
    the image's flow. -/
theorem queue_pair_timeouts {image : SimulationImage (family (Role Kept))} {A Y : Type}
    {d : Driver A Rust Y}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routed : ∀ {x y s node a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = .RetransmissionTimeout → Real (hostStorage sentBits) x →
      d.ops.dispatch_into x node .HostRetransmissionTimeout a old = ok (.Ok (), y, out) →
      ∃ blank z, blank.val = [] ∧ SameRun sentBits x z ∧ Ran z y node a blank out)
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout
      (Alarms image (Renews (tokenFlow image) anyQp)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Alarms image (Renews (tokenFlow image) anyQp)) fix.marks .HostRetransmissionTimeout := by
  refine timeout_arm owned ids oracle distinct (fun {x _ _ _ _ _ _} there live due real owner ran => ?_) run buf held rest'
  obtain ⟨blank, z, empty, same, ran⟩ := routed there live due real ran
  have store : packets z = packets x := by obtain ⟨_, _, _, rfl⟩ := same; rfl
  exact ⟨blank, empty, same.does (ran.does (same.real real) owner fun e stored =>
    (listed.flow (run.known there _ _ (show (packets x _).map (fun e => factsOf e.descriptor) = _ by
      rw [← store, stored]; rfl))).symm)⟩

end DispatchProof.HostArm
