import Proof.Dispatch.Slots
import Proof.Dispatch.Opening
import Proof.Roce.State

/-! # The senders of an accepted image

Two facts about the image alone. The arms read them in every state, because a
run never changes the flow or the timer token of a sender
(`HostArm.Still`). -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model Start
open Completion hiding bound same
open Route (same_node)
open HostArm (kindOf)

namespace Start

/-- One sender of a flow in the whole image. -/
def Lone (im : Image) : Prop :=
  ∀ {i j : Nat} {a b : image.HostState}, im.host_states.val[i]? = some a → im.host_states.val[j]? = some b →
    ∀ {m n : Nat} {g h : image.FlowGeneratorState}, a.generators.val[m]? = some g → b.generators.val[n]? = some h →
      g.flow = h.flow → i = j ∧ m = n

/-- The packet that carries the timers of a queue pair. -/
def tokenOf (g : image.FlowGeneratorState) : Option event.PayloadId := match g.kind with
  | .Roce r => some r.pacing_timer_payload
  | .Hpcc q => some q.pacing_timer_payload
  | .Swift q => some q.pacing_timer_payload
  | .Falcon h => some h.pacing_timer_payload
  | _ => none

/-- The image has the token of each queue pair, and it is no data packet. -/
def Tokens (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ p, tokenOf g = some p →
    ∃ d ∈ im.initial_packets.val, d.id = p ∧ d.flow = g.flow ∧ kindOf d.kind = .rocePacingTimer ∧
      ∀ h, g.kind = .Falcon h → d.kind = .FalconPacingTimer

/-- **The packets of the departure events.** -/
structure Ticking (im : Image) : Prop where
  /-- The image has the packet of each sender with BBR (`validate::bbr::sender`). -/
  named : ∀ s ∈ im.host_states.val, ∀ e ∈ HostArm.tickersOf (HostArm.scores s.tcp_receivers),
    ∃ d ∈ im.initial_packets.val, d.id = e.2 ∧ d.flow = e.1 ∧ d.kind = .TcpPacingTimer
  /-- Each such packet belongs to a sender (`owned` in `validate_packets_and_derive_delays`). -/
  owners : ∀ d ∈ im.initial_packets.val, d.kind = .TcpPacingTimer →
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = d.flow → (d.flow, d.id) ∈ HostArm.tickersOf (HostArm.scores s.tcp_receivers)

/-- **The validator found the flow of each sender**, at the host with the sender. -/
def Sends (im : Image) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s →
    ∀ i : Usize, i.val < s.generators.val.length →
      ∃ f, validate.senders.sender_flow im.flows.deref d.id s.generators.deref i = ok (.Ok f)

/-- **The validator found the token of each queue pair.** -/
def Tokened (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ p, tokenOf g = some p →
    ∃ d ∈ im.initial_packets.val, d.id = p ∧ match g.kind with
      | .Roce r => validate.qp.token g r (some d) = ok (.Ok ())
      | _ => validate.senders.timer_token g d = ok true

end Start

namespace Senders

theorem own_flow {flows : Slice image.FlowDescriptor} {owner : event.NodeId} {id : event.FlowId}
    {f : image.FlowDescriptor} (run : validate.senders.own_flow flows owner id = ok (.Ok f)) :
    f.source = owner ∧ f.id = id ∧ flows.val[(UScalar.cast .Usize id : Usize).val]? = some f := by
  unfold validate.senders.own_flow at run
  simp only [lift, bind_ok] at run
  split at run
  · exact nomatch same run
  obtain ⟨g, read, run⟩ := bound run
  obtain ⟨b, label, run⟩ := bound run
  cases b with
  | true => exact nomatch same run
  | false =>
    obtain ⟨b, source, run⟩ := bound run
    cases b with
    | true => exact nomatch same run
    | false =>
      cases same run
      refine ⟨same_node source, ?_, slice_at read⟩
      simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        event.FlowId.Insts.CoreCmpPartialEqFlowId, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] using label

/-- One sender: its flow starts here, and it follows the flow before it. -/
theorem sender_flow {flows : Slice image.FlowDescriptor} {owner : event.NodeId}
    {senders : Slice image.FlowGeneratorState} {i : Usize} {f : image.FlowDescriptor}
    (run : validate.senders.sender_flow flows owner senders i = ok (.Ok f)) :
    ∃ g, senders.val[i.val]? = some g ∧ f.source = owner ∧ f.id = g.flow ∧
      flows.val[(UScalar.cast .Usize g.flow : Usize).val]? = some f ∧
      ∀ j, j + 1 = i.val → ∀ b, senders.val[j]? = some b → b.flow.val < g.flow.val := by
  unfold validate.senders.sender_flow at run
  obtain ⟨g, read, run⟩ := bound run
  refine ⟨g, slice_at read, ?_⟩
  split at run
  · obtain ⟨j, before, run⟩ := bound run
    obtain ⟨b, read', run⟩ := bound run
    dsimp only at run
    split at run
    · exact nomatch same run
    next less =>
    obtain ⟨source, label, place⟩ := own_flow run
    refine ⟨source, label, place, fun k step b' here => ?_⟩
    have sub := UScalar.sub_equiv i 1#usize
    rw [before] at sub
    change _ ∧ i.val = j.val + _ ∧ _ at sub
    have one : (1#usize).val = 1 := rfl
    have back : j.val = k := by omega
    have at' := slice_at read'
    rw [back] at at'
    cases Option.some.inj (at'.symm.trans here)
    simpa using less
  next first =>
    obtain ⟨source, label, place⟩ := own_flow run
    refine ⟨source, label, place, fun k step => ?_⟩
    have : ¬ 0 < i.val := by simpa using first
    omega

/-- A sender of a declared host: its flow starts at that host. -/
theorem placed_at {im : Image} (sends : Sends im) {d : image.NodeDescriptor} (declared : d ∈ im.nodes.val) (kind : d.kind = .Host)
    {a : image.HostState} (here : im.host_states.val[d.state_slot.val]? = some a) {m : Nat}
    {g : image.FlowGeneratorState} (mem : a.generators.val[m]? = some g) :
    ∃ f, f.source = d.id ∧ f.id = g.flow ∧ im.flows.val[(UScalar.cast .Usize g.flow : Usize).val]? = some f ∧
      ∀ k, k + 1 = m → ∀ b, a.generators.val[k]? = some b → b.flow.val < g.flow.val := by
  have low := (List.getElem?_eq_some_iff.mp mem).1
  have fits : m < 2 ^ System.Platform.numBits := by
    have := a.generators.property
    have : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    have := Nat.two_pow_pos System.Platform.numBits
    omega
  obtain ⟨f, run⟩ := sends d declared kind a here ⟨BitVec.ofNat _ m⟩
    (by simpa [UScalar.val, Nat.mod_eq_of_lt fits] using low)
  have val : (⟨BitVec.ofNat _ m⟩ : Usize).val = m := by
    simp [UScalar.val, Nat.mod_eq_of_lt fits]
  obtain ⟨g', read, source, label, place, order⟩ := sender_flow run
  rw [val] at read order
  simp only [slice_val] at read place order
  cases Option.some.inj (read.symm.trans mem)
  exact ⟨f, source, label, place, order⟩

/-- **Each sender of an accepted image sits at the host that is the source of its flow**,
    after the sender of the flow before it. -/
theorem placed {im : Image} (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im)
    {i : Nat} {a : image.HostState} (here : im.host_states.val[i]? = some a) {m : Nat}
    {g : image.FlowGeneratorState} (mem : a.generators.val[m]? = some g) :
    ∃ d ∈ im.nodes.val, d.kind = .Host ∧ d.state_slot.val = i ∧ ∃ f, f.source = d.id ∧ f.id = g.flow ∧
      im.flows.val[(UScalar.cast .Usize g.flow : Usize).val]? = some f ∧
      ∀ k, k + 1 = m → ∀ b, a.generators.val[k]? = some b → b.flow.val < g.flow.val := by
  have inside := (hosts.2 i).mpr (List.getElem?_eq_some_iff.mp here).1
  simp only [Slots.named, List.mem_filterMap, Option.ite_none_right_eq_some] at inside
  obtain ⟨d, declared, kind, slot⟩ := inside
  have slot := Option.some.inj slot
  have kind : d.kind = .Host := by cases k : d.kind with
    | Host => rfl
    | Switch => rw [k] at kind; exact nomatch kind
  subst slot
  obtain ⟨f, facts⟩ := placed_at sends declared kind here mem
  exact ⟨d, declared, kind, rfl, f, facts⟩

/-- **No two senders of an accepted image have one flow.** -/
theorem lone {im : Image} (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im) : Lone im := by
  have at' := @placed im hosts sends
  have ascend {i : Nat} {a : image.HostState} (here : im.host_states.val[i]? = some a) :
      ∀ (k m : Nat) {g h : image.FlowGeneratorState}, a.generators.val[m]? = some g →
        a.generators.val[m + k + 1]? = some h → g.flow.val < h.flow.val := by
    intro k
    induction k with
    | zero =>
      intro m g h one two
      obtain ⟨_, _, _, _, _, _, _, _, order⟩ := at' here two
      exact order m rfl g one
    | succ k ih =>
      intro m g h one two
      obtain ⟨_, _, _, _, _, _, _, _, order⟩ := at' here two
      have low := (List.getElem?_eq_some_iff.mp two).1
      have mid : a.generators.val[m + k + 1]? = some a.generators.val[m + k + 1] :=
        List.getElem?_eq_getElem (by omega)
      exact (ih m one mid).trans (order (m + k + 1) (by omega) _ mid)
  intro i j a b ha hb m n g h hg hh flow
  obtain ⟨d, md, _, sd, f, source, _, place, _⟩ := at' ha hg
  obtain ⟨e, me, _, se, f', source', _, place', _⟩ := at' hb hh
  rw [flow] at place
  cases Option.some.inj (place.symm.trans place')
  have : d = e := List.inj_on_of_nodup_map ids md me (congrArg UScalar.val (source.symm.trans source'))
  subst this
  have : i = j := sd.symm.trans se
  subst this
  cases Option.some.inj (ha.symm.trans hb)
  refine ⟨rfl, ?_⟩
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with less | less
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt less
    exact absurd (congrArg UScalar.val flow) (ascend ha k m hg hh).ne
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt less
    exact absurd (congrArg UScalar.val flow) (ascend ha k n hh hg).ne'

/-- Two hosts of an accepted image do not send one flow. -/
theorem alone {im : Image} (lone : Lone im) {i j : Nat} {a b : image.HostState}
    (one : im.host_states.val[i]? = some a) (two : im.host_states.val[j]? = some b) :
    ∀ g ∈ a.generators.val, ∀ h ∈ b.generators.val, g.flow = h.flow → i = j := by
  intro g mg h mh flow
  obtain ⟨m, mg⟩ := List.mem_iff_getElem?.mp mg
  obtain ⟨n, mh⟩ := List.mem_iff_getElem?.mp mh
  exact (lone one two mg mh flow).1

/-- The token check of an HPCC or Swift sender. -/
theorem timer_token {g : image.FlowGeneratorState} {d : image.PacketDescriptor}
    (run : validate.senders.timer_token g d = ok true) :
    d.flow = g.flow ∧ kindOf d.kind = .rocePacingTimer := by
  unfold validate.senders.timer_token at run
  cases sender : g.kind <;> cases kind : d.kind <;>
    simp [sender, kind, kindOf, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] at run ⊢ <;>
    (by_contra other; simp [other] at run)

/-- **The timer of a queue pair carries no data packet.** -/
theorem tokens {im : Image} (found : Tokened im) : Tokens im := by
  intro s host g mem p token
  obtain ⟨d, declared, label, check⟩ := found s host g mem p token
  refine ⟨d, declared, label, ?_⟩
  cases kind : g.kind with
  | Roce r =>
    simp only [kind] at check
    obtain ⟨q, eq, good⟩ := (RoceProof.token_refines ..).mp check
    cases eq
    simp only [RoceProof.tokenOk, RoceSpec.token, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at good
    refine ⟨UScalar.eq_of_val_eq good.1, ?_, fun _ is => by cases is⟩
    cases k : d.kind <;> simp [k] at good
    rfl
  | Hpcc q | Swift q => simp only [kind] at check; exact ⟨(timer_token check).1, (timer_token check).2, fun _ is => by cases is⟩
  | Falcon h =>
    simp only [kind] at check
    refine ⟨(timer_token check).1, (timer_token check).2, fun _ _ => ?_⟩
    unfold validate.senders.timer_token at check
    cases k : d.kind <;> simp [kind, k] at check ⊢
  | _ => simp [tokenOf, kind] at token

/-- `new` stores each token, because it is no TCP segment. -/
theorem token_imported {im : Image} {d : image.PacketDescriptor} (declared : d ∈ im.initial_packets.val)
    (kind : kindOf d.kind = .rocePacingTimer) : d ∈ imported im := by
  refine List.mem_filter.mpr ⟨declared, ?_⟩
  cases k : d.kind <;> simp [k, isTcpData, kindOf] at kind ⊢

/-- The model knows each token as the timer of its flow. -/
theorem token_known {bits : SentBits} {im : Image} {c : Caches} {net : SimulationImage (family (SwitchArm.Role HostArm.Kept))}
    (h : Imports bits im c net) (tokens : Tokens im) {s : image.HostState} (host : s ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mem : g ∈ s.generators.val) {p : event.PayloadId} (token : tokenOf g = some p) :
    (net.packetIdentity p.val).kind = .rocePacingTimer ∧ (net.packetIdentity p.val).flow = g.flow.val := by
  obtain ⟨d, declared, id, flow, kind, _⟩ := tokens s host g mem p token
  rw [← id, h.packets d (token_imported declared kind), ← flow]
  exact ⟨by rw [originalOf_intact (by rw [kind]; decide)]; exact kind, rfl⟩

end Senders

end DispatchProof
