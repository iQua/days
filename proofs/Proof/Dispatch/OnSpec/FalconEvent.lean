import Proof.Dispatch.OnSpec.FalconCall

/-! # Separating Swift and Falcon timers at a mixed host

Sender flows are unique. Each receiver of Falcon has a sender of Falcon
in the initial image, even when it holds a stale timer. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The initial image contains both ends of each Falcon flow. -/
def FalconSources (net : image.SimulationImage) : Prop :=
  ∀ t ∈ net.host_states.val, ∀ pair ∈ (receiversOf t).falcon, ∃ s ∈ net.host_states.val,
    ∃ g ∈ s.generators.val, g.flow = pair.1 ∧ (fixedOf g).2.isFalcon = true

/-- The flow `n` has a Swift sender at this host. -/
def SwiftSender (k : HostArm.Kept) (n : Nat) : Prop :=
  ∃ g ∈ k.state.generators.val, g.flow.val = n ∧ ∃ q, g.kind = .Swift q

variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept}

/-- At every cut the same flows have receiver entries. -/
theorem OccursAt.rx_at {f : event.FlowId} {r : falcon.FalconReceiver} (now : OccursAt net slot k)
    (mem : (f, r) ∈ (receiversOf k.state).falcon) :
    ∃ t, net.host_states.val[slot]? = some t ∧ ∃ r', (f, r') ∈ (receiversOf t).falcon := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  rw [state, receivers_erased] at mem
  have same := congrArg (·[slot]?) still.replies
  simp only [HostArm.others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at same
  obtain ⟨s0, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have fixed : (receiversOf s0).fixed = (receiversOf s).fixed := eq
  simp only [Receivers.fixed, Prod.mk.injEq, List.cons.injEq, and_true] at fixed
  have row : (f, 94#u64) ∈ (receiversOf s0).falcon.flatMap (falconReplies ·.1) := by
    rw [fixed.1.2.2.2]
    exact List.mem_flatMap.mpr ⟨_, mem, .head _⟩
  obtain ⟨⟨g, r'⟩, belongs, size⟩ := List.mem_flatMap.mp row
  have : f = g := by simpa [falconReplies] using size
  exact ⟨s0, first, r', this.symm ▸ belongs⟩

theorem OccursAt.rx {f : event.FlowId} {r : falcon.FalconReceiver} (now : OccursAt net slot k)
    (mem : (f, r) ∈ (receiversOf k.state).falcon) :
    ∃ t ∈ net.host_states.val, ∃ r', (f, r') ∈ (receiversOf t).falcon := by
  obtain ⟨s0, first, rest⟩ := now.rx_at mem
  exact ⟨s0, List.mem_of_getElem? first, rest⟩

theorem FalconSources.exclusive (pairs : FalconSources net) (now : OccursAt net slot k) (one : OneSender net)
    {f : event.FlowId} {r : falcon.FalconReceiver} (mem : (f, r) ∈ (receiversOf k.state).falcon) : ¬SwiftSender k f.val := by
  obtain ⟨t, there, r', inside⟩ := now.rx mem
  obtain ⟨s, host, g, gen, named, tag⟩ := pairs t there _ inside
  rintro ⟨g', gen', flow, q, kind⟩
  obtain ⟨x, hs, still, at', state, _⟩ := now
  rw [state] at gen'
  obtain ⟨s₀, slot₀, fixed, _⟩ := still.host_at at'
  obtain ⟨g₀, old, eq⟩ := List.mem_map.mp (fixed.symm ▸ List.mem_map_of_mem (f := fixedOf) (show g' ∈ hs.generators.val from gen') :
    fixedOf g' ∈ s₀.generators.val.map fixedOf)
  have same : g.flow = g₀.flow := named.trans ((UScalar.eq_of_val_eq flow).symm.trans (congrArg Prod.fst eq).symm)
  cases one.single s host g gen s₀ (List.mem_of_getElem? slot₀) g₀ old same
  rw [eq] at tag
  simp [fixedOf, kind, Transport.isFalcon] at tag

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id : Nat}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

theorem FalconCall.noSwift (call : FalconCall r id slot a mark seq input res)
    (pairs : FalconSources r.net) (one : OneSender r.net) (now : OccursAt r.net slot input.privateState.rest)
    (timer : a.kind = .PacingTimer) : ¬SwiftSender input.privateState.rest (tokenFlow r.image a) := by
  cases call with
  | packet remote => cases remote.symm.trans timer
  | alarm _ _ c =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step, _⟩ := c
    obtain ⟨f, i, _, g, _, _, named, _, _, at', flow, kind, _⟩ := step
    rintro ⟨g', mem, flow', _, other⟩
    have same : g.flow = g'.flow := flow.trans (UScalar.eq_of_val_eq (named.trans flow'.symm))
    obtain ⟨x, s, still, host, state, _⟩ := now
    rw [state] at at' mem
    obtain ⟨j, j'⟩ := List.mem_iff_getElem?.mp mem
    cases (one.still still host host at' j' same).2
    cases Option.some.inj (at'.symm.trans j')
    cases kind.symm.trans other
  | ack _ _ does _ =>
    obtain ⟨f, _, _, named, ⟨_, _, _, _, _, _, _, _, ⟨_, first, _⟩, _⟩, _⟩ := does
    change ¬SwiftSender _ (r.image.packetIdentity a.payload.val).flow
    rw [← named]
    exact pairs.exclusive now one (ack_slot first)

/-- A Falcon event cannot replace an event of another transport. -/
def FalconOnly (r : Setting HeapT M A Y) (k : HostArm.Kept) (a : Raw) : Prop :=
  (a.kind = .RemoteArrival ∧ ∃ p, Brings r.values.content a p ∧ falconPacket p.kind = true) ∨
  (a.kind = .PacingTimer ∧ ¬SwiftSender k (tokenFlow r.image a)) ∨
  (a.kind = .RetransmissionTimeout ∧ ¬Paired r.image r.values.loaded a)

theorem FalconCall.event (call : FalconCall r id slot a mark seq input res)
    (pairs : FalconSources r.net) (one : OneSender r.net) (now : OccursAt r.net slot input.privateState.rest) :
    FalconOnly r input.privateState.rest a := by
  have ticks := call.noSwift pairs one now
  cases call with
  | packet remote does =>
    refine .inl ⟨remote, ?_⟩
    rcases does with data | feedback
    · obtain ⟨p, h, came, kind⟩ := data.packet
      exact ⟨p, came, by rw [kind]; rfl⟩
    · obtain ⟨p, came, reply⟩ := falcon_hears_packet feedback
      exact ⟨p, came, reply.fields.2.1⟩
  | ack time => exact .inr (.inl ⟨time, ticks time⟩)
  | alarm time tag =>
    rcases time with time | time
    · exact .inr (.inl ⟨time, ticks time⟩)
    refine .inr (.inr ⟨time, ?_⟩)
    obtain ⟨_, u, load, word⟩ := tag
    rintro ⟨_, v, load', kind⟩
    cases load.symm.trans load'
    simp [word, Token] at kind

end DispatchProof.OnSpec
