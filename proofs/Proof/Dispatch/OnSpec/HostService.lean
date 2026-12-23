import Proof.Dispatch.OnSpec.State

/-! # The transmitter of a host, and the steps that are no protocol step

A host transmitter serves the oldest packet whose class is not paused. The steps in `Rests` do no protocol work, and
`OnSpec` asks that they keep the protocol state. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The link of the host has no credits. -/
def Creditless (HPCC : Bool) (k : HostArm.Kept) : Prop := ∀ g, gate HPCC k.state.pfc = some g → g.2 = none

theorem billed_same {HPCC : Bool} {k : HostArm.Kept} (free : Creditless HPCC k) (packet : Seen) :
    billed HPCC packet k.state.pfc = k.state.pfc := by
  unfold Creditless at free
  rcases link : k.state.pfc with _ | ⟨sets, parked, _ | (credit | int | ⟨credit, int⟩)⟩ <;>
    simp only [link, gate, billed, bill] at free ⊢
  · rfl
  · rfl
  · exact absurd (free _ rfl) (by simp)
  · rfl
  · cases HPCC
    · rfl
    · exact absurd (free _ rfl) (by simp)

/-- **What a host sends.** Without pause frames it is the oldest packet, with them the oldest one whose class is open.
    `gate` reads the paused classes. The packet leaves the queue, and the protocol state stays. -/
def HostSends (HPCC : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ i, choice input.privateState.rest.net ((gate HPCC input.privateState.rest.state.pfc).map (·.1)) none
      input.privateState.waiting = some i ∧ i < input.serviceQueue.length ∧
    res.nextState.committedService = input.serviceQueue[i]?.toList ∧
    res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
    protocol res.nextState.privateState.rest = protocol input.privateState.rest

/-- **The steps of a host that do no protocol work.** -/
inductive Rests (HPCC : Bool) (content : Nat → Nat → Option Content) (brings : Raw → Seen) (a : Raw)
    (input : RoleState Rows .host) : Prop
  /-- A wake-up that finds no packet that may leave. -/
  | wake (kind : a.kind = .TxReady) (none' : serves HPCC input.privateState.rest.net input.privateState.rest.state.pfc
      input.privateState.waiting = none)
  /-- The last bit of a packet has left. -/
  | sent (kind : a.kind = .TxComplete)
  /-- A timer that no TCP sender of the host waits for. -/
  | stale (kind : a.kind = .RetransmissionTimeout) (none' : ∀ g ∈ input.privateState.rest.state.generators.val,
      TcpProof.Host.fires a g = false)
  /-- A packet of a flow without a transport arrives. -/
  | delivered (kind : a.kind = .RemoteArrival) (packet : image.PacketDescriptor) (brought : Brings content a packet)
      (plain : PlainKind HPCC packet.kind)
  /-- A packet of the image enters the queue of its source, and no sender of the host has its flow. -/
  | preloaded (kind : a.kind = .PacketArrival) (time : Option Nat) (packet : image.PacketDescriptor)
      (brought : brings a = some (time, packet)) (alone : input.privateState.rest.finds packet.flow none)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- **Each packet that a host sends is the oldest whose class is open**, or no packet may leave and nothing changes. -/
theorem host_sends (free : Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSends r.HPCC input res ∨ Rests r.HPCC r.values.content r.brings a input ∧
      protocol res.nextState.privateState.rest = protocol input.privateState.rest := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := call
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready none', rfl⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  have picks : serves r.HPCC p.rest.net p.rest.state.pfc p.waiting = some i := picks
  obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp leaves.at'
  refine .inl ⟨i, ?_, fits, ?_, rfl, ?_⟩
  · unfold serves at picks
    unfold Creditless at free
    split at picks
    · rename_i shut; rw [shut]; exact picks
    · rename_i sets credit shut
      have := free _ shut
      simp only at this
      subst this
      rw [shut]; exact picks
  · change [s.payload.val] = (q[i]?).toList
    rw [leaves.at']; rfl
  · change protocol (spend r.HPCC p.rest p.waiting[i]?.join) = _
    have : billed r.HPCC p.waiting[i]?.join p.rest.state.pfc = p.rest.state.pfc := billed_same free _
    simp only [spend, this]
    rfl

end DispatchProof.OnSpec
