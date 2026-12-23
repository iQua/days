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

/-- **What a host with credits sends**: its oldest packet, if the credits pay for all of it. No packet passes another one, and
    the packet pays its units. The rest of the protocol state stays. -/
def HostPays (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ link c c' stamp packet, input.privateState.rest.state.pfc = some link ∧ link.extra = some (.Credit c) ∧
    input.privateState.waiting.head? = some (some (stamp, packet)) ∧ CreditProof.grant c' = CreditProof.grant c ∧
    CreditSpec.charge (CreditProof.balance c) packet.size_bytes.val = some (CreditProof.balance c') ∧
    res.nextState.committedService = input.serviceQueue.head?.toList ∧ res.nextState.serviceQueue = input.serviceQueue.tail ∧
    protocol res.nextState.privateState.rest = protocol { input.privateState.rest with
      state := { input.privateState.rest.state with pfc := some { link with extra := some (.Credit c') } } }

/-- The sends of a host with credits, for any stamp that the packet gets as it leaves. -/
theorem pays_of {write} (off : r.HPCC = false) (credits : ¬Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    (HostPays input res ∧ ∃ time d, input.privateState.waiting.head? = some (some (time, d)) ∧
      res.nextState.privateState.serving = [some (time, write a.key.time_ns d)]) ∨ Rests r.HPCC r.values.content r.brings a input ∧
      protocol res.nextState.privateState.rest = protocol input.privateState.rest := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := call
  obtain ⟨link, c, port, extra⟩ : ∃ link c, p.rest.state.pfc = some link ∧ link.extra = some (.Credit c) := by
    change ¬Creditless r.HPCC p.rest at credits
    rw [off] at credits
    unfold Creditless at credits
    rcases is : p.rest.state.pfc with _ | ⟨sets, parked, _ | (credit | int | ⟨credit, int⟩)⟩ <;> simp only [is, gate] at credits
    · simp at credits
    · simp at credits
    · exact ⟨_, credit, rfl, rfl⟩
    · simp at credits
    · simp at credits
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready none', rfl⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  have picks : serves r.HPCC p.rest.net p.rest.state.pfc p.waiting = some i := picks
  obtain ⟨stamp, packet, waits, _, _⟩ := leaves.packet
  have first : i = 0 ∧ p.waiting.head?.any (affords c) = true := by
    simp only [serves, port, gate, extra, HostArm.choice] at picks
    split at picks
    · rename_i pays; exact ⟨(Option.some.inj picks).symm, pays⟩
    · cases picks
  obtain ⟨rfl, pays⟩ := first
  have head : p.waiting.head? = some (some (stamp, packet)) := by rw [List.head?_eq_getElem?]; exact waits
  simp only [head, affords, Option.any_some, Option.all_some, decide_eq_true_eq] at pays
  refine .inl ⟨⟨link, c, pay c (some (stamp, packet)), stamp, packet, port, extra, head, rfl, ?_, ?_, ?_, ?_⟩, stamp, packet, head, ?_⟩
  · have value : (pay c (some (stamp, packet))).available_credits.val =
        c.available_credits.val - CreditSpec.cost c.unit_bytes.val packet.size_bytes.val := by
      have := c.available_credits.hBounds
      simp only [pay, UScalar.val, BitVec.toNat_ofNat]
      refine Nat.mod_eq_of_lt ?_
      change _ - _ < 2 ^ 64
      have : c.available_credits.val < 2 ^ 64 := by simpa using this
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) this
    unfold CreditSpec.charge
    rw [ite_eq_left (show packet.size_bytes.val ≤ (CreditProof.balance c).free * (CreditProof.balance c).quantum from pays)]
    simp only [CreditProof.balance, value]
    rfl
  · change [s.payload.val] = _
    have := leaves.at'
    change _ = q.head?.toList
    rw [List.head?_eq_getElem?, this]; rfl
  · change q.eraseIdx 0 = q.tail
    cases q <;> rfl
  · change protocol (spend r.HPCC p.rest p.waiting[0]?.join) = _
    have : p.waiting[0]?.join = some (stamp, packet) := by rw [waits]; rfl
    rw [this]
    have paid : billed r.HPCC (some (stamp, packet)) p.rest.state.pfc =
        some { link with extra := some (.Credit (pay c (some (stamp, packet)))) } := by
      rw [port]
      simp only [billed, Option.map_some, bill, extra]
    simp only [spend, paid]
    rfl
  · change (p.waiting[0]?.toList).map (·.map fun s => (s.1, write a.key.time_ns s.2)) = _
    rw [waits]; rfl

/-- **Each packet that a host with credits sends pays the units of the credit specification**, or no packet may leave and
    nothing changes. -/
theorem host_pays (off : r.HPCC = false) (credits : ¬Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostPays input res ∨ Rests r.HPCC r.values.content r.brings a input ∧
      protocol res.nextState.privateState.rest = protocol input.privateState.rest :=
  (pays_of (write := fun _ d => d) off credits (by rw [writing_none rfl]; exact call)).imp_left And.left

end DispatchProof.OnSpec
