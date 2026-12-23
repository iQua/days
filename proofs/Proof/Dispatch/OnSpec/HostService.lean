import Proof.Dispatch.OnSpec.Service

/-! # The transmitter of a host, and the steps that are no protocol step

A host transmitter serves the oldest packet whose class is not paused. The steps in `Rests` do no protocol work: each case says why
no protocol has work at this event, and fixes the whole step. -/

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

variable {HeapT M A Y : Type}

/-- **What a host without credits sends.** Without pause frames it is the oldest packet, with them the oldest one whose class is open.
    `gate` reads the paused classes. The protocol state stays, and the record of the packet leaves with it. -/
def HostSends (r : Setting HeapT M A Y) (port : Model.Port (Role HostArm.Kept)) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  let waiting := input.privateState.waiting
  Creditless r.HPCC k ∧ ∃ i, choice k.net ((gate r.HPCC k.state.pfc).map (·.1)) none waiting = some i ∧
    Departs r.image port a seq input i { k with records := without k.records waiting[i]?.join } res

/-- **The steps of a host that do no protocol work.** -/
inductive Rests (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop
  /-- A wake-up that finds no packet that may leave. -/
  | wake (kind : a.kind = .TxReady) (none' : serves r.HPCC input.privateState.rest.net input.privateState.rest.state.pfc
      input.privateState.waiting = none) (dozes : Dozes input res)
  /-- The last bit of a packet has left. The next wake-up has the name of this packet, if another packet may follow (`follows`). -/
  | sent (kind : a.kind = .TxComplete) (ends : ServiceEnds a seq input
      (if follows r.HPCC input.privateState.rest input.serviceQueue input.privateState.waiting then some a.payload.val else none)
      input.privateState.rest res)
  /-- A timer that is not one of a queue pair, and that no TCP sender of the host waits for. -/
  | stale (kind : a.kind = .RetransmissionTimeout) (unpaired : ¬Ticks r.image a)
      (none' : ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false)
      (follows : Follows input a mark seq (still input input.privateState.rest) res)
  /-- Data without a transport arrives, and no notification point of DCQCN has its flow. The host counts it. In a run without Swift or without
      HPCC this holds for data of these transports too. -/
  | delivered (kind : a.kind = .RemoteArrival) (packet : image.PacketDescriptor) (count : U64) (brought : Brings r.values.content a packet)
      (plain : PlainKind r.HPCC packet.kind)
      (unwatched : packet.kind = .Data → Unwatched input.privateState.rest.state.dcqcn_receivers packet.flow)
      (counts : count.val = input.privateState.rest.state.received_packets.val + 1)
      (follows : Follows input a mark seq (still input { input.privateState.rest with
        state := { input.privateState.rest.state with received_packets := count } }) res)
  /-- A packet of the image enters the queue of its source, and no sender of the host has its flow. The host counts it. -/
  | preloaded (kind : a.kind = .PacketArrival) (time : Option Nat) (packet : image.PacketDescriptor) (count : U64)
      (brought : r.brings a = some (time, packet)) (alone : input.privateState.rest.finds packet.flow none)
      (counts : count.val = input.privateState.rest.state.sourced_packets.val + 1)
      (follows : Follows input a mark seq (inject input a { packet with ecn_marked := r.values.marks a }
        (r.values.carried a.payload.val a.target.val) ⟨{ input.privateState.rest.state with sourced_packets := count },
          input.privateState.rest.segments, [], [], sourceWake input a⟩) res)

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- A wake-up at a host is an event of its own. -/
theorem serves_ready {port : Model.Port (Role HostArm.Kept)} {k : NodeKind} {input : RoleState Rows k} {res : TransitionResult Rows k}
    (call : Serves r.image port h (⟨id, k, slot⟩ : NodeDescriptor) a mark input seq rows req res) : a.kind = .TxReady := by
  obtain ⟨_, _, _, _, _, ready, _⟩ := call; exact ready

/-- **The end of a service at a host does no protocol work.** -/
theorem host_finishes (call : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Rests r a mark seq input res :=
  .sent (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) (ends_of call)

/-- **Each packet that a host without credits sends is the oldest whose class is open**, for any stamp that the packet gets as it leaves. -/
theorem sends_of {write} (free : Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSends r (writing write r.port) a seq input res ∨ Rests r a mark seq input res := by
  have ready := serves_ready call
  rcases departs_or_dozes call with ⟨none', dozes⟩ | ⟨i, picks, departs⟩
  · exact .inr (.wake ready none' dozes)
  have picks : serves r.HPCC input.privateState.rest.net input.privateState.rest.state.pfc input.privateState.waiting = some i := picks
  refine .inl ⟨free, i, ?_, ?_⟩
  · unfold serves at picks
    have free' := free
    unfold Creditless at free'
    split at picks
    · rename_i shut; rw [shut]; exact picks
    · rename_i sets credit shut
      have := free' _ shut
      simp only at this
      subst this
      rw [shut]; exact picks
  · have departs : Departs r.image (writing write r.port) a seq input i (spend r.HPCC input.privateState.rest input.privateState.waiting[i]?.join) res := departs
    unfold spend at departs
    rw [billed_same free] at departs
    exact departs

theorem host_sends (free : Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSends r r.port a seq input res ∨ Rests r a mark seq input res := by
  have := sends_of (write := fun _ d => d) free (by rw [writing_none rfl]; exact call)
  rwa [writing_none rfl] at this

/-- **What a host with credits sends**: its oldest packet, if the credits pay for all of it. No packet passes another one, and
    the packet pays its units. The rest of the protocol state stays. -/
def HostPays (r : Setting HeapT M A Y) (port : Model.Port (Role HostArm.Kept)) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ link c c' stamp packet, k.state.pfc = some link ∧ link.extra = some (.Credit c) ∧
    input.privateState.waiting.head? = some (some (stamp, packet)) ∧ CreditProof.grant c' = CreditProof.grant c ∧
    CreditSpec.charge (CreditProof.balance c) packet.size_bytes.val = some (CreditProof.balance c') ∧
    Departs r.image port a seq input 0 { k with
      state := { k.state with pfc := some { link with extra := some (.Credit c') } }, records := without k.records (some (stamp, packet)) } res

/-- The sends of a host with credits, for any stamp that the packet gets as it leaves. -/
theorem pays_of {write} (off : r.HPCC = false) (credits : ¬Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostPays r (writing write r.port) a seq input res ∨ Rests r a mark seq input res := by
  have ready := serves_ready call
  obtain ⟨link, c, port, extra⟩ : ∃ link c, input.privateState.rest.state.pfc = some link ∧ link.extra = some (.Credit c) := by
    rw [off] at credits
    unfold Creditless at credits
    rcases is : input.privateState.rest.state.pfc with _ | ⟨sets, parked, _ | (credit | int | ⟨credit, int⟩)⟩ <;> simp only [is, gate] at credits
    · simp at credits
    · simp at credits
    · exact ⟨_, credit, rfl, rfl⟩
    · simp at credits
    · simp at credits
  rcases departs_or_dozes call with ⟨none', dozes⟩ | ⟨i, picks, departs⟩
  · exact .inr (.wake ready none' dozes)
  have picks : serves r.HPCC input.privateState.rest.net input.privateState.rest.state.pfc input.privateState.waiting = some i := picks
  have departs : Departs r.image (writing write r.port) a seq input i (spend r.HPCC input.privateState.rest input.privateState.waiting[i]?.join) res := departs
  have first : i = 0 ∧ input.privateState.waiting.head?.any (affords c) = true := by
    simp only [serves, port, gate, extra, HostArm.choice] at picks
    split at picks
    · rename_i pays; exact ⟨(Option.some.inj picks).symm, pays⟩
    · cases picks
  obtain ⟨rfl, pays⟩ := first
  obtain ⟨stamp, packet, waits⟩ : ∃ stamp packet, input.privateState.waiting[0]? = some (some (stamp, packet)) := by
    obtain ⟨_, _, _, _, leaves, _⟩ := departs
    obtain ⟨stamp, packet, waits, _⟩ := leaves.packet
    exact ⟨stamp, packet, waits⟩
  have head : input.privateState.waiting.head? = some (some (stamp, packet)) := by rw [List.head?_eq_getElem?]; exact waits
  simp only [head, affords, Option.any_some, Option.all_some, decide_eq_true_eq] at pays
  refine .inl ⟨link, c, pay c (some (stamp, packet)), stamp, packet, port, extra, head, rfl, ?_, ?_⟩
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
  · have paid : billed r.HPCC (some (stamp, packet)) input.privateState.rest.state.pfc =
        some { link with extra := some (.Credit (pay c (some (stamp, packet)))) } := by
      rw [port]
      simp only [billed, Option.map_some, bill, extra]
    unfold spend at departs
    rw [waits, Option.join_some, paid] at departs
    exact departs

/-- **Each packet that a host with credits sends pays the units of the credit specification**, or no packet may leave. -/
theorem host_pays (off : r.HPCC = false) (credits : ¬Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostPays r r.port a seq input res ∨ Rests r a mark seq input res := by
  have := pays_of (write := fun _ d => d) off credits (by rw [writing_none rfl]; exact call)
  rwa [writing_none rfl] at this

end DispatchProof.OnSpec
