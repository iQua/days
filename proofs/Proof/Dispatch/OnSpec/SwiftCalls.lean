import Proof.Dispatch.OnSpec.SwiftSound
import Proof.Dispatch.OnSpec.TcpReceiver
import Proof.Dispatch.OnSpec.Untold
import Proof.Dispatch.OnSpec.FalconCall

/-! # The calls at a host in a run with Swift

A run with Swift has its own bodies for four of the nine handlers. `swift_call` divides the calls at a host: a call is
one of a run without Swift, or it is one of the steps that only a run with Swift has. So the theorems about a run without Swift serve the
first part, and only the second part needs new ones. `swift_rings` says that each call keeps the Swift receivers of its host valid. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (RingInv)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {HeapT M A Y : Type}

/-- **The event `a` of a host is none that only a run with Swift has**: no wake-up, no Swift data, and no timer whose packet belongs to a Swift
    receiver. A pacing timer may be one of a queue pair, which can be a Swift sender, one of a sender with BBR, or one of a stage. A retransmission timer is
    one of a queue pair. -/
structure Foreign (r : Setting HeapT M A Y) (a : Raw) : Prop where
  wakes : a.kind ≠ .TxReady
  data : a.kind = .RemoteArrival → ∃ packet, Brings r.values.content a packet ∧ Into.Foreign packet.kind
  paces : a.kind = .PacingTimer → HostArm.Ticks r.image a → Paired r.image r.values.loaded a ∨ TimedBy r.image r.values.loaded .TcpPacingTimer a
  expires : a.kind = .RetransmissionTimeout → Paired r.image r.values.loaded a

/-- **A call at a host in a run with Swift.** -/
inductive SwiftCall (r : Setting HeapT M A Y) (h : model.TransitionHandler) (id slot : Nat) (a : Raw) (mark : Bool)
    (input : RoleState Rows .host) (seq : U64) (rows : List Recorded) (req : Option scalar.SupersededTimer)
    (res : TransitionResult Rows .host) : Prop
  /-- The call is one of a run without Swift. The tick and the timeout of a Swift sender are here, because all queue pairs share them. -/
  | common (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) (foreign : Foreign r a)
  /-- The host is woken. A Swift packet that leaves gets its time stamp. -/
  | wakes (call : Wakes r.image stamped (pathsOf r.values.chosen) (writing stamped r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
  | data {plan timer} (remote : a.kind = .RemoteArrival) (does : swiftDataReplies r.values.content .host input a plan timer)
      (follows : Follows input a mark seq plan res timer)
  | feedback {plan timer} (remote : a.kind = .RemoteArrival) (does : pairReplies r.values.content r.values.carried swiftHears .host input a plan timer)
      (follows : Follows input a mark seq plan res timer)
  | drain {flow b} (kind : a.kind = .PacingTimer) (unpaired : ¬Paired r.image r.values.loaded a) (named : flow.val = tokenFlow r.image a)
      (does : DrainTicks flow input.privateState.rest a b) (follows : Follows input a mark seq (tickPlan input a none b none) res)
  | falcon (step : FalconCall r id slot a mark seq input res)
  /-- A retransmission timer whose packet is no token of a queue pair. -/
  | alarm {plan} (kind : a.kind = .RetransmissionTimeout) (unpaired : ¬Paired r.image r.values.loaded a)
      (does : TcpTimeout.Timeouts input a plan) (follows : Follows input a mark seq plan res)

variable {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- The token of a queue pair is no packet for later. -/
theorem undeferred {im : SimulationImage Rows} (ticks : HostArm.Ticks im a) : ¬Deferred (im.packetIdentity a.payload.val).kind := by
  unfold HostArm.Ticks at ticks
  rintro (is | is) <;> cases ticks.symm.trans is

/-- The token of a queue pair is no packet of a sender with BBR. -/
theorem pair_timed {im : SimulationImage Rows} {loaded : Nat → Option Content} (paired : Paired im loaded a) : PairTimed im loaded a := by
  obtain ⟨ticks, u, known, pair⟩ := paired
  refine ⟨ticks, fun ⟨_, u', known', kind⟩ => ?_⟩
  obtain rfl := Option.some.inj (known.symm.trans known')
  rw [kind] at pair
  rcases pair with is | is | ⟨_, is⟩ <;> cases is

/-- **Each call at a host in a run with Swift is one of the listed ones.** -/
theorem swift_call (hpcc : r.HPCC = false) (branch : handler h = (NodeKind.host, EventProof.kind a.kind))
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftCall r h id slot a mark input seq rows req res := by
  have kind := congrArg Prod.snd branch
  cases h with
  | HostTxReady => exact .wakes call
  | HostTxComplete =>
    have kind : a.kind = .TxComplete := kind_injective kind.symm
    exact .common call ⟨by simp [kind], by simp [kind], by simp [kind], by simp [kind]⟩
  | HostPacketArrival =>
    have kind : a.kind = .PacketArrival := kind_injective kind.symm
    exact .common call ⟨by simp [kind], by simp [kind], by simp [kind], by simp [kind]⟩
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, effect⟩ := call
    have follows := answered_follows call
    have remote := call.remote
    obtain ⟨packet, came, does⟩ := call.does
    have foreign : Into.Foreign packet.kind → hostReplies false r.values.content r.values.carried .host input a plan timer →
        SwiftCall r .HostRemoteArrival id slot a mark input seq rows req res := fun free does => by
      refine .common ⟨⟨p, q, busy, marks, from', to', plan, timer, { call with does := ?_ }⟩, effect⟩
        ⟨by simp [remote], fun _ => ⟨packet, came, free⟩, by simp [remote], by simp [remote]⟩
      change hostReplies r.HPCC _ _ _ _ _ _ _
      rw [hpcc]; exact does
    cases kind : packet.kind <;> rw [kind] at does <;> first
      | exact .falcon (.packet remote does follows)
      | exact .data remote does follows
      | exact .feedback remote does follows
      | exact foreign (by rw [kind]; trivial) does
  | HostRetransmissionTimeout =>
    have kind : a.kind = .RetransmissionTimeout := kind_injective kind.symm
    rcases call with ⟨timed, call⟩ | ⟨_, call⟩
    · exact .falcon (.alarm (.inr kind) timed call)
    rcases call with ⟨paired, call⟩ | ⟨no, p, q, busy, marks, from', to', plan, call⟩
    · exact .common (.inl ⟨pair_timed paired, call⟩) ⟨by simp [kind], by simp [kind], by simp [kind], fun _ => paired⟩
    · exact .alarm kind no call.does (queued_follows call)
  | HostPacingTimer =>
    have kind : a.kind = .PacingTimer := kind_injective kind.symm
    rcases call with ⟨owned, call⟩ | ⟨other, call⟩
    · exact .common (.inl ⟨owned, call⟩) ⟨by simp [kind], by simp [kind], fun _ _ => .inr owned, by simp [kind]⟩
    rcases call with ⟨timed, call⟩ | ⟨_, call⟩
    · rcases call with ⟨sender, call⟩ | ⟨off, p, q, busy, marks, from', to', plan, call⟩
      · exact .falcon (.alarm (.inl kind) sender call)
      · exact .falcon (.ack kind (Or.resolve_left timed off) call.does (queued_follows call))
    rcases call with ⟨paired, call⟩ | ⟨no, p, q, busy, marks, from', to', plan, call⟩
    · exact .common (.inr ⟨other, .inl ⟨paired.1, call⟩⟩) ⟨by simp [kind], by simp [kind], fun _ _ => .inl paired, by simp [kind]⟩
    have follows := queued_follows call
    obtain ⟨own, b, m, does, rfl⟩ := call.does
    cases does with
    | sender does =>
      have off : ¬HostArm.Ticks r.image a := fun ticks => undeferred ticks (by cases does <;> assumption)
      exact .common (.inr ⟨other, .inr ⟨off, p, q, busy, marks, from', to', _, { call with does := ⟨own, b, m, does, rfl⟩ }⟩⟩)
        ⟨by simp [kind], by simp [kind], fun _ ticks => absurd ticks off, by simp [kind]⟩
    | drain token named does => exact .drain kind no named does follows
  | _ => cases congrArg Prod.fst branch

/-! ## The receivers -/

/-- **Each Swift receiver of the host is in a valid state.** -/
def Rings (net : image.SimulationImage) (k : HostArm.Kept) : Prop := ∀ r ∈ (receiversOf k.state).swift, Ringed net r

/-- The configuration of the receiver, on the call of the arm. -/
theorem received_setup {node : event.NodeId} {count stop received next sourced received' next' sourced' : U64}
    {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} {full idle pending wake : Bool}
    {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node count a packet header stop full r received next sourced idle pending =
      ok (.Ok out, r', received', next', sourced', wake)) : setup r' = setup r := by
  have run := swift_received_plain run
  obtain ⟨reply, ready, drain, token, record⟩ := out
  unfold scalar.swift.receive_data at run
  obtain ⟨⟨r1, r2⟩, step, run⟩ := bound run
  have fixed := on_data_setup _ step
  simp only [uncurry] at run
  obtain ⟨r3, _, run⟩ := bound run
  cases r3 with
  | Err e => simp at run
  | Ok took =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
  obtain ⟨r4, _, run⟩ := bound run
  cases r4 with
  | Err e => simp at run
  | Ok total =>
  simp only [bind_ok] at run
  cases word : took.feedback with
  | none =>
    simp only [word, Bool.false_eq_true, ite_false] at run
    obtain ⟨level, _, run⟩ := bound run
    cases same run
    exact fixed
  | some fb =>
    simp only [word, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r5, n1, s1⟩, _, run⟩ := bound run
    simp only [uncurry] at run
    cases r5 with
    | Err e => simp at run
    | Ok id =>
    simp only [bind_ok] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    exact fixed

/-- A TCP timeout can write the sender scoreboard alongside the receivers. Its receiver rows stay put. -/
theorem timeout_unheard {plan : Plan HostArm.Kept} (does : TcpTimeout.Timeouts input a plan) :
    Untold input.privateState.rest.state plan.rest.state := by
  cases does with
  | stale | due => exact ⟨rfl, rfl, rfl⟩
  | paced R => exact bbr_unheard _ _ _ _ _ R.steps
  | repairs _ repair _ =>
    have keeps (src : scalar.tcp.Source) (st : image.HostState) (pos : Usize) :
        Sizes.Holds (scalar.sack.step src st pos .Expiry) fun out => Untold st out.2 := by
      unfold scalar.sack.step
      refine Sizes.Holds.bind fun ⟨g, put⟩ _ => ?_
      cases kind : g.kind with
      | Tcp =>
        simp only [uncurry, kind]
        cases rows : st.tcp_receivers <;> simp only [image.TcpReceivers.sack_mut, bind_ok] <;> unwind
        all_goals exact ⟨by simp only [rows, receiverSide], rfl, rfl⟩
      | _ => simp only [uncurry, kind]; exact Sizes.Holds.pure ⟨rfl, rfl, rfl⟩
    exact keeps _ _ _ _ repair.steps

/-- **Each call keeps the Swift receivers of its host valid.** -/
theorem swift_rings (call : SwiftCall r h id slot a mark input seq rows req res) {net : image.SimulationImage}
    (old : Rings net input.privateState.rest) : Rings net res.nextState.privateState.rest := by
  have keep : ∀ {k : HostArm.Kept}, k.state.swift_receivers.map (·.receivers) = input.privateState.rest.state.swift_receivers.map (·.receivers) → Rings net k := by
    intro k same
    unfold Rings receiversOf at old ⊢
    have eq := congrArg (fun rows => (rows.map fun t => t.val).getD []) same
    simp only [Option.map_map, Function.comp_def] at eq
    rw [eq]; exact old
  have one : ∀ {k : HostArm.Kept} {rs : image.SwiftHostReceivers} {position : Usize} {r r' : image.SwiftReceiverState},
      input.privateState.rest.state.swift_receivers = some rs → rs.receivers.val[position.val]? = some r →
      (Ringed net r → Ringed net r') → k.state.swift_receivers = some { rs with receivers := rs.receivers.set position r' } → Rings net k := by
    intro k rs position r r' has here step wrote
    have all : ∀ r ∈ rs.receivers.val, Ringed net r := by
      intro r mem; exact old r (by simpa [receiversOf, has] using mem)
    intro r1 mem
    simp only [receiversOf, wrote] at mem
    rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
    · exact all r1 mem
    · exact step (all r (List.mem_of_getElem? here))
  cases call with
  | falcon step => exact keep step.untold.2.2
  | common call _ => exact keep (common_swift call)
  | wakes call => exact keep (wakes_unheard call).2.2
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, rs, _, _, _, _, _, _, _, _, _, _, _, _, has, _, here, _, _, step, rfl, _⟩ := does
    exact one has here (fun ⟨usual, s, inS, r₀, inR, eq⟩ => ⟨(swift_received_spec usual step).choose_spec.2.2.2.2,
      s, inS, r₀, inR, (received_setup step).trans eq⟩) rfl
  | feedback _ does follows => rw [follows.rest]; exact keep (pair_unheard does).2.2
  | drain _ _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, has, _, here, _, step, rfl⟩ := does
    exact one has here (fun ⟨usual, s, inS, r₀, inR, eq⟩ => ⟨(drain_spec usual step).choose_spec.2.2.2,
      s, inS, r₀, inR, (on_drain_setup _ step).trans eq⟩) rfl
  | alarm _ _ does follows => rw [follows.rest]; exact keep (timeout_unheard does).2.2

/-- **Each call keeps the receivers of TCP.** A segment is a step of a run without Swift. -/
theorem swift_listens (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (call : SwiftCall r h id slot a mark input seq rows req res)
    (old : Listens r.net input.privateState.rest.state.tcp_receivers) : Listens r.net res.nextState.privateState.rest.state.tcp_receivers := by
  cases call with
  | falcon step => exact old.congr step.untold.1
  | common call _ => exact host_listens now told call old
  | wakes call => exact old.congr (wakes_unheard call).1
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact old
  | feedback _ does follows => rw [follows.rest]; exact old.congr (pair_unheard does).1
  | drain _ _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact old
  | alarm _ _ does follows => rw [follows.rest]; exact old.congr (timeout_unheard does).1

end DispatchProof.OnSpec
