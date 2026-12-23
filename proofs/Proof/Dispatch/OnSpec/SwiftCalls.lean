import Proof.Dispatch.OnSpec
import Proof.Dispatch.OnSpec.SwiftSound

/-! # The calls at a host in a run with Swift

A run with Swift has its own bodies for four of the nine handlers. `swift_call` divides the calls at a host: a call is
one of a run without Swift, or it is one of the Swift steps. So the theorems about a run without Swift serve the first
part, and only the second part needs new ones. `swift_moves` and `swift_rings` say what a call does to the senders and to
the Swift receivers of its host. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (SenderInv RingInv)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {HeapT M A Y : Type}

/-- **A call at a host in a run with Swift.** -/
inductive SwiftCall (r : Setting HeapT M A Y) (h : model.TransitionHandler) (id slot : Nat) (a : Raw) (mark : Bool)
    (input : RoleState Rows .host) (seq : U64) (rows : List Recorded) (req : Option scalar.SupersededTimer)
    (res : TransitionResult Rows .host) : Prop
  /-- The call is one of a run without Swift, and no packet of Swift arrives. The tick and the timeout of a Swift sender are here. -/
  | common (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) (ready : h ≠ .HostTxReady)
      (foreign : h = .HostRemoteArrival → ∃ packet, Brings r.values.content a packet ∧ Into.Foreign packet.kind)
  /-- The host sends a packet. A Swift packet gets its time stamp. -/
  | sends (call : Serves r.image (writing stamped r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
  | data {plan timer} (remote : a.kind = .RemoteArrival) (does : swiftDataReplies r.values.content .host input a plan timer)
      (follows : Follows input a mark seq plan res timer)
  | feedback {plan timer} (remote : a.kind = .RemoteArrival) (does : swiftFeedback r.values.content .host input a plan timer)
      (follows : Follows input a mark seq plan res timer)
  /-- A pause frame or a credit return, after which parked Swift pairs start again. -/
  | reopens {plan timer} (remote : a.kind = .RemoteArrival)
      (does : reopening r.values.content (hostReplies false r.values.content r.values.carried) .host input a plan timer)
      (follows : Follows input a mark seq plan res timer)
  | drain {flow b} (kind : a.kind = .PacingTimer) (named : flow.val = tokenFlow r.image a) (does : DrainTicks flow input.privateState.rest a b)
      (follows : Follows input a mark seq (takes input a none b none) res)
  /-- A retransmission timer whose packet is no token of a queue pair. -/
  | alarm {plan} (kind : a.kind = .RetransmissionTimeout) (ticks : Ticks r.image a) (none' : ¬Paired r.image r.values.loaded a)
      (does : TcpTimeout.Timeouts input a plan) (follows : Follows input a mark seq plan res)

variable {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- **Each call at a host in a run with Swift is one of the listed ones.** -/
theorem swift_call (hpcc : r.HPCC = false)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftCall r h id slot a mark input seq rows req res := by
  cases h with
  | HostTxReady => exact .sends call
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, effect⟩ := call
    have follows := answered_follows call
    obtain ⟨packet, came, does⟩ := call.does
    have foreign : Into.Foreign packet.kind → hostReplies false r.values.content r.values.carried .host input a plan timer →
        SwiftCall r .HostRemoteArrival id slot a mark input seq rows req res := fun free does => by
      refine .common ⟨⟨p, q, busy, marks, from', to', plan, timer, { call with does := ?_ }⟩, effect⟩ nofun fun _ => ⟨packet, came, free⟩
      change hostReplies r.HPCC _ _ _ _ _ _ _
      rw [hpcc]; exact does
    cases kind : packet.kind <;> rw [kind] at does <;> first
      | exact .data call.remote does follows
      | exact .feedback call.remote does follows
      | exact .reopens call.remote does follows
      | exact foreign (by rw [kind]; trivial) does
  | HostRetransmissionTimeout =>
    rcases call with ⟨⟨ticks, token⟩, call⟩ | ⟨no, p, q, busy, marks, from', to', plan, call⟩
    · exact .common (.inl ⟨ticks, call⟩) nofun nofun
    by_cases ticks : Ticks r.image a
    · exact .alarm (raised (congrArg Prod.snd call.branch)) ticks no call.does
        (queued_follows call)
    · exact .common (.inr ⟨ticks, p, q, busy, marks, from', to', plan, call⟩) nofun nofun
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := call
    have follows := queued_follows call
    obtain ⟨own, b, m, does, rfl⟩ := call.does
    cases does with
    | sender does =>
      refine .common ⟨p, q, busy, marks, from', to', _, { call with does := ⟨own, b, m, ?_, rfl⟩ }⟩ nofun nofun
      rw [hpcc]; exact does
    | drain token named silent does =>
      exact .drain (raised (congrArg Prod.snd call.branch)) named does follows
  | _ => exact .common call nofun nofun

/-! ## The senders -/

/-- The common handler of an arriving packet leaves the Swift receivers and the image as they are.
    Only a TCP segment writes a TCP receiver. -/
theorem replies_swift {HPCC : Bool} {sent : Sent} {carried : Carried} {plan timer} (does : hostReplies HPCC sent carried .host input a plan timer) :
    plan.rest.state.swift_receivers = input.privateState.rest.state.swift_receivers ∧
      plan.rest.net = input.privateState.rest.net ∧
      (plan.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers ∨
        ∃ packet header, Brings sent a packet ∧ packet.kind = .TcpData header) := by
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | dcqcn => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | tcpData =>
    obtain ⟨p, came, header, is⟩ := Kind.brings (i := .tcpData) (HPCC := HPCC) (carried := carried) does
    obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    cases takes
    exact ⟨rfl, rfl, .inr ⟨p, header, came, is⟩⟩
  | tcpAck => obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does; cases credits <;> exact ⟨rfl, rfl, .inl rfl⟩
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact ⟨rfl, rfl, .inl rfl⟩
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
    rcases how with ⟨_, g, _, at', one, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact ⟨rfl, rfl, .inl rfl⟩
  | cnp => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | roceFeedback => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, what, _, _, at', _, step, rfl, starts, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | selectiveData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact ⟨rfl, rfl, .inl rfl⟩
  | selectiveFeedback => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, index, first, at', step, rfl, starts, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | hpccData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact ⟨rfl, rfl, .inl rfl⟩
  | hpccFeedback => obtain ⟨on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, at', step, rfl, starts, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | pause => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, resumed, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | credit => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩
  | notice => obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does; exact ⟨rfl, rfl, .inl rfl⟩

theorem SwiftMoved.path {k : HostArm.Kept} {l l' : List image.FlowGeneratorState} (path : Path (Moved false k a) l l') :
    Path (SwiftMoved k a) l l' :=
  path.imp fun _ _ steps => by
    induction steps with
    | refl => exact .refl
    | tail _ last ih => exact ih.tail (.shared last)

/-- The restarts after a pause frame or a credit return write only parked Swift pairs. -/
theorem SwiftMoved.revives {k : HostArm.Kept} {test : Test} {places l l' ticks}
    (all : Revives test a.key.time_ns k.net.stop_time_ns places l l' ticks) : Path (SwiftMoved k a) l l' := by
  induction all with
  | done => exact .refl _
  | stays _ _ _ ih => exact ih
  | restarts here kind _ _ step _ ih => exact (Path.set here (.revived kind step)).trans ih

/-- **Each call moves the senders of its host only by listed calls.** -/
theorem swift_moves (hpcc : r.HPCC = false) (names : Named input.privateState.rest)
    (call : SwiftCall r h id slot a mark input seq rows req res) :
    Path (SwiftMoved input.privateState.rest a) input.privateState.rest.state.generators.val
      res.nextState.privateState.rest.state.generators.val := by
  cases call with
  | common call _ _ => have := host_moves names call; rw [hpcc] at this; exact SwiftMoved.path this
  | sends call =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact .refl _
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact .refl _
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact .refl _
  | feedback _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    exact Path.at at' (.heard step)
  | reopens _ does follows =>
    rw [follows.rest]
    obtain ⟨packet, first, gens, ticks, _, base, opens, rfl⟩ := does
    refine (SwiftMoved.path (Moved.replies names base)).trans ?_
    have net := (replies_swift base).2.1
    have all : ∀ {test ticks}, Revives test a.key.time_ns first.rest.net.stop_time_ns (swiftPlaces first.rest.state.generators.val)
        first.rest.state.generators.val gens.val ticks →
        Path (SwiftMoved input.privateState.rest a) first.rest.state.generators.val gens.val := by
      rw [net]; exact SwiftMoved.revives
    have none' : gens.val = first.rest.state.generators.val →
        Path (SwiftMoved input.privateState.rest a) first.rest.state.generators.val gens.val := fun same => by rw [same]; exact .refl _
    unfold Reopens at opens
    split at opens
    · split at opens
      exacts [all opens, none' opens.1]
    · split at opens
      exacts [all opens, none' opens.1]
    · exact opens.elim
  | drain _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact .refl _
  | alarm _ _ _ does follows => rw [follows.rest]; exact SwiftMoved.path (Moved.timeouts does)

/-! ## The receivers -/

/-- **Each Swift receiver of the host is in a valid state.** -/
def Rings (net : image.SimulationImage) (k : HostArm.Kept) : Prop := ∀ r ∈ (receiversOf k.state).swift, Ringed net r

/-- A call of a run without Swift leaves the Swift receivers as they are. -/
theorem common_swift (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    res.nextState.privateState.rest.state.swift_receivers = input.privateState.rest.state.swift_receivers := by
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.swift_receivers = input.privateState.rest.state.swift_receivers := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; rfl
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.swift_receivers = input.privateState.rest.state.swift_receivers := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; rfl
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨_, _, b, _, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | preloaded => rfl
    | constant => rfl
    | tcp => rfl
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨_, _, _, _, out, _, _, _, _, _, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; rfl
      | some new => obtain ⟨_, rfl⟩ := how; rfl
    · rw [call.result]
      cases call.does with
      | stale => rfl
      | due R => rfl
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]; exact (replies_swift call.does).1
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨own, b, mark, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | pair _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := does; rfl
    | source _ _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := does; rfl
    | compute _ _ _ _ does | message _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; rfl
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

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

/-- **Each call keeps the Swift receivers of its host valid.** -/
theorem swift_rings (call : SwiftCall r h id slot a mark input seq rows req res) {net : image.SimulationImage}
    (old : Rings net input.privateState.rest) : Rings net res.nextState.privateState.rest := by
  have keep : ∀ {k : HostArm.Kept}, k.state.swift_receivers = input.privateState.rest.state.swift_receivers → Rings net k := by
    intro k same
    unfold Rings receiversOf at old ⊢
    rw [same]; exact old
  have one : ∀ {k : HostArm.Kept} {rs : image.SwiftHostReceivers} {position : Usize} {r r' : image.SwiftReceiverState},
      input.privateState.rest.state.swift_receivers = some rs → rs.receivers.val[position.val]? = some r →
      (Ringed net r → Ringed net r') → k.state.swift_receivers = some { receivers := rs.receivers.set position r' } → Rings net k := by
    intro k rs position r r' has here step wrote
    have all : ∀ r ∈ rs.receivers.val, Ringed net r := by
      intro r mem; exact old r (by simpa [receiversOf, has] using mem)
    intro r1 mem
    simp only [receiversOf, wrote] at mem
    rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
    · exact all r1 mem
    · exact step (all r (List.mem_of_getElem? here))
  cases call with
  | common call _ _ => exact keep (common_swift call)
  | sends call =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact keep rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact keep rfl
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, rs, _, _, _, _, _, _, _, _, _, _, _, _, has, _, here, _, _, step, rfl, _⟩ := does
    exact one has here (fun ⟨usual, s, inS, r₀, inR, eq⟩ => ⟨(swift_received_spec usual step).choose_spec.2.2.2.2,
      s, inS, r₀, inR, (received_setup step).trans eq⟩) rfl
  | feedback _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    exact keep rfl
  | reopens _ does follows =>
    rw [follows.rest]
    obtain ⟨packet, first, gens, ticks, _, base, opens, rfl⟩ := does
    exact keep (k := { first.rest with state := { first.rest.state with generators := gens } }) (replies_swift base).1
  | drain _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, has, _, here, _, step, rfl⟩ := does
    exact one has here (fun ⟨usual, s, inS, r₀, inR, eq⟩ => ⟨(drain_spec usual step).choose_spec.2.2.2,
      s, inS, r₀, inR, (on_drain_setup _ step).trans eq⟩) rfl
  | alarm _ _ _ does follows =>
    rw [follows.rest]
    cases does with
    | stale => exact keep rfl
    | due R => exact keep rfl

end DispatchProof.OnSpec
