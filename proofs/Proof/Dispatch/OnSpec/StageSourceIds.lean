import Proof.Dispatch.OnSpec.StageSource

/-! # The packets of the stages and the packets of the constant sources are different

A stage and a constant source store their next packet in the same field of the sender. The packet of a stage is on a timer, and the
packet of a constant source arrives at its own host. The host numbers all of them with one counter, so no packet that arrives is the
one of a stage. `Numbered` says this for each host, and each step of the run keeps it. So the premise `free` of `staged_sends`
holds in each run. The witness is in `StageSourceWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Approved Driven)

/-- The sender waits for its own packet `p`. -/
def Awaits (g : image.FlowGeneratorState) (p : Nat) : Prop := g.next_emission.status = .Scheduled ∧ g.next_emission.payload.val = p

/-- `p` is a packet of the LP `node` with a number from `low` to below `high`. `nodes` is the number of LPs. -/
def Numbers (node nodes low high p : Nat) : Prop := ∃ q, low ≤ q ∧ q < high ∧ p = node + nodes * q

/-- The senders at the places `C` have a constant rate. -/
def Constancy (C : Nat → Prop) (l : List image.FlowGeneratorState) : Prop :=
  ∀ (i : Nat) g, C i → l[i]? = some g → ∃ c, g.kind = .Constant c

/-- **One step for the senders of a host and its counter of packets.** The counter does not go back, and a sender at a place in `C`
    waits for the packet that it waited for before, or for a new one. -/
structure Advances (C : Nat → Prop) (node nodes : Nat) (l : List image.FlowGeneratorState) (n : U64) (l' : List image.FlowGeneratorState) (n' : U64) :
    Prop where
  grows : n.val ≤ n'.val
  kinds : Constancy C l → Constancy C l'
  old : Constancy C l → ∀ (i : Nat) g' p, C i → l'[i]? = some g' → Awaits g' p →
    (∃ g, l[i]? = some g ∧ Awaits g p) ∨ Numbers node nodes n.val n'.val p

variable {C : Nat → Prop} {node nodes : Nat} {l l' l'' : List image.FlowGeneratorState} {n n' n'' : U64}

theorem Numbers.widen {low high low' high' p : Nat} (is : Numbers node nodes low high p) (down : low' ≤ low) (up : high ≤ high') :
    Numbers node nodes low' high' p := by
  obtain ⟨q, a, b, rfl⟩ := is
  exact ⟨q, down.trans a, b.trans_le up, rfl⟩

theorem Advances.counter (grows : n.val ≤ n'.val) : Advances C node nodes l n l n' :=
  ⟨grows, id, fun _ _ g' _ _ at' is => .inl ⟨g', at', is⟩⟩

theorem Advances.trans (one : Advances C node nodes l n l' n') (two : Advances C node nodes l' n' l'' n'') : Advances C node nodes l n l'' n'' := by
  refine ⟨one.grows.trans two.grows, fun k => two.kinds (one.kinds k), fun k i g p inC at' is => ?_⟩
  rcases two.old (one.kinds k) i g p inC at' is with ⟨g1, at1, is1⟩ | new
  · exact (one.old k i g1 p inC at1 is1).imp_right fun new => new.widen le_rfl two.grows
  · exact .inr (new.widen one.grows le_rfl)

/-- What a step may do to one constant source or stage. -/
def Renumbers (node nodes : Nat) (n n' : U64) (g g' : image.FlowGeneratorState) : Prop := ∀ c, g.kind = .Constant c →
  (∃ c, g'.kind = .Constant c) ∧ ∀ u, Awaits g' u → Awaits g u ∨ Numbers node nodes n.val n'.val u

theorem Advances.set {p : Nat} {g g' : image.FlowGeneratorState} (at' : l[p]? = some g) (grows : n.val ≤ n'.val)
    (step : Renumbers node nodes n n' g g') : Advances C node nodes l n (l.set p g') n' := by
  refine ⟨grows, fun k i h inC there => ?_, fun k i h u inC there is => ?_⟩ <;> by_cases here : p = i
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there
    obtain ⟨c, kind⟩ := k p g inC at'
    exact (step c kind).1
  · rw [List.getElem?_set_ne here] at there
    exact k i h inC there
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there
    obtain ⟨c, kind⟩ := k p g inC at'
    exact ((step c kind).2 u is).imp_left fun is => ⟨g, at', is⟩
  · rw [List.getElem?_set_ne here] at there
    exact .inl ⟨h, there, is⟩

theorem Advances.path {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} (path : Path R l l') (grows : n.val ≤ n'.val)
    (step : ∀ {g g'}, R g g' → ∀ c, g.kind = .Constant c → g'.kind = .Constant c ∧ g'.next_emission = g.next_emission) :
    Advances C node nodes l n l' n' := by
  have key : ∀ (i : Nat) g' , l'[i]? = some g' → ∃ g, l[i]? = some g ∧
      ∀ c, g.kind = .Constant c → g'.kind = .Constant c ∧ g'.next_emission = g.next_emission := by
    intro i g' at'
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
    have inside' : i < l.length := path.length_eq ▸ inside
    have one := (List.forall₂_iff_get.mp path).2 i inside' inside
    simp only [List.get_eq_getElem] at one
    have on : ∀ {g g'}, Relation.ReflTransGen R g g' → ∀ c, g.kind = .Constant c → g'.kind = .Constant c ∧ g'.next_emission = g.next_emission :=
      fun all c kind => by
        induction all with
        | refl => exact ⟨kind, rfl⟩
        | tail _ last ih => obtain ⟨kind', same⟩ := step last c ih.1; exact ⟨kind', same.trans ih.2⟩
    exact ⟨l[i], List.getElem?_eq_getElem inside', on one⟩
  refine ⟨grows, fun k i g' inC at' => ?_, fun k i g' u inC at' is => .inl ?_⟩ <;> obtain ⟨g, was, same⟩ := key i g' at' <;>
    obtain ⟨c, kind⟩ := k i g inC was
  · exact ⟨c, (same c kind).1⟩
  · exact ⟨g, was, by unfold Awaits at is ⊢; rwa [(same c kind).2] at is⟩

/-- **A step that is no start, no timer and no arrival changes no constant source.** -/
theorem still_constant {k : HostArm.Kept} {HPCC : Bool} {a : Raw} {g g' : image.FlowGeneratorState} (move : Moved HPCC k a g g')
    (alone : ¬Staged k.state.stages.val) (other : a.kind ≠ .PacketArrival) (still : a.kind ≠ .PacingTimer) (c : image.ConstantGenerator)
    (kind : g.kind = .Constant c) : g'.kind = .Constant c ∧ g'.next_emission = g.next_emission := by
  cases move with
  | start staged _ => exact absurd staged alone
  | tallied one => exact ⟨kind, rfl⟩
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | restart step => exact (constant_unrestarted kind step).elim
  | pairTimeout own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', _⟩ | ⟨_, kind', _⟩ <;> cases kind.symm.trans kind'
  | pairTick here own which size step => exact (constant_unticked kind step).elim
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | hpccAck on step =>
    obtain ⟨_, _, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | constant => exact absurd ‹a.kind = .PacketArrival› other
  | source step => exact (constant_untimed kind step).elim
  | cnp step => obtain ⟨_, is⟩ := noticed step; cases kind.symm.trans is
  | ends => exact absurd ‹a.kind = .PacingTimer› still

/-! ## The starts -/

variable {net : image.SimulationImage} {id : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState}

/-- **The start of a stage takes its packet from the counter.** A start sends no packet to its own host. -/
theorem Launches.numbered {g : image.FlowGeneratorState} {s : image.CollectiveStage} {next : U64} {port port' : TcpBurst.Port} {m : Begun}
    (launch : Launches net id now sel g s next port m port') :
    next.val ≤ m.next.val ∧ Renumbers id.val net.nodes.val.length next m.next g m.sender ∧ ∀ o ∈ m.ops, o.kind ≠ .PacketArrival := by
  cases launch with
  | @timer t r start next' is spec does =>
    obtain ⟨x, eq, cursor, status, due, token, asks⟩ := does
    cases eq
    unfold StageSpec.start at spec
    simp only at spec
    split at spec
    · cases spec
    split at spec
    · cases spec
    cases spec
    unfold StageSpec.release at cursor status token asks
    simp only at cursor status token asks
    refine ⟨?_, fun c kind => ⟨⟨c, kind⟩, fun u is => ?_⟩, ?_⟩
    · change next.val ≤ next'.val
      by_cases early : now.val + (StageProof.timer t).waitNs ≤ net.stop_time_ns.val <;> simp only [early, ite_true, ite_false] at cursor <;> omega
    · obtain ⟨sched, rfl⟩ := is
      simp only at sched
      right
      by_cases early : now.val + (StageProof.timer t).waitNs ≤ net.stop_time_ns.val <;> simp only [early, ite_true, ite_false] at cursor status token
      · exact ⟨next.val, le_rfl, by change _ < next'.val; omega, token⟩
      · rw [sched] at status; cases status
    · intro o mem
      unfold Begun.ops Begun.op at mem
      cases ask : start.request with
      | none => rw [ask] at mem; simp at mem
      | some p =>
        obtain ⟨p, child⟩ := p
        rw [ask] at mem asks
        simp at mem
        subst mem
        rw [asks.2.1]; simp
  | pair kind => exact ⟨le_rfl, fun c k => by (cases kind.symm.trans k), by simp [Begun.ops, Begun.op, StageProof.tick]⟩
  | selective kind => exact ⟨le_rfl, fun c k => by (cases kind.symm.trans k), by simp [Begun.ops, Begun.op, StageProof.tick]⟩
  | hpcc kind => exact ⟨le_rfl, fun c k => by (cases kind.symm.trans k), by simp [Begun.ops, Begun.op]⟩
  | @window q u nodes next' emitted timer ps ready port'' kind _ batch =>
    refine ⟨batch.used ▸ Nat.le_add_right _ _, fun c k => by (cases kind.symm.trans k), ?_⟩
    cases timer <;> cases ready <;> simp [Begun.ops, Begun.op, windowOf, ringing]

/-- **The counts and the starts of one event.** -/
theorem Advances.feeds {side flow step} {t t' : Tables} {ms : List Begun} (all : Feeds net id now sel side flow step t ms t') :
    Advances C id.val net.nodes.val.length t.senders t.next t'.senders t'.next ∧ ∀ o ∈ ms.flatMap Begun.ops, o.kind ≠ .PacketArrival := by
  obtain ⟨stages, counts, starts⟩ := all
  rcases starts with ⟨_, rfl, rfl⟩ | starts
  · exact ⟨.counter le_rfl, by simp⟩
  have loop : ∀ {t t' : Tables} {ms}, Launched net id now sel t ms t' →
      Advances C id.val net.nodes.val.length t.senders t.next t'.senders t'.next ∧ ∀ o ∈ ms.flatMap Begun.ops, o.kind ≠ .PacketArrival := by
    intro t t' ms all
    induction all with
    | done => exact ⟨.counter le_rfl, by simp⟩
    | @more t t' m ms p g s port first sender stage launch rest ih =>
      obtain ⟨grows, stays, quiet⟩ := launch.numbered
      refine ⟨(Advances.set sender grows stays).trans ih.1, fun o mem => ?_⟩
      rw [List.flatMap_cons] at mem
      exact (List.mem_append.mp mem).elim (quiet o) (ih.2 o)
  have := loop starts
  exact this

/-! ## The arms of a host -/

section
variable {slot : Nat} {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {a : Raw}

/-- **What the plan of a call does to the packets of the constant sources and the stages.** It sends no packet to its own host. -/
structure Renumbered (C : Nat → Prop) (net : image.SimulationImage) (input : RoleState Rows .host) (a : Raw) (plan : Plan HostArm.Kept) : Prop where
  senders : Advances C a.target.val net.nodes.val.length input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
    plan.rest.state.generators.val plan.rest.state.next_payload_seq
  quiet : ∀ o ∈ plan.ops, o.kind ≠ .PacketArrival

theorem wakes_quiet {out : Option (image.PacketDescriptor × Bool)} : ∀ o ∈ HostArm.wakes a out, o.kind ≠ .PacketArrival := by
  intro o mem
  unfold HostArm.wakes at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; simp
  · cases mem

theorem asks_quiet {id : event.NodeId} {token : event.PayloadId} {tick deadline : Option U64} : ∀ o ∈ HostArm.asks id token tick deadline, o.kind ≠ .PacketArrival := by
  cases tick <;> cases deadline <;> simp [HostArm.asks]

theorem issues_quiet {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} : ∀ o ∈ TcpSend.issues a timer ready, o.kind ≠ .PacketArrival := by
  cases timer <;> cases ready <;> simp [TcpSend.issues]

theorem restart_quiet {id : event.NodeId} {ready : Option event.PayloadId} {timers : List (event.PayloadId × U64)} :
    ∀ o ∈ HostArm.restartOps id now ready timers, o.kind ≠ .PacketArrival := by
  cases ready <;> simp [HostArm.restartOps] <;> intros <;> subst_vars <;> simp

/-- **A packet from a link.** -/
theorem Renumbered.replies {HPCC : Bool} {content : Sent} {carried : Carried} {timer : Option ArmedTimer}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (within : Within input.privateState.rest.state.stages.val) (remote : a.kind = .RemoteArrival)
    (does : hostReplies HPCC content carried .host input a plan timer) : Renumbered C net input a plan := by
  have own' := now.occurs.image
  have moves : ∀ {g g' : image.FlowGeneratorState}, Moved HPCC (flattened input.privateState.rest) a g g' → ∀ c, g.kind = .Constant c →
      g'.kind = .Constant c ∧ g'.next_emission = g.next_emission :=
    fun move => still_constant move (flattened_alone _) (by rw [remote]; simp) (by rw [remote]; simp)
  have renew : ∀ {g g' : image.FlowGeneratorState} {n n' : U64}, Moved HPCC (flattened input.privateState.rest) a g g' →
      Renumbers a.target.val net.nodes.val.length n n' g g' := fun move c kind =>
    have still := moves move c kind
    ⟨⟨c, still.1⟩, fun u is => .inl (by unfold Awaits at is ⊢; rwa [still.2] at is)⟩
  have fed : ∀ {first' : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel side flow step},
      Renumbered C net input a first' →
      (ms = [] ∧ c = boardAfter input first' i ∨
        Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first' i)) ms (tablesOf c)) →
      Renumbered C net input a (withStarts first' i c ms) := by
    intro first' i c ms sel side flow step mid starts
    rcases starts with ⟨rfl, rfl⟩ | feeds
    · exact ⟨mid.senders, fun o mem => mid.quiet o (by simpa [withStarts] using mem)⟩
    · have F := Advances.feeds (C := C) feeds
      refine ⟨mid.senders.trans F.1, fun o mem => ?_⟩
      exact (List.mem_append.mp mem).elim (mid.quiet o) (F.2 o)
  have resent : ∀ {position : Usize} {g g' : image.FlowGeneratorState}, input.privateState.rest.state.generators.val[position.val]? = some g →
      Moved HPCC (flattened input.privateState.rest) a g g' →
      Advances C a.target.val net.nodes.val.length input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
        (input.privateState.rest.state.generators.set position g').val input.privateState.rest.state.next_payload_seq := by
    intro position g g' at' move
    rw [alloc.vec.Vec.set_val_eq]
    exact .set at' le_rfl (renew move)
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact ⟨.counter le_rfl, by simp⟩
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, out, brings, data, _, _, _, _, _, step, rfl, _⟩ := does
    have made := (notify_made data step).2
    refine ⟨.counter ?_, wakes_quiet⟩
    cases out with
    | none => exact (congrArg UScalar.val made).ge
    | some p => exact made.2.1 ▸ Nat.le_succ _
  | tcpData =>
    obtain ⟨packet, header, i, advance, first', ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    cases takes with
    | takes _ _ _ index _ _ _ _ _ counts =>
      exact fed ⟨.counter (counts.2.2 ▸ Nat.le_succ _), wakes_quiet⟩ (.inr (arrived.feeds (hosted_after now one joined index rfl rfl) rfl))
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first', b, ms, c, credits, counts, starts, rfl⟩ := does
    obtain ⟨mid, stages, index, later⟩ : Renumbered C net input a first' ∧
        first'.rest.state.stages = input.privateState.rest.state.stages ∧ first'.rest.index = some i ∧ first'.join.later = [] := by
      cases credits with
      | rests hears _ => exact ⟨⟨resent hears.sender (.tcpAck hears.route hears.step), issues_quiet⟩, rfl, hears.index, rfl⟩
      | sends hears _ _ _ prepares =>
        refine ⟨⟨?_, issues_quiet⟩, rfl, hears.index, rfl⟩
        have mid := resent hears.sender (.tcpAck hears.route hears.step)
        refine mid.trans ?_
        change Advances _ _ _ _ _ ((input.privateState.rest.state.generators.set _ _).set _ _).val _
        simp only [alloc.vec.Vec.set_val_eq]
        exact .set (g := _) (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1)
          ((Nat.le_add_right _ _).trans (TcpMade.prepared prepares).1.used.ge) (renew (.tcpSend prepares))
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first' i c ms = first' := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]; exact mid
    · exact fed mid (.inr (ack_feeds now one joined all within credits counts starts last))
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, answer, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, respond, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine fed ⟨.counter ?_, wakes_quiet⟩ (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl))
    have made := answer_made respond
    cases answer with
    | none => exact (congrArg UScalar.val made).ge
    | some p => exact made.2 ▸ Nat.le_succ _
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', one', rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact ⟨resent at' (.tallied one'), by simp [quietly]⟩
    · exact ⟨.counter le_rfl, by simp [quietly]⟩
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, brings, kind, index, found, at', step, rfl, _⟩ := does
    exact ⟨resent at' (.cnp step), by simp [quietly]⟩
  | roceFeedback =>
    obtain ⟨packet, header, nack, _, position, i, g, out, c, ms, first', brings, what, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have K := HostArm.Reacts.fixed step
    exact fed ⟨resent at' (.roceAck what step), asks_quiet⟩
      ((follows_feeds now one joined index found at' K.1 (fun t is => by cases K.2.symm.trans is) rfl within rfl starts).imp And.right And.right)
  | selectiveData =>
    obtain ⟨_, _, sel, position, _, r', _, _, _, answer, _, _, _, _, _, _, i, ms, c, _, _, data, some', chosen, _, _, arrive, respond, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine fed ⟨.counter ?_, wakes_quiet⟩ (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl))
    have made := (selective_answered respond).2.2
    split at made
    · exact (congrArg UScalar.val made.2.2.1).ge
    · obtain ⟨_, fresh, _⟩ := made; exact fresh.2.1 ▸ Nat.le_succ _
  | selectiveFeedback =>
    obtain ⟨packet, said, position, i, g, out, c, ms, _, brings, spoken, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have own := now.occurs.named index found at'
    have K := SelectiveReacts.keeps own step
    have other : ∀ t, out.generator.kind ≠ .Tcp t := by
      intro t is
      obtain ⟨r, kind, _⟩ := K.token
      have := congrArg Prod.snd K.fixed
      simp only [fixedOf, is, kind] at this
      cases this
    exact fed ⟨resent at' (.selectiveAck own step), asks_quiet⟩
      ((follows_feeds now one joined index found at' K.flow other rfl within rfl starts).imp And.right And.right)
  | hpccData =>
    obtain ⟨on, _, _, _, _, _, _, _, _, step, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, receives, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine fed ⟨.counter ?_, wakes_quiet⟩ (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl))
    have made := (hpcc_received receives).2
    split at made
    · exact (congrArg UScalar.val made).ge
    · exact made.2.1 ▸ Nat.le_succ _
  | hpccFeedback =>
    obtain ⟨on, packet, header, nack, hops, position, i, g, out, c, ms, _, brings, what, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    obtain ⟨q, K⟩ := step.keeps
    exact fed ⟨resent at' (.hpccAck on step), asks_quiet⟩
      ((follows_feeds now one joined index found at' K.flow (fun t is => by cases K.after.symm.trans is) rfl within rfl starts).imp And.right And.right)
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, _, _, resumed, rfl, _⟩ := does
    refine ⟨?_, restart_quiet⟩
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', members', starts, _, is⟩ := resumed
      exact .path (restarted_each starts Path.refl fun at' one rest => (Path.set at' (.restart one)).trans rest) le_rfl moves
    · obtain ⟨_, _, _, rfl, _⟩ := resumed; exact .counter le_rfl
  | credit =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, rfl, _⟩ := does
    exact ⟨.path (restarted_each starts Path.refl fun at' one rest => (Path.set at' (.restart one)).trans rest) le_rfl moves, restart_quiet⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    have F := Advances.feeds (C := C) (Arrived.feeds (now.hosted one joined has (portIn input)) rfl ⟨stages, index, causes, counts, starts⟩)
    exact ⟨F.1, by simpa [startsPlan] using F.2⟩

/-- **A pacing timer.** The end of a stage makes no packet for this host, and the next stages start with new packets. -/
theorem Renumbered.paces {HPCC : Bool} {model : SimulationImage Rows} {timed : Nat → Option Content}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (staffed : Staffed net)
    (within : Within input.privateState.rest.state.stages.val) (does : Paces HPCC model timed .host input a plan) : Renumbered C net input a plan := by
  obtain ⟨own, b, marked, does, rfl⟩ := does
  have ready : ∀ {free data}, ∀ o ∈ readyOps a free data, o.kind ≠ .PacketArrival := by
    intro free data o mem
    unfold readyOps at mem
    split at mem
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem); simp [SourceTick.ready]
    · cases mem
  have ticks : ∀ {message flow}, StageTicks message flow input.privateState.rest (portIn input) a b marked → Renumbered C net input a (takes input a own b marked) := by
    intro message flow does
    obtain ⟨i, position, g, g', op, c, ms, _, at', _, _, ends, feeds, rfl, _⟩ := timer_feeds now one joined staffed within does
    have F := Advances.feeds (C := C) feeds
    have over : ∀ u, ¬Awaits g' u := by
      rintro u ⟨is, _⟩
      cases ends <;> simp [StageProof.finished, StageProof.sent] at is
    have kinds : ∀ c, g.kind = .Constant c → ∃ c, g'.kind = .Constant c := by
      intro c kind
      cases ends <;> exact ⟨c, kind⟩
    have quiet : ∀ o ∈ op.toList, o.kind ≠ .PacketArrival := by cases ends <;> simp
    refine ⟨(Advances.set at' le_rfl fun c kind => ⟨kinds c kind, fun u is => absurd is (over u)⟩).trans F.1, fun o mem => ?_⟩
    exact (List.mem_append.mp mem).elim (quiet o) (F.2 o)
  cases does with
  | pair _ _ does =>
    obtain ⟨_, _, _, _, step, _, _, _, _, _, finds, at', which, size, run, rfl⟩ := does
    refine ⟨?_, fun o mem => (List.mem_append.mp mem).elim (fun mem => ?_) (ready o)⟩
    · change Advances _ _ _ _ _ (alloc.vec.Vec.set _ _ _).val _
      rw [alloc.vec.Vec.set_val_eq]
      refine .set at' ?_ fun c kind => (constant_unticked kind run).elim
      have made := (PairTick.ticked run).issued
      cases is : step.data.map (·.id) with
      | none => rw [is] at made; exact (congrArg UScalar.val made).ge
      | some p => rw [is] at made; exact made.2 ▸ Nat.le_succ _
    · obtain ⟨op, inside, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with mem | mem <;> obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem) <;> simp
  | source _ _ _ does =>
    obtain ⟨_, _, _, o, _, _, _, _, at', step, _, rfl⟩ := does
    refine ⟨?_, fun o mem => (List.mem_append.mp mem).elim (fun mem => ?_) (ready o)⟩
    · change Advances _ _ _ _ _ (alloc.vec.Vec.set _ _ _).val _
      rw [alloc.vec.Vec.set_val_eq]
      refine .set at' ?_ fun c kind => (constant_untimed kind step).elim
      obtain ⟨_, _, stepped⟩ := step.stepped
      have follows := stepped.follows
      generalize o.1 = o1, o.2.1 = o2, o.2.2.1 = o3, o.2.2.2 = o4 at follows
      cases follows with
      | sent _ _ more => exact more ▸ Nat.le_succ _
      | waits same => exact (congrArg UScalar.val same).ge
      | ends same => exact (congrArg UScalar.val same).ge
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem); simp
  | compute _ _ _ _ does => exact ticks does
  | message _ _ _ does => exact ticks does

/-- **A packet arrives at its source.** If its sender has no stage, then the stages wait for the same packets as before, and the next
    packet of the source has a new number. -/
theorem Sources.numbered {d : image.PacketDescriptor} {b : Born} (own : input.privateState.rest.net = net) (does : Sources input a d b)
    (free : ∀ (position : Usize) g, input.privateState.rest.finds d.flow (some position) → input.privateState.rest.state.generators.val[position.val]? = some g →
      (∃ c, g.kind = .Constant c) → g.next_emission.status = .Scheduled → g.next_emission.payload = a.payload → ¬C position.val) :
    let n := input.privateState.rest.state.next_payload_seq
    Advances C a.target.val net.nodes.val.length input.privateState.rest.state.generators.val n b.state.generators.val n ∧
      n.val ≤ b.state.next_payload_seq.val ∧
      ∀ o ∈ b.ops, o.kind = .PacketArrival → o.target = a.target ∧ Numbers a.target.val net.nodes.val.length n.val b.state.next_payload_seq.val o.payload.val := by
  intro n
  have woken : ∀ o ∈ sourceWake input a, o.kind ≠ .PacketArrival := by
    intro o mem
    unfold sourceWake at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; simp
    · cases mem
  cases does with
  | preloaded => exact ⟨.counter le_rfl, le_rfl, fun o mem is => absurd is (woken o mem)⟩
  | @constant position g g' nodes' seq _ generators next found plain at' size step _ stored =>
    obtain ⟨c, kind, status, _, token⟩ := constant_due step
    have away := free position g found at' ⟨c, kind⟩ status token
    obtain ⟨new, _⟩ := Arrival.minted step
    refine ⟨⟨le_rfl, fun k i h inC there => ?_, fun k i h u inC there is => .inl ⟨h, ?_, is⟩⟩, ?_, fun o mem is => ?_⟩
    · rw [stored, List.getElem?_set_ne (by rintro rfl; exact away inC)] at there; exact k i h inC there
    · rwa [stored, List.getElem?_set_ne (by rintro rfl; exact away inC)] at there
    · cases next with
      | none => exact (congrArg UScalar.val (show seq = _ from new)).ge
      | some p => exact new.1 ▸ Nat.le_succ _
    · refine (List.mem_append.mp mem).elim (fun mem => ?_) fun mem => absurd is (woken o mem)
      obtain ⟨⟨p, time⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
      refine ⟨rfl, n.val, le_rfl, new.1 ▸ Nat.lt_succ_self _, ?_⟩
      have id := made new.2.1
      rw [← own, ← size, Nat.add_comm, Nat.mul_comm]
      exact id
  | tcp _ _ at' first _ _ prepares _ stored =>
    have used := (TcpMade.prepared prepares).1.used
    refine ⟨?_, (Nat.le_add_right _ _).trans used.ge, fun o mem is => absurd is (issues_quiet o mem)⟩
    simp only [stored]
    refine .set at' le_rfl fun c kind => ?_
    unfold scalar.tcp.initial at first; simp [kind] at first

end

/-! ## One step of the machine -/

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer}

/-- A new event of a plan has the kind of its operation. -/
theorem emitted {seq : Nat} {ops : List scalar.ChildEmission} {c : DaysExecutor.Event} (mem : c ∈ emits a seq ops) :
    ∃ o ∈ ops, c.kind = EventProof.kind o.kind ∧ c.payload = o.payload.val ∧ c.target = o.target.val := by
  obtain ⟨i, fits, rfl⟩ := List.mem_mapIdx.mp mem
  exact ⟨_, List.getElem_mem fits, rfl, rfl, rfl⟩

theorem kind_arrival {k : event.EventKind} (is : EventProof.kind k = .packetArrival) : k = .PacketArrival := by cases k <;> first | rfl | cases is

/-- **Only an arrival at the source sends another packet to the source.** -/
theorem source_only {n : NodeDescriptor} {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (call : bodies r h h n a mark input seq rows req res) (role : handler h = (n.kind, EventProof.kind a.kind)) (other : n.kind = .switch ∨ h = .HostTxReady ∨ h = .HostTxComplete) :
    ∀ c ∈ res.children, c.kind ≠ .packetArrival := by
  have serve : Serves r.image r.port h n a mark input seq rows req res → ∀ c ∈ res.children, c.kind ≠ .packetArrival := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ c mem is
    split at pick
    · obtain ⟨_, rfl⟩ := pick; cases mem
    · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with ahead | pair
      · have := (first x (Option.mem_toList.mp ahead)).kind
        rw [is] at this; cases this
      · simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl <;> cases is
  have complete : Completes r.image (ports (finishing r.HPCC)) h n a mark input seq rows req res → ∀ c ∈ res.children, c.kind ≠ .packetArrival := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ c mem is
    change c ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases is
    · cases mem
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | SwitchRemoteArrival =>
    intro c mem is
    obtain ⟨p, q, busy, marks, l, call⟩ := call
    rw [call.result] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rcases call.sends x inside with woken | first
    · have := woken.kind
      change EventProof.kind x.event.kind = _ at is
      rw [this] at is; cases is
    · have := first.kind
      rw [is] at this; cases this
  | HostPacketArrival | HostRetransmissionTimeout | HostPacingTimer | HostRemoteArrival =>
    have := congrArg Prod.fst role
    simp [handler] at this
    rw [← this] at other; simp at other

/-- **One step of a host for the packets of its constant sources and stages**, if it is no arrival at the source. -/
theorem Advances.step {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host} (now : OccursAt r.net slot input.privateState.rest)
    (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net) (staffed : Staffed r.net)
    (within : Within input.privateState.rest.state.stages.val) (branch : handler h = (.host, EventProof.kind a.kind)) (other : a.kind ≠ .PacketArrival)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Advances C a.target.val r.net.nodes.val.length input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
      res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.next_payload_seq ∧
    ∀ c ∈ res.children, c.kind ≠ .packetArrival := by
  have same := now.occurs.image
  have planned : ∀ {plan : Plan HostArm.Kept}, Renumbered C r.net input a plan → res.nextState.privateState.rest = plan.rest →
      res.children = emits a seq.val plan.ops → _ := fun {plan} R rest sends => by
    refine (⟨by rw [rest]; exact R.senders, fun c mem is => ?_⟩ : Advances C a.target.val r.net.nodes.val.length
      input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
      res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.next_payload_seq ∧ ∀ c ∈ res.children, c.kind ≠ .packetArrival)
    rw [sends] at mem
    obtain ⟨o, inside, kind, _⟩ := emitted mem
    exact R.quiet o inside (kind_arrival (kind.symm.trans is))
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators ∧
        res.nextState.privateState.rest.state.next_payload_seq = input.privateState.rest.state.next_payload_seq := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact ⟨rfl, rfl⟩
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators ∧
        res.nextState.privateState.rest.state.next_payload_seq = input.privateState.rest.state.next_payload_seq := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
  cases h with
  | HostTxReady => exact ⟨by rw [(serve call).1, (serve call).2]; exact .counter le_rfl, source_only call branch (.inr (.inl rfl))⟩
  | HostTxComplete => exact ⟨by rw [(complete call).1, (complete call).2]; exact .counter le_rfl, source_only call branch (.inr (.inr rfl))⟩
  | HostPacketArrival => cases is : a.kind <;> simp_all [handler, EventProof.kind]
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    exact planned (Renumbered.paces now one joined staffed within call.does) (by rw [call.result]; rfl) (by rw [call.result]; rfl)
  | HostRetransmissionTimeout =>
    have timer : a.kind = .RetransmissionTimeout := by cases is : a.kind <;> simp_all [handler, EventProof.kind]
    have moves : ∀ {g g' : image.FlowGeneratorState}, Moved r.HPCC (flattened input.privateState.rest) a g g' → ∀ c, g.kind = .Constant c →
        g'.kind = .Constant c ∧ g'.next_emission = g.next_emission :=
      fun move => still_constant move (flattened_alone _) (by rw [timer]; simp) (by rw [timer]; simp)
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · refine ⟨?_, fun c mem is => by rcases (call.children c mem).1 with k | k <;> cases k.symm.trans is⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ := call
      obtain ⟨_, _, _, _, out, _, index, find, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact .counter le_rfl
      | some new =>
        obtain ⟨_, rfl⟩ := how
        change Advances _ _ _ _ _ (alloc.vec.Vec.set _ _ _).val _
        rw [alloc.vec.Vec.set_val_eq]
        refine .set at' le_rfl fun c kind => ?_
        have still := moves (.pairTimeout (now.occurs.named index find at') step) c kind
        exact ⟨⟨c, still.1⟩, fun u is => .inl (by unfold Awaits at is ⊢; rwa [still.2] at is)⟩
    · refine planned ?_ (by rw [call.result]; rfl) (by rw [call.result]; rfl)
      cases call.does with
      | stale => exact ⟨.counter le_rfl, by simp⟩
      | due R =>
        have sends := Path.set (R := Moved r.HPCC (flattened input.privateState.rest) a) R.sender (.tcpSend R.prepares)
        rw [← R.stores] at sends
        exact ⟨.path ((Path.expired_loop .tcpExpire _ _ R.expires).trans sends) ((Nat.le_add_right _ _).trans (TcpMade.prepared R.prepares).1.used.ge) moves, issues_quiet⟩
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer', call⟩, _⟩ := call
    exact planned (Renumbered.replies now one joined all within call.remote call.does) (by rw [call.result]; rfl) (by rw [call.result]; rfl)
  | SwitchTxReady | SwitchTxComplete | SwitchRemoteArrival => simp [handler] at branch

end

end DispatchProof.OnSpec
