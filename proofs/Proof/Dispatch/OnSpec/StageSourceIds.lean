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

end

end DispatchProof.OnSpec
