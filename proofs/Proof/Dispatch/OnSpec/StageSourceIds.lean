import Proof.Dispatch.OnSpec.StageSource

/-! # The packets of the stages and the packets of the constant sources are different

A stage and a constant source store their next packet in the same field of the sender. The packet of a stage is on a timer, and the
packet of a constant source arrives at its own host. The host numbers all of them with one counter, so no packet that arrives is the
one of a stage. `Numbering` says this for each host, and each step of the run keeps it. So the premise `free` of `staged_sends`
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

/-- **A timeout of a TCP sender.** -/
theorem Renumbered.expires (arrives : a.kind ≠ .PacketArrival) (timer : a.kind ≠ .PacingTimer) (does : TcpTimeout.Timeouts input a plan) :
    Renumbered C net input a plan := by
  cases does with
  | stale => exact ⟨.counter le_rfl, by simp⟩
  | due R =>
    have sends := Path.set (R := Moved false (flattened input.privateState.rest) a) R.sender (.tcpSend R.prepares)
    rw [← R.stores] at sends
    exact ⟨.path ((Path.expired_loop .tcpExpire _ _ R.expires).trans sends) ((Nat.le_add_right _ _).trans (TcpMade.prepared R.prepares).1.used.ge)
      fun move => still_constant move (flattened_alone _) arrives timer, issues_quiet⟩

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

/-- A step is at the LP that its event names. -/
theorem owned {n : NodeDescriptor} {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (call : bodies r h h n a mark input seq rows req res) : n.id = a.target.val := by
  cases h with
  | HostTxReady | SwitchTxReady => obtain ⟨_, _, _, _, owner, _⟩ := call; exact owner
  | HostTxComplete | SwitchTxComplete => obtain ⟨_, _, _, _, _, _, owner, _⟩ := call; exact owner
  | HostPacketArrival | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact call.owner
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact call.owner
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, owner, _⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact owner
    · exact call.owner
  | SwitchRemoteArrival => obtain ⟨_, _, _, _, _, call⟩ := call; exact call.owner

/-- **A packet goes to its source only from the source.** -/
theorem homeward {n : NodeDescriptor} {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (role : handler h = (n.kind, EventProof.kind a.kind)) (call : bodies r h h n a mark input seq rows req res) :
    ∀ c ∈ res.children, c.kind = .packetArrival → c.target = a.target.val := by
  have joined : ∀ {from' to' q busy marks j}, Model.Joins r.image n a mark from' to' q busy marks j rows → res.children = rows.map Recorded.wire →
      ∀ c ∈ res.children, c.kind = .packetArrival → c.target = a.target.val := by
    intro _ _ _ _ _ j joins sent c mem is
    rw [sent] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rcases joins.children x inside with ⟨home, _⟩ | leaves
    · exact congrArg UScalar.val home
    · change EventProof.kind x.event.kind = _ at is
      rw [leaves.kind] at is; cases is
  intro c mem is
  cases h with
  | HostTxReady => exact absurd is (source_only call role (.inr (.inl rfl)) c mem)
  | HostTxComplete => exact absurd is (source_only call role (.inr (.inr rfl)) c mem)
  | SwitchTxReady | SwitchTxComplete | SwitchRemoteArrival => exact absurd is (source_only call role (.inl (congrArg Prod.fst role).symm) c mem)
  | HostPacketArrival | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    exact joined call.joins (by rw [call.result, call.wires]; rfl) c mem is
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact joined call.joins (by rw [call.result, call.wires]; rfl) c mem is
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · rcases (call.children c mem).1 with k | k <;> cases k.symm.trans is
    · exact joined call.joins (by rw [call.result, call.wires]; rfl) c mem is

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
      exact Renumbered.expires (by rw [timer]; simp) (by rw [timer]; simp) call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer', call⟩, _⟩ := call
    exact planned (Renumbered.replies now one joined all within call.remote call.does) (by rw [call.result]; rfl) (by rw [call.result]; rfl)
  | SwitchTxReady | SwitchTxComplete | SwitchRemoteArrival => simp [handler] at branch

/-- **What a kind of run has to say of its calls** `B` for its constant sources, as `Walks` for its queue pairs. `source_calls` has it for a run
    without Swift. -/
structure SourceCalls (r : Setting HeapT M A Y) (B : model.TransitionHandler → Body Rows) : Prop where
  /-- The premises are those of `Steadies.step`. -/
  steady : ∀ {h id slot a mark} {input : RoleState Rows .host} {seq rows req} {res : TransitionResult Rows .host} {s₀ : image.HostState},
    ConstantsAll r.net → OneSender r.net → Joined r.net → Controlled r.net → Staffed r.net → OccursAt r.net slot input.privateState.rest →
    r.net.host_states.val[slot]? = some s₀ → Within input.privateState.rest.state.stages.val →
    (a.kind = .PacketArrival → ∀ packet, Brings r.values.content a packet →
      kindOf packet.kind = .data ∧ (Given r.net (factsOf packet) ∨ Edges.Fits r.net (factsOf packet))) →
    (a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.kind = .StageNotify → Edges.Noticed r.net u.2.flow) →
    handler h = (.host, EventProof.kind a.kind) → B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
    Steadies r.net.stop_time_ns s₀ input.privateState.rest.state.generators.val →
    Steadies r.net.stop_time_ns s₀ res.nextState.privateState.rest.state.generators.val
  /-- The premises are those of `Advances.step`. -/
  advances : ∀ {C : Nat → Prop} {h id slot a mark} {input : RoleState Rows .host} {seq rows req} {res : TransitionResult Rows .host},
    OccursAt r.net slot input.privateState.rest → OneSender r.net → Joined r.net → Controlled r.net → Staffed r.net →
    Within input.privateState.rest.state.stages.val → handler h = (.host, EventProof.kind a.kind) → a.kind ≠ .PacketArrival →
    B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
    Advances C a.target.val r.net.nodes.val.length input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
      res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.next_payload_seq ∧
    ∀ c ∈ res.children, c.kind ≠ .packetArrival
  arrives : ∀ {n a mark input seq rows req res}, B .HostPacketArrival .HostPacketArrival n a mark input seq rows req res →
    bodies r .HostPacketArrival .HostPacketArrival n a mark input seq rows req res
  owner : ∀ {h n a mark input seq rows req res}, B h h n a mark input seq rows req res → n.id = a.target.val
  home : ∀ {h n a mark input seq rows req res}, handler h = (n.kind, EventProof.kind a.kind) → B h h n a mark input seq rows req res →
    ∀ c ∈ res.children, c.kind = .packetArrival → c.target = a.target.val

/-- **The calls of a run without Swift.** -/
theorem source_calls (r : Setting HeapT M A Y) : SourceCalls r (bodies r) where
  steady := Steadies.step
  advances := Advances.step
  arrives := id
  owner := owned
  home := homeward

end

/-! ## The whole run -/

/-- The place `i` of the host has a stage, and its sender has a constant rate. -/
def Tokened (s₀ : image.HostState) (i : Nat) : Prop :=
  ¬Sourced s₀.stages.val i ∧ ∃ (g₀ : image.FlowGeneratorState) (c : image.ConstantGenerator), s₀.generators.val[i]? = some g₀ ∧ g₀.kind = .Constant c

/-- The LP `node` does not give `p` to a packet from the number `next` on. -/
def Spent (node nodes next p : Nat) : Prop := ∀ q, next ≤ q → p ≠ node + nodes * q

theorem Numbers.spent {node nodes low high p : Nat} (some' : 0 < nodes) (is : Numbers node nodes low high p) : Spent node nodes high p := by
  rintro q above same
  obtain ⟨u, _, below, eq⟩ := is
  have := Nat.eq_of_mul_eq_mul_left some' (Nat.add_left_cancel (eq.symm.trans same))
  omega

/-- **What each state of the run keeps of the packets of one host.** The counter of the host is past each packet that arrives at its
    source and past each packet of a stage, and none of them is both. -/
structure Numbering (net : image.SimulationImage) (id : Nat) (s₀ : image.HostState) (k : HostArm.Kept) (pending : List DaysExecutor.Event) : Prop where
  comes : ∀ b ∈ pending, b.kind = .packetArrival → b.target = id → Numbers id net.nodes.val.length 0 k.state.next_payload_seq.val b.payload
  stages : ∀ (i : Nat) g p, Tokened s₀ i → k.state.generators.val[i]? = some g → Awaits g p →
    Spent id net.nodes.val.length k.state.next_payload_seq.val p ∧ ∀ b ∈ pending, b.kind = .packetArrival → b.target = id → b.payload ≠ p

/-- **What the run needs of the image**: `Numbering` for its hosts and its events. The validator checks it. A stage that has started has
    a timer for its packet (`validate_compute_stage`, `validate_notify_timer`), and `positions` refuses a packet that has both a timer and an
    arrival at its source. `validate_payload_sequences` checks that no host gives the number of a packet of the image once more. -/
def PacketsApart (im : image.SimulationImage) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s₀, im.host_states.val[d.state_slot.val]? = some s₀ →
    (∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → e.target = d.id →
      Numbers d.id.val im.nodes.val.length 0 s₀.next_payload_seq.val e.payload.val) ∧
    ∀ (i : Nat) g p, Tokened s₀ i → s₀.generators.val[i]? = some g → Awaits g p →
      Spent d.id.val im.nodes.val.length s₀.next_payload_seq.val p ∧
        ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → e.target = d.id → e.payload.val ≠ p

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {s₀ : image.HostState}
  {pending pending' : List DaysExecutor.Event}

theorem OccursAt.constancy {net : image.SimulationImage} {k : HostArm.Kept} (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) :
    Constancy (Tokened s₀) k.state.generators.val := by
  rintro i g ⟨_, g₀, c₀, at₀, kind⟩ at'
  have eq := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', at₀, Option.map_some, Option.some.injEq] at eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases is : g.kind <;> rw [is] at eq <;> try cases eq
  exact ⟨_, rfl⟩

/-- **The packet that arrives at its source is not the one of a stage.** -/
theorem Numbering.free {k : HostArm.Kept} (old : Numbering r.net id s₀ k pending) (live : wire a mark ∈ pending) (kind : a.kind = .PacketArrival)
    (owner : id = a.target.val) {position : Nat} {g : image.FlowGeneratorState} (at' : k.state.generators.val[position]? = some g)
    (status : g.next_emission.status = .Scheduled) (token : g.next_emission.payload = a.payload) : ¬Tokened s₀ position := fun staged =>
  (old.stages position g a.payload.val staged at' ⟨status, congrArg UScalar.val token⟩).2 _ live (congrArg EventProof.kind kind) owner.symm rfl

/-- **Each step of a host keeps it.** -/
theorem Numbering.step {B : model.TransitionHandler → Body Rows} (calls : SourceCalls r B) (some' : 0 < r.net.nodes.val.length) (now : OccursAt r.net slot input.privateState.rest)
    (first : r.net.host_states.val[slot]? = some s₀) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net) (staffed : Staffed r.net)
    (within : Within input.privateState.rest.state.stages.val) (branch : handler h = (.host, EventProof.kind a.kind)) (owner : id = a.target.val)
    (call : B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) (live : wire a mark ∈ pending)
    (sent : ∀ b ∈ pending', b ∈ res.children ∨ b ∈ pending)
    (old : Numbering r.net id s₀ input.privateState.rest pending) : Numbering r.net id s₀ res.nextState.privateState.rest pending' := by
  have constancy := now.constancy first
  by_cases arrives : a.kind = .PacketArrival
  · cases h <;> simp only [handler, arrives, EventProof.kind] at branch <;> cases branch
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := calls.arrives call
    have result := call.result
    obtain ⟨t, d, b, came, source, rfl⟩ := call.does
    obtain ⟨A, grows, new⟩ := Sources.numbered (C := Tokened s₀) now.occurs.image source fun position g _ at' _ status token =>
      old.free live arrives owner at' status token
    have fresh : ∀ c ∈ res.children, c.kind = .packetArrival → Numbers id r.net.nodes.val.length input.privateState.rest.state.next_payload_seq.val
        b.state.next_payload_seq.val c.payload := by
      intro c mem is
      rw [result] at mem
      obtain ⟨o, inside, kind, token, _⟩ := emitted (show c ∈ emits a seq.val b.ops from mem)
      rw [token, owner]
      exact (new o inside (kind_arrival (kind.symm.trans is))).2
    rw [result]
    change Numbering r.net id s₀ { input.privateState.rest with state := b.state, segments := b.segments, records := _ } pending'
    refine ⟨fun c mem is home => ?_, fun i g p staged at' waits => ?_⟩
    · rcases sent c mem with child | was
      · exact (fresh c child is).widen (Nat.zero_le _) le_rfl
      · exact (old.comes c was is home).widen le_rfl grows
    · rcases A.old constancy i g p staged at' waits with ⟨g1, at1, waits1⟩ | ⟨q, low, high, _⟩
      · obtain ⟨number, other⟩ := old.stages i g1 p staged at1 waits1
        refine ⟨fun q above => number q (Nat.le_trans grows above), fun c mem is home same => ?_⟩
        rcases sent c mem with child | was
        · obtain ⟨v, above, _, is2⟩ := fresh c child is
          exact number v above (same.symm.trans is2)
        · exact other c was is home same
      · omega
  · obtain ⟨A, quiet⟩ := calls.advances (C := Tokened s₀) now one joined all staffed within branch arrives call
    rw [← owner] at A
    have was : ∀ c ∈ pending', c.kind = .packetArrival → c ∈ pending := fun c mem is => (sent c mem).resolve_left fun child => quiet c child is
    refine ⟨fun c mem is home => (old.comes c (was c mem is) is home).widen le_rfl A.grows, fun i g p staged at' waits => ?_⟩
    rcases A.old constancy i g p staged at' waits with ⟨g1, at1, waits1⟩ | ⟨u, low, high, is1⟩
    · obtain ⟨number, other⟩ := old.stages i g1 p staged at1 waits1
      exact ⟨fun q above => number q (Nat.le_trans A.grows above), fun c mem is => other c (was c mem is) is⟩
    · refine ⟨Numbers.spent some' ⟨u, low, high, is1⟩, fun c mem is home same => ?_⟩
      obtain ⟨v, _, below, is2⟩ := old.comes c (was c mem is) is home
      have : r.net.nodes.val.length * u = r.net.nodes.val.length * v := Nat.add_left_cancel (is1.symm.trans (same.symm.trans is2))
      have := Nat.eq_of_mul_eq_mul_left some' this
      omega

/-- **In each state of a run, each constant source without a stage is where its specification says.** The image may have
    stages. `sided` is the state of the queue pairs (`shipped_sided` or `swift_sided`). -/
theorem emitters_run {HeapT M A Y : Type} {r : Setting HeapT M A Y} {B : model.TransitionHandler → Body Rows} (calls : SourceCalls r B)
    {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (p : Start.Passed im via) (bound : Start.Bound im) (stages : Startable im) (own : r.net = im)
    (check : ConstantsAll im) (silent : Silent im) (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (sided : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest)
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, EmittersAll im f.node f.input := by
  subst own
  refine (run.loop.always (EmittersAll r.net) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => trivial
    | host =>
      intro s₀ first
      obtain ⟨h, host, state, _⟩ := host_at run.began mem
      have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
        (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
      have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by
        rw [state, copy.1]; rfl
      rw [same]
      intro i g₀ g at₀ at' free
      cases at₀.symm.trans at'
      exact check.start (List.mem_of_getElem? first) at₀ free
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, _⟩ := run.loop.called f mem
    obtain ⟨x', s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent branch called eq pending
    subst parent
    cases role with
    | switch => trivial
    | host =>
      intro s₀ first
      obtain ⟨_, _, side⟩ := sided mem
      exact calls.steady check p.single stages.joined bound.controlled stages.staffed (eq ▸ occurs sync member) first side.within
        (fun kind packet brings => ⟨brought_data listed sync pending kind brings, told fits sync pending (.inr (congrArg EventProof.kind kind)) packet brings⟩)
        (fun kind carries u known is => noticed_timer fits silent sync pending kind carries known is) branch called (old s₀ first)

/-- **In each state of a run no packet that arrives at its source is the one of a stage.** `init` says that the run starts with
    the events of the image, as in `first_run`. -/
theorem numbering_run {HeapT M A Y : Type} {r : Setting HeapT M A Y} {B : model.TransitionHandler → Body Rows} (calls : SourceCalls r B)
    {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (p : Start.Passed im via) (bound : Start.Bound im) (stages : Startable im) (own : r.net = im)
    (counted : PacketsApart im) (nodes : r.image.nodes = im.nodes.val.map descriptor)
    (events : r.image.initialEvents = im.initial_events.val.map (project (Start.bitOf im))) (ids : (r.image.nodes.map (·.id)).Nodup)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (sided : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest)
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (init : InitialMachine r.image before) :
    ∀ f ∈ frames, ∃ s : MachineState Rows, f.parent ∈ s.pending ∧ f.input = s.localState f.node ∧
      ∀ {id slot : Nat}, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes →
        ∀ s₀, im.host_states.val[slot]? = some s₀ → Numbering im id s₀ (s.localState ⟨id, .host, slot⟩).privateState.rest s.pending := by
  subst own
  have key := run.loop.whole run.protocol.laws run.start (fun s => ∀ {id slot : Nat},
    (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes →
      ∀ s₀, r.net.host_states.val[slot]? = some s₀ → Numbering r.net id s₀ (s.localState ⟨id, .host, slot⟩).privateState.rest s.pending) ?_ ?_
  · intro f mem
    obtain ⟨s, J, _, live, input⟩ := key f mem
    exact ⟨s, live, input, J⟩
  · intro id slot mem s₀ first
    obtain ⟨h, host, state, _⟩ := host_at run.began mem
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
      (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    have gens : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by rw [state, copy.1]; rfl
    have next : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.next_payload_seq = s₀.next_payload_seq := by rw [state, copy.1]; rfl
    obtain ⟨n, inN, is⟩ := List.mem_map.mp (nodes ▸ mem)
    unfold descriptor at is
    simp only [NodeDescriptor.mk.injEq] at is
    obtain ⟨rfl, role, rfl⟩ := is
    obtain ⟨comes, held⟩ := counted n inN (by cases k : n.kind with | Host => rfl | Switch => rw [k] at role; cases role) s₀ first
    have born : ∀ b ∈ before.pending, b.kind = .packetArrival → b.target = n.id.val →
        ∃ e ∈ r.net.initial_events.val, e.kind = .PacketArrival ∧ e.target = n.id ∧ b.payload = e.payload.val := by
      intro b mem kind home
      rw [init.1, canonicalizeEvents] at mem
      have mem : b ∈ r.image.initialEvents := by simpa using (mem_insertEvents_iff ..).mp mem
      rw [events] at mem
      obtain ⟨e, inE, rfl⟩ := List.mem_map.mp mem
      exact ⟨e, inE, kind_arrival kind, UScalar.eq_of_val_eq home, rfl⟩
    refine ⟨fun b mem kind home => ?_, fun i g u staged at' waits => ?_⟩
    · obtain ⟨e, inE, kind, home, is⟩ := born b mem kind home
      rw [is, next]; exact comes e inE kind home
    · rw [gens] at at'
      obtain ⟨number, other⟩ := held i g u staged at' waits
      refine ⟨by rw [next]; exact number, fun b mem kind home same => ?_⟩
      obtain ⟨e, inE, kind, home, is⟩ := born b mem kind home
      exact other e inE kind home (is.symm.trans same)
  · intro f mem s s' old _ member live input here away sent id slot inside s₀ first
    obtain ⟨_, h, a, mark, seq, rows, req, parent, branch, called, _⟩ := run.loop.called f mem
    obtain ⟨x', s1, sync, _, eq⟩ := run.shown f mem
    have some' : 0 < r.net.nodes.val.length := by
      obtain ⟨n, inN, _⟩ := List.mem_map.mp (nodes ▸ member)
      exact List.length_pos_of_mem inN
    have owner : f.node.id = a.target.val := calls.owner called
    obtain ⟨⟨id', role, slot'⟩, e, st, res⟩ := f
    simp only at member parent branch called eq live input here away sent owner
    subst parent
    by_cases same : (⟨id, .host, slot⟩ : NodeDescriptor) = ⟨id', role, slot'⟩
    · cases same
      obtain ⟨s₁, _, side⟩ := sided mem
      rw [here]
      exact Numbering.step calls some' (eq ▸ occurs sync member) first p.single stages.joined bound.controlled stages.staffed side.within branch owner
        called live sent (input ▸ old inside s₀ first)
    · rw [away _ same]
      have kept := old inside s₀ first
      have was : ∀ b ∈ s'.pending, b.kind = .packetArrival → b.target = id → b ∈ s.pending := by
        intro b mem' kind home
        refine (sent b mem').resolve_left fun child => same ?_
        have := calls.home (branch : handler h = (role, EventProof.kind a.kind)) called b child kind
        exact List.inj_on_of_nodup_map ids inside member (home.symm.trans (this.trans owner.symm))
      exact ⟨fun b mem' kind home => kept.comes b (was b mem' kind home) kind home, fun i g u staged at' waits =>
        ⟨(kept.stages i g u staged at' waits).1, fun b mem' kind home => (kept.stages i g u staged at' waits).2 b (was b mem' kind home) kind home⟩⟩

/-! ## The row in a run -/

/-- **What the row of constant sources needs of a host before a step.** Each constant source without a stage is where its specification
    says, and if the event `e` is a packet that arrives at its source, the packet is the one of no stage. -/
def Sourcing (net : image.SimulationImage) (n : NodeDescriptor) (st : RoleState Rows n.kind) (e : DaysExecutor.Event) : Prop :=
  EmittersAll net n st ∧ match n, st with
    | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ → e.kind = .packetArrival →
        ∀ (i : Nat) g p, Tokened s₀ i → st.privateState.rest.state.generators.val[i]? = some g → Awaits g p → e.payload ≠ p
    | ⟨_, .switch, _⟩, _ => True

/-- **Each step of a run has it**, with or without stages. -/
theorem sourcing_run {HeapT M A Y : Type} {r : Setting HeapT M A Y} {B : model.TransitionHandler → Body Rows} (calls : SourceCalls r B)
    {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (p : Start.Passed im via) (bound : Start.Bound im) (stages : Startable im) (own : r.net = im)
    (check : ConstantsAll im) (silent : Silent im) (apart : PacketsApart im) (nodes : r.image.nodes = im.nodes.val.map descriptor)
    (events : r.image.initialEvents = im.initial_events.val.map (project (Start.bitOf im))) (ids : (r.image.nodes.map (·.id)).Nodup)
    (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (sided : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest)
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (init : InitialMachine r.image before) : ∀ f ∈ frames, Sourcing im f.node f.input f.parent := by
  intro f mem
  have steady := emitters_run calls p bound stages own check silent listed fits sided start run f mem
  obtain ⟨s, live, input, kept⟩ := numbering_run calls p bound stages own apart nodes events ids sided start run init f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨⟨id, role, slot⟩, e, st, res⟩ := f
  refine ⟨steady, ?_⟩
  cases role with
  | switch => trivial
  | host =>
    intro s₀ first kind i g u staged at' waits
    have home : e.target = id := by
      simp only at parent
      rw [parent]; exact (calls.owner called).symm
    simp only at input at'
    rw [input] at at'
    exact ((kept member s₀ first).stages i g u staged at' waits).2 e live kind home

/-- **Each step of a shipped run without Swift has it.** -/
theorem shipped_sourcing {HPCC SPRAY : Bool} {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
    {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} (p : Approved HPCC SPRAY im) (recovery : Recovery im)
    (stages : Startable im) (check : ConstantsAll im) (silent : Silent im) (apart : PacketsApart im) {mode : scalar.ObservationMode}
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)} (init : InitialMachine (Start.first HPCC SPRAY c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Sourcing im f.node f.input f.parent :=
  have machine := Start.Passed.machine (l := Start.first HPCC SPRAY c d sides im x log) (p.toScreened.passed start o) start (p.toScreened.decoding start o)
  sourcing_run (source_calls _) p.toPassed p.bound stages rfl check silent apart rfl rfl machine.ids Start.Launch.listed rfl
    (shipped_sided p recovery stages start o run) start run init

/-- **Each packet of a constant source is a step of the specification, for each image.** The other premises are those of
    `staged_sends`. -/
theorem begun_sends {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {seq : Nat}
    {plan : Plan HostArm.Kept} {time : Option Nat} {d : image.PacketDescriptor} {b : Born} {position : Usize} (check : ConstantsAll net) (one : OneSender net)
    (now : OccursAt net slot input.privateState.rest) (begun : Sourcing net ⟨id, .host, slot⟩ input (wire a mark)) (kind : a.kind = .PacketArrival)
    (came : brings a = some (time, d)) (sized : kindOf d.kind = .data ∧ (Given net (factsOf d) ∨ Edges.Fits net (factsOf d)))
    (does : Sources input a { d with ecn_marked := marks a } b) (found : input.privateState.rest.finds d.flow (some position))
    (plain : ∀ header, d.kind ≠ .TcpData header)
    (is : plan = inject input a { d with ecn_marked := marks a } (carried a.payload.val a.target.val) b)
    (follows : Follows input a mark seq plan res) : ConstantSends net brings marks carried a mark seq input res := by
  obtain ⟨s₀, first⟩ : ∃ s₀, net.host_states.val[slot]? = some s₀ := by
    obtain ⟨_, _, still, host, _⟩ := now
    obtain ⟨h0, first, _⟩ := still.host_at host
    exact ⟨h0, first⟩
  refine staged_sends check one now first ?_ begun.1 came sized does found plain is follows
  by_contra staged
  cases does with
  | preloaded alone =>
    obtain ⟨i, at', ran⟩ := alone
    obtain ⟨i', at2, ran'⟩ := found
    obtain rfl := Option.some.inj (at'.symm.trans at2)
    cases (Prod.mk.inj (Completion.same (ran.symm.trans ran'))).1
  | tcp _ kind => exact plain _ kind
  | @constant place g g' nodes next count generators out finds _ at' size step counted stored =>
    obtain rfl : place = position := by
      obtain ⟨i, at₁, ran⟩ := finds
      obtain ⟨i', at₂, ran'⟩ := found
      obtain rfl := Option.some.inj (at₁.symm.trans at₂)
      exact Option.some.inj (Prod.mk.inj (Completion.same (ran.symm.trans ran'))).1
    obtain ⟨c, is, status, _, token⟩ := constant_due step
    obtain ⟨g₀, at₀, _⟩ := now.before first at'
    have eq := congrArg (·[place.val]?) (now.fixed first)
    simp only [List.getElem?_map, at', at₀, Option.map_some, Option.some.injEq] at eq
    have eq := congrArg Prod.snd eq
    simp only [fixedOf, is] at eq
    refine begun.2 s₀ first (congrArg EventProof.kind kind) place.val g a.payload.val ⟨staged, g₀, ?_⟩ at' ⟨status, congrArg UScalar.val token⟩ rfl
    cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
    exact ⟨_, at₀, rfl⟩

end

/-! ## The condition on an image, as a computation -/

/-- `p` is a number that the LP `node` has given. -/
def given (im : image.SimulationImage) (node : Nat) (s : image.HostState) (p : Nat) : Bool :=
  p % im.nodes.val.length == node && decide (p / im.nodes.val.length < s.next_payload_seq.val)

/-- The packets that arrive at their source `node` at the start. -/
def arrivals (im : image.SimulationImage) (node : Nat) : List Nat :=
  im.initial_events.val.filterMap fun e => match e.kind with
    | .PacketArrival => if e.target.val = node then some e.payload.val else none
    | _ => none

/-- `PacketsApart`, for an image with known lists. -/
def packetsApart (im : image.SimulationImage) : Bool :=
  im.nodes.val.all fun d => decide (d.id.val < im.nodes.val.length) && match d.kind, im.host_states.val[d.state_slot.val]? with
    | .Host, some s => (arrivals im d.id.val).all (given im d.id.val s) &&
      (s.generators.val.zip s.stages.val).all fun x => match x.1.kind, x.2, x.1.next_emission.status with
        | .Constant _, some _, .Scheduled => (x.1.next_emission.payload.val % im.nodes.val.length != d.id.val ||
              given im d.id.val s x.1.next_emission.payload.val) &&
            (arrivals im d.id.val).all (· != x.1.next_emission.payload.val)
        | _, _, _ => true
    | _, _ => true

theorem given_iff {im : image.SimulationImage} {node p : Nat} {s : image.HostState} (has : given im node s p = true) :
    Numbers node im.nodes.val.length 0 s.next_payload_seq.val p := by
  simp only [given, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at has
  exact ⟨_, Nat.zero_le _, has.2, by have := Nat.mod_add_div p im.nodes.val.length; omega⟩

theorem PacketsApart.of {im : image.SimulationImage} (check : packetsApart im = true) : PacketsApart im := by
  intro d inD role s₀ first
  have ids : ∀ d ∈ im.nodes.val, d.id.val < im.nodes.val.length := fun d inD =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check d inD)).1
  have here := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check d inD)).2
  simp only [role, first, Bool.and_eq_true] at here
  have born : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → e.target = d.id → e.payload.val ∈ arrivals im d.id.val :=
    fun e inE kind home => List.mem_filterMap.mpr ⟨e, inE, by simp [kind, home]⟩
  refine ⟨fun e inE kind home => given_iff (List.all_eq_true.mp here.1 _ (born e inE kind home)), fun i g p staged at' waits => ?_⟩
  obtain ⟨some', g₀, c, at₀, kind⟩ := staged
  cases at₀.symm.trans at'
  simp only [Sourced, not_forall, not_not] at some'
  obtain ⟨w, stage⟩ := some'
  have own := List.all_eq_true.mp here.2 (g, some w) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨at', stage⟩))
  obtain ⟨status, rfl⟩ := waits
  simp only [kind, status, Bool.and_eq_true] at own
  refine ⟨fun q above same => ?_, fun e inE is home same => by simpa [same] using List.all_eq_true.mp own.2 _ (born e inE is home)⟩
  have small : d.id.val < im.nodes.val.length := ids d inD
  have mod : (d.id.val + im.nodes.val.length * q) % im.nodes.val.length = d.id.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  rw [same] at own
  rcases Bool.or_eq_true_iff.mp own.1 with other | has
  · simp [mod] at other
  · obtain ⟨u, _, below, eq⟩ := given_iff has
    have := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le _) small) (Nat.add_left_cancel eq)
    omega

end DispatchProof.OnSpec
