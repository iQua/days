import Proof.Dispatch.OnSpec.NsccTcp

/-! # Preloaded packets, source bursts and stage timers -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}
theorem Sender.notPair {stop i} {g' : image.FlowGeneratorState} (old : Sender p stop m h sel gens stages)
    (at' : gens[i]? = some g) (other : ¬QueuePair g) : Sender p stop m h sel (gens.set i g') stages := by
  refine old.retain ?_ rfl rfl Iff.rfl
  intro our r there kind
  have diff : i ≠ p.place := by
    rintro rfl; cases at'.symm.trans there; exact other (.inl ⟨r, kind⟩)
  rw [List.getElem?_set_ne diff, there]

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

/-- An arrival from the source queue can only arrive at the unique
    source LP. The run supplies the packet, the image supplies the route. -/
theorem home {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (arrival' : a.kind = .PacketArrival) {time d} (brought : run.brings a = some (time, d)) (named : d.flow = p.flow) :
    (⟨id, .host, slot⟩ : NodeDescriptor) = p.source := by
  obtain ⟨x, sync⟩ := c.step.source
  have live : wire a mark ∈ m.pending := c.step.live
  have during : run.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  have arrival : (wire a mark).kind = .packetArrival := by change kind a.kind = _; rw [arrival']; rfl
  obtain ⟨_, e, there, stored, is⟩ := content_stored during live (.inr arrival)
  unfold Setting.brings at brought
  rw [there] at brought
  have flow : d.flow = e.descriptor.flow := by cases brought; rw [is]
  obtain ⟨data, head⟩ := (during.begins _ live).source arrival
  obtain ⟨s₀, g₀, first, at₀, own, _⟩ := c.position.slot
  obtain ⟨fd, inside, eq, src⟩ := mapped.placed _ c.position.member c.position.host s₀ first g₀ (List.mem_of_getElem? at₀)
  have known := known_of during stored
  have kind : ((factsOf e.descriptor).original run.net).kind = .data := by
    have is := congrArg PacketIdentity.kind (c.listed.packet known)
    exact is.symm.trans data
  have path := mapped.head c.listed known kind inside
    ((eq.trans (own.trans (named.symm.trans flow))).trans (Facts.original_flow run.net (factsOf e.descriptor)).symm)
  have target : p.source.id = id := src.symm.trans ((Option.some.inj (head.symm.trans path)).symm.trans c.step.owner)
  exact List.inj_on_of_nodup_map machine.ids c.step.member c.position.member target.symm

/-- The source arm cannot manufacture a network copy of this pair.
    Preloaded packets are ruled out by the index. Both kinds of TCP
    senders are disjoint from the selected pair. -/
theorem injects {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (covers : AllFound input.privateState.rest) (arrival : a.kind = .PacketArrival)
    (does : Injects run.brings run.values.marks run.values.carried .host input a plan)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨time, d, b, came, does, rfl⟩ := does
  have quiet : ∀ {position : Usize} {g}, input.privateState.rest.finds d.flow (some position) →
      input.privateState.rest.state.generators.val[position.val]? = some g → ¬QueuePair g → d.flow ≠ p.flow := by
    intro position g found at' plain own
    have eq := c.now.occurs.named found.choose_spec.1 found.choose_spec.2 at'
    exact plain (c.loc.unique at' (eq.trans own)).2.2
  cases does with
  | preloaded alone =>
    refine c.unchanged rfl rfl rfl (c.waiting.line ?_)
    intro pkt mem
    obtain rfl : pkt = _ := by simpa using mem
    intro flow
    obtain ⟨g, at', own⟩ := c.loc.has (c.home machine mapped arrival came flow)
    obtain ⟨x, has, run⟩ := alone
    refine False.elim (covers _ (by unfold finder; rw [has]; rfl) p.place g at' ?_)
    rw [own, ← show d.flow = _ from flow]
    change stage_index.HostStageIndex.first_generator x.index d.flow = _ at run
    unfold stage_index.HostStageIndex.first_generator at run
    obtain ⟨_, look, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run; exact look
  | @constant position g g' nodes _ _ generators _ found _ at' _ step _ stored =>
    have plain := constant_plain step
    refine ⟨_, .still, fun home => ?_, c.old.receiver, c.waiting.line ?_⟩
    · change Sender _ _ _ _ _ generators.val _
      rw [stored]
      exact ((c.old.sender home).notPair at' plain).moves c.step
    · intro pkt mem
      obtain rfl : pkt = _ := by simpa using mem
      exact fun flow => absurd flow (quiet found at' plain)
  | tcp found _ _ at' first _ _ prepares _ stored =>
    refine c.others loc ?_ rfl rfl (c.waiting.line ?_)
    · have two := (Path.set (R := Sourced) at' (.tcp (first_tcp first).choose_spec)).trans
        (Path.set (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (.tcp (tcp_prepared prepares).choose_spec))
      rw [List.set_set] at two
      exact stored ▸ two
    · intro pkt mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun flow => absurd flow (quiet found at' (initial_source first))
      obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
      exact .tcp ((TcpMade.prepared prepares).1.each i _ here).2.2.1.choose_spec
  | @sack _ position g g1 _ _ charged _ _ _ found _ _ at' first _ charges steps =>
    have here : charged.val[position.val]? = some g1 := by rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
    obtain ⟨one', _⟩ := TcpCounts.initial (c.now.occurs.counted _ (List.mem_of_getElem? at')) first
    obtain ⟨_, _, _, _, _, _, B⟩ := TcpTimeout.first_window (fun k s at2 kind => by
      obtain rfl := Option.some.inj (at2.symm.trans here)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    obtain rfl := Option.some.inj (B.sender.symm.trans here)
    obtain ⟨_, _, _, _, _, _, gens, rfl⟩ := B.frame
    refine c.others loc ?_ rfl rfl (c.waiting.line ?_)
    · have two := (Path.set (R := Sourced) at' (.tcp (first_tcp first).choose_spec)).trans
        (Path.set (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (.tcp B.kind'))
      rw [← show charged.val = _ from charges, ← gens] at two
      exact two
    · intro pkt mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun flow => absurd flow (quiet found at' (initial_source first))
      exact .tcp (B.each mem).2.1.choose_spec

end AtCall

/-- A compute or message timer updates a constant sender. Its newly
    satisfied stages may include the selected pair. -/
theorem AtCall.paces (c : AtCall run p m u h id slot a mark input res) (tick : a.kind = .PacingTimer)
    (does : Paces run.image run.values.timed .host input a plan)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  have ticks : ∀ {message flow b mark}, (message = true → Gated input.privateState.rest flow) →
      StageTicks message flow input.privateState.rest (portIn input) a b mark →
      Located p ⟨id, .host, slot⟩ (tickPlan input a none b mark).rest.state.generators.val →
      MovedTo run p u h id slot a (tickPlan input a none b mark).rest (tickPlan input a none b mark).waiting := by
    intro message flow b mark gate does loc
    obtain ⟨i, j, g, g', op, board, ms, has, at', own, ⟨_, kind⟩, _, E, feeds, rfl, rfl⟩ :=
      timer_feeds c.now c.position.one c.joined c.staffed c.stands gate does
    have other : ¬QueuePair g := by
      rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> cases kind.symm.trans is
    let start := { tables input with senders := input.privateState.rest.state.generators.val.set j.val g' }
    have before : Progress p run.net.stop_time_ns.val a.key.time_ns.val u ⟨id, .host, slot⟩ h
        start.pairs start.senders start.stages start.port.queue.2 :=
      ⟨_, .still, fun here => ((c.old.sender here).notPair at' other).moves c.step, c.old.receiver, c.waiting⟩
    obtain ⟨_, change, sender, peer, _⟩ := Progress.fed (t := start) (t' := tablesOf board) before c.step.later loc feeds
    have prev := Located.fed (t := start) (t' := tablesOf board) loc feeds
    refine ⟨_, change, sender, peer, (c.old.queue.later c.step change.rule.extendsHistory).line ?_⟩
    exact fun d mem flow => absurd flow (feeds.bursts prev.tcps d mem)
  obtain ⟨_, _, _, does, rfl⟩ := does
  cases does with
  | compute _ _ _ does => exact ticks (by simp) does loc
  | message carries known notice does =>
    exact ticks (fun _ => c.now.gated c.position.one (c.heeds.noticed tick carries _ known notice)) does loc

end DispatchProof.OnSpec.Nscc
