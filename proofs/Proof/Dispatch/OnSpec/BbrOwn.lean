import Proof.Dispatch.OnSpec.BbrRemote

/-! # The events of a flow with BBR at its own host

An acknowledgment, a resend timer that is due, and a departure event. The same event of another sender leaves the flow alone. -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Sizes

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g g' : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {req : Option scalar.SupersededTimer}

/-- A step of a sender with SACK writes one scoreboard. -/
theorem written_aside {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {action : scalar.sack.Input} {r : Sack.StepRows} {tm}
    {step : scalar.sack.Step} {o : Sack.Output} {kept} {flow : event.FlowId} (pre : Sack.StepInputs src h pos action r tm)
    (W : Sack.Written src h pos action r tm step h' o kept) (off : src.flow ≠ flow) :
    Aside flow (scores h.tcp_receivers) (scores h'.tcp_receivers) := by
  rw [W.frame, pre.mode]
  refine ⟨?_, rfl⟩
  change ((r.before ++ (r.gen.flow, o.board) :: r.after).find? _).map _ = (r.table.senders.entries.find? _).map _
  rw [pre.entries, pre.flow]
  exact congrArg _ (find_middle off)

theorem scores_withReply (h : image.HostState) (id : event.PayloadId) (r : Option image.SackReply) :
    scores (withReply h id r).tcp_receivers = scores h.tcp_receivers := by
  unfold withReply; cases h.tcp_receivers <;> rfl

theorem receiverSide_withReply (h : image.HostState) (id : event.PayloadId) (r : Option image.SackReply) :
    receiverSide (withReply h id r).tcp_receivers = receiverSide h.tcp_receivers := by
  unfold withReply; cases h.tcp_receivers <;> rfl

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

/-- **A step of the flow itself.** The host does it on the state `host`, and `k` is what it keeps. -/
theorem owned {κ : Cause} {src : BbrProof.Host.Source} {host host' : image.HostState} {pos : Usize} {r : BbrProof.Host.Rows} {step : scalar.host.bbr.Step}
    {k : HostArm.Kept} {w : List Seen} {l : List Nat} {asks : List scalar.ChildEmission} (gens : host.generators = input.privateState.rest.state.generators)
    (boards : scores host.tcp_receivers = scores input.privateState.rest.state.tcp_receivers) (place : BbrProof.Host.At src host pos r)
    (own : src.flow = p.flow) (senders : k.state.generators = host'.generators) (tables : scores k.state.tcp_receivers = scores host'.tcp_receivers)
    (stages : k.state.stages = input.privateState.rest.state.stages)
    (receiver : receiverSide k.state.tcp_receivers = receiverSide input.privateState.rest.state.tcp_receivers)
    (options : k.options = input.privateState.rest.options)
    (waits : w = (HostArm.line a.key.time_ns (l, input.privateState.waiting) step.plan.packets.val).2)
    (means : Means run p a input.privateState.rest.state κ)
    (turn : Reads p m b (OnSpec.Dormant input.privateState.rest.state.stages.val p.place) r → a.target.val = p.source.id →
      (∀ o' : BbrProof.Host.Rows, host'.generators.val[pos.val]? = some o'.gen → host'.generators.val[p.place]? = some o'.gen) →
      Turned p a.key.time_ns.val κ u b host'.generators.val host' input.privateState.rest.state.stages.val step.plan.packets.val) :
    MovedTo run p u b id slot a input k w asks := by
  have at' := place.position
  rw [gens] at at'
  obtain ⟨home, there, _⟩ := c.loc.unique at' (place.flow.trans own)
  have reads := (c.old.sender home).reads place own (there ▸ at') boards
  have done := (turn reads (c.step.owner.trans (congrArg NodeDescriptor.id home)) (fun o' is => there ▸ is)).progress (asks := asks) (b := b) (node := ⟨id, .host, slot⟩)
    (l := (l, input.privateState.waiting)) (w₀ := input.privateState.waiting) rfl home (fun _ => c.old.queue) (fun _ => .rest)
  refine ⟨⟨κ, fun _ => means, ?_⟩, c.old.receiver.congr receiver, fun home => mode_same receiver (c.mode home)⟩
  rw [senders, tables, stages, options, waits]
  exact done

/-- The same step of another flow. -/
theorem others {src : BbrProof.Host.Source} {host host' : image.HostState} {pos : Usize} {r o : BbrProof.Host.Rows} {step : scalar.host.bbr.Step}
    {old live arrivals completed out} {k : HostArm.Kept} {w : List Seen} {l : List Nat} {timer : Option image.TcpTimerState} {ready : Option event.PayloadId}
    (other : Else run p id slot a input)
    (gens : host.generators = input.privateState.rest.state.generators)
    (boards : scores host.tcp_receivers = scores input.privateState.rest.state.tcp_receivers)
    (W : BbrCall.Went src host pos r old live arrivals completed step host' o out)
    (off : src.flow ≠ p.flow) (senders : k.state.generators = host'.generators) (tables : scores k.state.tcp_receivers = scores host'.tcp_receivers)
    (stages : k.state.stages = input.privateState.rest.state.stages)
    (receiver : receiverSide k.state.tcp_receivers = receiverSide input.privateState.rest.state.tcp_receivers)
    (options : k.options = input.privateState.rest.options)
    (waits : w = (HostArm.line a.key.time_ns (l, input.privateState.waiting) step.plan.packets.val).2) :
    MovedTo run p u b id slot a input k w (TcpSend.issues a timer ready ++ step.departure.toList) := by
  have at' := W.rows.position
  rw [gens] at at'
  refine c.beside other (fun home => ?_) (fun _ => ?_) stages receiver (fun _ _ _ => by rw [options]) waits (fun d mem => .foreign (by rw [(W.each mem).1]; exact off))
    fun _ => c.departures boards W off
  · rw [senders, W.left.frame]
    change Stays p _ (alloc.vec.Vec.set _ _ _).val
    rw [alloc.vec.Vec.set_val_eq, gens]
    exact .set (c.elsewhere at' (W.rows.flow ▸ off) home)
  · have := bbr_aside W off
    rwa [boards, ← tables] at this

variable (loc : Rests p ⟨id, .host, slot⟩ plan.rest) (ops : ∀ op ∈ plan.ops, Arises u op)
include loc ops

/-- **An acknowledgment arrives at a sender with SACK.** -/
theorem sackAck (remote : a.kind = .RemoteArrival) (does : sackAckReplies run.values.content run.values.carried .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  rcases sack_heard c.now c.position.one c.joined c.stands does with
    ⟨packet, step, first, ⟨position, nodes, rows, next, o, kept, ready, came, _, _, free, pre, W, _, made, _⟩, how⟩ |
    ⟨packet, step, first, ⟨position, nodes, rows, next, ready, came, role, _, _, place, call, _, made, _⟩, how⟩
  · have at' : input.privateState.rest.state.generators.val[position.val]? = some rows.gen := pre.position
    have off : packet.flow ≠ p.flow := by
      have := c.free at' (by rw [show rows.gen.flow = packet.flow from pre.flow]; exact free)
      rwa [show rows.gen.flow = packet.flow from pre.flow] at this
    have other : Else run p id slot a input := .remote remote came fun _ own => absurd own off
    have mid : MovedTo run p u b id slot a input first.rest first.waiting first.ops := by
      subst first
      have aside := written_aside (flow := p.flow) pre W off
      rw [scores_withReply] at aside
      refine c.beside other (fun home => ?_) (fun _ => ?_) rfl ?_ (fun _ _ _ => rfl) rfl (fun d mem => ?_) fun _ => calm_issues
      · change Stays p _ next.generators.val
        rw [W.frame]
        change Stays p _ (alloc.vec.Vec.set _ _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        exact .set (c.elsewhere at' (by rw [show rows.gen.flow = packet.flow from pre.flow]; exact off) home)
      · change Aside _ _ (scores (withoutOptions next.tcp_receivers)); rw [scores_withoutOptions]; exact aside
      · change receiverSide (withoutOptions next.tcp_receivers) = _
        rw [← receiverSide_withReply _ packet.id (run.values.carried a.payload.val a.target.val).2, pre.mode, W.frame]; rfl
      · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
        obtain ⟨s, at'⟩ : ∃ s, o.ss[j]? = some s := ⟨_, List.getElem?_eq_getElem (W.length ▸ inside)⟩
        obtain ⟨d, here, carries⟩ := W.packet j s at'
        obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans here)
        exact .foreign (by rw [carries.2.1]; exact off)
    rcases how with ⟨_, rfl⟩ | ⟨_, i, board, ms, _, feeds, rfl⟩
    · exact mid
    · exact c.fed loc ops feeds (by rw [made]; exact (Nat.le_add_right _ _).trans W.advance.ge) fun _ _ => mid
  have grows : input.privateState.rest.state.next_payload_seq.val ≤ first.rest.state.next_payload_seq.val := by
    subst first
    obtain ⟨_, _, _, _, _, W, _, _⟩ := bbr_fed c.now (fun g there => by
      obtain rfl := Option.some.inj (there.symm.trans place.position); exact place.flow) call
    exact W.used ▸ Nat.le_add_right _ _
  have mid : (∀ op ∈ first.ops, Arises u op) → MovedTo run p u b id slot a input first.rest first.waiting first.ops := by
    subst first
    intro ops
    obtain ⟨_, _, _, _, _, W, _, gens⟩ := bbr_fed c.now (fun g there => by
      obtain rfl := Option.some.inj (there.symm.trans place.position); exact place.flow) call
    have side : receiverSide (withoutOptions next.tcp_receivers) = receiverSide input.privateState.rest.state.tcp_receivers := by
      have := (bbr_unheard _ _ _ _ _ call).1
      rw [← receiverSide_withReply _ packet.id (run.values.carried a.payload.val a.target.val).2]
      refine Eq.trans ?_ this
      cases next.tcp_receivers <;> rfl
    by_cases own : packet.flow = p.flow
    swap
    · exact c.others (host' := next) (host := withReply input.privateState.rest.state packet.id (run.values.carried a.payload.val a.target.val).2) (.remote remote came fun _ is => absurd is own) rfl (scores_withReply ..) W own rfl (scores_withoutOptions _) rfl side rfl rfl
    have tells : Tells packet.kind := by cases k : packet.kind <;> rw [k] at role <;> first | trivial | cases role
    obtain ⟨awake, words⟩ := c.arrived remote came own tells
    -- The ACK, as the host reads it.
    obtain ⟨ack, reads, whole, same⟩ : ∃ ack, heardAck packet (run.values.carried a.payload.val a.target.val).sack = some ack ∧
        (BbrProof.Edge p.mss p.total ack.edge ∧ Blocks p ack.blocks) ∧
        ∀ header blocks live, BbrProof.Host.Decoded packet rows.table.live live header blocks →
          SackProof.ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, packet.ecn_marked, blocks⟩ = ack := by
      unfold heardAck
      cases kind : packet.kind <;> rw [kind] at tells words <;> first | exact tells.elim | skip
      · rw [kind] at role; cases role
      · refine ⟨_, rfl, ⟨words, fun x mem => by cases mem⟩, ?_⟩
        rintro header blocks live (⟨kind', _, rfl⟩ | ⟨_, _, kind', _⟩) <;> cases kind.symm.trans kind'
        rfl
      · obtain ⟨edge, v, is, _, each⟩ := words
        rw [is]
        refine ⟨_, rfl, ⟨edge, each⟩, ?_⟩
        rintro header blocks live (⟨kind', _⟩ | ⟨h, row, kind', option, _, rfl, count, ranges⟩) <;> cases kind.symm.trans kind'
        have mode := place.mode
        unfold withReply at mode
        split at mode
        · cases mode
        obtain eq := image.TcpReceivers.WithSack.inj mode
        rw [← eq, is] at option
        obtain rfl : v = row := by simpa [BbrProof.Host.readOption] using option
        simp only [SackProof.ackOf, SackProof.blocksOf, count, ranges]
    refine c.owned (host' := next) (host := withReply input.privateState.rest.state packet.id (run.values.carried a.payload.val a.target.val).2) rfl (scores_withReply ..) place own rfl (scores_withoutOptions _) rfl side rfl rfl
      (.ack remote came own reads) fun reads node here => ?_
    cases b with
    | asleep => exact awake.elim
    | over => exact absurd rfl c.on
    | running last n s =>
    have on : ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place := by cases reads.phase with | running on _ => exact on
    exact reads.hears c.step rfl own node place (fun op set => ops op (List.mem_append_right _ (Option.mem_toList.mpr set))) here on whole same call
  rcases how with ⟨_, rfl⟩ | ⟨_, i, board, ms, _, feeds, rfl⟩
  · exact mid ops
  · exact c.fed loc ops feeds grows fun _ ops => mid ops

omit loc in
/-- **A departure event.** -/
theorem departs {flow : event.FlowId} (tick : a.kind = .PacingTimer) (timed : TimedBy run.image run.values.loaded .TcpPacingTimer a) (named : flow.val = tokenFlow run.image a) (does : TcpTimeout.Turns flow .Tick input a plan req) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨_, _, _, step, _, _, T, _, _, _, rfl⟩ := does
  obtain ⟨rows, _, _, W, at', gens⟩ := T.went c.now.occurs
  have side := (bbr_unheard _ _ _ _ _ T.steps).1
  by_cases own : flow = p.flow
  swap
  · exact c.others (.pacing tick c.position.pin fun is => own (UScalar.eq_of_val_eq (named.trans is.2))) rfl rfl W own rfl rfl (by rw [W.left.frame]; rfl) side rfl rfl
  refine c.owned rfl rfl W.rows own rfl rfl (by rw [W.left.frame]; rfl) side rfl rfl (.tick tick ⟨timed, by rw [← named, own]⟩) fun reads node here => ?_
  have home : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source := (c.loc.unique at' (W.rows.flow.trans own)).1
  cases b with
  | asleep =>
    -- A sleeping flow has no departure event in the event list.
    refine absurd ?_ (c.old.idle home rfl _ c.step.live (c.step.owner.trans (congrArg NodeDescriptor.id home)) (by change EventProof.kind a.kind = _; rw [tick]; rfl))
    exact congrArg UScalar.val (c.position.pin.same ⟨timed, by rw [← named, own]⟩)
  | over => exact absurd rfl c.on
  | running last n s =>
  have on : ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place := by cases reads.phase with | running on _ => exact on
  exact reads.ticks c.step rfl own node W.rows (fun op set => ops op (List.mem_append_right _ (Option.mem_toList.mpr set))) here on T.steps

end AtCall

end DispatchProof.OnSpec.Bbr
