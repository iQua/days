import Proof.Dispatch.BbrBoards
import Proof.Dispatch.BbrCalled
import Proof.Dispatch.TcpRows
import Proof.Dispatch.HostInjected

/-! # A TCP timeout in rows

`paced_moved` is the timeout of a sender with BBR: its step sends at most one packet, and the event of the next departure follows. `moved` joins
it with the two other forms of the handler. -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival TcpSend
open EventProof hiding Children
open Model (Seen Plan Plans emits Join)
open HostArm (Kept kindOf)
open TcpProof.Host (fires expired)

/-- What each timer of a sender with BBR gives: the rows before and after the step. -/
private theorem turned {src : scalar.tcp.Source} {host next : image.HostState} {position : Usize} {g : image.FlowGeneratorState} {s : image.TcpGenerator}
    {move : scalar.host.bbr.Input} {step : scalar.host.bbr.Step} (turn : move = .Expiry ∨ move = .Tick)
    (at' : host.generators.val[position.val]? = some g) (flow : g.flow = src.flow) (kind : g.kind = .Tcp s) (valid : TcpProof.Host.Valid s)
    (active : ∀ t, s.active_timer = some t → s.highest_ack.val < s.next_sequence.val) (boards : HostArm.Boarded [g] (HostArm.scores host.tcp_receivers))
    (run : scalar.host.bbr.step src host position move = ok (.Ok step, next)) :
    ∃ (r o : BbrProof.Host.Rows) (out : List sack.Segment) (old : Option image.TcpTimerState), r.gen = g ∧ r.tcp = s ∧ BbrCall.Steady r.gen r.tcp r.board ∧
      BbrCall.Went src host position r old r.table.live 0 none step next o out ∧
      (move = .Expiry → step.superseded = none) := by
  rcases turn with rfl | rfl
  · obtain ⟨r, o, out, a1, a2, a3, a4, _⟩ := BbrCall.expiry_went at' flow kind valid active boards run
    exact ⟨r, o, out, _, a1, a2, a3, a4, fun _ => by rcases a4.left.timer with ⟨_, _, none'⟩ | ⟨_, none'⟩ <;> exact none'⟩
  · obtain ⟨r, o, out, a1, a2, a3, a4, _⟩ := BbrCall.tick_went at' flow kind valid active boards run
    exact ⟨r, o, out, _, a1, a2, a3, a4, nofun⟩

/-- The same step on another host with the same sender, the same counters and the same rows. -/
private theorem framed {src : scalar.tcp.Source} {host next host2 : image.HostState} {pos : Usize} {a : BbrProof.Host.Rows} {live}
    {move : scalar.host.bbr.Input} {step : scalar.host.bbr.Step} (turn : move = .Expiry ∨ move = .Tick) (at' : BbrProof.Host.At src host pos a)
    (generators : host2.generators = host.generators) (number : host2.next_payload_seq = host.next_payload_seq)
    (sourced : host2.sourced_packets = host.sourced_packets) (table : host2.tcp_receivers = .WithSack { a.table with live })
    (run : scalar.host.bbr.step src host pos move = ok (.Ok step, next)) :
    ∃ gen' row' b n m, next = BbrProof.Host.place src host pos a a.table.live gen' b row' n m ∧
      scalar.host.bbr.step src host2 pos move = ok (.Ok step, BbrProof.Host.place src host2 pos { a with table := { a.table with live } } live gen' b row' n m) := by
  rcases turn with rfl | rfl
  · exact BbrCall.expiry_framed at' generators number sourced table run
  · exact BbrCall.tick_framed at' generators number sourced table run

/-- **A timer of a sender with BBR**: its timeout, or its next departure. `own` says that the index of the host finds the sender of the flow. -/
theorem paced_moved {sentBits : Model.SentBits} {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h : image.HostState} {flow : event.FlowId} {blank out : Children}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (inv : Inv x.packets)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = a.target) (R : Ready x node a t h)
    (counted : ∀ g ∈ h.generators.val, HostArm.Counted h.roce_selective g)
    (boards : HostArm.Boarded h.generators.val (HostArm.scores h.tcp_receivers))
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (old : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = node.id.val →
      p.val / x.image.nodes.val.length < h.next_payload_seq.val)
    {move : scalar.host.bbr.Input} (turn : move = .Expiry ∨ move = .Tick)
    (own : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g : image.FlowGeneratorState}, (HostArm.indices x.hosts)[node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) → h.generators.val[position.val]? = some g → g.flow = flow)
    (run : scalar.host.bbr.TransitionState.host_bbr SPRAY x node a flow move blank = ok (.Ok (), y, out)) :
    ∃ h2 ps plan req, Moved (fun st b p => Turns flow move st b p req) req.toList SPRAY sentBits x y node a t h h2 ps plan blank out ∧
      (∀ s ∈ req, s.target = node.id) ∧ (move = .Expiry → req = none) ∧
      ∃ i position nodes step next, Takes (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h).rest a.target a flow move
        i position nodes step next ∧ ps = step.plan.packets.val := by
  have stateX : (HostArm.states x.hosts)[node.state_slot.val]? = some h := by rw [table_states table]; exact hostAt
  obtain ⟨step, v, S, I⟩ := OnSpec.Bbr.event_ran run
  obtain ⟨_, i, there, slot⟩ : ∃ s i, (HostArm.states x.hosts)[node.state_slot.val]? = some s ∧ (HostArm.indices x.hosts)[node.state_slot.val]? = some i := by
    obtain ⟨_, _, _, _, _, _, _, place, _⟩ := S
    exact HostArm.position_there whole place
  obtain ⟨position, h1, nodes, count, finds, took, hs, cs, rfl, slots, states, cancels⟩ := HostArm.bbr_stepped whole stateX slot S
  -- The sender and its step.
  obtain ⟨g, s, sender, kind⟩ := BbrCall.ran_sender took
  have member := List.mem_of_getElem? sender
  have table' : t.indices.val[node.state_slot.val]? = some i := by rw [← table_indices table]; exact slot
  have old0 := counted g member
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind).mp old0
  have small : node.id.val < nodes.val := by rw [count]; exact R.declared
  have mine : g.flow = flow := own slot finds sender
  obtain ⟨r, o, segments, old1, rfl, rfl, steady, W, silent⟩ := turned turn sender mine kind T.valid (fun e is => (T.timer e is).1)
    (BbrCall.lone_boarded boards member) took
  have on := W.paced
  obtain ⟨counted2, fixed2⟩ := W.counted old0
  have frame := W.left.frame
  have leaves : ∀ c ∈ step.departure, c.target = node.id ∧ c.kind = .PacingTimer ∧
      (flow, c.payload) ∈ HostArm.tickersOf (HostArm.scores h.tcp_receivers) := fun c is => by
    obtain ⟨eq, mem⟩ := W.departs is
    rw [eq]; exact ⟨rfl, rfl, mem⟩
  -- The packets leave.
  obtain ⟨h2, ready, A⟩ := HostArm.poured_on (x := { x with superseded_timers := cs }) (hsm := hs) (trace := x.mechanism_transitions) (sent := x.tcp_sent_segments) (h1 := h1) whole stateX inv owner
    states slots (by rw [frame]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun c is => ⟨(leaves c is).1, (leaves c is).2.1⟩) I
  obtain ⟨q, pending, seq, shape⟩ := A.port
  have fits := (List.getElem?_eq_some_iff.mp hostAt).1
  have generators : h2.generators.val = h.generators.val.set position.val o.gen := by
    rw [shape, frame]; exact alloc.vec.Vec.set_val_eq ..
  have port : h2.in_service = h.in_service ∧ h2.departed_packets = h.departed_packets ∧ h2.pfc = h.pfc ∧
      HostArm.optionsOf h2.tcp_receivers = HostArm.optionsOf h.tcp_receivers ∧ h2.swift_receivers = h.swift_receivers := by
    rw [shape, frame]
    exact ⟨rfl, rfl, rfl, by rw [W.rows.mode]; rfl, rfl⟩
  have others : h2.roce_receivers = h.roce_receivers ∧ h2.roce_selective = h.roce_selective ∧ h2.stages = h.stages ∧
      HostArm.tcpRows h2.tcp_receivers = HostArm.tcpRows h.tcp_receivers ∧ h2.next_payload_seq = h1.next_payload_seq := by
    rw [shape, frame]
    exact ⟨rfl, rfl, rfl, by rw [W.rows.mode]; rfl, rfl⟩
  obtain ⟨roce, selective, stages, receivers, next⟩ := others
  have tickers : HostArm.tickersOf (HostArm.scores h2.tcp_receivers) = HostArm.tickersOf (HostArm.scores h.tcp_receivers) := by
    rw [← W.tickers, shape]
  have grows : h.next_payload_seq.val ≤ h2.next_payload_seq.val := by rw [next]; have := W.used; omega
  have named : ∀ p ∈ step.plan.packets.val, p.id.val % x.image.nodes.val.length = node.id.val ∧
      h.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧ p.id.val / x.image.nodes.val.length < h2.next_payload_seq.val := fun p inside => by
    rw [next, ← count]; exact W.numbered small inside
  -- The queue.
  have away : ∀ o ∈ h.queue.contents, ∀ p ∈ step.plan.packets.val, o.val ≠ p.id.val := by
    intro o waits p inside same'
    have := old o waits (by rw [same']; exact (named p inside).1)
    rw [same'] at this
    have := (named p inside).2.1
    omega
  have line := A.line away
  have queue := congrArg Prod.fst line
  dsimp only at queue
  have perm : (h2.queue.contents.map (·.val)).Perm (h.queue.contents.map (·.val) ++ step.plan.packets.val.map (·.id.val)) := by
    rw [queue]; exact HostArm.line_perm (by simp)
  have fresh : ∀ p ∈ step.plan.packets.val, _ := fun p inside => R.unused _ (named p inside).1 (named p inside).2.1
  have records : SwitchArm.shown (h2.queue.contents.map (·.val)) (HostArm.recordsOf h2.pfc) =
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc) := by
    rw [port.2.2.1]; exact HostArm.shown_joined (SwitchArm.recordIn (HostArm.recordsOf h.pfc)) perm fun p inside => (fresh p inside).1
  have options : SwitchArm.visible (h2.queue.contents.map (·.val)) (HostArm.optionsOf h2.tcp_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers) := by
    rw [port.2.2.2.1]; exact HostArm.shown_joined (SwitchArm.replyIn (HostArm.optionsOf h.tcp_receivers)) perm fun p inside => (fresh p inside).2.1
  have bitmaps : SwitchArm.visible (h2.queue.contents.map (·.val)) (HostArm.bitmapsOf h2.swift_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers) := by
    rw [port.2.2.2.2]; exact HostArm.shown_joined (SwitchArm.replyIn (HostArm.bitmapsOf h.swift_receivers)) perm fun p inside => (fresh p inside).2.2
  have flows : sends h2 = sends h := by
    funext f
    exact HostArm.flows_of (position := position) sender (by rw [shape, frame]; rfl) W.flow f
  have rest : (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h2).rest =
      { (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h).rest with state := HostArm.erase h2 } := by
    unfold HostArm.row
    dsimp only
    rw [records, options, bitmaps]
    exact congrArg (fun f => (⟨HostArm.erase h2, t.indices.val[node.state_slot.val]?, x.tcp_sent_segments.entries.filter fun e => f e.1, x.image,
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc),
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers),
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers)⟩ : Kept)) flows
  -- The step on the row of the host.
  have table1 : (HostArm.erase h).tcp_receivers = .WithSack { r.table with live := ⟨[]⟩ } := by
    simp only [HostArm.erase, W.rows.mode, HostArm.withoutOptions]
  obtain ⟨gen', row', b', n, m, eq1, erased⟩ := framed turn (host2 := HostArm.erase h) (live := ⟨[]⟩) W.rows rfl rfl rfl table1 took
  have due : Takes (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h).rest a.target a flow move i position nodes step
      (HostArm.erase h2) :=
    { on := by change HostArm.WithBbr (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) _; rw [HostArm.scores_withoutOptions]; exact on
      index := table', finds := finds, counts := count
      steps := by
        rw [← owner]
        refine erased.trans ?_
        rw [shape, eq1]; rfl }
  have seen : (h.queue.contents.map (·.val)).map (HostArm.seesIn (SwitchArm.packets x)) =
      (h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen :=
    List.map_congr_left fun o _ => (HostArm.seesIn_table sentBits x o).symm
  have joined : lined (Model.decode (R := SwitchArm.Role Kept) (k := .host) (fun q => (entries x q).map SwitchArm.resident)
      (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)) a step.plan.packets.val =
      (h2.queue.contents.map (·.val), (h2.queue.contents.map (·.val)).map (HostArm.seesIn (SwitchArm.packets y))) :=
    (congrArg (fun w : List Seen => HostArm.line a.key.time_ns (h.queue.contents.map fun o : event.PayloadId => o.val, w) step.plan.packets.val) seen.symm).trans line.symm
  obtain ⟨rows, batch, wires, all⟩ := A.sends
  have H := A.wake
  refine ⟨h2, step.plan.packets.val, _, step.superseded,
    { hosts := ?_, states := A.hosts, same := ⟨A.other.1, A.other.2.1, A.other.2.2.1, (congrArg (·.val) A.other.2.2.2.2.2.1).trans cancels⟩, injects := A.injects.before rfl rfl, books := A.books.frame rfl rfl
      tables := ⟨A.other.2.2.2.1, A.other.2.2.2.2.1⟩, port := port, store := A.store, distinct := A.distinct, absent := A.absent
      enters := fun p inside => (congrFun A.enters _).trans (TcpSend.Enter.here inside A.distinct)
      kept := fun q out => (congrFun A.enters q).trans (TcpSend.Enter.other out)
      lengths := A.lengths
      data := fun p inside => ?_, numbered := named, grows := grows, join := ?_, order := perm
      does := ⟨i, position, nodes, step, _, ready, due, fun c is => (leaves c is).2.1, ?_, rfl, rfl⟩
      renewed := ?_, flag := A.other.2.2.2.2.2.2, form := congrArg Prod.snd A.slots, logs := ?_, adds := by rw [A.segments]; exact .refl _ _
      wake := H.2, rest := by rw [A.segments, A.other.2.1]; exact rest, waiting := ?_
      sent := ⟨rows, batch, wires, fun r inside => ?_⟩ }, fun s is => ?_, silent, i, position, nodes, step, _, due, rfl⟩
  rotate_right
  · rcases W.left.timer with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at is
    · cases is
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp is; rfl
  · unfold HostArm.hosts
    refine List.ext_getElem? fun j => ?_
    rw [A.hosts, A.segments, A.other.2.1, show HostArm.indices y.hosts = HostArm.indices x.hosts from congrArg Prod.fst A.slots, table_indices table]
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    have there := (List.getElem?_eq_some_iff.mp stateX).1
    by_cases at' : node.state_slot.val = j
    · subst at'; simp [there]
    · simp only [at', ite_false]
  · obtain ⟨a1, ⟨d, a2⟩, a3, _⟩ := W.each inside
    exact ⟨a3, by rw [a2]; rfl, List.any_eq_true.mpr ⟨r.gen, member, by simp [mine, a1]⟩⟩
  · exact congrArg (fun l : List Nat × List Seen => (⟨false, step.plan.packets.val.map (·.id.val), [], [], l.1⟩ : Join)) joined
  · exact H.1.trans (congrArg (fun l : List Nat × List Seen => wakes (h.in_service.map (·.val)).toList h.tx_ready_pending l.1) joined.symm)
  · rw [A.segments, A.other.2.1]
    refine .sends (fun i g0 at' idle => ?_) (fun _ k inside => ?_) ?_ ?_ rfl ?_
      (fun i g0 g1 at' now ⟨t, kind⟩ => ?_)
      (.still (by change h2.generators.val.map HostArm.standing = h.generators.val.map HostArm.standing
                  rw [generators]; exact HostArm.set_view sender _ (HostArm.standing_plain fixed2 (by unfold HostArm.grid; rw [kind])))
        (by change HostArm.waitingOf (HostArm.unrecorded h2.pfc) = HostArm.waitingOf (HostArm.unrecorded h.pfc); rw [port.2.2.1])
        fun n round => by change HostArm.turnsOf n (HostArm.unrecorded h2.pfc) = true; rw [port.2.2.1]; exact round)
      (fun agree => by
        change HostArm.Boarded h.generators.val (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) at agree
        change HostArm.Boarded h2.generators.val (HostArm.scores (HostArm.withoutOptions h2.tcp_receivers))
        rw [HostArm.scores_withoutOptions] at agree ⊢
        rw [generators, shape]
        refine BbrCall.boarded agree W sender fun j k at3 same3 => ?_
        have most : j ≤ Usize.max := by have := (List.getElem?_eq_some_iff.mp at3).1; have := h.generators.property; omega
        have here : (Usize.ofNatCore j (by clear * - most; scalar_tac)).val = j := Usize.ofNatCore_val_eq ..
        have := R.single _ position k r.gen (by rw [here]; exact at3) ⟨i, table', by rw [same3]; exact finds⟩ sender
        rw [this, here]) (.of stages) (.still (congrArg (·.val) stages) rfl)
      (by
        change HostArm.tickersOf (HostArm.scores (HostArm.withoutOptions h2.tcp_receivers)) = HostArm.tickersOf (HostArm.scores (HostArm.withoutOptions h.tcp_receivers))
        rw [HostArm.scores_withoutOptions, HostArm.scores_withoutOptions]; exact tickers)
      (by
        change (HostArm.scores (HostArm.withoutOptions h2.tcp_receivers)).isSome =
          (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)).isSome
        rw [shape, frame, W.rows.mode]; rfl)
    · by_cases here : position.val = i
      · subst here
        obtain rfl := Option.some.inj (sender.symm.trans at')
        exact ⟨o.gen, by change h2.generators.val[_]? = _; rw [generators]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1, W.flow, (W.rests old0 idle).2⟩
      · exact ⟨g0, by change h2.generators.val[_]? = _; rw [generators, List.getElem?_set_ne here]; exact at', rfl, idle⟩
    · change HostArm.Counted h2.roce_selective k
      rw [selective]
      have inside : k ∈ h2.generators.val := inside
      rw [generators] at inside
      rcases List.mem_or_eq_of_mem_set inside with old' | rfl
      · exact counted k old'
      · exact counted2
    · change h2.generators.val.map HostArm.fixedOf = h.generators.val.map HostArm.fixedOf
      rw [generators]; exact HostArm.set_view sender _ fixed2
    · exact congrArg HostArm.recorded selective
    · change HostArm.receiversOf (HostArm.erase _) = HostArm.receiversOf (HostArm.erase _)
      unfold HostArm.receiversOf HostArm.erase
      simp only [HostArm.tcpRows_withoutOptions, receivers, roce, port.2.2.2.2]
    · change h2.generators.val[i]? = _ at now
      rw [generators] at now
      by_cases here : position.val = i
      · subst here
        obtain rfl := Option.some.inj (sender.symm.trans at')
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1] at now
        obtain rfl := Option.some.inj now
        refine .paced (by
          change HostArm.WithBbr (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) _
          rw [HostArm.scores_withoutOptions, mine]; exact on) W.flow (fun t' kind' rests => ?_) (fun _ old => ?_)
        · obtain rfl := image.FlowGeneratorKind.Tcp.inj (W.kind.symm.trans kind')
          exact W.steady.calm rests
        · have flight : r.tcp.bytes_in_flight.val = r.tcp.next_sequence.val - r.tcp.highest_ack.val := by have := T.flight; omega
          have := W.issued small flight steady.first (by change HostArm.IdsIssued nodes.val _ _; rw [count]; exact old)
          change HostArm.IdsIssued nodes.val _ _ at this
          rw [count] at this
          change HostArm.IdsIssued _ h2.next_payload_seq.val _
          rw [next]; exact this
      · rw [List.getElem?_set_ne here] at now
        obtain rfl := Option.some.inj (at'.symm.trans now)
        exact .same
  · rw [A.segments]
    intro within
    by_cases none' : step.plan.packets.val = []
    · exact .inl ⟨rfl, none'⟩
    · refine .inr ⟨position.val, r.gen, r.tcp, sender, kind, .refl _ _, sorted, within position.val r.gen r.tcp sender kind, fun q mem => ?_⟩
      obtain ⟨a1, _, _, a4⟩ := W.each mem
      exact ⟨a1.trans mine.symm, a4, fun idle => none' (W.rests old0 idle).1⟩
  · change (lined _ a _).2 = (lined _ a _).1.map _
    rw [joined]
    exact List.map_congr_left fun o _ => (HostArm.seesIn_table sentBits y o).symm
  · obtain ⟨a1, a2, a3⟩ := all r inside
    refine ⟨a1, a2, a3.imp_right (Or.imp_right fun tick => ⟨tick, ?_⟩)⟩
    have mem : Recorded.wire r ∈ emits a h.next_origin_seq.val (issues a step.plan.timer ready ++ step.departure.toList) :=
      wires ▸ List.mem_map_of_mem inside
    obtain ⟨i, lt, eq⟩ := List.mem_mapIdx.mp mem
    have inside' := List.getElem_mem lt
    generalize (issues a step.plan.timer ready ++ step.departure.toList)[i] = o at eq inside'
    have named := congrArg (·.kind) eq
    have payload := congrArg (·.payload) eq
    dsimp only [Recorded.wire, EventProof.wire] at named payload
    rw [tick] at named
    rcases List.mem_append.mp inside' with old | leaving
    · unfold issues at old
      rcases List.mem_append.mp old with old | old <;> obtain ⟨_, _, op⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp old) <;>
        rw [← op] at named <;> cases named
    · exact ⟨_, (leaves _ (Option.mem_toList.mp leaving)).2.2, UScalar.eq_of_val_eq payload.symm⟩

/-- **`host_tcp_timeout` in rows.** -/
theorem moved {sentBits : Model.SentBits} {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h : image.HostState} {blank out : Children}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (inv : Inv x.packets)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = a.target) (R : Ready x node a t h)
    (counted : ∀ g ∈ h.generators.val, HostArm.Counted h.roce_selective g)
    (boards : HostArm.Boarded h.generators.val (HostArm.scores h.tcp_receivers))
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (old : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = node.id.val →
      p.val / x.image.nodes.val.length < h.next_payload_seq.val)
    (run : scalar.host.timeout.TransitionState.host_tcp_timeout SPRAY x node a blank = ok (.Ok (), y, out)) :
    ∃ h2 ps plan, Moved Timeouts [] SPRAY sentBits x y node a t h h2 ps plan blank out := by
  obtain ⟨h0, at', ⟨plain, stale | ⟨w, position, g, g', hit, plan, due, install⟩⟩ |
      ⟨w, flow, plan, due, install⟩ | ⟨flow, found, asked, step⟩⟩ :=
    split whole table (fun h0 at' => by obtain rfl := Option.some.inj (hostAt.symm.trans at'); exact R.good) run
  · obtain rfl := Option.some.inj (hostAt.symm.trans at')
    obtain ⟨none, rfl, rfl⟩ := stale
    have fits := (List.getElem?_eq_some_iff.mp hostAt)
    have here : (HostArm.hosts sentBits y)[node.state_slot.val]? =
        some (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h) := by
      simp only [HostArm.hosts, List.getElem?_mapIdx, table_states table, table_indices table, hostAt, Option.map_some]
    obtain ⟨r, gs', ran, first⟩ := TcpProof.Host.expire h.generators.deref_mut.1 a.target a (fun g mem => R.good g mem)
    cases r with
    | some hit =>
      obtain ⟨j, g, _, _, at'', fire, _⟩ := first
      rw [none g (List.mem_of_getElem? at'')] at fire; cases fire
    | none =>
    refine ⟨h, [], _,
      { hosts := ?_, states := ?_, same := ⟨rfl, rfl, rfl, (List.append_nil _).symm⟩, injects := by rw [drawing_nil]; exact ⟨rfl, rfl⟩, books := .refl _, tables := ⟨rfl, rfl⟩, port := ⟨rfl, rfl, rfl, rfl, rfl⟩
        store := inv, distinct := by simp, absent := by simp, enters := by simp, kept := fun _ _ => rfl
        lengths := rfl, data := by simp, numbered := by simp, grows := Nat.le_refl _, join := rfl, order := by simp
        does := .stale (expired_erase plain) ran, renewed := .sends (fun _ g at' idle => ⟨g, at', rfl, idle⟩) id rfl rfl rfl rfl .same (.still rfl rfl fun _ round => round) id, flag := rfl, form := rfl, logs := fun _ => .inl ⟨rfl, rfl⟩, adds := .refl _ _, wake := rfl, rest := rfl, waiting := rfl
        sent := ⟨[], .nil .., rfl, by simp⟩ }⟩
    · obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
      exact ((congrArg _ eq.symm).trans (List.set_getElem_self inside)).symm
    · rw [table_states table]
      exact ((congrArg _ fits.2.symm).trans (List.set_getElem_self fits.1)).symm
  · obtain rfl := Option.some.inj (hostAt.symm.trans at')
    obtain ⟨h', p, after, one, P⟩ := due.planned (sentBits := sentBits) whole hostAt owner R plain boards counted sorted
    obtain ⟨h2, p, plan, M⟩ := P.moved whole table inv hostAt owner R one old install
    exact ⟨h2, [p], plan, M⟩
  · obtain rfl := Option.some.inj (hostAt.symm.trans at')
    obtain ⟨h', p, after, one, P⟩ := due.planned (sentBits := sentBits) whole table hostAt owner R counted sorted
    obtain ⟨h2, p, plan, M⟩ := P.moved whole table inv hostAt owner R one old install
    exact ⟨h2, [p], plan, M⟩
  · obtain rfl := Option.some.inj (hostAt.symm.trans at')
    have stateX : (HostArm.states x.hosts)[node.state_slot.val]? = some h := by rw [table_states table]; exact hostAt
    have on := (HostArm.paced_probe whole stateX asked).mp rfl
    obtain ⟨h2, ps, plan, req, M, _, none', _⟩ := paced_moved (sentBits := sentBits) whole table inv hostAt owner R counted boards sorted old (.inl rfl)
      (fun {i position g} slot finds sender => by
        obtain ⟨_, g0, inside, _, _, same', _, _⟩ := TcpTimeout.found found
        obtain ⟨j, fits, at'⟩ := List.getElem_of_mem inside
        have most : j ≤ Usize.max := by have := h.generators.property; omega
        have here : h.generators.val[(Usize.ofNatCore j (by scalar_tac)).val]? = some g0 := by rw [Usize.ofNatCore_val_eq, List.getElem?_eq_getElem fits, at']
        have := R.single _ position g0 g here ⟨i, by rw [← table_indices table]; exact slot, same' ▸ finds⟩ sender
        rw [← this] at here
        obtain rfl := Option.some.inj (sender.symm.trans here)
        exact same') step
    obtain ⟨i, position, nodes, taken, next, ready, T, leaves, wakes, rfl, eq⟩ := M.does
    rw [none' rfl] at M
    exact ⟨h2, ps, plan, { M with does := eq ▸ .paced (ready := ready) ⟨expired_erase found, T.on, T.index, T.finds, T.counts, T.steps⟩ leaves wakes }⟩

end DispatchProof.TcpTimeout
