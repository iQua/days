import Proof.Dispatch.TcpPlan
import Proof.Dispatch.Line
import Proof.Dispatch.TcpInside
import Proof.Dispatch.SackBoards
import Proof.Dispatch.HostChoice
import Proof.Tcp.Publish
import Proof.Dispatch.Queues

/-! # A TCP timeout in rows

`timeouts` is the plan of D1i's body `Queues` for this handler: a stale timeout
changes nothing, and a due one puts one packet into the queue, arms the timer and
wakes an idle transmitter. The packet comes from the ledger, or from the scoreboard
if the sender has a SACK row. `moved` proves it on the shipped handler, and
`Timeouts.refines` says that it is the timeout of the TCP specification or of the
specification of SACK. -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival TcpSend
open EventProof hiding Children
open Model (Seen Plan Plans emits Join)
open HostArm (Kept kindOf)
open TcpProof.Host (fires expired)

/-! ## One packet enters -/

/-- `installs` (`TcpJoins.lean`) for a plan of one packet, with the packet's exact
    place in the queue. -/
theorem installs_one {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {plan : scalar.TcpSendPlan} {before out : Children} {t : scalar.HostTables} {h : image.HostState}
    {p : image.PacketDescriptor} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = parent.target)
    (inv : Inv x.packets) (one : plan.packets.val = [p])
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY x node parent plan before =
      ok (.Ok (), y, out)) :
    ∃ q ready pending seq rows,
      Sent x y t node.state_slot.val
        { h with queue := q, tx_ready_pending := pending, next_origin_seq := seq } ∧
      Inv y.packets ∧
      entries y = (entries x).put p.id.val ⟨p, some parent.key.time_ns.val, ⟨0, false⟩⟩ ∧
      entries x p.id.val = none ∧ SwitchArm.saved y.packets = SwitchArm.saved x.packets ∧
      DrawsAll x y (drawing SPRAY [p]) ∧ Completion.Wrote [.sourced p] x y ∧
      q.contents = placed (fun i => StoreProof.storeView y.packets i.val) p parent.key.time_ns h.queue.contents ∧
      scalar.tcp.wake fifo q h.in_service h.tx_ready_pending = ok (ready, pending) ∧
      Batch parent h.next_origin_seq before rows seq out ∧
      rows.map Recorded.wire = emits parent h.next_origin_seq.val (issues parent plan.timer ready) ∧
      ∀ row ∈ rows, row.event.target = parent.target ∧ row.marked = false ∧
        (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout) := by
  obtain ⟨w, leave, last⟩ := installed run
  rw [one] at leave
  obtain ⟨z, send, rfl⟩ := leave
  obtain ⟨v, sprayer, w', enter, injects, wait, kept, books⟩ := segment send
  have lengths := entered_saved inv enter
  obtain ⟨absent, ⟨packets, rfl⟩, inv', after⟩ := entered inv enter
  obtain ⟨h0, q, at0, order, states, moved, set⟩ :=
    enqueued (x := { x with packets := packets, spray := sprayer }) whole table (reads_of inv') wait
  subst moved
  obtain rfl := Option.some.inj (at0.symm.trans hostAt)
  obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
  obtain ⟨h', ready, pending, seq, at', wake, send', states', rfl, set'⟩ :=
    issued (x := { x with
        packets := packets, hosts := retable x.hosts { t with states := states }, spray := sprayer, summary := summary
        observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
      (t := { t with states := states }) whole (tableOf_retable _ _) last
  have hostAt' : states.val[node.state_slot.val]? = some { h0 with queue := q } := by
    rw [set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at0).1]
  obtain rfl := Option.some.inj (at'.symm.trans hostAt')
  obtain ⟨rows, batch, wires, all⟩ := issued_rows owner send'
  refine ⟨q, ready, pending, seq, rows, ⟨packets, states', sprayer, ⟨summary, observed, departures, mechanism, by simp only [retable_retable]⟩, ?_⟩,
    inv', after, absent, lengths, (injects.before (x := x) rfl rfl).after rfl rfl, books.frame rfl rfl, order, wake, batch, wires, all⟩
  rw [set', set, List.set_set]

/-! ## The plan -/

/-- The transmitter's first packet, if the timeout wakes it. -/
def wakes (busy : List Nat) (wake : Bool) (queue : List Nat) : Option Nat :=
  if busy.isEmpty && !wake then queue.head? else none

/-- The plan of a due timer: the host's rest becomes `rest`, and `packet` enters the queue. -/
@[reducible] def entering (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host) (a : event.Event) (rest : Kept)
    (packet : image.PacketDescriptor) (timer : Option image.TcpTimerState) (ready : Option event.PayloadId) : Plan Kept :=
  { rest := rest
    wake := input.privateState.wake || ready.isSome
    waiting := input.privateState.waiting.insertIdx (spot packet a.key.time_ns input.privateState.waiting)
      (some (some a.key.time_ns.val, { packet with ecn_marked := false }))
    join := ⟨false, [packet.id.val], [], [],
      input.serviceQueue.insertIdx (spot packet a.key.time_ns input.privateState.waiting) packet.id.val⟩
    ops := issues a timer ready }

/-- The wake-up of an idle transmitter after `packet` entered. -/
@[reducible] def Woken (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host) (a : event.Event)
    (packet : image.PacketDescriptor) (ready : Option event.PayloadId) : Prop :=
  ready.map (·.val) = wakes input.committedService input.privateState.wake
    (input.serviceQueue.insertIdx (spot packet a.key.time_ns input.privateState.waiting) packet.id.val)

/-- **The timeout of a sender with BBR, on the host's row.** `next` is the state of the host after the step. -/
structure Paces (k : Kept) (node : event.NodeId) (a : event.Event) (flow : event.FlowId) (i : stage_index.HostStageSlot) (position : Usize)
    (nodes : U64) (step : scalar.host.bbr.Step) (next : image.HostState) : Prop where
  expires : scalar.sack.expired k.state a = ok (some flow)
  on : HostArm.WithBbr (HostArm.scores k.state.tcp_receivers) flow
  index : k.index = some i
  finds : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  counts : nodes.val = k.net.nodes.val.length
  steps : scalar.host.bbr.step { node := node, nodes := nodes, flow := flow, now := a.key.time_ns } k.state position .Expiry = ok (.Ok step, next)

/-- **The row determines the computation.** -/
theorem Paces.unique {k : Kept} {node : event.NodeId} {a : event.Event} {flow flow' i i' position position' nodes nodes' step step' next next'}
    (one : Paces k node a flow i position nodes step next) (two : Paces k node a flow' i' position' nodes' step' next') :
    step = step' ∧ next = next' := by
  obtain rfl := Option.some.inj (same (one.expires.symm.trans two.expires))
  obtain rfl := Option.some.inj (one.index.symm.trans two.index)
  have e := same (one.finds.symm.trans two.finds)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
  subst e
  obtain rfl : nodes = nodes' := UScalar.eq_of_val_eq (one.counts.trans two.counts.symm)
  have e := same (one.steps.symm.trans two.steps)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  exact e

/-- The queue of the host after the packets of a step. -/
@[reducible] def lined (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host) (a : event.Event)
    (ps : List image.PacketDescriptor) : List Nat × List Seen :=
  HostArm.line a.key.time_ns (input.serviceQueue, input.privateState.waiting) ps

/-- The plan of a sender with BBR: at most one packet, the timer, the wake and the next departure. -/
@[reducible] def pacing (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host) (a : event.Event) (next : image.HostState)
    (step : scalar.host.bbr.Step) (ready : Option event.PayloadId) : Plan Kept :=
  { rest := { input.privateState.rest with state := next }
    wake := input.privateState.wake || ready.isSome
    waiting := (lined input a step.plan.packets.val).2
    join := ⟨false, step.plan.packets.val.map (·.id.val), [], [], (lined input a step.plan.packets.val).1⟩
    ops := issues a step.plan.timer ready ++ step.departure.toList }

/-- **One step of a sender with BBR** on the row of its host, at a timer of the flow. -/
structure Takes (k : Kept) (node : event.NodeId) (a : event.Event) (flow : event.FlowId) (move : scalar.host.bbr.Input)
    (i : stage_index.HostStageSlot) (position : Usize) (nodes : U64) (step : scalar.host.bbr.Step) (next : image.HostState) : Prop where
  on : HostArm.WithBbr (HostArm.scores k.state.tcp_receivers) flow
  index : k.index = some i
  finds : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  counts : nodes.val = k.net.nodes.val.length
  steps : scalar.host.bbr.step { node := node, nodes := nodes, flow := flow, now := a.key.time_ns } k.state position move = ok (.Ok step, next)

/-- What the host does with it: the plan, and the timer that the step withdraws. -/
def Turns (flow : event.FlowId) (move : scalar.host.bbr.Input) (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host)
    (a : event.Event) (plan : Plan Kept) (req : Option scalar.SupersededTimer) : Prop :=
  ∃ i position nodes step next, ∃ ready : Option event.PayloadId, Takes input.privateState.rest a.target a flow move i position nodes step next ∧
    (∀ c ∈ step.departure, c.kind = .PacingTimer) ∧
    ready.map (·.val) = wakes input.committedService input.privateState.wake (lined input a step.plan.packets.val).1 ∧
    req = step.superseded ∧ plan = pacing input a next step ready

theorem Turns.once {flow move} {input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event} {plan plan' : Plan Kept}
    {req req' : Option scalar.SupersededTimer} (one : Turns flow move input a plan req) (two : Turns flow move input a plan' req') :
    plan = plan' ∧ req = req' := by
  obtain ⟨i, position, nodes, step, next, ready, T, _, wake, rfl, rfl⟩ := one
  obtain ⟨i', position', nodes', step', next', ready', T', _, wake', rfl, rfl⟩ := two
  obtain rfl := Option.some.inj (T.index.symm.trans T'.index)
  have e := same (T.finds.symm.trans T'.finds)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
  subst e
  obtain rfl : nodes = nodes' := UScalar.eq_of_val_eq (T.counts.trans T'.counts.symm)
  have e := same (T.steps.symm.trans T'.steps)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have eq : ready = ready' := Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) (wake.trans wake'.symm)
  exact ⟨by rw [eq], rfl⟩

/-- **What a TCP timeout does to one host.** -/
inductive Timeouts (input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host) (a : event.Event) :
    Plan Kept → Prop
  /-- No armed timer of this host is due. -/
  | stale {gs} (plain : scalar.sack.expired input.privateState.rest.state a = ok none)
      (none : scalar.tcp.expire input.privateState.rest.state.generators.deref_mut.1 a.target a = ok (none, gs)) :
      Timeouts input a
        { rest := input.privateState.rest, wake := input.privateState.wake, waiting := input.privateState.waiting
          join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [] }
  /-- The first due timer is that of a sender without a SACK row. -/
  | due {hit gs choice i position g g' nodes plan o} {ready : Option event.PayloadId}
      (plain : scalar.sack.expired input.privateState.rest.state a = ok none)
      (resends : Resends input.privateState.rest a.target a hit gs choice i position g g' nodes plan o)
      (wakes : Woken input a o.packet ready) :
      Timeouts input a (entering input a (o.rest input.privateState.rest) o.packet o.timer ready)
  /-- A timer of a sender with a SACK row is due. -/
  | repairs {flow i position nodes step next packet} {ready : Option event.PayloadId}
      (free : ¬HostArm.WithBbr (HostArm.scores input.privateState.rest.state.tcp_receivers) flow)
      (repairs : Repairs input.privateState.rest a.target a flow i position nodes step next packet)
      (wakes : Woken input a packet ready) :
      Timeouts input a (entering input a { input.privateState.rest with state := next } packet step.plan.timer ready)
  /-- A timer of a sender with BBR is due. -/
  | paced {flow i position nodes step next} {ready : Option event.PayloadId}
      (paces : Paces input.privateState.rest a.target a flow i position nodes step next)
      (leaves : ∀ c ∈ step.departure, c.kind = .PacingTimer)
      (wakes : ready.map (·.val) = wakes input.committedService input.privateState.wake (lined input a step.plan.packets.val).1) :
      Timeouts input a (pacing input a next step ready)

/-- The wake of a timeout is due at once. -/
theorem Timeouts.due_now {input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event} {plan : Plan Kept}
    (T : Timeouts input a plan) : ∀ o ∈ plan.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns := by
  cases T with
  | stale => intro o inside; cases inside
  | due => exact issues_due
  | repairs => exact issues_due
  | paced _ leaves =>
    intro o inside is
    rcases List.mem_append.mp inside with inside | inside
    · exact issues_due o inside is
    · rw [leaves o (Option.mem_toList.mp inside)] at is; cases is

/-- The wake of a new segment names a packet of the queue. -/
theorem names_queue {busy : List Nat} {wake : Bool} {queue : List Nat} {a : event.Event} {timer : Option image.TcpTimerState}
    {ready : Option event.PayloadId} (woken : ready.map (·.val) = wakes busy wake queue) :
    ∀ o ∈ issues a timer ready, o.kind = .TxReady → o.payload.val ∈ queue := by
  intro o inside is
  cases ready with
  | none => cases timer <;> simp [issues] at inside; rw [inside] at is; cases is
  | some p =>
    have head : queue.head? = some p.val := by
      unfold wakes at woken
      split at woken
      · exact woken.symm
      · cases woken
    have : o.payload = p := by
      cases timer <;> simp [issues] at inside
      · rw [inside]
      · rcases inside with rfl | rfl
        · cases is
        · rfl
    rw [this]; exact List.mem_of_mem_head? head

/-- The wake of a timeout names a packet of the queue. -/
theorem Timeouts.names {input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event} {plan : Plan Kept}
    (T : Timeouts input a plan) : ∀ o ∈ plan.ops, o.kind = .TxReady → o.payload.val ∈ plan.join.queue := by
  cases T with
  | stale => intro o inside; cases inside
  | due _ _ wakes => exact names_queue wakes
  | repairs _ _ wakes => exact names_queue wakes
  | paced _ leaves wakes =>
    intro o inside is
    rcases List.mem_append.mp inside with inside | inside
    · exact names_queue wakes o inside is
    · rw [leaves o (Option.mem_toList.mp inside)] at is; cases is

/-- A timeout does not read what the transmitter serves, only that it is busy. -/
theorem Timeouts.seen {input input' : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event}
    {plan : Plan Kept} (T : Timeouts input a plan) (rest : input'.privateState.rest = input.privateState.rest)
    (wake : input'.privateState.wake = input.privateState.wake) (waiting : input'.privateState.waiting = input.privateState.waiting)
    (queue : input'.serviceQueue = input.serviceQueue) (busy : input'.committedService = input.committedService) :
    Timeouts input' a plan := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := input
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := input'
  dsimp only at rest wake waiting queue busy
  subst rest wake waiting queue busy
  cases T with
  | stale plain none => exact .stale plain none
  | due plain resends wakes => exact .due plain resends wakes
  | repairs free repairs wakes => exact .repairs free repairs wakes
  | paced paces leaves wakes => exact .paced paces leaves wakes

/-- **What the arm of a timer asks of the decisions of a protocol**: the transmitter wakes now and for a packet of the queue, and the
    decision reads only the row of the host, its queue and whether the transmitter is busy. -/
structure Timely (moves : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host → event.Event → Plan Kept → Prop) : Prop where
  due_now : ∀ {input a plan}, moves input a plan → ∀ o ∈ plan.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns
  names : ∀ {input a plan}, moves input a plan → ∀ o ∈ plan.ops, o.kind = .TxReady → o.payload.val ∈ plan.join.queue
  seen : ∀ {input input' a plan}, moves input a plan → input'.privateState.rest = input.privateState.rest →
    input'.privateState.wake = input.privateState.wake → input'.privateState.waiting = input.privateState.waiting →
    input'.serviceQueue = input.serviceQueue → input'.committedService = input.committedService → moves input' a plan

theorem Timeouts.timely : Timely Timeouts := ⟨Timeouts.due_now, Timeouts.names, Timeouts.seen⟩

theorem Turns.timely {flow : event.Event → event.FlowId → Prop} {move : scalar.host.bbr.Input} {req : Option scalar.SupersededTimer} :
    Timely fun input a plan => ∃ f, flow a f ∧ Turns f move input a plan req where
  due_now := by
    rintro input a plan ⟨f, _, i, position, nodes, step, next, ready, _, leaves, _, _, rfl⟩ o inside is
    rcases List.mem_append.mp inside with inside | inside
    · exact issues_due o inside is
    · rw [leaves o (Option.mem_toList.mp inside)] at is; cases is
  names := by
    rintro input a plan ⟨f, _, i, position, nodes, step, next, ready, _, leaves, wake, _, rfl⟩ o inside is
    rcases List.mem_append.mp inside with inside | inside
    · exact names_queue wake o inside is
    · rw [leaves o (Option.mem_toList.mp inside)] at is; cases is
  seen := by
    intro input input' a plan T rest wake waiting queue busy
    obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := input
    obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := input'
    dsimp only at rest wake waiting queue busy
    subst rest wake waiting queue busy
    obtain ⟨f, own, i, position, nodes, step, next, ready, taken, more⟩ := T
    exact ⟨f, own, i, position, nodes, step, next, ready, ⟨taken.on, taken.index, taken.finds, taken.counts, taken.steps⟩, more⟩

def timeouts : Plans (SwitchArm.Role Kept)
  | .host, input, a, plan => Timeouts input a plan
  | .switch, _, _, _ => False

theorem timeouts_unique {k input a} {plan plan' : Plan (SwitchArm.Role Kept k)}
    (one : timeouts k input a plan) (two : timeouts k input a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    change Timeouts input a plan at one
    change Timeouts input a plan' at two
    have ready : ∀ {packet} {r r' : Option event.PayloadId}, Woken input a packet r → Woken input a packet r' → r = r' := fun w w' =>
      Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) (w.trans w'.symm)
    cases one with
    | stale plain none =>
      cases two with
      | stale _ _ => rfl
      | due _ R _ => have := same (none.symm.trans R.expires); simp at this
      | repairs _ R _ => have := same (plain.symm.trans R.expires); cases this
      | paced R _ _ => have := same (plain.symm.trans R.expires); cases this
    | due plain R w =>
      cases two with
      | stale _ none => have := same (none.symm.trans R.expires); simp at this
      | due _ R' w' =>
        obtain rfl := R.unique R'
        obtain rfl := ready w w'
        rfl
      | repairs _ R' _ => have := same (plain.symm.trans R'.expires); cases this
      | paced R' _ _ => have := same (plain.symm.trans R'.expires); cases this
    | repairs free R w =>
      cases two with
      | stale plain _ => have := same (plain.symm.trans R.expires); cases this
      | due plain _ _ => have := same (plain.symm.trans R.expires); cases this
      | repairs _ R' w' =>
        obtain ⟨rfl, rfl, rfl⟩ := R.unique R'
        obtain rfl := ready w w'
        rfl
      | paced R' _ _ =>
        obtain rfl := Option.some.inj (same (R.expires.symm.trans R'.expires))
        exact absurd R'.on free
    | paced R _ w =>
      cases two with
      | stale plain _ => have := same (plain.symm.trans R.expires); cases this
      | due plain _ _ => have := same (plain.symm.trans R.expires); cases this
      | repairs free R' _ =>
        obtain rfl := Option.some.inj (same (R.expires.symm.trans R'.expires))
        exact absurd R.on free
      | paced R' _ w' =>
        obtain ⟨rfl, rfl⟩ := R.unique R'
        obtain rfl := Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) (w.trans w'.symm)
        rfl

/-! ## The call in rows -/

/-- The packets of a plan are data without a CE bit. -/
theorem planned_data {x : TcpProof.Host.Source} {s t : TcpProof.Host.Sender} {cursor count c a : U64}
    {r : TcpProof.Host.Retry} {enable : Bool} {ps : TcpProof.Host.Packets}
    (batch : TcpProof.Host.BatchResult x s cursor count r enable t c a ps) :
    ∀ p ∈ ps.val, p.ecn_marked = false ∧ ∃ header, p.kind = .TcpData header := by
  intro p mem
  obtain ⟨i, at', rfl⟩ := List.getElem_of_mem mem
  have lt : i < (TcpProof.Host.batch x s r enable cursor).length := batch.data.length_eq ▸ at'
  obtain ⟨one, unmarked⟩ := (List.forall₂_iff_get.mp batch.data).2 i at' lt
  refine ⟨unmarked, ?_⟩
  change TcpProof.Host.carries ps.val[i] = _ at one
  unfold TcpProof.Host.carries at one
  split at one
  · exact ⟨_, by assumption⟩
  · cases one

/-- What the state gives for a due timeout at host `h`. One host per flow and one
    generator per flow come from validation. -/
structure Ready (x : Rust) (node : image.NodeDescriptor) (a : event.Event) (t : scalar.HostTables)
    (h : image.HostState) : Prop where
  good : ∀ g ∈ h.generators.val, TcpProof.Host.Good g
  declared : node.id.val < x.image.nodes.val.length
  /-- The flow has one sender here. -/
  single : ∀ (position q : Usize) g k, h.generators.val[position.val]? = some g →
    Finds t node.state_slot.val g.flow q → h.generators.val[q.val]? = some k → q = position
  /-- No other host sends the flow. -/
  sole : ∀ g ∈ h.generators.val, ∀ (j : Nat) h', t.states.val[j]? = some h' → j ≠ node.state_slot.val →
    ∀ g' ∈ h'.generators.val, g'.flow ≠ g.flow
  /-- An id that was never given out has no HPCC record and no SACK blocks. -/
  unused : ∀ id, id % x.image.nodes.val.length = node.id.val → h.next_payload_seq.val ≤ id / x.image.nodes.val.length →
    SwitchArm.recordIn (HostArm.recordsOf h.pfc) id = none ∧ SwitchArm.replyIn (HostArm.optionsOf h.tcp_receivers) id = none ∧
    SwitchArm.replyIn (HostArm.bitmapsOf h.swift_receivers) id = none

/-- A sender whose timer is due has data in flight, by what the run says of it. -/
theorem flying_of {sel : Option roce_selective.HostSelectiveRoceState} {a : event.Event} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} (counted : HostArm.Counted sel g) (kind : g.kind = .Tcp s) (due : fires a g = true) :
    Flying s g := by
  obtain ⟨T, _⟩ := (TcpCounts.counted_tcp kind).mp counted
  refine ⟨T.sent, ?_⟩
  cases armed : s.active_timer with
  | none => unfold fires at due; rw [kind] at due; simp [armed] at due
  | some timer => exact (T.timer timer armed).1

/-- A sender with a due timer is not done. -/
theorem busy_of {sel : Option roce_selective.HostSelectiveRoceState} {a : event.Event} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} (counted : HostArm.Counted sel g) (kind : g.kind = .Tcp s) (due : fires a g = true) :
    ¬HostArm.Idle g := fun idle => by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind).mp counted
  have := T.within
  have := done idle
  cases armed : s.active_timer with
  | none => unfold fires at due; rw [kind] at due; simp [armed] at due
  | some timer => have := (T.timer timer armed).1; omega

/-- A timeout keeps the kind of the controller. -/
theorem mode_timeout {c c' : tcp.TcpCongestionControl} {flight high : Nat}
    (same : TcpProof.controlOf c' = (TcpProof.controlOf c).timeout flight high) :
    TcpProof.mode c' = TcpProof.mode c := by
  cases c <;> cases c' <;> first | rfl | cases same

/-- A sender that lost its timer keeps what the run says of it. -/
theorem expired_counted {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} {c : tcp.TcpCongestionControl} {rto : U64} {e : image.TcpTimerState}
    (counted : HostArm.Counted sel g) (kind : g.kind = .Tcp s) (armed : s.active_timer = some e)
    (back : rto.val = TcpSpec.backoff e.rto_ns.val) (valid : TcpProof.Host.Valid (expired s c rto))
    (mode : TcpProof.mode c = TcpProof.mode s.control) :
    HostArm.Counted sel { g with kind := .Tcp (expired s c rto) } ∧
      HostArm.fixedOf { g with kind := .Tcp (expired s c rto) } = HostArm.fixedOf g := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind).mp counted
  refine ⟨(TcpCounts.counted_tcp (g := { g with kind := .Tcp (expired s c rto) }) (t := expired s c rto) rfl).mpr
    ⟨⟨T.within, T.sent, T.flight, ?_, fun timer at' => by simp [expired] at at', valid⟩, done⟩,
    by unfold HostArm.fixedOf; simp only [kind, expired, mode]⟩
  have some' := (T.timer e armed).2
  change 0 < rto.val
  rw [back]; unfold TcpSpec.backoff TcpSpec.maxRto; omega

/-- **A timeout, in rows.** `h2` is the host after the call. `ps` is the repeated
    segment of a due timeout, and empty for a stale one. -/
structure Moved (moves : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host → event.Event → Plan Kept → Prop)
    (gone : List scalar.SupersededTimer) (SPRAY : Bool) (sentBits : Model.SentBits) (x y : Rust) (node : image.NodeDescriptor) (a : event.Event)
    (t : scalar.HostTables) (h h2 : image.HostState) (ps : List image.PacketDescriptor) (plan : Plan Kept)
    (blank out : Children) : Prop where
  hosts : HostArm.hosts sentBits y = (HostArm.hosts sentBits x).set node.state_slot.val
    (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2)
  states : HostArm.states y.hosts = (HostArm.states x.hosts).set node.state_slot.val h2
  same : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.superseded_timers.val = x.superseded_timers.val ++ gone
  /-- With spraying each new packet gets its path. -/
  injects : DrawsAll x y (drawing SPRAY ps)
  /-- The repeated segment is injected once more, and nothing else is recorded. -/
  books : Completion.Wrote (ps.map .sourced) x y
  tables : y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders
  port : h2.in_service = h.in_service ∧ h2.departed_packets = h.departed_packets ∧ h2.pfc = h.pfc ∧
    HostArm.optionsOf h2.tcp_receivers = HostArm.optionsOf h.tcp_receivers ∧ h2.swift_receivers = h.swift_receivers
  store : Inv y.packets
  distinct : (ps.map (·.id.val)).Nodup
  absent : ∀ p ∈ ps, entries x p.id.val = none
  enters : ∀ p ∈ ps, entries y p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩
  kept : ∀ q, q ∉ ps.map (·.id.val) → entries y q = entries x q
  /-- No packet gets a saved length. -/
  lengths : SwitchArm.saved y.packets = SwitchArm.saved x.packets
  data : ∀ p ∈ ps, p.ecn_marked = false ∧ kindOf p.kind = .data ∧ sends h p.flow = true
  numbered : ∀ p ∈ ps, p.id.val % x.image.nodes.val.length = node.id.val ∧
    h.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
    p.id.val / x.image.nodes.val.length < h2.next_payload_seq.val
  grows : h.next_payload_seq.val ≤ h2.next_payload_seq.val
  join : plan.join = ⟨false, ps.map (·.id.val), [], [], h2.queue.contents.map (·.val)⟩
  order : (h2.queue.contents.map (·.val)).Perm (h.queue.contents.map (·.val) ++ ps.map (·.id.val))
  does : moves (Model.decode (R := SwitchArm.Role Kept) (k := .host) (fun q => (entries x q).map SwitchArm.resident)
    (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)) a plan
  /-- The senders keep what the run says of them. -/
  renewed : HostArm.Renewed (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h).rest
    (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2).rest
  flag : y.has_selective_roce = x.has_selective_roce
  form : HostArm.tabled y.hosts = HostArm.tabled x.hosts
  logs : TcpLedger.Logs h x.tcp_sent_segments y.tcp_sent_segments ps
  adds : TcpLedger.Adds x.tcp_sent_segments y.tcp_sent_segments ps
  wake : h2.tx_ready_pending = plan.wake
  rest : (HostArm.row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2).rest = plan.rest
  waiting : plan.waiting = plan.join.queue.map fun q => ((entries y q).map SwitchArm.resident).map Model.Resident.seen
  sent : ∃ rows, Batch a h.next_origin_seq blank rows h2.next_origin_seq out ∧
    rows.map Recorded.wire = emits a h.next_origin_seq.val plan.ops ∧
    ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout ∨
        row.event.kind = .PacingTimer ∧ ∃ e ∈ HostArm.tickersOf (HostArm.scores h.tcp_receivers), row.event.payload = e.2)

/-- What a stored packet shows, on both sides. -/
theorem shows_seen (x : Rust) (p : event.PayloadId) :
    (StoreProof.storeView x.packets p.val).map shows =
      ((entries x p.val).map SwitchArm.resident).map Model.Resident.seen := by
  simp only [entries, StoreProof.specOf, Option.map_map]
  cases StoreProof.storeView x.packets p.val <;> rfl

/-- A new packet without a record leaves the shown records as they were. -/
theorem shown_more {V : Type} {f : Nat → Option V} {q l : List Nat} {p : Nat} (perm : q.Perm (l ++ [p])) (none' : f p = none) :
    (fun o => if o ∈ q then f o else none) = fun o => if o ∈ l then f o else none := by
  funext o
  by_cases was : o ∈ l
  · rw [ite_eq_left was, ite_eq_left (perm.mem_iff.mpr (List.mem_append_left _ was))]
  · rw [ite_eq_right was]
    split
    · rename_i now
      obtain rfl := List.mem_singleton.mp ((List.mem_append.mp (perm.mem_iff.mp now)).resolve_left was)
      exact none'
    · rfl

/-- **The host between the plan of a due timer and its installation.** `h'` is the host after the plan, `p` the packet that it sends again,
    and `after` its private rest. Both ways of a timeout give this. -/
structure Planned (sentBits : Model.SentBits) (x w : Rust) (node : image.NodeDescriptor) (a : event.Event) (t : scalar.HostTables)
    (h h' : image.HostState) (p : image.PacketDescriptor) (timer : Option image.TcpTimerState) (after : Kept) : Prop where
  state : ∃ states transitions sent, w = { x with
    hosts := retable x.hosts { t with states := states }, tcp_transitions := transitions, tcp_sent_segments := sent } ∧
    states.val = t.states.val.set node.state_slot.val h'
  /-- The plan does not write the port of the host. -/
  frame : h'.queue = h.queue ∧ h'.in_service = h.in_service ∧ h'.tx_ready_pending = h.tx_ready_pending ∧
    h'.next_origin_seq = h.next_origin_seq ∧ h'.pfc = h.pfc ∧ h'.departed_packets = h.departed_packets ∧
    HostArm.optionsOf h'.tcp_receivers = HostArm.optionsOf h.tcp_receivers ∧ h'.swift_receivers = h.swift_receivers
  numbered : p.id.val % x.image.nodes.val.length = node.id.val ∧ h.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
    p.id.val / x.image.nodes.val.length < h'.next_payload_seq.val
  data : p.ecn_marked = false ∧ kindOf p.kind = .data ∧ sends h p.flow = true
  /-- The other hosts do not send the flow, so they keep their rows. -/
  others : ∀ (j : Nat) h0, t.states.val[j]? = some h0 → j ≠ node.state_slot.val →
    HostArm.row sentBits t.indices.val w.tcp_sent_segments x.image j h0 = HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image j h0
  rest : ∀ q pending seq,
    SwitchArm.shown (q.contents.map (·.val)) (HostArm.recordsOf h'.pfc) =
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc) →
    SwitchArm.visible (q.contents.map (·.val)) (HostArm.optionsOf h'.tcp_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers) →
    SwitchArm.visible (q.contents.map (·.val)) (HostArm.bitmapsOf h'.swift_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers) →
    restOf sentBits x w.tcp_sent_segments t node.state_slot.val { h' with queue := q, tx_ready_pending := pending, next_origin_seq := seq } = after
  renewed : ∀ q pending seq, HostArm.Renewed (restOf sentBits x x.tcp_sent_segments t node.state_slot.val h)
    (restOf sentBits x w.tcp_sent_segments t node.state_slot.val { h' with queue := q, tx_ready_pending := pending, next_origin_seq := seq })
  logs : TcpLedger.Logs h x.tcp_sent_segments w.tcp_sent_segments [p]
  adds : TcpLedger.Adds x.tcp_sent_segments w.tcp_sent_segments [p]
  does : ∀ ready,
    let input := Model.decode (R := SwitchArm.Role Kept) (k := .host) (fun q => (entries x q).map SwitchArm.resident)
      (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)
    Woken input a p ready → Timeouts input a (entering input a after p timer ready)

/-- **The installation of a plan of one packet, in rows.** -/
theorem Planned.moved {SPRAY : Bool} {sentBits : Model.SentBits} {x w y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h h' : image.HostState} {p : image.PacketDescriptor} {after' : Kept}
    {plan : scalar.TcpSendPlan} {blank out : Children} (P : Planned sentBits x w node a t h h' p plan.timer after')
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (inv : Inv x.packets)
    (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = a.target)
    (R : Ready x node a t h) (one : plan.packets.val = [p])
    (old : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = node.id.val →
      p.val / x.image.nodes.val.length < h.next_payload_seq.val)
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY w node a plan blank = ok (.Ok (), y, out)) :
    ∃ h2 p plan, Moved Timeouts [] SPRAY sentBits x y node a t h h2 [p] plan blank out := by
  obtain ⟨⟨states, transitions, sent, eqW, set⟩, ⟨queue, busy, woken, cursor, link, gone, live, ends⟩, named, data, others, rest, renewed, logs, adds, does⟩ := P
  have fits := (List.getElem?_eq_some_iff.mp hostAt).1
  subst eqW
  let mid : Rust := { x with
    hosts := retable x.hosts { t with states := states }, tcp_transitions := transitions, tcp_sent_segments := sent }
  obtain ⟨q, ready, pending, seq, rows, ⟨packets, states', sprayer, ⟨summary, observed, departures, mechanism, eqY⟩, set'⟩,
      inv', after, absent, lengths, injects, books, order, wake, batch, wires, all⟩ :=
    installs_one (x := mid) (t := { t with states := states }) (h := h') whole (tableOf_retable _ _)
      (by change states.val[_]? = _; rw [set, List.getElem?_set_self fits]) owner inv one run
  have after : entries y = (entries x).put p.id.val ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩ := after
  have absent : entries x p.id.val = none := absent
  have hostsY : y.hosts = retable x.hosts { t with states := states' } := by rw [eqY]; exact retable_retable ..
  have tablesY : y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders := by
    rw [eqY]; exact ⟨rfl, rfl⟩
  have sameY : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.superseded_timers.val = x.superseded_timers.val ++ [] := by rw [eqY]; exact ⟨rfl, rfl, rfl, (List.append_nil _).symm⟩
  have injects : DrawsAll x y (drawing SPRAY [p]) := injects.before rfl rfl
  have ledgerY : y.tcp_sent_segments = sent := by rw [eqY]
  have flagY : y.has_selective_roce = x.has_selective_roce := by rw [eqY]
  clear eqY run
  rw [queue] at order
  rw [busy, woken] at wake
  rw [cursor] at batch wires
  -- The new id has no HPCC record and no SACK blocks, so the queue shows the same ones.
  have perm : (q.contents.map (·.val)).Perm (h.queue.contents.map (·.val) ++ [p.id.val]) := by
    refine (List.Perm.map _ (order ▸ placed_perm _ _ _ _)).trans ?_
    exact (List.perm_append_singleton _ _).symm
  have records : SwitchArm.shown (q.contents.map (·.val)) (HostArm.recordsOf h'.pfc) =
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc) := by
    rw [link]
    exact shown_more perm (R.unused _ named.1 named.2.1).1
  have options : SwitchArm.visible (q.contents.map (·.val)) (HostArm.optionsOf h'.tcp_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers) := by
    rw [live]
    exact shown_more perm (R.unused _ named.1 named.2.1).2.1
  have bitmaps : SwitchArm.visible (q.contents.map (·.val)) (HostArm.bitmapsOf h'.swift_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers) := by
    rw [ends]
    exact shown_more perm (R.unused _ named.1 named.2.1).2.2
  have rest := rest q pending seq records options bitmaps
  have renewed := renewed q pending seq
  -- The place of the new packet, from what the waiting packets show.
  have away : ∀ o ∈ h.queue.contents, o.val ≠ p.id.val := by
    intro o mem same'
    have := old o mem (by rw [same']; exact named.1)
    rw [same'] at this; omega
  have stay : ∀ o ∈ h.queue.contents, entries y o.val = entries x o.val := fun o mem => by
    rw [after]; simp [StoreSpec.Map.put, away o mem]
  have look : h.queue.contents.map (fun o => (StoreProof.storeView y.packets o.val).map shows) =
      (h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen := by
    rw [List.map_map]
    exact List.map_congr_left fun o mem => by rw [shows_seen]; simp only [Function.comp, stay o mem]
  have here : ((entries y p.id.val).map SwitchArm.resident).map Model.Resident.seen =
      some (some a.key.time_ns.val, { p with ecn_marked := false }) := by
    rw [after]; simp [StoreSpec.Map.put, SwitchArm.resident, Model.Resident.seen]
  have most := place_le (fun i => StoreProof.storeView y.packets i.val) p a.key.time_ns h.queue.contents
  unfold placed at order
  rw [place_spot, look] at order most
  generalize shown : ((h.queue.contents.map (·.val)).map fun o =>
    ((entries x o).map SwitchArm.resident).map Model.Resident.seen) = waits at order most look
  have contents : q.contents.map (·.val) =
      (h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns waits) p.id.val := by
    rw [order, List.map_insertIdx]
  have peek : fifo.head q = ok q.contents.head? := TcpSend.head_read q
  have woke := same (wake.symm.trans (TcpProof.Host.wake fifo q h.in_service h.tx_ready_pending _ peek))
  simp only [Prod.mk.injEq] at woke
  obtain ⟨readyIs, pendingIs⟩ := woke
  let h2 : image.HostState := { h' with queue := q, tx_ready_pending := pending, next_origin_seq := seq }
  have tableY : states'.val = t.states.val.set node.state_slot.val h2 := by
    rw [set']; change states.val.set _ _ = _; rw [set, List.set_set]
  have woke : Woken (Model.decode (R := SwitchArm.Role Kept) (k := .host) (fun q => (entries x q).map SwitchArm.resident)
      (HostArm.row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)) a p ready := by
    change ready.map (·.val) = wakes (h.in_service.map (·.val)).toList h.tx_ready_pending
      ((h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns _) p.id.val)
    change ready.map (·.val) = wakes _ _ ((h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns
      ((h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen)) p.id.val)
    rw [shown, ← contents, readyIs]
    unfold wakes TcpProof.Host.ready
    cases h.in_service <;> cases h.tx_ready_pending <;> simp [List.head?_map]
  refine ⟨h2, p, _,
    { hosts := ?_, states := by rw [hostsY, states_retable, table_states table]; exact tableY, same := sameY, injects := injects, books := books.frame rfl rfl, tables := tablesY
      port := ⟨busy, gone, link, live, ends⟩, store := inv', distinct := by simp
      absent := by simpa using absent
      enters := by rw [after]; simp [StoreSpec.Map.put]
      kept := fun o away => by rw [after]; simp only [List.map_cons, List.map_nil, List.mem_singleton] at away; simp [StoreSpec.Map.put, away]
      lengths := lengths, data := by simpa using data
      numbered := by simpa using named, grows := by change _ ≤ h'.next_payload_seq.val; omega, join := ?_, order := ?_
      does := does ready woke
      renewed := by rw [ledgerY, sameY.2.1]; exact renewed
      flag := flagY, form := by rw [hostsY]; exact tabled_retable table, logs := by rw [ledgerY]; exact logs
      adds := by rw [ledgerY]; exact adds
      wake := ?_, rest := ?_, waiting := ?_, sent := ⟨rows, batch, wires, fun row mem => ⟨(all row mem).1, (all row mem).2.1, (all row mem).2.2.imp_right .inl⟩⟩ }⟩
  · unfold HostArm.hosts
    rw [hostsY, states_retable, indices_retable, table_states table, table_indices table, ledgerY, sameY.2.1]
    simp only [tableY]
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases at' : node.state_slot.val = j
    · subst at'; simp [fits]
    · simp only [at', ite_false]
      cases other : t.states.val[j]? with
      | none => rfl
      | some h0 => exact congrArg some (others j h0 other (Ne.symm at'))
  · change _ = (⟨false, [p.id.val], [], [], q.contents.map (·.val)⟩ : Join)
    rw [contents, ← shown]; rfl
  · change (q.contents.map (·.val)).Perm _
    rw [contents]
    exact (List.perm_insertIdx _ _ (by simpa using most)).trans (List.perm_append_singleton _ _).symm
  · exact pendingIs.trans (by rw [readyIs]; rfl)
  · rw [ledgerY, sameY.2.1]; exact rest
  · change List.insertIdx ((h.queue.contents.map (·.val)).map fun o =>
        ((entries x o).map SwitchArm.resident).map Model.Resident.seen) (spot p a.key.time_ns
      ((h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen)) _ =
      ((h.queue.contents.map (·.val)).insertIdx (spot p a.key.time_ns
        ((h.queue.contents.map (·.val)).map fun o => ((entries x o).map SwitchArm.resident).map Model.Resident.seen))
        p.id.val).map _
    rw [List.map_insertIdx, here]
    congr 1
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun o mem => by simp only [Function.comp, stay o mem]

/-- **A due timer without a SACK row gives such a plan.** -/
theorem Due.planned {sentBits : Model.SentBits} {x w : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h : image.HostState} {position : Usize} {g g' : image.FlowGeneratorState}
    {hit : TcpProof.Host.Hit} {plan : scalar.TcpSendPlan}
    (whole : x.local_node = none) (hostAt : t.states.val[node.state_slot.val]? = some h) (owner : node.id = a.target)
    (R : Ready x node a t h) (D : Due x w node a t h position g g' hit plan) (plain : scalar.sack.expired h a = ok none)
    (boards : HostArm.Boarded h.generators.val (HostArm.scores h.tcp_receivers)) (counted : ∀ g ∈ h.generators.val, HostArm.Counted h.roce_selective g)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) :
    ∃ h' p after, plan.packets.val = [p] ∧ Planned sentBits x w node a t h h' p plan.timer after := by
  have member := List.mem_of_getElem? D.sender
  obtain ⟨s, h', kind, flow, P, choice, nodes, g2, S⟩ := D.repeats whole hostAt (fun q k => R.single position q g k D.sender)
    (fun s kind => flying_of (counted g member) kind D.due)
  obtain ⟨p, one⟩ := List.length_eq_one_iff.mp P.one
  obtain ⟨i, resends⟩ := D.resends (sentBits := sentBits) flow P S sorted one
  have adds := TcpLedger.recorded_adds P.noted
  rw [show plan.packets.deref.val = plan.packets.val from by simp [alloc.vec.Vec.deref]] at adds
  obtain ⟨c, rto, u, timer, nodes', emitted, sourced, n, _, _, count, _, planned, _, _, _, _, generators, eq⟩ := P.step
  have inside : p ∈ plan.packets.val := by rw [one]; exact List.mem_singleton_self p
  have small : node.id.val < x.image.nodes.val.length := R.declared
  have named := (numbered planned (by change node.id.val < nodes'.val; omega)).2 p.id.val
    (List.mem_map_of_mem inside)
  change p.id.val % nodes'.val = node.id.val ∧ h.next_payload_seq.val ≤ p.id.val / nodes'.val ∧
    p.id.val / nodes'.val < h'.next_payload_seq.val at named
  rw [count] at named
  obtain ⟨aside, sortedY⟩ := P.aside sorted
  -- The sender keeps its counters, its size and its MSS. No sender that is done has a timer.
  obtain ⟨s0, e, c0, rto0, kind0, armed, _, _, _, eqG, back, control, valid⟩ := D.shrinks.effect
  obtain ⟨one', same'⟩ := expired_counted (c := c0) (counted g member) kind0 armed back valid (mode_timeout control)
  rw [← eqG] at one' same'
  have selective : h'.roce_selective = h.roce_selective := by rw [eq]
  have stages : h'.stages = h.stages := by rw [eq]
  have port : h'.pfc = h.pfc := by rw [eq]
  have tables : h'.tcp_receivers = h.tcp_receivers := by rw [eq]
  have replies : h'.roce_receivers = h.roce_receivers ∧ h'.swift_receivers = h.swift_receivers := by rw [eq]; exact ⟨rfl, rfl⟩
  refine ⟨h', p, _, one,
    { state := P.state, frame := by rw [eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, numbered := named, data := ?_
      others := fun j h0 other ne => TcpLedger.row_kept aside (R.sole g member j h0 other ne) _ _ _
      rest := fun q pending seq records options => P.rest (sentBits := sentBits) (y := x) (p := p) D.sender ⟨q, pending, seq, rfl⟩ records options
      renewed := fun q pending seq => ?_, logs := ?_, adds := by rw [← one]; exact adds
      does := fun ready wakes => .due (o := ⟨h'.generators, h'.next_payload_seq, h'.sourced_packets,
        TcpLedger.slice (sends h) w.tcp_sent_segments, p, plan.timer⟩) (ready := ready) (expired_erase plain) (owner ▸ resends) wakes }⟩
  · obtain ⟨unmarked, header, kindP⟩ := planned_data planned p inside
    simp only [kindP, unmarked]
    exact ⟨trivial, rfl, List.any_eq_true.mpr ⟨g, member, by simp [TcpLedger.planned_flow planned p inside]⟩⟩
  · clear eq
    obtain ⟨two, same''⟩ := TcpCounts.prepared one' S.prepares
    have wrote : h'.generators.val = h.generators.val.set position.val g2 := by rw [S.stores, List.set_set]
    refine .sends (fun i g0 at' idle => ?_) (fun _ k inside => ?_) ?_ ?_ rfl ?_
      (fun i g0 g1 at' now ⟨t, kind⟩ => ?_)
      (.still (by change h'.generators.val.map HostArm.standing = h.generators.val.map HostArm.standing
                  rw [wrote]; exact HostArm.set_view D.sender _ (HostArm.standing_plain (same''.trans same') (by unfold HostArm.grid; rw [kind0])))
        (by change HostArm.waitingOf (HostArm.unrecorded h'.pfc) = HostArm.waitingOf (HostArm.unrecorded h.pfc); rw [port])
        fun n round => by change HostArm.turnsOf n (HostArm.unrecorded h'.pfc) = true; rw [port]; exact round)
      (fun agree => by
        change HostArm.Boarded h.generators.val (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) at agree
        change HostArm.Boarded h'.generators.val (HostArm.scores (HostArm.withoutOptions h'.tcp_receivers))
        rw [HostArm.scores_withoutOptions] at agree ⊢
        rw [tables, wrote]
        exact agree.write D.sender (same''.trans same') fun _ _ => .inr (unexpired plain member D.due)) (.of stages) (.still (congrArg (·.val) stages) rfl)
      (by change HostArm.tickersOf (HostArm.scores (HostArm.withoutOptions h'.tcp_receivers)) = HostArm.tickersOf (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)); rw [tables])
      (by change (HostArm.scores (HostArm.withoutOptions h'.tcp_receivers)).isSome =
            (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)).isSome
          rw [tables])
    · have ne : position.val ≠ i := by
        rintro rfl
        obtain rfl := Option.some.inj (D.sender.symm.trans at')
        obtain ⟨T, done⟩ := (TcpCounts.counted_tcp kind0).mp (counted _ member)
        exact absurd ((T.timer e armed).1) (Nat.not_lt.mpr (T.within.trans (done idle)))
      refine ⟨g0, ?_, rfl, idle⟩
      change h'.generators.val[i]? = _
      rw [wrote, List.getElem?_set_ne ne]; exact at'
    · change HostArm.Counted h'.roce_selective k
      rw [selective]
      have inside : k ∈ h'.generators.val := inside
      rw [wrote] at inside
      rcases List.mem_or_eq_of_mem_set inside with old' | rfl
      · exact counted k old'
      · exact two
    · change h'.generators.val.map HostArm.fixedOf = h.generators.val.map HostArm.fixedOf
      rw [wrote]; exact HostArm.set_view D.sender _ (same''.trans same')
    · exact congrArg HostArm.recorded selective
    · change HostArm.receiversOf (HostArm.erase _) = HostArm.receiversOf (HostArm.erase _)
      unfold HostArm.receiversOf HostArm.erase
      simp only [tables, replies.1, replies.2]
    · change h'.generators.val[i]? = _ at now
      rw [wrote] at now
      by_cases here : position.val = i
      · subst here
        obtain rfl := Option.some.inj (D.sender.symm.trans at')
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp D.sender).1] at now
        obtain rfl := Option.some.inj now
        refine .plain (by
          change ¬HostArm.WithBbr (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) _
          rw [HostArm.scores_withoutOptions]; exact boards.free member kind0 (unexpired plain member D.due)) (congrArg Prod.fst (same''.trans same'))
          (fun unsent => ?_) (fun grows old => ?_)
        · obtain ⟨T, _⟩ := (TcpCounts.counted_tcp kind0).mp (counted _ member)
          have := (T.timer e armed).1
          have := unsent.2 _ kind0
          omega
        · obtain ⟨old', over⟩ := TcpIssued.lapsed D.shrinks old
          obtain ⟨t', kind'⟩ : ∃ t, g'.kind = .Tcp t := ⟨_, by rw [eqG]⟩
          have := TcpIssued.planned (x := { node := node.id, nodes := nodes, flow := hit.1, now := a.key.time_ns })
            (by change node.id.val < nodes.val; rw [S.counts]; exact small) kind' (TcpIssued.unreserved over) grows
            (by change HostArm.IdsIssued nodes.val _ _; rw [S.counts]; exact old') S.prepares
          change HostArm.IdsIssued nodes.val _ _ at this
          rw [S.counts] at this; exact this
      · rw [List.getElem?_set_ne here] at now
        obtain rfl := Option.some.inj (at'.symm.trans now)
        exact .same
  · intro within
    obtain ⟨t1, kind1, total1⟩ := TcpCounts.same_total same' kind0
    have old := within position.val g s0 D.sender kind0
    have new := TcpCounts.plans (l := x.tcp_sent_segments) (flow := g.flow) one' kind1 (total1 ▸ old) (flow ▸ S.chooses)
      S.prepares
    rw [total1] at new
    exact .inr ⟨position.val, g, s0, D.sender, kind0, aside, sortedY,
      TcpLedger.recorded_within old (fun p mem => new p (by simpa [alloc.vec.Vec.deref] using mem)) P.noted,
      fun q mem => by
        have mem : q ∈ plan.packets.val := by rw [one]; exact mem
        exact ⟨TcpLedger.planned_flow planned q mem, new q mem, busy_of (counted g member) kind0 D.due⟩⟩

/-- **A due timer of a sender with a SACK row gives such a plan.** The ledger of sent segments does not change: a SACK sender keeps its
    segments in its scoreboard. -/
theorem SackDue.planned {sentBits : Model.SentBits} {x w : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h : image.HostState} {flow : event.FlowId} {plan : scalar.TcpSendPlan}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (hostAt : t.states.val[node.state_slot.val]? = some h)
    (owner : node.id = a.target) (R : Ready x node a t h) (D : SackDue x w node a h flow plan)
    (counted : ∀ g ∈ h.generators.val, HostArm.Counted h.roce_selective g)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) :
    ∃ h' p after, plan.packets.val = [p] ∧ Planned sentBits x w node a t h h' p plan.timer after := by
  obtain ⟨position, h', nodes, step, g, g', s, m, s', z, p, rfl, count, L, own, due, ⟨i', index, found⟩, states, eqW, set⟩ :=
    D.lapsed whole table hostAt R.single R.good
  have small : node.id.val < x.image.nodes.val.length := R.declared
  have member := List.mem_of_getElem? L.sender
  have old := counted g member
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp L.kind).mp old
  obtain ⟨e, armed, _⟩ := armed_of L.kind due
  have busy := (T.timer e armed).1
  have free : ¬HostArm.WithBbr (HostArm.scores h.tcp_receivers) flow := fun on => by
    have := (HostArm.paced_probe whole (by rw [table_states table]; exact hostAt) D.free).mpr on
    cases this
  obtain ⟨two, same'⟩ := L.counted old
  have id' : p.id.val = node.id.val + nodes.val * h.next_payload_seq.val := L.carries.1
  have used := L.used
  have ledgerW : w.tcp_sent_segments = x.tcp_sent_segments := by rw [eqW]
  have flowP : p.flow = g.flow := L.carries.2.1.trans own.symm
  obtain ⟨host, senders, gens, cursor, sourced, rows, wrote, eq⟩ := L.frame
  have generators : h'.generators.val = h.generators.val.set position.val g' := by rw [eq]; exact wrote
  have receivers : HostArm.tcpRows h'.tcp_receivers = HostArm.tcpRows h.tcp_receivers := by rw [eq, rows]; rfl
  have others : h'.roce_receivers = h.roce_receivers ∧ h'.swift_receivers = h.swift_receivers ∧ h'.roce_selective = h.roce_selective ∧
      h'.stages = h.stages ∧ h'.pfc = h.pfc := by rw [eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨roce, swift, selective, stages, port⟩ := others
  have flows : sends h' = sends h := by
    funext f
    unfold sends
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true, generators]
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp L.sender
    constructor
    · rintro ⟨k, mem, is⟩
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact ⟨k, old, is⟩
      · exact ⟨g, member, by rw [← is, L.flow]⟩
    · rintro ⟨k, mem, is⟩
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      by_cases here : position.val = j
      · subst here
        exact ⟨g', List.mem_set fits _, by rw [← is, at', L.flow]⟩
      · exact ⟨_, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne here]; exact List.getElem?_eq_getElem inside⟩, is⟩
  refine ⟨h', p, { restOf sentBits x x.tcp_sent_segments t node.state_slot.val h with state := HostArm.erase h' }, L.one,
    { state := ⟨states, x.tcp_transitions, x.tcp_sent_segments, by rw [eqW], set⟩
      frame := by rw [eq, rows]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      numbered := ?_, data := ?_, others := fun j h0 _ _ => by rw [ledgerW]
      rest := fun q pending seq records options bitmaps => ?_, renewed := fun q pending seq => ?_, logs := ?_
      adds := by rw [ledgerW]; exact .refl _ _
      does := fun ready wakes => .repairs (ready := ready) (by
          change ¬HostArm.WithBbr (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) _
          rw [HostArm.scores_withoutOptions]; exact free)
        ⟨expired_erase D.found, index, found, count, owner ▸ L.erased, L.one⟩ wakes }⟩
  · rw [id', count, Nat.add_comm, Nat.mul_comm]
    have div : idOf x.image.nodes.val.length node.id.val h.next_payload_seq.val / x.image.nodes.val.length = _ := idOf_div small
    unfold idOf at div
    exact ⟨idOf_mod small, div.ge, by rw [div]; omega⟩
  · obtain ⟨_, _, unmarked, _, header, kindP, _⟩ := L.carries
    simp only [kindP, unmarked]
    exact ⟨trivial, rfl, List.any_eq_true.mpr ⟨g, member, by simp [flowP]⟩⟩
  · rw [ledgerW]
    unfold restOf HostArm.row
    dsimp only
    rw [show SwitchArm.shown (q.contents.map (·.val)) (HostArm.recordsOf h'.pfc) = _ from records,
      show SwitchArm.visible (q.contents.map (·.val)) (HostArm.optionsOf h'.tcp_receivers) = _ from options,
      show SwitchArm.visible (q.contents.map (·.val)) (HostArm.bitmapsOf h'.swift_receivers) = _ from bitmaps]
    exact congrArg (fun f => (⟨HostArm.erase h', t.indices.val[node.state_slot.val]?, x.tcp_sent_segments.entries.filter fun e => f e.1, x.image,
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc),
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers),
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers)⟩ : Kept)) flows
  · rw [ledgerW]
    refine .sends (fun i g0 at' idle => ?_) (fun _ k inside => ?_) ?_ ?_ rfl ?_
      (fun i g0 g1 at' now ⟨t, kind⟩ => ?_)
      (.still (by change h'.generators.val.map HostArm.standing = h.generators.val.map HostArm.standing
                  rw [generators]; exact HostArm.set_view L.sender _ (HostArm.standing_plain same' (by unfold HostArm.grid; rw [L.kind])))
        (by change HostArm.waitingOf (HostArm.unrecorded h'.pfc) = HostArm.waitingOf (HostArm.unrecorded h.pfc); rw [port])
        fun n round => by change HostArm.turnsOf n (HostArm.unrecorded h'.pfc) = true; rw [port]; exact round)
      (fun agree => by
        change HostArm.Boarded (HostArm.erase h).generators.val (HostArm.scores (HostArm.erase h).tcp_receivers) at agree
        change HostArm.Boarded (HostArm.erase h').generators.val (HostArm.scores (HostArm.erase h').tcp_receivers)
        obtain ⟨table', _, _, b, mode, _, _, row⟩ := TcpTimeout.found D.found
        obtain ⟨r, own', _, pre⟩ := (Boards.boarded agree).takes (position := position) (input := .Expiry)
          (src := { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns })
          (HostArm.sacked_sender.mpr ⟨_, b, by simp only [HostArm.erase, HostArm.scores_withoutOptions, mode]; rfl, row⟩) L.sender own L.kind T.valid
          (by obtain ⟨e', armed', at''⟩ := armed_of L.kind due
              change OnSpec.Sack.deadline s = some a.key.time_ns.val
              rw [OnSpec.Sack.deadline, armed', ← at'']; rfl)
        obtain ⟨o, kept, W⟩ := OnSpec.Sack.step_spec pre L.erased
        have gens : (HostArm.erase h').generators.val = (HostArm.erase h).generators.val.set position.val o.gen := by
          rw [W.frame]; exact alloc.vec.Vec.set_val_eq ..
        rw [gens]
        refine agree.stepped pre W rfl (own' ▸ L.sender) (fun j k at3 same3 => ?_) (by
          change ¬HostArm.WithBbr (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) _
          rw [HostArm.scores_withoutOptions]; exact free)
        have fits := (List.getElem?_eq_some_iff.mp at3).1
        have small : j ≤ Usize.max := by have := h.generators.property; change j < h.generators.val.length at fits; omega
        have here : (Usize.ofNatCore j (by scalar_tac)).val = j := Usize.ofNatCore_val_eq ..
        have := R.single (Usize.ofNatCore j (by scalar_tac)) position k g (by rw [here]; exact at3) (same3 ▸ ⟨i', index, found⟩) L.sender
        rw [this, here]) (.of stages) (.still (congrArg (·.val) stages) rfl)
      (by
        change HostArm.tickersOf (HostArm.scores (HostArm.withoutOptions h'.tcp_receivers)) = HostArm.tickersOf (HostArm.scores (HostArm.withoutOptions h.tcp_receivers))
        rw [eq, rows]; rfl)
      (by change (HostArm.scores (HostArm.withoutOptions h'.tcp_receivers)).isSome =
            (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)).isSome
          rw [eq, rows]; rfl)
    · have ne : position.val ≠ i := by
        rintro rfl
        obtain rfl := Option.some.inj (L.sender.symm.trans at')
        exact busy_of old L.kind due idle
      refine ⟨g0, ?_, rfl, idle⟩
      change h'.generators.val[i]? = _
      rw [generators, List.getElem?_set_ne ne]; exact at'
    · change HostArm.Counted h'.roce_selective k
      rw [selective]
      have inside : k ∈ h'.generators.val := inside
      rw [generators] at inside
      rcases List.mem_or_eq_of_mem_set inside with old' | rfl
      · exact counted k old'
      · exact two
    · change h'.generators.val.map HostArm.fixedOf = h.generators.val.map HostArm.fixedOf
      rw [generators]; exact HostArm.set_view L.sender _ same'
    · exact congrArg HostArm.recorded selective
    · change HostArm.receiversOf (HostArm.erase _) = HostArm.receiversOf (HostArm.erase _)
      unfold HostArm.receiversOf HostArm.erase
      simp only [HostArm.tcpRows_withoutOptions, receivers, roce, swift]
    · change h'.generators.val[i]? = _ at now
      rw [generators] at now
      by_cases here : position.val = i
      · subst here
        obtain rfl := Option.some.inj (L.sender.symm.trans at')
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp L.sender).1] at now
        obtain rfl := Option.some.inj now
        refine .plain (by
          change ¬HostArm.WithBbr (HostArm.scores (HostArm.withoutOptions h.tcp_receivers)) _
          rw [HostArm.scores_withoutOptions, own]; exact free) L.flow (fun unsent => ?_) (fun grows old => ?_)
        · have := unsent.2 _ L.kind
          omega
        · have := L.issued (next := h'.next_payload_seq.val) (by change node.id.val < nodes.val; rw [count]; exact small) ⟨e, armed⟩ (by omega)
            (by change HostArm.IdsIssued nodes.val _ _; rw [count]; exact old)
          change HostArm.IdsIssued nodes.val _ _ at this
          rw [count] at this; exact this
      · rw [List.getElem?_set_ne here] at now
        obtain rfl := Option.some.inj (at'.symm.trans now)
        exact .same
  · intro within
    rw [ledgerW]
    exact .inr ⟨position.val, g, s, L.sender, L.kind, .refl _ _, sorted, within position.val g s L.sender L.kind, fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨flowP, L.inside T.valid busy, busy_of old L.kind due⟩⟩

/-! ## What the plan means -/

/-- **A TCP timeout is the timeout of the specification.** If no timer of the host is
    due, nothing changes. Otherwise the first sender whose timer is due takes its
    timeout: it doubles its timer, shrinks its window by its own controller, sends
    its oldest unacknowledged segment again, opens no new window, and arms the timer.
    A sender with a SACK row takes the timeout of `SackSpec`: it marks as lost what no reply reported, and sends the first
    segment again (`Written` carries `SackSpec.Sender.onTimeout`). `flying`, `boards` and `lone` are facts about the host's state. -/
theorem Timeouts.refines {input : DaysExecutor.RoleState (Model.family (SwitchArm.Role Kept)) .host} {a : event.Event}
    {plan : Plan Kept} (does : Timeouts input a plan)
    (good : ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.Good g)
    (flying : ∀ g ∈ input.privateState.rest.state.generators.val, fires a g = true → ∀ s, g.kind = .Tcp s → Flying s g)
    (lone : ∀ (position q : Usize) g i, input.privateState.rest.state.generators.val[position.val]? = some g →
      input.privateState.rest.index = some i →
      stage_index.HostStageIndex.first_generator i.index g.flow = ok (some q, i.index) →
      q.val < input.privateState.rest.state.generators.val.length → q = position)
    (boards : Boards input.privateState.rest.state) :
    ((∀ g ∈ input.privateState.rest.state.generators.val, fires a g = false) ∧
      plan.rest = input.privateState.rest ∧ plan.join.queue = input.serviceQueue ∧ plan.ops = []) ∨
    (∃ (position : Usize) (g : image.FlowGeneratorState) (s : image.TcpGenerator) (c : tcp.TcpCongestionControl)
      (rto : U64) (u : TcpProof.Host.Sender) (timer : image.TcpTimerState) (nodes emitted n : U64)
      (ps : TcpProof.Host.Packets) (p : image.PacketDescriptor) (ready : Option event.PayloadId),
      (∀ j < position.val, ∀ g', input.privateState.rest.state.generators.val[j]? = some g' → fires a g' = false) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧ fires a g = true ∧ g.kind = .Tcp s ∧
      (∃ e, s.active_timer = some e ∧ rto.val = TcpSpec.backoff e.rto_ns.val) ∧
      TcpProof.controlOf c = (TcpProof.controlOf s.control).timeout s.bytes_in_flight.val s.next_sequence.val ∧
      nodes.val = input.privateState.rest.net.nodes.val.length ∧
      TcpProof.Host.BatchResult ⟨a.target, nodes, g.flow, a.key.time_ns⟩ (TcpProof.Host.expired s c rto)
        input.privateState.rest.state.next_payload_seq g.packets_emitted (some (s.highest_ack, n)) false u
        plan.rest.state.next_payload_seq emitted ps ∧
      ps.val = [p] ∧ plan.join.fresh = [p.id.val] ∧
      some (TcpProof.Host.clock timer) = TcpProof.Host.install ⟨a.target, nodes, g.flow, a.key.time_ns⟩ u false ∧
      plan.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val
        (TcpProof.Host.planned { g with kind := .Tcp (TcpProof.Host.expired s c rto) }
          (TcpProof.Host.armed u (some timer)) emitted false) ∧
      plan.ops = issues a (some timer) ready) ∨
    (∃ (flow : event.FlowId) (nodes : U64) (position : Usize) (rows : OnSpec.Sack.StepRows) (step : scalar.sack.Step)
      (next : image.HostState) (o : OnSpec.Sack.Output) (kept : Option image.TcpTimerState) (p : image.PacketDescriptor)
      (ready : Option event.PayloadId),
      OnSpec.Sack.expiryOf input.privateState.rest.state a = some flow ∧ nodes.val = input.privateState.rest.net.nodes.val.length ∧
      OnSpec.Sack.StepInputs ⟨a.target, nodes, flow, a.key.time_ns⟩ input.privateState.rest.state position .Expiry rows (some a.key.time_ns.val) ∧
      OnSpec.Sack.Written ⟨a.target, nodes, flow, a.key.time_ns⟩ input.privateState.rest.state position .Expiry rows (some a.key.time_ns.val)
        step next o kept ∧
      step.plan.packets.val = [p] ∧ plan.join.fresh = [p.id.val] ∧
      plan.rest = { input.privateState.rest with state := next } ∧ plan.ops = issues a step.plan.timer ready) ∨
    ∃ (flow : event.FlowId) (i : stage_index.HostStageSlot) (position : Usize) (nodes : U64) (step : scalar.host.bbr.Step) (next : image.HostState)
      (ready : Option event.PayloadId), Paces input.privateState.rest a.target a flow i position nodes step next ∧
      plan.rest = { input.privateState.rest with state := next } ∧ plan.ops = issues a step.plan.timer ready ++ step.departure.toList := by
  cases does with
  | @paced flow i position nodes step next ready R _ _ => exact .inr (.inr (.inr ⟨flow, i, position, nodes, step, next, ready, R, rfl, rfl⟩))
  | @repairs flow i position nodes step next p ready _ R _ =>
    obtain ⟨g, g', s, m, s', z, p', L⟩ := TcpTimeout.lapsed
      (fun g s at' kind => (good g (List.mem_of_getElem? at') s kind).control) R.steps
    obtain ⟨_, g0, inside, _, _, own, due, _⟩ := found R.expires
    obtain ⟨j, fits, at'⟩ := List.getElem_of_mem inside
    have small : j ≤ Usize.max := by have := input.privateState.rest.state.generators.property; omega
    have : position = Usize.ofNatCore j (by scalar_tac) := lone (Usize.ofNatCore j (by scalar_tac)) position g0 i
      (by rw [Usize.ofNatCore_val_eq, List.getElem?_eq_getElem fits, at']) R.index (own ▸ R.finds) (List.getElem?_eq_some_iff.mp L.sender).1
    subst this
    have sender := L.sender
    simp only [Usize.ofNatCore_val_eq, List.getElem?_eq_getElem fits, at', Option.some.injEq] at sender
    subst sender
    obtain ⟨rows, pre⟩ := boards.inputs (src := ⟨a.target, nodes, flow, a.key.time_ns⟩) R.expires rfl L.sender own due (good _ inside)
    obtain ⟨o, kept, W⟩ := OnSpec.Sack.step_spec pre R.steps
    exact .inr (.inr (.inl ⟨flow, nodes, _, rows, step, next, o, kept, p, ready, (OnSpec.Sack.expired_spec R.expires).symm, R.counts, pre, W, R.one, rfl, rfl, rfl⟩))
  | stale plain none =>
    obtain ⟨r, gs', run, first⟩ := TcpProof.Host.expire _ a.target a (fun g mem => good g mem)
    have eq := same (none.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨_, skipped⟩ := first
    refine .inl ⟨fun g mem => ?_, rfl, rfl, rfl⟩
    obtain ⟨j, fits, rfl⟩ := List.getElem_of_mem mem
    exact skipped j fits _ (List.getElem?_eq_getElem fits)
  | @due hit gs choice i q g1 g2 nodes plan o ready plain R _ =>
    obtain ⟨r, gs', run, first⟩ := TcpProof.Host.expire _ a.target a (fun g mem => good g mem)
    have eq := same (R.expires.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨position, g, g', skipped, sender, due, shrinks, rfl⟩ := first
    have sender : input.privateState.rest.state.generators.val[position.val]? = some g := sender
    obtain ⟨s, e, c, rto, kind, armedE, _, _, rfl, rfl, back, control, valid⟩ := shrinks.effect
    have A := flying g (List.mem_of_getElem? sender) due s kind
    obtain rfl : q = position := lone position q g i sender R.index R.finds (by
      have := (List.getElem?_eq_some_iff.mp R.sender).1
      rwa [Slice.set_val_eq, List.length_set] at this)
    obtain ⟨n, rfl⟩ := chosen R.chooses
    have values : (input.privateState.rest.state.generators.deref_mut.1.set q
        { g with kind := .Tcp (expired s c rto) }).val =
          input.privateState.rest.state.generators.val.set q.val { g with kind := .Tcp (expired s c rto) } := by
      simp only [alloc.vec.Vec.deref_mut]; exact Slice.set_val_eq _ _ _
    have at' := R.sender
    obtain rfl := Option.some.inj ((List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1).symm.trans
      ((congrArg (·[q.val]?) values.symm).trans at'))
    have one : TcpProof.Host.attempts (expired s c rto) (some (s.highest_ack, n)) false = 1 := by
      simp [TcpProof.Host.attempts, TcpProof.Host.chosen]
    have bound := g.packets_emitted.hBounds
    have inside : s.highest_ack.val < s.total_bytes.val := Nat.lt_of_lt_of_le A.unacked valid.sent
    have some' : 0 < s.bytes_in_flight.val := by
      rw [show s.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val from valid.flight]
      exact Nat.sub_pos_of_lt A.unacked
    have room := roomy (s := expired s c rto) rfl inside rfl some' R.prepares
    obtain ⟨u, tm, cursor, emitted, src, ps, ran, batch, timer, _, _, _⟩ := TcpProof.Host.prepare
      ⟨a.target, nodes, g.flow, a.key.time_ns⟩ { g with kind := .Tcp (expired s c rto) } (expired s c rto)
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets
      (some (s.highest_ack, n)) false false rfl A.bytes valid
      (fun p mem => by obtain rfl := Option.some.inj mem; exact ⟨rfl, A.unacked⟩)
      (by rw [one]; exact ⟨room.counter, fun i less => by
        obtain rfl : i = 0 := by omega
        rw [Nat.add_zero]; exact room.id⟩)
      (by rw [one]; scalar_tac)
      (by simp only [TcpProof.Host.chosen, Bool.false_eq_true, ite_false, List.length_nil, TcpProof.Host.word,
            TcpStream.word]; scalar_tac)
      (by rw [one]; exact room.total) (fun _ => room.generation)
      (fun _ => room.time)
    have eq := same (R.prepares.symm.trans ran)
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, next, _⟩ := eq
    obtain ⟨timer', rfl⟩ : ∃ timer, tm = some timer := by
      have can : TcpProof.Host.CanArm u false := (TcpProof.Host.need batch).mpr ⟨rfl, rfl, by
        simp only [TcpProof.Host.chosen, Bool.false_eq_true, ite_false, List.sum_nil, Nat.add_zero]
        exact A.unacked⟩
      have := (TcpProof.Host.installs_iff ⟨a.target, nodes, g.flow, a.key.time_ns⟩ u false).mpr can
      rw [← timer] at this
      cases tm with
      | none => simp at this
      | some clock => exact ⟨clock, rfl⟩
    refine .inr (.inl ⟨q, g, s, c, rto, u, timer', nodes, emitted, n, ps, o.packet, ready, skipped, sender, due, kind,
      ⟨e, armedE, back⟩, control, R.counts, ?_, R.one, rfl, timer, ?_, ?_⟩)
    · change TcpProof.Host.BatchResult _ _ _ _ _ _ u o.next emitted ps
      rw [next]; exact batch
    · change o.generators.val = _
      refine R.stores.trans ?_
      refine (congrArg (fun l : List image.FlowGeneratorState => l.set q.val _) values).trans ?_
      exact List.set_set ..
    · change issues a o.timer ready = _
      rw [← R.timer]

end DispatchProof.TcpTimeout
