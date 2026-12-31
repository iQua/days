import Proof.Dispatch.BbrBoards
import Proof.Dispatch.HostAlarm
import Proof.Dispatch.HostJoin
import Proof.Dispatch.Line
import Proof.Dispatch.SackBegin
import Proof.Dispatch.SackRow
import Proof.Dispatch.TcpMade

/-! # What the arrival of a packet at its source does, as a plan

`host_packet_arrival` puts the packet into the host's queue, lets the flow's source
make its next packets, and wakes an idle transmitter. `Sources` is the generator's
part and `Injects` is the plan, for the body `Queues`. Both read the host's state
only. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- A host's state in the model. -/
abbrev Source := RoleState (family (Role Kept)) .host

/-- The first generator of the flow at this host. -/
def Kept.finds (k : Kept) (flow : event.FlowId) (found : Option Usize) : Prop :=
  ∃ i, k.index = some i ∧ stage_index.HostStageIndex.first_generator i.index flow = ok (found, i.index)

/-- The transmitter is free and no wake is under way. -/
def idle (st : Source) : Bool := st.committedService.isEmpty && !st.privateState.wake

/-- The wake of an idle transmitter by the packet of the event. -/
def sourceWake (st : Source) (a : Raw) : List scalar.ChildEmission :=
  if idle st then [⟨a.target, .TxReady, a.payload, a.key.time_ns⟩] else []

/-- What the source leaves: the host's private state, its part of the TCP ledger, the
    new packets that wait at once, the ids of those that arrive here later, and the
    events. -/
structure Born where
  state : image.HostState
  segments : List (event.FlowId × alloc.collections.btree.map.BTreeMap U64
    image.PacketDescriptor alloc.alloc.Global)
  fresh : List image.PacketDescriptor
  later : List Nat
  ops : List scalar.ChildEmission

/-- The new packets' ids. -/
def Born.ids (b : Born) : List Nat := b.fresh.map (·.id.val) ++ b.later

/-- **The generator's part.** A packet without a generator here, as for a preloaded
    flow, is only counted. A constant-rate source makes its next packet, if it has
    one, with its departure time. A TCP sender charges its first segment, opens its
    window and arms its timer. A sender with a SACK row takes the SACK step for its window, and the ledger does not list
    its segments. Every step is a shipped function. -/
inductive Sources (st : Source) (a : Raw) (d : image.PacketDescriptor) : Born → Prop
  | preloaded {v : U64} (alone : st.privateState.rest.finds d.flow none)
      (count : v.val = st.privateState.rest.state.sourced_packets.val + 1) :
      Sources st a d ⟨{ st.privateState.rest.state with sourced_packets := v }, st.privateState.rest.segments, [], [],
        sourceWake st a⟩
  | constant {position : Usize} {g g' : image.FlowGeneratorState} {nodes seq v : U64}
      {generators : alloc.vec.Vec image.FlowGeneratorState} {next : Option (image.PacketDescriptor × U64)}
      (found : st.privateState.rest.finds d.flow (some position)) (plain : ∀ header, d.kind ≠ .TcpData header)
      (generator : st.privateState.rest.state.generators.val[position.val]? = some g)
      (size : nodes.val = st.privateState.rest.net.nodes.val.length)
      (step : scalar.source.constant a.target nodes st.privateState.rest.net.stop_time_ns a d g
        st.privateState.rest.state.next_payload_seq = ok (.Ok next, g', seq))
      (count : v.val = st.privateState.rest.state.sourced_packets.val + 1)
      (stored : generators.val = st.privateState.rest.state.generators.val.set position.val g') :
      Sources st a d ⟨{ st.privateState.rest.state with
        generators := generators, next_payload_seq := seq, sourced_packets := v }, st.privateState.rest.segments, [],
        (next.map (·.1.id.val)).toList, (Arrival.arriving a.target next).toList ++ sourceWake st a⟩
  | tcp {header : image.TcpDataHeader} {position : Usize} {g g1 g2 : image.FlowGeneratorState}
      {nodes cursor v1 v2 : U64} {seeded sent : TcpLedger.Table} {plan : scalar.TcpSendPlan}
      {generators : alloc.vec.Vec image.FlowGeneratorState} {ready : Option event.PayloadId}
      (found : st.privateState.rest.finds d.flow (some position)) (kind : d.kind = .TcpData header)
      (bare : sacked st.privateState.rest.state.tcp_receivers d.flow true = false) (free : ¬WithBbr (scores st.privateState.rest.state.tcp_receivers) d.flow)
      (generator : st.privateState.rest.state.generators.val[position.val]? = some g)
      (first : scalar.tcp.initial a.target a.key.time_ns d header g st.privateState.rest.state.sourced_packets =
        ok (.Ok (), g1, v1))
      (seeds : tcp_ledger.seed_segment TcpSend.ledger ⟨st.privateState.rest.segments⟩ d = ok (.Ok (), seeded))
      (size : nodes.val = st.privateState.rest.net.nodes.val.length)
      (prepares : scalar.tcp.prepare { node := a.target, nodes := nodes, flow := d.flow, now := a.key.time_ns } g1
        st.privateState.rest.state.next_payload_seq v1 none true false = ok (.Ok plan, g2, cursor, v2))
      (records : scalar.tcp.record_attempts TcpSend.ledger seeded plan.packets.deref = ok (.Ok (), sent))
      (stored : generators.val = st.privateState.rest.state.generators.val.set position.val g2)
      (head : ready.map (·.val) = if idle st then
        (line a.key.time_ns (st.serviceQueue, st.privateState.waiting) (d :: plan.packets.val)).1.head? else none) :
      Sources st a d ⟨{ st.privateState.rest.state with
        generators := generators, next_payload_seq := cursor, sourced_packets := v2 }, sent.entries,
        plan.packets.val, [], TcpSend.issues a plan.timer ready⟩
  | sack {header : image.TcpDataHeader} {position : Usize} {g g1 : image.FlowGeneratorState} {nodes v1 : U64}
      {charged : alloc.vec.Vec image.FlowGeneratorState} {step : scalar.sack.Step} {host : image.HostState} {ready : Option event.PayloadId}
      (found : st.privateState.rest.finds d.flow (some position)) (kind : d.kind = .TcpData header)
      (board : sacked st.privateState.rest.state.tcp_receivers d.flow true = true) (free : ¬WithBbr (scores st.privateState.rest.state.tcp_receivers) d.flow)
      (generator : st.privateState.rest.state.generators.val[position.val]? = some g)
      (first : scalar.tcp.initial a.target a.key.time_ns d header g st.privateState.rest.state.sourced_packets =
        ok (.Ok (), g1, v1))
      (size : nodes.val = st.privateState.rest.net.nodes.val.length)
      (charges : charged.val = st.privateState.rest.state.generators.val.set position.val g1)
      (steps : scalar.sack.step { node := a.target, nodes := nodes, flow := d.flow, now := a.key.time_ns }
        { st.privateState.rest.state with generators := charged, sourced_packets := v1 } position .Start = ok (.Ok step, host))
      (head : ready.map (·.val) = if idle st then
        (line a.key.time_ns (st.serviceQueue, st.privateState.waiting) (d :: step.plan.packets.val)).1.head? else none) :
      Sources st a d ⟨host, st.privateState.rest.segments, step.plan.packets.val, [], TcpSend.issues a step.plan.timer ready⟩
  | paced {header : image.TcpDataHeader} {position : Usize} {g g1 : image.FlowGeneratorState} {nodes v1 : U64}
      {charged : alloc.vec.Vec image.FlowGeneratorState} {step : scalar.host.bbr.Step} {host : image.HostState} {ready : Option event.PayloadId}
      (found : st.privateState.rest.finds d.flow (some position)) (kind : d.kind = .TcpData header)
      (on : WithBbr (scores st.privateState.rest.state.tcp_receivers) d.flow)
      (generator : st.privateState.rest.state.generators.val[position.val]? = some g)
      (first : scalar.tcp.initial a.target a.key.time_ns d header g st.privateState.rest.state.sourced_packets =
        ok (.Ok (), g1, v1))
      (size : nodes.val = st.privateState.rest.net.nodes.val.length)
      (mine : g1.flow = d.flow) (charges : charged.val = st.privateState.rest.state.generators.val.set position.val g1)
      (steps : scalar.host.bbr.step { node := a.target, nodes := nodes, flow := d.flow, now := a.key.time_ns }
        { st.privateState.rest.state with generators := charged, sourced_packets := v1 } position .Start = ok (.Ok step, host))
      (leaves : ∀ c ∈ step.departure, c.target = a.target ∧ c.kind = .PacingTimer)
      (head : ready.map (·.val) = if idle st then
        (line a.key.time_ns (st.serviceQueue, st.privateState.waiting) (d :: step.plan.packets.val)).1.head? else none) :
      Sources st a d ⟨host, st.privateState.rest.segments, step.plan.packets.val, [],
        TcpSend.issues a step.plan.timer ready ++ step.departure.toList⟩

/-- The wake of a source is due at once. -/
theorem Sources.due {st : Source} {a : Raw} {d : image.PacketDescriptor} {b : Born} (S : Sources st a d b) :
    ∀ o ∈ b.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns := by
  have wake : ∀ o ∈ sourceWake st a, o.kind = .TxReady → o.time_ns = a.key.time_ns := by
    intro o inside _
    unfold sourceWake at inside
    split at inside
    · obtain rfl := List.mem_singleton.mp inside; rfl
    · cases inside
  cases S with
  | preloaded => exact wake
  | constant =>
    intro o inside is
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      cases is
    · exact wake o inside is
  | tcp => exact TcpSend.issues_due
  | sack => exact TcpSend.issues_due
  | paced _ _ _ _ _ _ _ _ _ leaves =>
    intro o inside is
    rcases List.mem_append.mp inside with inside | inside
    · exact TcpSend.issues_due o inside is
    · rw [(leaves o (Option.mem_toList.mp inside)).2] at is; cases is

/-- The wake names a packet that waits here after the call. -/
theorem Sources.names {st : Source} {a : Raw} {d : image.PacketDescriptor} {b : Born} (S : Sources st a d b) :
    ∀ o ∈ b.ops, o.kind = .TxReady → o.payload = a.payload ∨
      o.payload.val ∈ (line a.key.time_ns (st.serviceQueue, st.privateState.waiting) (d :: b.fresh)).1 := by
  have wake : ∀ o ∈ sourceWake st a, o.payload = a.payload := by
    intro o inside
    unfold sourceWake at inside
    split at inside
    · obtain rfl := List.mem_singleton.mp inside; rfl
    · cases inside
  have issued : ∀ {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} {queue : List Nat},
      (ready.map (·.val) = if idle st then queue.head? else none) →
      ∀ o ∈ TcpSend.issues a timer ready, o.kind = .TxReady → o.payload.val ∈ queue := by
    intro timer ready queue head o inside is
    unfold TcpSend.issues at inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      cases is
    · obtain ⟨p, some', rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      rw [some', Option.map_some] at head
      split at head
      · exact List.mem_of_mem_head? head.symm
      · cases head
  cases S with
  | preloaded => exact fun o inside _ => .inl (wake o inside)
  | constant =>
    intro o inside is
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      cases is
    · exact .inl (wake o inside)
  | tcp _ _ _ _ _ _ _ _ _ _ _ head => exact fun o inside is => .inr (issued head o inside is)
  | sack _ _ _ _ _ _ _ _ _ head => exact fun o inside is => .inr (issued head o inside is)
  | paced _ _ _ _ _ _ _ _ _ leaves head =>
    intro o inside is
    rcases List.mem_append.mp inside with inside | inside
    · exact .inr (issued head o inside is)
    · rw [(leaves o (Option.mem_toList.mp inside)).2] at is; cases is

/-- One result per input. -/
theorem Sources.once {st : Source} {a : Raw} {d : image.PacketDescriptor} {b b' : Born}
    (one : Sources st a d b) (two : Sources st a d b') : b = b' := by
  have look : ∀ {f f'}, st.privateState.rest.finds d.flow f → st.privateState.rest.finds d.flow f' → f = f' := by
    rintro f f' ⟨i, at', run⟩ ⟨i', at2, run'⟩
    obtain rfl := Option.some.inj (at'.symm.trans at2)
    exact (Prod.mk.inj (same (run.symm.trans run'))).1
  cases one with
  | preloaded alone count =>
    cases two with
    | preloaded _ count' => obtain rfl := UScalar.eq_of_val_eq (count.trans count'.symm); rfl
    | constant found => cases look alone found
    | tcp found => cases look alone found
    | sack found => cases look alone found
    | paced found => cases look alone found
  | constant found plain generator size step count stored =>
    cases two with
    | preloaded alone => cases look alone found
    | tcp _ kind => exact absurd kind (plain _)
    | sack _ kind => exact absurd kind (plain _)
    | paced _ kind => exact absurd kind (plain _)
    | constant found' _ generator' size' step' count' stored' =>
      obtain rfl := Option.some.inj (look found found')
      obtain rfl := Option.some.inj (generator.symm.trans generator')
      obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
      obtain rfl := UScalar.eq_of_val_eq (count.trans count'.symm)
      have eq := same (step.symm.trans step')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      obtain rfl : _ = _ := alloc.vec.Vec.ext _ _ (stored.trans stored'.symm)
      rfl
  | tcp found kind bare free generator first seeds size prepares records stored head =>
    cases two with
    | preloaded alone => cases look alone found
    | constant _ plain => exact absurd kind (plain _)
    | sack _ _ board => cases bare.symm.trans board
    | paced _ _ on => exact absurd on free
    | tcp found' kind' _ _ generator' first' seeds' size' prepares' records' stored' head' =>
      obtain rfl := Option.some.inj (look found found')
      obtain rfl := Option.some.inj (generator.symm.trans generator')
      obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
      obtain rfl := image.PacketKind.TcpData.inj (kind.symm.trans kind')
      have eq := same (first.symm.trans first')
      simp only [Prod.mk.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      have eq := same (seeds.symm.trans seeds')
      simp only [Prod.mk.injEq, true_and] at eq
      subst eq
      have eq := same (prepares.symm.trans prepares')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      have eq := same (records.symm.trans records')
      simp only [Prod.mk.injEq, true_and] at eq
      subst eq
      obtain rfl : _ = _ := alloc.vec.Vec.ext _ _ (stored.trans stored'.symm)
      obtain rfl := Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) (head.trans head'.symm)
      rfl
  | sack found kind board free generator first size charges steps head =>
    cases two with
    | preloaded alone => cases look alone found
    | constant _ plain => exact absurd kind (plain _)
    | tcp _ _ bare => cases bare.symm.trans board
    | paced _ _ on => exact absurd on free
    | sack found' kind' _ _ generator' first' size' charges' steps' head' =>
      obtain rfl := Option.some.inj (look found found')
      obtain rfl := Option.some.inj (generator.symm.trans generator')
      obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
      obtain rfl := image.PacketKind.TcpData.inj (kind.symm.trans kind')
      have eq := same (first.symm.trans first')
      simp only [Prod.mk.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain rfl : _ = _ := alloc.vec.Vec.ext _ _ (charges.trans charges'.symm)
      have eq := same (steps.symm.trans steps')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain rfl := Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) (head.trans head'.symm)
      rfl
  | paced found kind on generator first size _ charges steps _ head =>
    cases two with
    | preloaded alone => cases look alone found
    | constant _ plain => exact absurd kind (plain _)
    | tcp _ _ _ free => exact absurd on free
    | sack _ _ _ free => exact absurd on free
    | paced found' kind' _ generator' first' size' _ charges' steps' _ head' =>
      obtain rfl := Option.some.inj (look found found')
      obtain rfl := Option.some.inj (generator.symm.trans generator')
      obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
      obtain rfl := image.PacketKind.TcpData.inj (kind.symm.trans kind')
      have eq := same (first.symm.trans first')
      simp only [Prod.mk.injEq, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain rfl : _ = _ := alloc.vec.Vec.ext _ _ (charges.trans charges'.symm)
      have eq := same (steps.symm.trans steps')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain rfl := Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) (head.trans head'.symm)
      rfl

/-- **A source that is not due stays as it is**, at its place and with its flow. An
    arrival that makes a packet has a generator that is `Scheduled`. -/
theorem Sources.rests {st : Source} {a : Raw} {d : image.PacketDescriptor} {b : Born}
    (step : Sources st a d b) {i : Nat} {g : image.FlowGeneratorState}
    (here : st.privateState.rest.state.generators.val[i]? = some g)
    (done : g.next_emission.status ≠ .Scheduled) : b.state.generators.val[i]? = some g := by
  have others : ∀ {position : Usize} {g₀ g' : image.FlowGeneratorState}
      {generators : alloc.vec.Vec image.FlowGeneratorState},
      st.privateState.rest.state.generators.val[position.val]? = some g₀ → g₀.next_emission.status = .Scheduled →
      generators.val = st.privateState.rest.state.generators.val.set position.val g' →
      generators.val[i]? = some g := by
    intro position g₀ g' generators generator due stored
    rw [stored, List.getElem?_set]
    split
    · rename_i eq; subst eq
      rw [generator] at here
      exact absurd (Option.some.inj here ▸ due) done
    · exact here
  cases step with
  | preloaded => exact here
  | constant _ _ generator _ step _ stored => exact others generator (Arrival.minted step).2.2 stored
  | tcp _ _ _ _ generator first _ _ _ _ stored => exact others generator (TcpMade.started first).1 stored
  | sack _ _ _ _ generator first _ charges steps _ =>
    obtain ⟨_, _, _, stored, _⟩ := TcpTimeout.first_sender steps
    exact others generator (TcpMade.started first).1 (stored.trans (by rw [charges, List.set_set]))
  | paced _ _ _ generator first _ mine charges steps _ _ =>
    have here := (List.getElem?_eq_some_iff.mp generator).1
    obtain ⟨_, stored⟩ := BbrCall.start_stores (by change _ = some _; rw [charges]; exact List.getElem?_set_self here) mine steps
    exact others generator (TcpMade.started first).1 (stored.trans (by rw [charges, List.set_set]))

/-- The plan for the packet `d`: it waits here from now on, with its record
    and its SACK blocks `carried`, and the new packets `fresh` join after it. -/
def inject (st : Source) (a : Raw) (d : image.PacketDescriptor) (carried : SideRecords) (b : Born) : Plan Kept :=
  let p := st.privateState
  let l := line a.key.time_ns (st.serviceQueue, p.waiting) (d :: b.fresh)
  { rest := { p.rest with state := b.state, segments := b.segments
                          records := fun q => if q = a.payload.val then carried.1 else p.rest.records q
                          options := fun q => if q = a.payload.val then carried.2 else p.rest.options q
                          bitmaps := fun q => if q = a.payload.val then carried.3 else p.rest.bitmaps q }
    wake := p.wake || idle st
    waiting := l.2
    join := { stays := true, fresh := b.fresh.map (·.id.val), later := b.later, echo := [], queue := l.1 }
    ops := b.ops }

/-- **What `host_packet_arrival` plans.** The run fixes with which descriptor
    (`brings`), CE bit and record (`carried`) each packet arrives. -/
def Injects (brings : Raw → Seen) (marks : Mark) (carried : Nat → Nat → SideRecords) : Plans (Role Kept)
  | .host, st, a, plan => ∃ t d b, brings a = some (t, d) ∧ Sources st a { d with ecn_marked := marks a } b ∧
      plan = inject st a { d with ecn_marked := marks a } (carried a.payload.val a.target.val) b
  | .switch, _, _, _ => False

theorem Injects.once {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → SideRecords} :
    ∀ {k input a plan plan'}, Injects brings marks carried k input a plan →
      Injects brings marks carried k input a plan' → plan = plan' := by
  rintro (_ | _) input a plan plan' one two
  · obtain ⟨t, d, b, came, step, rfl⟩ := one
    obtain ⟨t', d', b', came', step', rfl⟩ := two
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (came.symm.trans came'))
    obtain rfl := step.once step'
    rfl
  · exact one.elim

/-! ## The events -/

/-- An optional event is a batch of at most one row. -/
theorem offered {a : Raw} {op : Option scalar.ChildEmission} {seq last : U64} {before out : Children}
    (offers : SourceTick.Offers a op seq last before out) :
    ∃ rows, Batch a seq before rows last out ∧ rows.map Recorded.wire = emits a seq.val op.toList ∧
      rows.map (fun r => (r.event.kind, r.event.payload)) = op.toList.map (fun o => (o.kind, o.payload)) ∧
      last.val = seq.val + op.toList.length ∧
      ∀ row ∈ rows, ∃ o ∈ op, row.event.target = o.target ∧ row.event.kind = o.kind ∧
        row.event.payload = o.payload ∧ row.marked = false := by
  cases op with
  | none => obtain ⟨rfl, rfl⟩ := offers; exact ⟨[], .nil _ _, rfl, rfl, rfl, by simp⟩
  | some op =>
    obtain ⟨room, count, phase, named, later, grown⟩ := offers
    have fits : before.val.length < Usize.max := by
      have bound := out.property
      rw [grown, List.length_append] at bound
      simp only [List.length_singleton] at bound
      omega
    obtain ⟨last', out', wrote⟩ := (can_write a (stamped a (SourceTick.proposal a op) seq phase) seq before).mpr
      ⟨room, fits, rfl, rfl, named, later⟩
    obtain ⟨_, count', grown'⟩ := wrote_spec wrote
    obtain rfl : last' = last := UScalar.eq_of_val_eq (count'.trans count.symm)
    obtain rfl : out' = out := alloc.vec.Vec.ext _ _ (grown'.trans grown.symm)
    refine ⟨[⟨_, none, false⟩], .cons wrote (.nil _ _), ?_, rfl, by simpa using count, fun row mem => ?_⟩
    · simp only [List.map_singleton, Recorded.wire, EventProof.wire, key, stamped, SourceTick.proposal, named]
      rfl
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨op, rfl, rfl, rfl, rfl, rfl⟩

end DispatchProof.HostArm
