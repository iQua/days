import Proof.Dispatch.HostJoin
import Proof.Dispatch.Arrival

/-! # What the arrival of a packet at its source does, as a plan

`host_packet_arrival` puts the packet into the host's queue, lets the flow's
constant-rate source make its next packet, and wakes an idle transmitter. `Sources`
is the generator's part and `Injects` is the plan, for the body `Queues`. The first
segment of a TCP flow is a case of its own. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-! ## The place in the queue -/

/-- The order key of a waiting packet. -/
def seenKey (s : Option Nat × image.PacketDescriptor) : SourceSpec.Key :=
  ⟨SourceProof.control s.2.kind, s.1.isSome, s.1.getD 0, s.2.flow.val, s.2.id.val⟩

/-- Whether a waiting packet stays before a packet with the key `k`. -/
def ahead (k : SourceSpec.Key) (s : Seen) : Bool := s.any fun s => decide ((seenKey s).le k)

/-- **Where a packet joins the queue**: a control frame after the frames that are
    ahead of it, and data before the packets that it is ahead of. -/
def seat (d : image.PacketDescriptor) (now : Nat) (waiting : List Seen) : Nat :=
  let k := seenKey (some now, d)
  if SourceProof.control d.kind then (waiting.takeWhile (ahead k)).length
  else waiting.length - (waiting.reverse.takeWhile fun s => !ahead k s).length

theorem seat_le (d : image.PacketDescriptor) (now : Nat) (w : List Seen) : seat d now w ≤ w.length := by
  unfold seat; dsimp only
  split
  · exact (List.takeWhile_sublist _).length_le
  · omega

/-- The shipped place is `seat` on what the queue's packets look like. -/
theorem placed_seat {look : SourceTick.Look} {d : image.PacketDescriptor} {now : U64}
    {q : List event.PayloadId} {f : event.PayloadId → Seen}
    (same : ∀ p ∈ q, SourceProof.before look (SourceProof.sourced d now) p =
      ahead (seenKey (some now.val, d)) (f p)) :
    SourceProof.place look d now q = seat d now.val (q.map f) := by
  have walk : ∀ (l : List event.PayloadId) (g : Bool → Bool), (∀ p ∈ l, p ∈ q) →
      (l.takeWhile fun p => g (SourceProof.before look (SourceProof.sourced d now) p)).length =
        ((l.map f).takeWhile fun s => g (ahead (seenKey (some now.val, d)) s)).length := by
    intro l g inside
    induction l with
    | nil => rfl
    | cons p l more =>
      have here := same p (inside p (List.mem_cons_self ..))
      have more := more fun r mem => inside r (List.mem_cons_of_mem _ mem)
      simp only [List.map_cons, List.takeWhile_cons, here]
      split <;> simp [more]
  unfold SourceProof.place seat
  dsimp only
  split
  · exact walk q id fun _ mem => mem
  · rw [List.length_map, ← List.map_reverse]
    exact congrArg (q.length - ·) (walk q.reverse (!·) fun _ mem => List.mem_reverse.mp mem)

/-! ## The plan -/

/-- The first generator of the flow at this host. -/
def Kept.finds (k : Kept) (flow : event.FlowId) (found : Option Usize) : Prop :=
  ∃ i, k.index = some i ∧ stage_index.HostStageIndex.first_generator i.index flow = ok (found, i.index)

/-- **The generator's part.** A packet without a generator here, as for a preloaded
    flow, is only counted. A constant-rate source makes its next packet, if it has
    one, with its departure time. -/
inductive Sources (k : Kept) (a : Raw) (d : image.PacketDescriptor) :
    image.HostState → Option (image.PacketDescriptor × U64) → Prop
  | preloaded {v : U64} (alone : k.finds d.flow none) (count : v.val = k.state.sourced_packets.val + 1) :
      Sources k a d { k.state with sourced_packets := v } none
  | constant {position : Usize} {g g' : image.FlowGeneratorState} {nodes seq v : U64}
      {generators : alloc.vec.Vec image.FlowGeneratorState} {next : Option (image.PacketDescriptor × U64)}
      (found : k.finds d.flow (some position)) (plain : ∀ header, d.kind ≠ .TcpData header)
      (generator : k.state.generators.val[position.val]? = some g)
      (size : nodes.val = k.net.nodes.val.length)
      (step : scalar.source.constant a.target nodes k.net.stop_time_ns a d g k.state.next_payload_seq =
        ok (.Ok next, g', seq))
      (count : v.val = k.state.sourced_packets.val + 1)
      (stored : generators.val = k.state.generators.val.set position.val g') :
      Sources k a d
        { k.state with generators := generators, next_payload_seq := seq, sourced_packets := v } next

/-- One result per input. -/
theorem Sources.once {k : Kept} {a : Raw} {d : image.PacketDescriptor} {s s' : image.HostState}
    {n n' : Option (image.PacketDescriptor × U64)} (one : Sources k a d s n) (two : Sources k a d s' n') :
    s = s' ∧ n = n' := by
  have look : ∀ {f f'}, k.finds d.flow f → k.finds d.flow f' → f = f' := by
    rintro f f' ⟨i, at', run⟩ ⟨i', at2, run'⟩
    obtain rfl := Option.some.inj (at'.symm.trans at2)
    exact (Prod.mk.inj (same (run.symm.trans run'))).1
  cases one with
  | preloaded alone count =>
    cases two with
    | preloaded _ count' => obtain rfl := UScalar.eq_of_val_eq (count.trans count'.symm); exact ⟨rfl, rfl⟩
    | constant found => cases look alone found
  | constant found _ generator size step count stored =>
    cases two with
    | preloaded alone => cases look alone found
    | constant found' _ generator' size' step' count' stored' =>
      obtain rfl := Option.some.inj (look found found')
      obtain rfl := Option.some.inj (generator.symm.trans generator')
      obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
      obtain rfl := UScalar.eq_of_val_eq (count.trans count'.symm)
      have eq := same (step.symm.trans step')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      obtain rfl : _ = _ := alloc.vec.Vec.ext _ _ (stored.trans stored'.symm)
      exact ⟨rfl, rfl⟩

/-- **What the source makes**: at most one data packet, unmarked and of the same flow,
    with the next id of this host. -/
theorem Sources.made {k : Kept} {a : Raw} {d : image.PacketDescriptor} {s : image.HostState}
    {next : Option (image.PacketDescriptor × U64)} (step : Sources k a d s next) :
    k.state.next_payload_seq.val ≤ s.next_payload_seq.val ∧
    ∀ d' time, next = some (d', time) → s.next_payload_seq.val = k.state.next_payload_seq.val + 1 ∧
      d'.flow = d.flow ∧ d'.kind = .Data ∧ d'.ecn_marked = false ∧
      ∃ nodes : U64, nodes.val = k.net.nodes.val.length ∧
        event.PayloadId.from_node_sequence a.target nodes k.state.next_payload_seq = ok (some d'.id) := by
  cases step with
  | preloaded => exact ⟨Nat.le_refl _, by simp⟩
  | @constant _ _ _ nodes seq _ _ next _ _ _ size step =>
    obtain ⟨made, _, _⟩ := Arrival.minted step
    cases next with
    | none => obtain rfl := made; exact ⟨Nat.le_refl _, by simp⟩
    | some p =>
      obtain ⟨d', time⟩ := p
      obtain ⟨more, issue, flow, kind, plain⟩ := made
      refine ⟨by simp only [more]; omega, ?_⟩
      rintro _ _ ⟨⟩
      exact ⟨more, flow, kind, plain, nodes, size, issue⟩

/-- **An idle source stays idle**, and every generator keeps its place and its flow. -/
theorem Sources.rests {k : Kept} {a : Raw} {d : image.PacketDescriptor} {s : image.HostState}
    {next : Option (image.PacketDescriptor × U64)} (step : Sources k a d s next) {i : Nat}
    {g : image.FlowGeneratorState} (here : k.state.generators.val[i]? = some g)
    (done : g.next_emission.status ≠ .Scheduled) : s.generators.val[i]? = some g := by
  cases step with
  | preloaded => exact here
  | @constant position g₀ _ _ _ _ _ _ _ _ generator _ step _ stored =>
    obtain ⟨_, _, due⟩ := Arrival.minted step
    simp only [stored, List.getElem?_set]
    split
    · rename_i eq; subst eq
      rw [generator] at here
      exact absurd (Option.some.inj here ▸ due) done
    · exact here

/-- The plan for the packet `d`: it waits here from now on, with its record
    `carried`. The events are the next packet's arrival and, at an idle transmitter
    without a wake, a `TxReady`. -/
def inject (st : RoleState (family (Role Kept)) .host) (a : Raw) (d : image.PacketDescriptor)
    (carried : Option Hops) (state : image.HostState) (next : Option (image.PacketDescriptor × U64)) :
    Plan Kept :=
  let p := st.privateState
  let i := seat d a.key.time_ns.val p.waiting
  let idle := st.committedService.isEmpty && !p.wake
  { rest := { p.rest with state := state
                          records := fun q => if q = a.payload.val then carried else p.rest.records q }
    wake := p.wake || idle
    waiting := p.waiting.insertIdx i (some (some a.key.time_ns.val, { d with ecn_marked := false }))
    join := { stays := true, fresh := [], later := (next.map (·.1.id.val)).toList, echo := []
              queue := st.serviceQueue.insertIdx i a.payload.val }
    ops := (Arrival.arriving a.target next).toList ++
      if idle then [⟨a.target, .TxReady, a.payload, a.key.time_ns⟩] else [] }

/-- **What `host_packet_arrival` plans.** The run fixes with which descriptor
    (`brings`) and record (`carried`) each packet arrives. -/
def Injects (brings : Raw → Seen) (carried : Nat → Nat → Option Hops) : Plans (Role Kept)
  | .host, st, a, plan => ∃ t d state next, brings a = some (t, d) ∧
      Sources st.privateState.rest a d state next ∧
      plan = inject st a d (carried a.payload.val a.target.val) state next
  | .switch, _, _, _ => False

theorem Injects.once {brings : Raw → Seen} {carried : Nat → Nat → Option Hops} :
    ∀ {k input a plan plan'}, Injects brings carried k input a plan →
      Injects brings carried k input a plan' → plan = plan' := by
  rintro (_ | _) input a plan plan' one two
  · obtain ⟨t, d, state, next, came, step, rfl⟩ := one
    obtain ⟨t', d', state', next', came', step', rfl⟩ := two
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (came.symm.trans came'))
    obtain ⟨rfl, rfl⟩ := step.once step'
    rfl
  · exact one.elim

/-! ## The events -/

theorem batch_append {a : Raw} {s m last : U64} {rs rs' : List Recorded} {before mid out : Children}
    (one : Batch a s before rs m mid) (two : Batch a m mid rs' last out) : Batch a s before (rs ++ rs') last out := by
  induction one with
  | nil => exact two
  | cons first _ more => exact .cons first (more two)

theorem emits_append (a : Raw) (s : Nat) (xs ys : List scalar.ChildEmission) :
    emits a s (xs ++ ys) = emits a s xs ++ emits a (s + xs.length) ys := by
  simp only [emits, List.mapIdx_append, Nat.add_assoc, Nat.add_comm xs.length]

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
