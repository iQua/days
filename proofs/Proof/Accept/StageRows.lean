import Proof.Accept.Rows
import Proof.Accept.Readers
import Proof.Stage.Dependencies
import Proof.Selective.Admit
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.StageSourceIds

/-! # What the validator says about the stages of an image

The run needs four facts about the stages (`OnSpec.Startable`). A queue pair whose stage has not started has sent nothing, and no
packet of it is on the way. Each stage lists each predecessor once, and its local predecessors are stages of the same host. And it
has counted no more ends than it waits for. A timer of a stage also has a packet number of its own (`OnSpec.PacketsApart`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (kindOf parents)

variable {im : Image}

/-! ## Queue pairs that wait for their stage -/

/-- **`qp::unreleased`, `selective::unreleased` or `hpcc::unreleased` accepted each queue pair whose stage has not started.** -/
def Rested (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage, s.generators.val[i]? = some g → s.stages.val[i]? = some (some stage) → stage.activated = false →
    (∀ r, g.kind = .Roce r → validate.qp.unreleased g r = ok (.Ok ()) ∨ ∃ record, validate.selective.unreleased g r record = ok (.Ok ())) ∧
    ∀ q, g.kind = .Hpcc q → validate.hpcc.unreleased g q = ok true

/-- **`senders::awake` accepted each data and each feedback packet** for a queue pair, with its stage. -/
def Awake (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, OnSpec.travels q = true → ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage, s.generators.val[i]? = some g →
    s.stages.val[i]? = some stage → OnSpec.QueuePair g → g.flow = q.flow → validate.senders.awake q g.kind stage = ok true

theorem roce_rested {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    (run : validate.qp.unreleased g r = ok (.Ok ()) ∨ ∃ record, validate.selective.unreleased g r record = ok (.Ok ())) : OnSpec.Asleep g r := by
  rcases run with run | ⟨record, run⟩
  · obtain ⟨_, bytes, _, _, una, _, _, armed, parked, _⟩ := (RoceProof.unreleased_refines g r).mp run
    exact ⟨parked, armed, by omega⟩
  · unfold validate.selective.unreleased at run
    obtain ⟨_, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨bytes, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨_, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨_, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨una, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨_, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨_, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨armed, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    obtain ⟨parked, run⟩ := (RoceProof.rejectL _ _ _ _).mp run
    have bytes : g.bytes_emitted = 0#u64 := UScalar.eq_of_val_eq (by simpa using bytes)
    have una : r.snd_una = 0#u64 := UScalar.eq_of_val_eq (by simpa using una)
    exact ⟨by simpa using parked, by simpa using armed, by rw [bytes, una]⟩

/-- An HPCC sender that is not `Finished` has data to send. -/
theorem hpcc_more {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {hops : Usize} {history : Slice hpcc.HpccHistoryEntry}
    (run : validate.hpcc.validate_generator_state g q hops history = ok none) (blocked : g.next_emission.status = .Blocked) :
    q.snd_una.val < q.pacer.total_bytes.val := by
  by_contra all
  unfold validate.hpcc.validate_generator_state at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | some m => exact nomatch same run
  | none =>
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | false => exact nomatch same run
  | true =>
  replace run : validate.hpcc.validate_generator_status g q = ok none := run
  unfold validate.hpcc.validate_generator_status at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | some m => exact nomatch same run
  | none =>
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => exact nomatch same run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le, UScalar.le_equiv, Nat.le_of_not_lt all, blocked] at run
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, RoceProof.status_eq, PfcControl.Grid.status] at run

theorem hpcc_rested {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} (run : validate.hpcc.unreleased g q = ok true)
    (state : ∃ hops history, validate.hpcc.validate_generator_state g q hops history = ok none) : OnSpec.Unstarted g q := by
  obtain ⟨_, _, state⟩ := state
  unfold validate.hpcc.unreleased at run
  split at run
  · split at run
    · simp at run
    split at run
    · simp at run
    have blocked : g.next_emission.status = .Blocked := by cases s : g.next_emission.status <;> simp_all
    exact ⟨fun history => by simp_all [HpccProof.senderOf, HpccProof.pacerOf], by simp_all, hpcc_more state blocked⟩
  · simp at run

/-- **A queue pair whose stage has not started has sent nothing.** -/
theorem Rested.idle (r : Rested im) (asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind = .Hpcc q →
      ∃ hops history, validate.hpcc.validate_generator_state g q hops history = ok none) :
    ∀ s ∈ im.host_states.val, ∀ (i : Nat) (g : image.FlowGeneratorState), OnSpec.Dormant s.stages.val i → s.generators.val[i]? = some g →
      OnSpec.QueuePair g → OnSpec.Unsent g := by
  rintro s ms i g ⟨stage, there, off⟩ at' pair
  obtain ⟨roce, hpcc⟩ := r s ms i g stage at' there off
  rcases pair with ⟨x, kind⟩ | ⟨x, kind⟩
  · exact .inl ⟨x, kind, roce_rested (roce x kind)⟩
  · exact .inr ⟨x, kind, hpcc_rested (hpcc x kind) (asked s ms g (List.mem_of_getElem? at') x kind)⟩

/-- **No data and no feedback of the image belongs to such a pair.** -/
theorem Awake.unsent (a : Awake im) : ∀ q ∈ im.initial_packets.val, OnSpec.travels q = true → ∀ s ∈ im.host_states.val, ∀ (i : Nat) (g : image.FlowGeneratorState),
    OnSpec.Dormant s.stages.val i → s.generators.val[i]? = some g → OnSpec.QueuePair g → g.flow ≠ q.flow := by
  rintro q mq moves s ms i g ⟨stage, there, off⟩ at' pair flow
  have run := a q mq moves s ms i g _ at' there pair flow
  unfold validate.senders.awake at run
  have carries := of_decide_eq_true moves
  unfold OnSpec.Carrying at carries
  rcases pair with ⟨x, kind⟩ | ⟨x, kind⟩ <;> cases k : q.kind <;>
    simp_all [kindOf, image.PacketKind.is_data, image.PacketKind.is_feedback]

/-! ## Predecessors -/

/-- `flow_source`: the entry of the flow at the position that its id names. -/
def sourceOf (im : Image) (id : event.FlowId) : Option event.NodeId :=
  match im.flows.val[(UScalar.cast .Usize id : Usize).val]? with
  | some f => if f.id = id then some f.source else none
  | none => none

/-- What `validate_stage_dependencies` reads of the local predecessor `id`: its sender, with its stage. -/
def localRead (im : Image) (id : event.FlowId) : StageProof.LocalRead :=
  (id, (senderOf im id).map fun x => ⟨x.1.flow, sourceOf im x.1.flow, x.2.isSome, x.1.next_emission.status matches .Finished⟩)

/-- **`stages::join` and `stages::locals` accepted the predecessors of each stage.** `ascending` is what `is_sorted_by` says of the list. -/
def Depending (im : Image) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ (i : Nat) g stage, s.generators.val[i]? = some g →
    s.stages.val[i]? = some (some stage) →
      (∀ side ∈ [stage.dependencies.local, stage.dependencies.inbound], ∀ first n, side = .Join first n → ∃ (len : Usize) (ascending : Bool),
        len.val = (parents im.stage_joins.deref side).length ∧
        (ascending = true ↔ ((parents im.stage_joins.deref side).map (·.val)).Pairwise (· < ·)) ∧ validate.stages.join n len ascending = ok true) ∧
      ∃ (L : Type) (read : StageProof.Feed L StageProof.LocalRead) (ls : L),
        StageProof.Reads read ls ((parents im.stage_joins.deref stage.dependencies.local).map (localRead im)) ∧
        validate.stages.locals read g.flow d.id stage.dependencies.local_completed ls = ok (.Ok ())

/-- **`canonical_stages` accepted the stages of each host** (`validate_stage_tables`). `scan` says if a sender has a stage. -/
def Shaped (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∃ (S : Type) (scan : core.ops.function.FnOnce S Unit Bool) (t : S),
    scan.call_once t () = ok (s.stages.val.any Option.isSome) ∧ image.canonical_stages scan s.generators.len s.stages.len t = ok true

theorem side_listed {side : image.StagePredecessors} (joined : ∀ first n, side = .Join first n → ∃ (len : Usize) (ascending : Bool),
      len.val = (parents im.stage_joins.deref side).length ∧
      (ascending = true ↔ ((parents im.stage_joins.deref side).map (·.val)).Pairwise (· < ·)) ∧ validate.stages.join n len ascending = ok true) :
    (StageProof.count side).val = (parents im.stage_joins.deref side).length ∧ (parents im.stage_joins.deref side).Nodup := by
  have run : StageProof.ParentRun side ((parents im.stage_joins.deref side).map (·.val)) := by
    cases side with
    | None => simp [StageProof.ParentRun, parents, image.StagePredecessors.join_run, Std.Array.empty]
    | One id => rfl
    | Join first n =>
      obtain ⟨len, ascending, size, order, run⟩ := joined first n rfl
      exact ⟨len, ascending, by simpa using size, order, run⟩
  obtain ⟨size, order⟩ := StageProof.parent_run _ _ run
  exact ⟨by simpa using size, (List.pairwise_map.mp order).imp fun {x y} less (is : x = y) => by subst is; exact Nat.lt_irrefl _ less⟩

/-- **The parents of the stages are in order**, and no stage has counted more ends than it waits for. -/
theorem Depending.joined (a : Depending im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im)
    (ids : (im.nodes.val.map (·.id.val)).Nodup) (shaped : Shaped im) :
    OnSpec.Joined im ∧ ∀ s ∈ im.host_states.val, OnSpec.Within s.stages.val := by
  have each {s : image.HostState} (ms : s ∈ im.host_states.val) {i : Nat} {stage : image.CollectiveStage} (there : s.stages.val[i]? = some (some stage)) :
      ((parents im.stage_joins.deref stage.dependencies.local).Nodup ∧ (parents im.stage_joins.deref stage.dependencies.inbound).Nodup) ∧
      (∀ f ∈ parents im.stage_joins.deref stage.dependencies.local, ∃ (q : Nat) (g : image.FlowGeneratorState) (t : image.CollectiveStage),
        s.generators.val[q]? = some g ∧ g.flow = f ∧ s.stages.val[q]? = some (some t)) ∧
      (StageProof.current stage.dependencies).finished ≤ (StageProof.required stage.dependencies).finished := by
    obtain ⟨slot, here⟩ := List.getElem?_of_mem ms
    obtain ⟨g, at'⟩ : ∃ g, s.generators.val[i]? = some g := by
      obtain ⟨S, scan, t, read, run⟩ := shaped s ms
      exact ⟨_, List.getElem?_eq_getElem (StageProof.stage_slot ((StageProof.canonical_table scan _ _ t _ read).mp run) there).1⟩
    obtain ⟨d, md, host, own, _⟩ := Senders.placed hosts sends here at'
    subst own
    obtain ⟨joins, L, read, ls, feed, run⟩ := a d md host s here i g stage at' there
    obtain ⟨size, single⟩ := side_listed (joins stage.dependencies.local (by simp))
    obtain ⟨_, single'⟩ := side_listed (joins stage.dependencies.inbound (by simp))
    obtain ⟨valid, count⟩ := StageProof.local_sum read g.flow d.id _ ls 0#u32 _ feed
      (by rw [List.length_map, ← size, show (0#u32 : U32).val = 0 from rfl, Nat.zero_add]; scalar_tac) run
    refine ⟨⟨single, single'⟩, fun f mem => ?_, ?_⟩
    · obtain ⟨p, found, staged', _, source⟩ := valid _ (List.mem_map_of_mem mem)
      simp only [localRead, Option.map_eq_some_iff] at found
      obtain ⟨⟨g', st⟩, found, rfl⟩ := found
      have flow : g'.flow = f := by simpa using List.find?_some found
      obtain ⟨s', ms', inside⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨k, inside⟩ := List.getElem?_of_mem inside
      simp only [staged, List.getElem?_mapIdx, Option.map_eq_some_iff, Prod.mk.injEq] at inside
      obtain ⟨g', at'', rfl, role⟩ := inside
      obtain ⟨slot', here'⟩ := List.getElem?_of_mem ms'
      obtain ⟨d', md', _, own', x, home, label, entry, _⟩ := Senders.placed hosts sends here' at''
      have : sourceOf im g'.flow = some x.source := by simp only [sourceOf, entry, label, ↓reduceIte]
      have source : x.source.val = d.id.val := by simpa [StageProof.localInfo, this] using source
      obtain rfl := List.inj_on_of_nodup_map ids md' md (by rw [← home, source])
      obtain rfl : s' = s := Option.some.inj ((own' ▸ here').symm.trans here)
      cases there' : (s'.stages.val[k]?).join with
      | none => simp [StageProof.localInfo, ← role, there'] at staged'
      | some t => exact ⟨k, g', t, at'', flow, by simpa [Option.join_eq_some_iff] using there'⟩
    · have bits : ((((parents im.stage_joins.deref stage.dependencies.local).map (localRead im)).map fun row => (StageProof.doneBit row).toNat).sum) ≤
          (parents im.stage_joins.deref stage.dependencies.local).length := by
        generalize parents im.stage_joins.deref stage.dependencies.local = l
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := Bool.toNat_le (StageProof.doneBit (localRead im x)); omega
      have none' : (0#u32 : U32).val = 0 := rfl
      simp only [StageProof.current, StageProof.required]
      omega
  refine ⟨⟨fun s ms p stage there => (each ms there).1, fun s ms p stage there => (each ms there).2.1⟩, fun s ms p stage there => (each ms there).2.2⟩

/-! ## The packets of the timers -/

/-- **The timer of each compute interval and of each message that has started is pending**: `senders::ticks_once` accepted the number of its events,
    and its packet passed `senders::compute_token` or `senders::stage_notice`. -/
def Timed (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage c, s.generators.val[i]? = some g → s.stages.val[i]? = some (some stage) → g.kind = .Constant c →
    g.next_emission.status = .Scheduled →
      (∃ q ∈ im.initial_packets.val, q.id = g.next_emission.payload ∧ match stage.role with
        | .Compute _ => validate.senders.compute_token q g.flow = ok true
        | .Collective w => validate.senders.stage_notice q g.flow w.chunk_bytes = ok true) ∧
      ∃ (at' : event.NodeId) (ticks : Usize), ticks.val = im.initial_events.val.countP (fun e => e.kind = .PacingTimer ∧ e.target = at' ∧
          e.payload = g.next_emission.payload ∧ e.key.time_ns = g.next_emission.departure_time_ns) ∧
        validate.senders.ticks_once (some ticks) = ok true

/-- The event of a pending timer. -/
theorem ticks_event {events : List Raw} {p : Raw → Prop} [DecidablePred p] {ticks : Usize} (count : ticks.val = events.countP p)
    (run : validate.senders.ticks_once (some ticks) = ok true) : ∃ e ∈ events, p e := by
  have one : ticks = 1#usize := by simpa [validate.senders.ticks_once] using run
  have some' : 0 < events.countP p := by rw [← count, one]; decide
  simpa using List.countP_pos_iff.mp some'

/-- **`reserve::owner` and `reserve::issued` accepted each packet.** `arrival` finds the LPs that sent a control frame. -/
def Numbered (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, ∃ f ∈ im.flows.val, f.id = q.flow ∧ ∃ (T : Type) (arrival : core.ops.function.Fn T event.PayloadId validate.control.Origin)
    (t : T) (nodes owner sequence : U64), nodes.val = im.nodes.val.length ∧ validate.pfc.reserve.owner arrival q f nodes t = ok (.Ok (owner, sequence)) ∧
      ∀ d ∈ im.nodes.val, d.id.val = owner.val → validate.pfc.reserve.issued d im.host_states.deref sequence = ok (.Ok ())

theorem owner_checked {T : Type} {arrival : core.ops.function.Fn T event.PayloadId validate.control.Origin} {t : T} {q : Packet}
    {f : image.FlowDescriptor} {nodes owner sequence : U64} (some' : nodes.val ≠ 0)
    (run : validate.pfc.reserve.owner arrival q f nodes t = ok (.Ok (owner, sequence))) :
    owner.val = q.id.val % nodes.val ∧ sequence.val = q.id.val / nodes.val ∧ (image.PacketKind.is_data q.kind = ok true → owner = f.source) := by
  unfold validate.pfc.reserve.owner at run
  obtain ⟨o, rem, run⟩ := bound run
  obtain ⟨o', rem', rest⟩ := Protocols.success (UScalar.rem_spec q.id some')
  cases same (rem.symm.trans rem')
  obtain ⟨n, div, run⟩ := bound run
  obtain ⟨n', div', quotient⟩ := UScalar.div_spec q.id some'
  cases same (div.symm.trans div')
  obtain ⟨b, control, run⟩ := bound run
  cases b with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨_, b⟩, _, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
      cases same run
      refine ⟨rest, quotient, fun data => ?_⟩
      cases k : q.kind <;> simp [k, image.PacketKind.is_data, image.PacketKind.is_control_frame] at data control
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨b, data, run⟩ := bound run
    cases b with
    | true =>
      simp only [↓reduceIte] at run
      split at run
      · simp at run
      rename_i source
      obtain ⟨b, _, run⟩ := bound run
      have : (owner, sequence) = (o, n) := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
        · cases same run; rfl
        · split at run
          · simp at run
          · cases same run; rfl
      cases this
      exact ⟨rest, quotient, fun _ => UScalar.eq_of_val_eq (by simpa using source)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨b, _, run⟩ := bound run
      have : (owner, sequence) = (o, n) := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
        · cases same run; rfl
        · split at run
          · simp at run
          · cases same run; rfl
      cases this
      exact ⟨rest, quotient, fun yes => by rw [data] at yes; exact nomatch same yes⟩

theorem Numbered.allocated (a : Numbered im) : Allocated im := by
  intro q mq d md own sequence eq
  obtain ⟨_, _, _, _, _, _, nodes, owner, n, count, run, issued⟩ := a q mq
  have some' : nodes.val ≠ 0 := by rw [count]; exact fun none' => by rw [List.length_eq_zero_iff.mp none'] at md; cases md
  obtain ⟨rest, quotient, _⟩ := owner_checked some' run
  have : sequence = n := UScalar.eq_of_val_eq (by rw [eq, quotient, count])
  exact this ▸ issued d md (by rw [own, rest, count])

/-- **No packet is both the input of a source and the timer of a stage**, and no host gives the number of either again. -/
theorem apart_of (numbered : Numbered im) (timed : Timed im) (lanes : Lanes im) (ids : (im.flows.val.map (·.id.val)).Nodup)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i)
    (single : ∀ a ∈ im.initial_events.val, ∀ b ∈ im.initial_events.val, a.kind = .PacingTimer → a.payload.val = b.payload.val →
      b.kind = .PacingTimer ∨ b.kind = .RetransmissionTimeout) : OnSpec.PacketsApart im := by
  intro d md host s here
  have ms := List.mem_of_getElem? here
  have some' : im.nodes.val.length ≠ 0 := fun none' => by rw [List.length_eq_zero_iff.mp none'] at md; cases md
  have below {q : Packet} (mq : q ∈ im.initial_packets.val) (own : d.id.val = q.id.val % im.nodes.val.length) :
      q.id.val / im.nodes.val.length < s.next_payload_seq.val := by
    obtain ⟨f, mf, flow, _, _, _, nodes, owner, n, count, run, issued⟩ := numbered q mq
    obtain ⟨rest, quotient, _⟩ := owner_checked (count ▸ some') run
    have run := issued d md (by rw [own, rest, count])
    unfold validate.pfc.reserve.issued at run
    simp only [host, bind_ok, ↓reduceIte, lift] at run
    obtain ⟨h, read, run⟩ := bound run
    have at' : im.host_states.val[d.state_slot.val]? = some h := by simpa using slice_at read
    cases Option.some.inj (at'.symm.trans here)
    split at run
    · simp at run
    · rw [← count, ← quotient]; have := ‹¬_›; simp only [ge_iff_le, UScalar.le_equiv] at this; omega
  have low : d.id.val < im.nodes.val.length := by
    obtain ⟨j, node⟩ := List.getElem?_of_mem md
    rw [dense j d node]; exact (List.getElem?_eq_some_iff.mp node).1
  refine ⟨fun e me kind home => ?_, fun i g p staged at' waits => ?_⟩
  · obtain ⟨q, mq, id, f, mf, flow, run⟩ := lanes.inputs e me kind
    unfold validate.senders.input at run
    obtain ⟨b, data, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    have source : e.target = f.source := by simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using run
    obtain ⟨f', mf', flow', _, _, _, nodes, owner, n, count, run, _⟩ := numbered q mq
    obtain ⟨rest, _, own⟩ := owner_checked (count ▸ some') run
    obtain rfl := List.inj_on_of_nodup_map ids mf mf' (by rw [flow, flow'])
    have own : d.id.val = q.id.val % im.nodes.val.length := by rw [← count, ← rest, own data, ← source, home]
    refine ⟨_, Nat.zero_le _, below mq own, ?_⟩
    rw [← id, own]
    exact (Nat.mod_add_div _ _).symm
  · obtain ⟨some'', g₀, c, at₀, kind⟩ := staged
    cases at₀.symm.trans at'
    simp only [OnSpec.Sourced, not_forall, not_not] at some''
    obtain ⟨stage, there⟩ := some''
    obtain ⟨status, rfl⟩ := waits
    obtain ⟨⟨q, mq, id, _⟩, _, _, count, run⟩ := timed s ms i g stage c at' there kind status
    obtain ⟨e, me, is⟩ := ticks_event count run
    obtain ⟨timer, _, token, _⟩ := is
    refine ⟨fun k above eq => ?_, fun e' me' comes home eq => ?_⟩
    · rw [← id] at eq
      have := below mq (by rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low])
      rw [eq, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero some'), Nat.div_eq_of_lt low] at this
      omega
    · rcases single e me e' me' timer (by rw [token, eq]) with is | is <;> rw [comes] at is <;> cases is

end DispatchProof.Accept
