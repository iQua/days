import Proof.Accept.Evaluate
import Proof.Accept.Accepted
import Proof.Dispatch.ImageWitness

/-! # The premises that need the same proof for every image

For the image `compiled` of the open namespace, `list_premises` proves the premises of `whole_run` that are facts
about its lists, and `table_premises` the returns of the checks that read the whole image. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime HostArm
open DispatchProof.Small (leastAt note)

/-- Two lists that are read at one place are read at a place of their pairs. -/
theorem paired {α β : Type} {l : List α} {m : List β} {i : Nat} {a : α} {b : β} (one : l[i]? = some a) (two : m[i]? = some b) :
    (a, b) ∈ l.zip m := by
  rw [List.mem_iff_getElem?]; exact ⟨i, by simp [List.getElem?_zip_eq_some, one, two]⟩

theorem allocated_of {im : Start.Image} (made : ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length →
    q.id.val / im.nodes.val.length < Start.nextId im d) : Allocated im := by
  intro q mq d md own sequence eq
  have low := made q mq d md own
  rw [← eq] at low
  unfold validate.pfc.reserve.issued
  cases kind : d.kind with
  | Switch => simp
  | Host =>
    simp only [Start.nextId, kind] at low
    cases at' : im.host_states.val[d.state_slot.val]? with
    | none => simp [at'] at low
    | some h =>
      rw [at'] at low
      have read : Slice.index_usize im.host_states.deref (UScalar.cast .Usize d.state_slot) = ok h := by
        simp [Slice.index_usize, at']
      simp only [bind_ok, ↓reduceIte, lift, read]
      rw [ite_eq_right (by simpa [UScalar.le_equiv] using low)]

/-- `Unstarted`, for an image where no TCP sender has a stage that has not started. -/
theorem unstarted_of {im : Start.Image} (each : ∀ s ∈ im.host_states.val, ∀ p ∈ s.generators.val.zip s.stages.val, ∀ stage, p.2 = some stage →
    stage.activated = false → ∀ t, p.1.kind = .Tcp t → ∃ acks, validate.tcp.unreleased p.1 t acks = ok (.Ok ())) : Unstarted im :=
  fun s ms _ _ t stage one two off kind => each s ms _ (paired one two) stage rfl off t kind

theorem scheduled_of {p : event.PayloadId} {owner : event.NodeId} {nodes next emitted : U64} (above : owner.val ≤ p.val) (some' : nodes.val ≠ 0)
    (grid : (p.val - owner.val) % nodes.val = 0) (below : (p.val - owner.val) / nodes.val < next.val) (new : emitted.val ≤ (p.val - owner.val) / nodes.val) :
    validate.senders.scheduled p owner nodes next emitted = ok (.Ok ()) := by
  obtain ⟨o, sub, offset, _⟩ := Protocols.success (U64.sub_spec (x := p) (y := owner) above)
  obtain ⟨r, rem, rest⟩ := Protocols.success (UScalar.rem_spec o some')
  obtain ⟨q, div, quotient⟩ := UScalar.div_spec o some'
  have zero : r = 0#u64 := UScalar.eq_of_val_eq (by rw [rest, offset]; simpa using grid)
  unfold validate.senders.scheduled
  rw [ite_eq_right (by simpa [UScalar.lt_equiv] using above), ite_eq_right (fun is => some' (congrArg UScalar.val is)), sub, bind_ok, rem, bind_ok, zero]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, div, bind_ok]
  rw [ite_eq_right (by rw [ge_iff_le, UScalar.le_equiv, quotient, offset]; omega), ite_eq_right (by rw [UScalar.lt_equiv, quotient, offset]; omega)]

/-- `Attempted`, for an image where each TCP sender that waits has a stage that has not started. -/
theorem attempted_of {im : Start.Image} (some' : im.nodes.val.length ≠ 0) (each : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s,
    im.host_states.val[d.state_slot.val]? = some s → ∀ g ∈ s.generators.val, (∃ t, g.kind = .Tcp t) →
      (g.next_emission.status = .Scheduled → let p := g.next_emission.payload.val; d.id.val ≤ p ∧ (p - d.id.val) % im.nodes.val.length = 0 ∧
        (p - d.id.val) / im.nodes.val.length < s.next_payload_seq.val ∧ g.packets_emitted.val ≤ (p - d.id.val) / im.nodes.val.length))
    (waits : ∀ s ∈ im.host_states.val, s.generators.val.zipIdx.Forall fun p => (∃ t, p.1.kind = .Tcp t) → p.1.next_emission.status = .Blocked →
      ∃ stage, s.stages.val[p.2]? = some (some stage) ∧ stage.activated = false) : Attempted im := by
  intro d md host s at' i g t there kind nodes eq
  have first := each d md host s at' g (List.mem_of_getElem? there) ⟨t, kind⟩
  refine ⟨fun is => ?_, fun is started => ?_⟩
  rotate_left
  · obtain ⟨stage, own, off⟩ := List.forall_iff_forall_mem.mp (waits s (List.mem_of_getElem? at')) (g, i) (List.mem_zipIdx_iff_getElem?.mpr there) ⟨t, kind⟩ is
    exact absurd (started stage own) (by simp [off])
  obtain ⟨above, grid, below, new⟩ := first is
  exact scheduled_of above (eq ▸ some') (eq ▸ grid) (eq ▸ below) (eq ▸ new)

theorem parents_none {joins : Slice event.FlowId} : HostArm.parents joins .None = [] := by
  unfold HostArm.parents image.StagePredecessors.join_run
  simp [Std.Array.empty]

theorem parents_one {joins : Slice event.FlowId} {flow : event.FlowId} : HostArm.parents joins (.One flow) = [flow] := rfl

/-- `Rested` and `Awake`, from one check for each sender with a stage. -/
theorem rested_of {im : Start.Image} (each : ∀ s ∈ im.host_states.val, ∀ p ∈ s.generators.val.zip s.stages.val, ∀ stage, p.2 = some stage →
    stage.activated = false → (∀ r, p.1.kind = .Roce r → ∃ record, scalar.selective.find_sender s.roce_selective p.1.flow = ok record ∧ match record with
        | none => validate.qp.unreleased p.1 r = ok (.Ok ())
        | some x => validate.selective.unreleased p.1 r x = ok (.Ok ())) ∧
      ∀ q, p.1.kind = .Hpcc q → validate.hpcc.unreleased p.1 q = ok true) : Rested im := by
  intro s ms i g stage one two off
  obtain ⟨roce, hpcc⟩ := each s ms _ (paired one two) stage rfl off
  refine ⟨fun r kind record look => ?_, hpcc⟩
  obtain ⟨record', look', run⟩ := roce r kind
  cases Completion.same (look.symm.trans look')
  exact run

theorem awake_of {im : Start.Image} (each : ∀ s ∈ im.host_states.val, ∀ p ∈ s.generators.val.zip s.stages.val, ∀ stage, p.2 = some stage →
    stage.activated = false → ((∃ r, p.1.kind = .Roce r) ∨ (∃ q, p.1.kind = .Hpcc q) ∨ ∃ h, p.1.kind = .Falcon h) → ∀ q ∈ im.initial_packets.val,
      (image.PacketKind.travels_forward q.kind = ok true ∨ image.PacketKind.is_feedback q.kind = ok true) → p.1.flow ≠ q.flow) : Awake im := by
  intro q mq moves s ms i g stage at' there flow
  unfold validate.senders.awake
  have free (pair : (∃ r, g.kind = .Roce r) ∨ (∃ x, g.kind = .Hpcc x) ∨ ∃ h, g.kind = .Falcon h) : ∀ t, stage = some t → t.activated = true := fun t is => by
    by_contra off
    exact each s ms _ (paired at' there) t is (by simpa using off) pair q mq moves flow
  obtain ⟨data, one⟩ : ∃ b, image.PacketKind.travels_forward q.kind = ok b := ⟨_, HostArm.travels_forward _⟩
  obtain ⟨feedback, two⟩ : ∃ b, image.PacketKind.is_feedback q.kind = ok b := by cases q.kind <;> exact ⟨_, rfl⟩
  simp only [one, two, bind_ok]
  cases stage with
  | none => cases data <;> cases feedback <;> cases g.kind <;> simp
  | some t =>
  by_cases on : t.activated = true
  · cases data <;> cases feedback <;> cases g.kind <;> simp [on]
  · cases kind : g.kind with
    | Roce r => exact absurd (free (.inl ⟨r, kind⟩) t rfl) on
    | Hpcc r => exact absurd (free (.inr (.inl ⟨r, kind⟩)) t rfl) on
    | Falcon h => exact absurd (free (.inr (.inr ⟨h, kind⟩)) t rfl) on
    | _ => cases data <;> cases feedback <;> simp

/-- A loop that reads a list. -/
def feeder {A : Type} : StageProof.Feed (List A) A := ⟨⟨fun l _ => ok l.head?⟩, fun l _ => ok (l.head?, l.tail)⟩

theorem feeder_reads {A : Type} : ∀ l : List A, StageProof.Reads feeder l l
  | [] => ⟨[], rfl⟩
  | _ :: l => ⟨l, rfl, feeder_reads l⟩

/-- `Depending`, for an image without a stage that has two or more predecessors on one side. -/
theorem depending_of {im : Start.Image} (each : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s →
    (s.generators.val.zip s.stages.val).Forall fun p => ∀ stage, p.2 = some stage →
      (∀ side ∈ [stage.dependencies.local, stage.dependencies.inbound], ∀ first n, side ≠ .Join first n) ∧
        validate.stages.locals feeder p.1.flow d.id stage.dependencies.local_completed
          ((HostArm.parents im.stage_joins.deref stage.dependencies.local).map (localRead im)) = ok (.Ok ())) : Depending im := by
  intro d md host s here i g stage at' there
  obtain ⟨none', run⟩ := List.forall_iff_forall_mem.mp (each d md host s here) _ (paired at' there) stage rfl
  exact ⟨fun side mem first n is => absurd is (none' side mem first n), _, feeder, _, feeder_reads _, run⟩

theorem timed_of {im : Start.Image} (each : ∀ s ∈ im.host_states.val, ∀ p ∈ s.generators.val.zip s.stages.val, ∀ stage, p.2 = some stage →
    (∃ c, p.1.kind = .Constant c) → p.1.next_emission.status = .Scheduled →
      (∃ q ∈ im.initial_packets.val, q.id = p.1.next_emission.payload ∧ match stage.role with
        | .Compute _ => validate.senders.compute_token q p.1.flow = ok true
        | .Collective w => validate.senders.stage_notice q p.1.flow w.chunk_bytes = ok true) ∧
      ∃ d ∈ im.nodes.val, im.initial_events.val.countP (fun e => e.kind = .PacingTimer ∧ e.target = d.id ∧ e.payload = p.1.next_emission.payload ∧
        e.key.time_ns = p.1.next_emission.departure_time_ns) = 1) : Timed im := by
  intro s ms _ _ stage c one two kind status
  obtain ⟨packet, d, _, count⟩ := each s ms _ (paired one two) stage rfl ⟨c, kind⟩ status
  exact ⟨packet, d.id, 1#usize, count.symm, by simp [validate.senders.ticks_once]⟩

/-- `Hears`, from the checks of each receiver with the flow of the one before it. -/
theorem hears_of {im : Start.Image} (each : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ table ∈ answering s,
    ((none :: table.2.map fun row => some row.1).zip table.2).Forall fun p => validate.senders.hears im.flows.deref d.id p.2.1 = ok true ∧
      validate.senders.ascends p.1 p.2.1 = ok true)
    (serves : ∀ s ∈ im.host_states.val, ∀ table ∈ answering s, ∀ row ∈ table.2, ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ Serves g table.1) :
    Hears im := by
  intro d md kind s here ⟨transport, rows⟩ mr i row at'
  refine and_assoc.mp ⟨List.forall_iff_forall_mem.mp (each d md kind s here _ mr) (if i = 0 then none else (rows[i - 1]?).map (·.1), row) (List.mem_of_getElem? (i := i) ?_),
    serves s (List.mem_of_getElem? here) _ mr row (List.mem_of_getElem? at')⟩
  rw [List.getElem?_zip_eq_some]
  refine ⟨?_, at'⟩
  cases i with
  | zero => rfl
  | succ i =>
    have low : i < rows.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at').1
    simp [List.getElem?_eq_getElem low]

/-- `Numbered`, for an image without control frames. -/
theorem numbered_of {im : Start.Image} (made : ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val,
      d.id.val = q.id.val % im.nodes.val.length → q.id.val / im.nodes.val.length < Start.nextId im d)
    (some' : im.nodes.val.length ≠ 0) (owned : ∀ q ∈ im.initial_packets.val, image.PacketKind.is_control_frame q.kind = ok false ∧
      ∃ f ∈ im.flows.val, f.id = q.flow ∧
        (image.PacketKind.is_data q.kind = ok true → f.source.val = q.id.val % im.nodes.val.length) ∧
        (image.PacketKind.is_feedback q.kind = ok true → f.target.val = q.id.val % im.nodes.val.length)) : Numbered im := by
  intro q mq
  obtain ⟨plain, f, mf, flow, source, target⟩ := owned q mq
  have small : im.nodes.val.length < 2 ^ 64 := by
    have := im.nodes.property
    have : Usize.max < 2 ^ 64 := by cases h : System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]
    omega
  obtain ⟨nodes, count⟩ : ∃ n : U64, n.val = im.nodes.val.length := ⟨⟨BitVec.ofNat _ im.nodes.val.length⟩, by simpa [UScalar.val] using small⟩
  have some' : nodes.val ≠ 0 := count ▸ some'
  obtain ⟨owner, rem, rest⟩ := Protocols.success (UScalar.rem_spec q.id some')
  obtain ⟨sequence, div, quotient⟩ := UScalar.div_spec q.id some'
  obtain ⟨data, one⟩ : ∃ b, image.PacketKind.is_data q.kind = ok b := by cases q.kind <;> exact ⟨_, rfl⟩
  obtain ⟨feedback, two⟩ : ∃ b, image.PacketKind.is_feedback q.kind = ok b := by cases q.kind <;> exact ⟨_, rfl⟩
  have source (is : data = true) : owner = f.source := UScalar.eq_of_val_eq (by rw [source (by rw [one, is]), rest, count])
  have target (is : feedback = true) : owner = f.target := UScalar.eq_of_val_eq (by rw [target (by rw [two, is]), rest, count])
  refine ⟨f, mf, flow, _, Small.answers _ _ .Absent, (), nodes, owner, sequence, count, ?_, fun d md own => ?_⟩
  · unfold validate.pfc.reserve.owner
    simp only [rem, div, plain, one, two, bind_ok, Bool.false_eq_true, ↓reduceIte]
    cases data <;> cases feedback
    · rfl
    · rw [target rfl]; simp
    · rw [source rfl]; simp
    · have both := (source rfl).symm.trans (target rfl)
      rw [source rfl, both]; simp
  · exact allocated_of made q mq d md (by rw [own, rest, count]) sequence (by rw [quotient, count])

theorem half : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl

set_option hygiene false in
/-- One goal for each sender of the image with its stage. -/
macro "pairs" : tactic => `(tactic| (
  simp only [compiled, vec_val, hosts, List.forall_mem_cons, List.forall_mem_nil, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left]))

set_option hygiene false in
/-- The facts about the lists that `Accepted` has and `whole_run` does not ask for. -/
macro "extra_premises" : command => `(
theorem routed : RoutedBy compiled :=
  ⟨Unit, Unit, answers' _ _ (.Ok ()), (), (), by
    compute [answers', reads, carrier, senderOf, staged, computes, notifies, no_places, validate.PhysicalLocation.read_discriminant]⟩
theorem ticked : Ticked compiled := by
  unfold Ticked
  look [validate.senders.tick, validate.senders.ticks_at, validate.senders.tick_owner, image.PacketKind.is_timer_token,
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, core.cmp.impls.PartialEqU64.eq]
theorem unstarted : Unstarted compiled := by
  refine unstarted_of ?_
  pairs
  look [] <;> (repeat' with_reducible apply And.intro) <;> first
    | (exact ⟨⟨0#u64, 0#u64, 0#u64, 0#u64⟩, by compute⟩)
    | skip
theorem attempted : Attempted compiled := by
  refine attempted_of ?_ ?_ ?_ <;> look [List.zipIdx_cons, List.zipIdx_nil, List.Forall]
theorem recorded : Recorded compiled := by
  unfold Recorded
  look []
  try compute
theorem plain : Plain compiled := by
  unfold Plain
  look [HostArm.receiversOf, HostArm.tcpRows]
  try compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
theorem kept : Kept compiled := by
  first
    | (unfold Kept; look []; done)
    | (unfold Kept
       each []
       all_goals
         intro state has
         first
           | (cases has; done)
           | (obtain rfl := Option.some.inj has
              each []
              all_goals sender_found (⟨rfl, false, _, rfl, rfl⟩)))
theorem own_origins : Local compiled := by
  unfold Local
  look [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq]
theorem crossed {via : Wiring.Choices} : Crossed compiled via := by
  intro e me far
  exact absurd far (by revert e; look [])
theorem replied : Replied compiled := by unfold Replied; look []
theorem shaped : Shaped compiled := by
  intro s ms
  refine ⟨Unit, ⟨fun _ _ => ok (s.stages.val.any Option.isSome)⟩, (), rfl, ?_⟩
  revert s
  look [image.canonical_stages]
theorem rested : Rested compiled := by
  refine rested_of ?_
  pairs
  look [] <;> (repeat' with_reducible apply And.intro) <;> first
    | (refine ⟨none, ?_, ?_⟩ <;> compute [half] <;> done)
    | (refine ⟨_, by compute; rfl, ?_⟩; compute [half, no_bits, first_word, first_bit]; done)
    | (compute; done)
theorem awake : Awake compiled := by
  refine awake_of ?_
  pairs
  look [HostArm.travels_forward, HostArm.forward, HostArm.kindOf, image.PacketKind.is_feedback]
theorem depending : Depending compiled := by
  refine depending_of ?_
  look [List.Forall, parents_none, parents_one, localRead, sourceOf, senderOf, staged, feeder]
  try compute
theorem timed : Timed compiled := by
  refine timed_of ?_
  pairs
  look [List.countP_cons]
  try compute
theorem numbered : Numbered compiled := by
  refine numbered_of (by look [nextId]) (by look []) ?_
  look [image.PacketKind.is_control_frame, image.PacketKind.is_data, image.PacketKind.is_feedback]
theorem tokened : Start.Tokened compiled := by
  unfold Start.Tokened
  look [Start.tokenOf]
  try compute
theorem hears : Hears compiled := by
  refine hears_of ?_ ?_
  · look [List.Forall, answering, HostArm.receiversOf, HostArm.tcpRows, HostArm.recorded]
    try compute
  · each [answering, HostArm.receiversOf, HostArm.tcpRows, HostArm.recorded, List.map_cons, List.map_nil]
    all_goals sender_found (⟨rfl, false, _, rfl, rfl⟩)
theorem alone : ∃ used, validate.hpcc.alone compiled = ok (.Ok used) := by
  refine ⟨?used, ?run⟩
  case run => compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]; rfl
theorem paused : Paused compiled := by
  first
    | (left; compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]; done)
    | (right; look []; try compute))

set_option hygiene false in
/-- The premises that are facts about the lists. -/
macro "list_premises" : command => `(
theorem made : ∀ q ∈ compiled.initial_packets.val, ∀ d ∈ compiled.nodes.val, d.id.val = q.id.val % compiled.nodes.val.length →
    q.id.val / compiled.nodes.val.length < nextId compiled d := by look [nextId]
theorem ranked : Ranked compiled := by look [Ranked]
theorem segments : ∀ q ∈ compiled.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ compiled.host_states.val,
    ∀ g ∈ s.generators.val, g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d := by look [kindOf])

/-! ## Checks that read the whole image -/

/-- The counter of an LP for the origin numbers of its events. -/
def originOf (im : image.SimulationImage) (n : event.NodeId) : U64 :=
  (im.nodes.val[n.val]?).elim 0#u64 fun d => match d.kind with
    | .Host => (im.host_states.val[d.state_slot.val]?).elim 0#u64 (·.next_origin_seq)
    | .Switch => (im.switch_states.val[d.state_slot.val]?).elim 0#u64 (·.next_origin_seq)

theorem no_links : (Std.Array.empty event.LinkId).val = [] := rfl

theorem sat_val (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
    Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- The difference of two literals. -/
theorem lit_sat {a b : ℕ} (ha hb) : core.num.U64.saturating_sub (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    UScalar.ofNat (a - b) ((Nat.sub_le a b).trans ha) :=
  UScalar.eq_of_val_eq (by rw [sat_val]; simp)

/-- The greater of two literals. -/
theorem lit_max {a b : ℕ} (ha hb) : core.cmp.impls.OrdU64.max (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    (UScalar.ofNat (max a b) (max_le ha hb) : U64) :=
  UScalar.eq_of_val_eq (by simp only [core.cmp.impls.OrdU64.max]; split <;> simp_all <;> omega)

/-- The sum of two literals. -/
theorem lit_sum {a b : ℕ} (ha hb) (small : a + b ≤ 18446744073709551615) : core.num.U64.saturating_add (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    (UScalar.ofNat (a + b) (by simpa [UScalar.cMax, UScalar.rMax, U64.rMax] using small) : U64) := by
  refine UScalar.eq_of_val_eq ?_
  have own {n : ℕ} (h) : (UScalar.ofNat n h : U64).val = n := by simp
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, own, UScalar.max, UScalarTy.U64_numBits_eq]
  simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
  rw [Nat.min_eq_right (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem one_index {P : Usize → Prop} (a : P 0#usize) (i : Usize) (inside : i.val = 0) : P i := by
  have : i = 0#usize := UScalar.eq_of_val_eq (by simpa using inside)
  exact this ▸ a
theorem two_indices {P : Usize → Prop} (a : P 0#usize) (b : P 1#usize) (i : Usize) (inside : i.val ≤ 1) : P i := by
  have : i.val = 0 ∨ i.val = 1 := by omega
  rcases this with h | h
  · exact (UScalar.eq_of_val_eq (by simpa using h) : i = 0#usize) ▸ a
  · exact (UScalar.eq_of_val_eq (by simpa using h) : i = 1#usize) ▸ b

theorem four_indices {P : Usize → Prop} (a : P 0#usize) (b : P 1#usize) (c : P 2#usize) (d : P 3#usize) (i : Usize) (inside : i.val < 4) : P i := by
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases this with h | h | h | h
  · exact (UScalar.eq_of_val_eq (by simpa using h) : i = 0#usize) ▸ a
  · exact (UScalar.eq_of_val_eq (by simpa using h) : i = 1#usize) ▸ b
  · exact (UScalar.eq_of_val_eq (by simpa using h) : i = 2#usize) ▸ c
  · exact (UScalar.eq_of_val_eq (by simpa using h) : i = 3#usize) ▸ d

/-- One counter per physical switch for the validator's outgoing-link pass. -/
theorem port_counts (n : Usize) :
    alloc.vec.from_elem_global core.clone.CloneUsize 0#usize n = ok ⟨Small.lit (List.replicate n.val 0#usize)⟩ := by
  rw [Small.clones _ _ rfl, Small.vslice]

set_option hygiene false in
/-- The returns of the checks that read the whole image. The argument is the number of the LPs. -/
macro "table_premises" count:term : command => `(
theorem slots : validate.structure.state_slots compiled.nodes.deref compiled.host_states.len
    compiled.switch_states.len = ok (.Ok ()) := by compute
theorem owners : validate.ownership.unique_payloads compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref
    compiled.initial_events.deref = ok (.Ok ()) := by compute
theorem services : Services compiled := by
  unfold Services
  first
  | rw [show Routing.adaptive compiled = false by rfl, if_neg (by decide : false ≠ true)]; compute
  | rw [show Routing.adaptive compiled = true by rfl, if_pos (rfl : true = true)]; compute
theorem places : validate.placement.positions (never _) compiled.initial_events.deref () = ok (.Ok ()) := by compute
theorem flow_ids : validate.structure.flow_ids compiled.flows.deref = ok (.Ok ()) := by compute
theorem packet_ids : validate.structure.packet_ids compiled.initial_packets.deref = ok (.Ok ()) := by compute
theorem node_ids : validate.structure.node_ids compiled.nodes.deref = ok (.Ok ()) := by compute
theorem link_ids : validate.structure.link_ids compiled.links.deref = ok (.Ok ()) := by compute
theorem scanned : Nonempty (Scanned compiled.nodes.deref compiled.initial_events.deref) :=
  ⟨⟨Unit, Unit, answers' _ _ (.Ok ()), (), (), by
    compute [answers', core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body,
      core.cmp.impls.OrdU16.cmp]⟩⟩
theorem homed : Homed compiled :=
  ⟨Unit, Unit, Unit, Unit, answers _ _ (.Ok ()), answers' _ _ (.Ok ()), answers _ _ (.Ok ()), (), (), (), (), by
    compute [Routing.adaptive, answers', answers, port_counts, List.replicate_succ, List.replicate_zero]⟩
theorem reserved : ∃ next : event.NodeId → U64,
    Nonempty (Reserved compiled.nodes.deref compiled.initial_events.deref compiled.initial_packets.deref next) ∧
      ∀ d ∈ compiled.nodes.val, (next d.id).val = originAt compiled d := by
  refine ⟨originOf compiled, ⟨⟨_, _, by compute; rfl, by compute; rfl, ?_⟩⟩, by look [originOf, originAt]⟩
  rw [slice_val]
  simp only [compiled, vec_val, nodes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals
    refine ⟨_, _, $count, (0#u128, 0#u128), 0#u64, by look [vlit]; rfl, by look [vlit]; rfl, ?_⟩
    compute [originOf]
theorem sends : Sends compiled := by
  unfold Sends
  simp only [compiled, vec_val, nodes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals
    look []
    first
      | done
      | refine one_index ?_
        exact ⟨_, by compute <;> rfl⟩
      | refine two_indices ?_ ?_ <;> exact ⟨_, by compute <;> rfl⟩
      | refine four_indices ?_ ?_ ?_ ?_ <;> exact ⟨_, by compute <;> rfl⟩)

set_option hygiene false in
/-- The return of the check of the links. -/
macro "links_premise" : command => `(
theorem links_ok : validate.structure.links compiled.nodes.deref compiled.links.deref = ok (.Ok ()) := by compute)

set_option hygiene false in
/-- The returns of the checks of trimming and of marking at departure, for an image in which no port trims. -/
macro "untrimmed_premise" : command => `(
theorem untrimmed : image.SimulationImage.trim_config compiled = ok none := by
  compute [core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
theorem trimmed : ∃ config, Trimmed compiled config :=
  ⟨none, .off untrimmed (by look [] <;> compute) (by compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]) (by look [])⟩
theorem queued : Queued compiled := .none (by look [Trims.settings]))

set_option hygiene false in
/-- The returns of `sack::validate`, for an image without SACK. -/
macro "unsacked_premise" : command => `(
theorem sacked : Sacked compiled :=
  .off (by look [PortRows.Sacks]) ⟨Unit, Unit, answers _ _ (.Ok ()), answers _ _ (.Ok ()), (), (),
      ⟨Unit, answers _ _ (.Ok ()), (), ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, by compute,
        by compute [answers, alloc.collections.btree.map.BTreeMap.is_empty]⟩⟩ (by compute)
    ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, by compute⟩)

set_option hygiene false in
/-- The rows of PLB, for an image without PLB. -/
macro "unlabelled_premise" : command => `(
theorem labelled : Labelled compiled := .off (by intro plan is; look [] at is <;> (subst is; look [])))

set_option hygiene false in
/-- All of these, for an image that neither trims nor has SACK or PLB. -/
macro "options_premise" : command => `(
links_premise
untrimmed_premise
unsacked_premise
unlabelled_premise)

set_option hygiene false in
/-- The first two loops of the notes, for an image without a spray plan: the cases `one` and `two`. -/
macro "note_loops" : tactic => `(tactic| (
  case one =>
    compute [answers, reads, token, ownToken, HostArm.sprays, HostArm.needsChoice, HostArm.forward, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, HostArm.tcpRows, no_links, noting, Notes.put, note, leastAt,
      settledPath, Routing.adaptive, imagePath]
    rfl
  case two =>
    compute [answers, reads, replyBytes, hasData, HostArm.receiversOf, HostArm.tcpRows, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_sat, lit_max, lit_sum]
    rfl))

set_option hygiene false in
/-- The notes of the three loops, for an image without a spray plan. The third runs only in an image that trims. -/
macro "notes_premise" : command => `(
theorem noted : ∃ last, Noted compiled last := by
  refine ⟨?last, Unit, Unit, Unit, answers _ _ (.Ok ()), answers _ _ (alloc.vec.Vec.new _), (), (), ?first, ?last, none, by simp [compiled], ?one, ?two, untrimmed, rfl⟩
  note_loops)

end DispatchProof.Accept
