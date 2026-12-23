import Proof.Accept.Evaluate
import Proof.Accept.Accepted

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
      rw [if_neg (by simpa [UScalar.le_equiv] using low)]

/-- `Unstarted`, for an image where no TCP sender has a stage that has not started. -/
theorem unstarted_of {im : Start.Image} (each : ∀ s ∈ im.host_states.val, ∀ p ∈ s.generators.val.zip s.stages.val, ∀ stage, p.2 = some stage →
    stage.activated = false → ∀ t, p.1.kind ≠ .Tcp t) : Unstarted im :=
  fun s ms _ _ t stage one two off kind => absurd kind (each s ms _ (paired one two) stage rfl off t)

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

/-- `Attempted`, for an image where no TCP sender waits. -/
theorem attempted_of {im : Start.Image} (some' : im.nodes.val.length ≠ 0) (each : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s,
    im.host_states.val[d.state_slot.val]? = some s → ∀ g ∈ s.generators.val, (∃ t, g.kind = .Tcp t) → g.next_emission.status ≠ .Blocked ∧
      (g.next_emission.status = .Scheduled → let p := g.next_emission.payload.val; d.id.val ≤ p ∧ (p - d.id.val) % im.nodes.val.length = 0 ∧
        (p - d.id.val) / im.nodes.val.length < s.next_payload_seq.val ∧ g.packets_emitted.val ≤ (p - d.id.val) / im.nodes.val.length)) : Attempted im := by
  intro d md host s at' i g t there kind nodes eq
  obtain ⟨awake, first⟩ := each d md host s at' g (List.mem_of_getElem? there) ⟨t, kind⟩
  refine ⟨fun is => ?_, fun is => absurd is awake⟩
  obtain ⟨above, grid, below, new⟩ := first is
  exact scheduled_of above (eq ▸ some') (eq ▸ grid) (eq ▸ below) (eq ▸ new)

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
theorem ticked : Ticked compiled := by unfold Ticked; look [validate.senders.tick, image.PacketKind.is_timer_token]
theorem unstarted : Unstarted compiled := by
  refine unstarted_of ?_
  pairs; look []
theorem attempted : Attempted compiled := by
  refine attempted_of ?_ ?_ <;> look []
theorem recorded : Recorded compiled := by
  unfold Recorded
  look []
  try compute
theorem plain : Plain compiled := by
  unfold Plain
  look [HostArm.receiversOf]
  try compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
theorem replied : Replied compiled := by unfold Replied; look []
theorem tokened : Start.Tokened compiled := by
  unfold Start.Tokened
  look [Start.tokenOf]
  try compute
theorem hears : Hears compiled := by
  unfold Hears
  look [HostArm.receiversOf]
  try compute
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

set_option hygiene false in
/-- The returns of the checks that read the whole image. The argument is the number of the LPs. -/
macro "table_premises" count:term : command => `(
theorem slots : validate.structure.state_slots compiled.nodes.deref compiled.host_states.len
    compiled.switch_states.len = ok (.Ok ()) := by compute
theorem owners : validate.ownership.unique_payloads compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref
    compiled.initial_events.deref = ok (.Ok ()) := by compute
theorem services : validate.placement.service_events compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref
    compiled.initial_events.deref = ok (.Ok ()) := by compute
theorem places : validate.placement.positions (never _) (never _) compiled.initial_events.deref () () = ok (.Ok ()) := by compute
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
    compute [answers', answers]⟩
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
      | refine two_indices ?_ ?_ <;> exact ⟨_, by compute <;> rfl⟩)

set_option hygiene false in
/-- The notes of `packets::check` and `packets::senders`, for an image without a spray plan. -/
macro "notes_premise" : command => `(
theorem noted : ∃ last, Noted compiled last := by
  refine ⟨?last, Unit, Unit, Unit, answers _ _ (.Ok ()), answers _ _ (alloc.vec.Vec.new _), (), (), ?first, by simp [compiled], ?one, ?two⟩
  case one =>
    compute [answers, reads, token, ownToken, HostArm.sprays, HostArm.forward, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, no_links, noting, Notes.put, note, leastAt,
      imagePath]
    rfl
  case two =>
    compute [answers, reads, replyBytes, hasData, HostArm.receiversOf, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_sat, lit_max, lit_sum]
    rfl)

end DispatchProof.Accept
