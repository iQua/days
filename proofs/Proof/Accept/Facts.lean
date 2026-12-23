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

theorem unreleased_of {l : List image.FlowGeneratorState} {stages : List (Option image.CollectiveStage)}
    (each : ∀ p ∈ l.zip stages, ∀ s, p.2 = some s → s.activated = false → ∀ t, p.1.kind = .Tcp t →
      p.1.next_emission.status = .Blocked ∧ t.next_sequence.val = 0) : Unreleased l stages :=
  fun _ _ s t one two off kind => each _ (paired one two) s rfl off t kind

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
theorem inputs : ∀ e ∈ compiled.initial_events.val, e.kind = .PacketArrival → ∀ d ∈ compiled.initial_packets.val, d.id = e.payload →
    kindOf d.kind = .data := by look [kindOf]
theorem live : ∀ q ∈ compiled.initial_packets.val, (SwitchArm.factsOf q).travels → held compiled q.id = true := by
  look [SwitchArm.factsOf, SwitchArm.Facts.travels, kindOf, PacketKind.deliveryLane, held]
theorem unfinished : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ¬HostArm.Idle g → ∀ r, openLoop g = some r →
    g.bytes_emitted.val < r.total_bytes.val := by look [openLoop]
theorem either : Creditless compiled ∨ Pauseless compiled := by
  first
    | (left; unfold Creditless; look [creditOf]; done)
    | (right; unfold Pauseless; look [pfcOf]))

set_option hygiene false in
/-- The premises that are facts about the lists. -/
macro "list_premises" : command => `(
theorem one_queue : OneQueue compiled := by unfold OneQueue; look []
theorem claims : Claims compiled := by unfold Claims; look [kindOf]
theorem made : ∀ q ∈ compiled.initial_packets.val, ∀ d ∈ compiled.nodes.val, d.id.val = q.id.val % compiled.nodes.val.length →
    q.id.val / compiled.nodes.val.length < nextId compiled d := by look [nextId]
theorem unreleased : ∀ s ∈ compiled.host_states.val, HostArm.Unreleased s.generators.val s.stages.val := by
  intro s ms
  refine unreleased_of ?_
  revert s
  pairs; look []
theorem issued : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued compiled.nodes.val.length s.next_payload_seq.val g := by
  unfold HostArm.IdsIssued; look []
theorem few : ∀ plan, compiled.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30 ∧ plan.fabric.param_b.val ≤ 2 ^ 15 := by look []
theorem tokens : Start.Tokens compiled := by unfold Start.Tokens; look [Start.tokenOf, kindOf]
theorem named : ∀ e ∈ compiled.initial_events.val, e.kind ≠ .RetransmissionTimeout →
    ∃ q ∈ compiled.initial_packets.val, q.id = e.payload := by look []
theorem ranked : Ranked compiled := by look [Ranked]
theorem separate : Edges.Separate compiled := by
  constructor <;> look [kindOf, edgeOf, HostArm.receiversOf, Edges.Cumulative, Edges.Unrecorded, HostArm.recorded]
theorem segments : ∀ q ∈ compiled.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ compiled.host_states.val,
    ∀ g ∈ s.generators.val, g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d := by look [kindOf]
theorem late : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ∀ d, g.kind = .Dcqcn d →
    compiled.stop_time_ns.val < g.next_emission.departure_time_ns.val →
      d.rate.credit_quanta.val + d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val ≤ 2 ^ 128 - 1 := by look []
theorem away : ∀ n ∈ compiled.nodes.val, n.kind = .Switch → ∀ s, compiled.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, ∀ l, compiled.links.val[m.2.val]? = some l → l.source ≠ n.id := by
  look [watches, pfcOf, creditOf])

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
    compute [answers, reads, token, ownToken, held, senderOf, staged, computes, HostArm.receiversOf, no_links, noting, Notes.put, note, leastAt,
      sprayedPath, imagePath]
    rfl
  case two =>
    compute [answers, reads, replyBytes, hasData, HostArm.receiversOf, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_sat, lit_max, lit_sum]
    rfl)

end DispatchProof.Accept
