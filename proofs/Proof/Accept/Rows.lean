import Proof.Accept.Flags
import Proof.Dispatch.WholeRun
import Proof.Dispatch.OnSpec.Checked

/-! # What single calls of the validator say about an image

Each definition says that one extracted check returned `Ok` for each row of a table. Each theorem gives the fact about the
image that a premise of `whole_run` asks for. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open DispatchProof.Completion (creditOf pfcOf)
open HostArm (kindOf receiversOf)

variable {im : Image}

/-! ## The mechanisms that an image uses -/

/-- No port of the image has a monitor for credits. -/
def Creditless (im : Image) : Prop := ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none

/-- No port of the image has a monitor for PFC. -/
def Pauseless (im : Image) : Prop := ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, pfcOf q.pfc = none

/-- **`validate_credit` accepted the image**: it has no credits, or `credit::pausing` found no port with PFC at any switch. -/
def Paused (im : Image) : Prop :=
  device_pfc.image_has_credit im = ok false ∨ ∀ s ∈ im.switch_states.val, validate.credit.pausing s.queues.deref = ok none

theorem Paused.either (p : Paused im) : Creditless im ∨ Pauseless im :=
  p.imp credit_none fun none' s mem q inQ => pausing_none (none' s mem) q (by simpa using inQ)

/-- `spray::plan` accepted the spray plan, if the image has one. -/
def Planned (im : Image) : Prop := ∀ plan, im.spray = some plan → validate.spray.plan im plan = ok (.Ok ())

/-- **An accepted spray plan** is in an image without Swift and without HPCC, with a valid configuration, a size that the tables hold, a valid shape
    and an entry for each host. -/
theorem plan_checked {plan : spray.SprayImage} (run : validate.spray.plan im plan = ok (.Ok ())) :
    scalar.image_has_swift im = ok false ∧ scalar.image_has_hpcc im = ok false ∧ spray.config_valid plan.config = ok true ∧
      validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len = ok true ∧ spray.fabric_shape_valid plan.fabric = ok true ∧
      plan.fabric.host_switch.val.length = im.host_states.val.length := by
  unfold validate.spray.plan at run
  obtain ⟨swift, one, run⟩ := bound run
  cases swift with
  | true => simp at run
  | false =>
  obtain ⟨hpcc, two, run⟩ := bound run
  cases hpcc with
  | true => simp at run
  | false =>
  obtain ⟨valid, three, run⟩ := bound run
  cases valid with
  | false => simp at run
  | true =>
  obtain ⟨fits, four, run⟩ := bound run
  cases fits with
  | false => simp_all
  | true =>
  obtain ⟨shape, five, run⟩ := bound run
  cases shape with
  | false => simp at run
  | true =>
  refine ⟨one, two, three, four, five, ?_⟩
  by_contra other
  simp [UScalar.neq_to_neq_val, other] at run

/-- For the images of this folder, whose fabrics have up to four links in a row. -/
theorem four_fit : ¬Usize.max < 4 := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
  omega

theorem plan_accepted_of {plan : spray.SprayImage} (swift : scalar.image_has_swift im = ok false) (hpcc : scalar.image_has_hpcc im = ok false)
    (valid : spray.config_valid plan.config = ok true) (fits : validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len = ok true)
    (shape : spray.fabric_shape_valid plan.fabric = ok true) (size : plan.fabric.host_switch.len = im.host_states.len) :
    validate.spray.plan im plan = ok (.Ok ()) := by
  simp [validate.spray.plan, swift, hpcc, valid, fits, shape, size]

/-- **An image that `hpcc::alone` accepted** has no selective recovery and no Swift, if it has HPCC. -/
theorem alone_checked {used : Bool} (run : validate.hpcc.alone im = ok (.Ok used)) (on : scalar.image_has_hpcc im = ok true) :
    im.host_states.val.any (·.roce_selective.isSome) = false ∧ scalar.image_has_swift im = ok false := by
  unfold validate.hpcc.alone at run
  simp only [on, bind_ok, ↓reduceIte] at run
  obtain ⟨selective, one, run⟩ := bound run
  cases selective with
  | true => simp at run
  | false =>
  obtain ⟨swift, two, run⟩ := bound run
  cases swift with
  | true => simp at run
  | false => exact ⟨selective_none one, two⟩

/-! ## Packets -/

/-- **The packet of each pending pacing timer passed `senders::tick`.** -/
def Ticked (im : Image) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧ validate.senders.tick q = ok true

theorem Ticked.claims (t : Ticked im) : Claims im := by
  intro e mem kind
  obtain ⟨q, mq, id, run⟩ := t e mem kind
  refine ⟨q, mq, id, ?_⟩
  unfold validate.senders.tick at run
  cases k : q.kind <;> cases mark : q.ecn_marked <;> simp_all [kindOf, image.PacketKind.is_timer_token]

/-- **`reserve::issued` accepted each packet at the LP that made it.** -/
def Allocated (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length → ∀ sequence : U64,
    sequence.val = q.id.val / im.nodes.val.length → validate.pfc.reserve.issued d im.host_states.deref sequence = ok (.Ok ())

/-- **Each packet of the image is below the counter of its LP.** For a switch, `reserve::check` compared it with the counter of the events. -/
theorem Allocated.made (a : Allocated im) {next : event.NodeId → U64}
    (reserved : Reserved im.nodes.deref im.initial_events.deref im.initial_packets.deref next)
    (counts : ∀ d ∈ im.nodes.val, (next d.id).val = originAt im d) :
    ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length →
      q.id.val / im.nodes.val.length < nextId im d := by
  intro q mq d md own
  cases kind : d.kind with
  | Host =>
    obtain ⟨sequence, eq⟩ : ∃ s : U64, s.val = q.id.val / im.nodes.val.length :=
      ⟨⟨BitVec.ofNat _ (q.id.val / im.nodes.val.length)⟩, 
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) q.id.bv.isLt))⟩
    have run := a q mq d md own sequence eq
    rw [← eq]
    unfold validate.pfc.reserve.issued at run
    simp only [kind, bind_ok, ↓reduceIte, lift] at run
    obtain ⟨h, read, run⟩ := bound run
    have at' := slice_at read
    split at run
    · simp at run
    · rename_i below
      have at' : im.host_states.val[d.state_slot.val]? = some h := by simpa using at'
      simp only [nextId, kind, at', Option.elim_some]
      simpa [UScalar.le_equiv] using below
  | Switch =>
    have := reserved.payloads_below d (by simpa using md) kind q (by simpa using mq) (by simpa using own.symm)
    rw [counts d md] at this
    simpa [nextId, originAt, kind] using this

/-- **A source brings in only data** (`senders::input`). -/
theorem inputs_data (lanes : Lanes im) (unique : (im.initial_packets.val.map (·.id.val)).Nodup) :
    ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → ∀ d ∈ im.initial_packets.val, d.id = e.payload → kindOf d.kind = .data := by
  intro e mem kind d md id
  obtain ⟨q, mq, same', f, _, _, run⟩ := lanes.inputs e mem kind
  obtain rfl := List.inj_on_of_nodup_map unique md mq (by rw [id, same'])
  unfold validate.senders.input at run
  obtain ⟨data, is, run⟩ := bound run
  cases data with
  | false => simp at run
  | true => cases k : d.kind <;> simp_all [kindOf, image.PacketKind.is_data, HostArm.forward]

/-! ## Swift -/

/-- **`senders::hears` accepted each Swift receiver at the host that has it.** -/
def Hears (im : Image) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ r ∈ (receiversOf s).swift,
    validate.senders.hears im.flows.deref d.id r.flow = ok true

/-- **No host sends a flow that it receives.** -/
theorem Hears.sided (h : Hears im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im) :
    HostArm.OneSided im := by
  intro s mem r mr g mg flow
  obtain ⟨i, here⟩ := List.getElem?_of_mem mem
  obtain ⟨m, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨d, md, kind, slot, f, source, _, there, _⟩ := Senders.placed hosts sends here at'
  have run := h d md kind s (slot ▸ here) r mr
  unfold validate.senders.hears at run
  simp only [lift, bind_ok, ← flow] at run
  split at run
  · simp at run
  obtain ⟨g', read, run⟩ := bound run
  have at' := slice_at read
  have : g' = f := Option.some.inj ((show im.flows.val[_]? = some g' by simpa using at').symm.trans there)
  subst this
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · simp at run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, source] at run
  · simp at run

/-- **The packet of each drain timer is in the image** (`validate_receiver_drain`). -/
theorem drained_of (vetted : OnSpec.Vetted im) : Drained im := by
  intro s mem r mr
  obtain ⟨_, _, _, _, _, _, _, token, _, _, own, run⟩ := vetted.receivers s mem r mr
  unfold RustSwift.validate.swift.validate_receiver_state at run
  obtain ⟨c, _, run⟩ := bound run
  cases c with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨c, _, run⟩ := bound run
  cases c with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold RustSwift.validate.swift.validate_receiver_drain at run
  cases token with
  | none => simp at run
  | some d =>
  dsimp only at run
  obtain ⟨md, id⟩ := own d rfl
  refine ⟨d, md, id, ?_⟩
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · simp at run
  obtain ⟨is, kind, run⟩ := bound run
  cases is with
  | false => simp at run
  | true => cases k : d.kind <;> rw [k] at kind <;> first | rfl | exact nomatch same kind

end DispatchProof.Accept
