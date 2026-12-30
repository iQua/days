import Proof.Accept.Rows
import Proof.Accept.Readers
import Proof.Stage.Dependencies
import Proof.Roce.Release
import Proof.Selective.Release
import Proof.Hpcc.State

/-! # What the validator says about the stages of an image

A queue pair whose stage has not started has sent nothing (`Rested`), and no packet of it is on the way (`Awake`). Each stage lists each
predecessor once, and its local predecessors are stages of the same host (`Depending`). The timer of a stage that has started is pending
(`Timed`), and no host gives the number of a packet of the image again (`Numbered`). [StagesOnSpec.lean](StagesOnSpec.lean) proves from
these rows what the theorems about a run with stages need. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (kindOf parents)

variable {im : Image}

/-! ## Queue pairs that wait for their stage -/

/-- **`qp::unreleased`, `selective::unreleased` or `hpcc::unreleased` accepted each queue pair whose stage has not started**, with the
    selective record of its flow. -/
def Rested (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage, s.generators.val[i]? = some g → s.stages.val[i]? = some (some stage) → stage.activated = false →
    (∀ r, g.kind = .Roce r → ∀ record, scalar.selective.find_sender s.roce_selective g.flow = ok record → match record with
      | none => validate.qp.unreleased g r = ok (.Ok ())
      | some x => validate.selective.unreleased g r x = ok (.Ok ())) ∧
    ∀ q, g.kind = .Hpcc q → validate.hpcc.unreleased g q = ok true

/-- **`senders::awake` accepted each data packet, also one that a port has cut, and each feedback packet**, with the sender of its flow and the stage of that sender. -/
def Awake (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, (image.PacketKind.travels_forward q.kind = ok true ∨ image.PacketKind.is_feedback q.kind = ok true) →
    ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage, s.generators.val[i]? = some g → s.stages.val[i]? = some stage → g.flow = q.flow →
      validate.senders.awake q g.kind stage = ok true

/-- **A queue pair whose stage has not started waits for nothing**: its status is `Blocked`. -/
theorem Rested.asleep (r : Rested im) : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage, s.generators.val[i]? = some g →
    s.stages.val[i]? = some (some stage) → stage.activated = false → ((∃ r, g.kind = .Roce r) ∨ ∃ q, g.kind = .Hpcc q) →
      g.next_emission.status = .Blocked := by
  intro s ms i g stage at' there off pair
  obtain ⟨roce, hpcc⟩ := r s ms i g stage at' there off
  rcases pair with ⟨x, kind⟩ | ⟨x, kind⟩
  · obtain ⟨record, look⟩ := HostArm.record_search_ends s.roce_selective g.flow
    have run := roce x kind record look
    cases record with
    | none => exact ((RoceProof.unreleased_refines g x).mp run).status
    | some _ => exact (SelectiveProof.unreleased_spec run).queue.status
  · exact (HpccProof.unreleased_spec (hpcc x kind)).status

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

end DispatchProof.Accept
