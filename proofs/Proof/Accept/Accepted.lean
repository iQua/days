import Proof.Accept.Notes
import Proof.Dispatch.WholeRun
import Proof.Dispatch.MonitorLanes
import Proof.Dispatch.OnSpec.Checked

/-! # What the validator checked, as one premise

`Accepted` lists the calls of `validate_passes` ([validate.rs](../../../executor/src/validate.rs)) that the first
theorem about a whole run needs. `Accepted.premises` proves all premises of `whole_run` about the image from it, and
`Accepted.walks` those about the paths of the packets.

A field is one of three kinds.
* *Return*: an extracted function returned `Ok` for a whole table of the image. A closure that the function calls
  is one of [Readers.lean](Readers.lean), or any closure if the proof reads nothing of it.
* *Rows*: the extracted check of one row returned `Ok` for each row. The loop and the lookup around it are in
  `validate.rs`, and are not extracted.
* *Compiler*: no check of the validator implies it for each image that it accepts. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live
open DispatchProof.Start DispatchProof.Model DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf flowOf Idle fixedOf receiversOf)

/-- `flows::check` returned `Ok`, where `carrier` read the stage of the flow's sender. -/
def RoutedBy (im : Image) : Prop :=
  ∃ (E A : Type) (sender : core.ops.function.FnMut A image.FlowDescriptor (core.result.Result Unit E)) (a a' : A),
    validate.flows.check sender (reads (carrier im)) im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a () = ok (.Ok (), a')

/-- `packets::check` and then `packets::senders` returned `Ok` and left the notes `last`. Only for an image with a
    spray plan is the closure for the hops of a flow called, and then it lists what `for_each_forward_hop` does. -/
def Noted (im : Image) (last : Notes) : Prop :=
  ∃ (E F P : Type) (frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E))
    (hops : core.ops.function.Fn P image.FlowDescriptor (alloc.vec.Vec (event.LinkId × event.NodeId))) (f : F) (p : P) (first : Notes),
    (im.spray.isSome = true → ∀ f ∈ im.flows.val, ∀ all, hops.call p f = ok all → forwardHops im f = some all.val) ∧
    validate.packets.check (reads (token im)) (reads (ownToken im)) frame (reads (sprayedPath im)) (reads (held im)) noting
      im.links.deref im.flows.deref im.initial_packets.deref () () f () () ⟨[], []⟩ = ok (.Ok (), first) ∧
    validate.packets.senders hops (reads (replyBytes im)) (reads (hasData im)) noting
      im.links.deref im.flows.deref im.host_states.deref im.spray.isSome p () () first = ok (.Ok (), last)

/-- The least packet and the length of an open-loop source: a token bucket or plain DCQCN. -/
def openLoop (g : image.FlowGeneratorState) : Option image.RateGenerator :=
  match g.kind with
  | .Rate r => some r
  | .Dcqcn d => some d.rate
  | _ => none

/-- No port of the image has a monitor for credits. -/
def Creditless (im : Image) : Prop := ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none

/-- No port of the image has a monitor for PFC. -/
def Pauseless (im : Image) : Prop := ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, pfcOf q.pfc = none

/-- **The validator accepted the image** and left the notes `last`. The flags are those of the driver. -/
structure Accepted (HPCC SPRAY SWIFT : Bool) (im : Image) (last : Notes) : Prop where
  -- Returns.
  nodeIds : validate.structure.node_ids im.nodes.deref = ok (.Ok ())
  linkIds : validate.structure.link_ids im.links.deref = ok (.Ok ())
  flowIds : validate.structure.flow_ids im.flows.deref = ok (.Ok ())
  packetIds : validate.structure.packet_ids im.initial_packets.deref = ok (.Ok ())
  slots : validate.structure.state_slots im.nodes.deref im.host_states.len im.switch_states.len = ok (.Ok ())
  flows : RoutedBy im
  ports : Homed im
  packets : Noted im last
  events : Nonempty (Scanned im.nodes.deref im.initial_events.deref)
  services : validate.placement.service_events im.nodes.deref im.host_states.deref im.switch_states.deref
    im.initial_events.deref = ok (.Ok ())
  owners : validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
    im.initial_events.deref = ok (.Ok ())
  positions : ∃ (T0 T1 : Type) (segment : core.ops.function.Fn T0 event.PayloadId Bool)
    (siblings : core.ops.function.Fn T1 (Raw × Raw) Bool) (s0 : T0) (s1 : T1),
    validate.placement.positions segment siblings im.initial_events.deref s0 s1 = ok (.Ok ()) ∧ Siblings im (imagePath im) siblings s1
  flag : scalar.image_has_hpcc im = ok HPCC
  -- Rows of `validate_generators` and of the checks of one transport.
  sends : Sends im
  asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g
  heard : Heard im
  bound : Bound im
  recovery : OnSpec.Recovery im
  hpcc : scalar.image_has_hpcc im = ok true → OnSpec.HpccChecked im
  vetted : OnSpec.Vetted im
  constants : OnSpec.ConstantsAll im
  numbered : OnSpec.PacketsApart im
  rates : OnSpec.RatesAll im
  stages : OnSpec.Startable im
  unreleased : ∀ s ∈ im.host_states.val, HostArm.Unreleased s.generators.val s.stages.val
  issued : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, HostArm.IdsIssued im.nodes.val.length s.next_payload_seq.val g
  sequenced : Sequenced im
  fit : Fit im
  tokens : Tokens im
  claims : Claims im
  separate : Edges.Separate im
  staging : Staging im (marked im)
  /-- A receiver has a sender of its flow, and the reply that `packets::senders` counts with is no larger than its own. -/
  answered : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (receiversOf s) s.roce_selective,
    ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, flowOf im g.flow = some f →
      ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val
  -- Rows of `validate_events`, `validate_owned_service_state`, `validate_pfc` and `validate_spray_image`.
  inputs : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → ∀ d ∈ im.initial_packets.val, d.id = e.payload → kindOf d.kind = .data
  lanes : Lanes im
  named : ∀ e ∈ im.initial_events.val, e.kind ≠ .RetransmissionTimeout → ∃ q ∈ im.initial_packets.val, q.id = e.payload
  stands : Stands im (imagePath im)
  tables : Tabled im
  made : ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length →
    q.id.val / im.nodes.val.length < nextId im d
  reserved : ∃ next : event.NodeId → U64, Nonempty (Reserved im.nodes.deref im.initial_events.deref im.initial_packets.deref next) ∧
    ∀ d ∈ im.nodes.val, (next d.id).val = originAt im d
  paced : Paced im
  ranked : Ranked im
  policy : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, QueueRole.Admitted q.drop_mark
  /-- `validate_pfc` accepts credits or PFC, and not both. -/
  either : Creditless im ∨ Pauseless im
  spraying : Sprayable im
  moded : SPRAY = im.spray.isSome
  apart : HPCC = true → im.host_states.val.any (·.roce_selective.isSome) = false
  alone : HPCC = true → SPRAY = false
  transport : match SWIFT with
    | false => ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token HPCC d.kind
    | true => HPCC = false ∧ SPRAY = false ∧ (∀ d ∈ im.initial_packets.val, d.kind ≠ .HpccPacingTimer) ∧ HostArm.OneSided im ∧ Drained im
  -- Compiler.
  one : OneQueue im
  /-- A spray plan is small. A fat tree has at most 2^15 planes, but the validator has no limit for a rail fabric. -/
  few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30 ∧ plan.fabric.param_b.val ≤ 2 ^ 15
  /-- A packet of a sprayed flow that has no choice yet has a sender, which sends it next. The validator checks it for a flow
      with a sender, but it also accepts such a packet without one. -/
  early : ∀ q ∈ im.initial_packets.val, HostArm.sprays im q = true → imagePath im q.id = none →
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ ¬Idle g ∧ (fixedOf g).2.least ≤ q.size_bytes.val
  /-- A monitor watches the link of another LP. -/
  away : ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, ∀ l, im.links.val[m.2.val]? = some l → l.source ≠ n.id
  /-- An event or a queue names each packet that travels. -/
  live : ∀ q ∈ im.initial_packets.val, (factsOf q).travels → held im q.id = true
  /-- An open-loop source that has not finished has bytes left. The validator checks it for a source that has not stopped. -/
  unfinished : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ¬Idle g → ∀ r, openLoop g = some r → g.bytes_emitted.val < r.total_bytes.val
  -- Return, in an image with a spray plan.
  configured : ∀ plan, im.spray = some plan → spray.config_valid plan.config = ok true

variable {HPCC SPRAY SWIFT : Bool} {im : Image} {last : Notes}

/-- `flows::check` accepted the flows. -/
theorem RoutedBy.routed (by' : RoutedBy im) : Routed im := by
  obtain ⟨E, A, sender, a, a', run⟩ := by'
  exact ⟨E, A, Unit, sender, _, a, a', (), run⟩

/-- **A flow that a compute stage sends has no route** (`flows::flow`, the case `Timer`). -/
theorem RoutedBy.timer (by' : RoutedBy im) {f : image.FlowDescriptor} (mem : f ∈ im.flows.val) (own : (senderOf im f.id).any computes = true) :
    f.route.val = [] := by
  obtain ⟨E, A, sender, a, a', run⟩ := by'
  obtain ⟨s, t, here⟩ := flows_run run f mem
  unfold validate.flows.flow at here
  split at here
  · simp at here
  split at here
  · simp at here
  obtain ⟨⟨r, u⟩, _, here⟩ := Completion.bound here
  cases r with
  | Err => simp at here
  | Ok =>
  obtain ⟨r, _, here⟩ := Completion.bound here
  cases r with
  | Err => simp at here
  | Ok =>
  simp only [reads, carrier, own, ↓reduceIte, bind_ok] at here
  obtain ⟨_, _, here⟩ := Completion.bound here
  split at here
  · obtain ⟨none', is, here⟩ := Completion.bound here
    cases none' with
    | false => simp at here
    | true => simpa [alloc.vec.Vec.is_empty, List.length_eq_zero_iff] using is
  · simp at here

/-- `packets::check` accepted the packets. -/
theorem Noted.carried (noted : Noted im last) : Carried im := by
  obtain ⟨E, F, _, frame, _, f, _, first, _, run, _⟩ := noted
  exact ⟨E, _, _, F, _, _, _, _, _, frame, _, _, _, _, _, f, _, _, _, _, run, fun q _ is => token_sent (by simpa [reads] using is)⟩

/-- **Only data and the ACK of a DCTCP receiver have the ECN bit** (`placement::may_mark`). -/
theorem Noted.marks (noted : Noted im last) : ∀ d ∈ im.initial_packets.val, d.ecn_marked = true → (kindOf d.kind).carriesMark = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := noted
  intro q mem mark
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each q mem
  unfold Judged validate.packets.packet at here
  obtain ⟨own, _, here⟩ := Completion.bound here
  cases own with
  | true =>
    -- The token of a compute stage is data.
    obtain ⟨data, is, here⟩ := Completion.bound here
    cases data with
    | false => simp at here
    | true =>
    unfold validate.senders.compute_token at is
    obtain ⟨_, _, is⟩ := Completion.bound is
    split at is
    · split at is
      · obtain ⟨plain, kind, is⟩ := Completion.bound is
        cases plain with
        | false => simp at is
        | true => cases k : q.kind with
          | Data => rfl
          | _ => rw [k] at kind; exact nomatch Completion.same kind
      · simp at is
    · simp at is
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, mark] at here
  obtain ⟨timer, _, here⟩ := Completion.bound here
  have checked {E : Type} {next : Result (core.result.Result Unit (validate.packets.Rule E) × Notes)} {flow : image.FlowDescriptor}
      (run : (do let b ← validate.placement.may_mark q.kind flow.dctcp
                 if b = true then next else ok (core.result.Result.Err validate.packets.Rule.Mark, x)) = ok (core.result.Result.Ok (), y)) : (kindOf q.kind).carriesMark = true := by
    obtain ⟨may, is, run⟩ := Completion.bound run
    cases may with
    | false => simp at run
    | true => exact may_mark is
  split at here
  · split at here
    · obtain ⟨o, _, here⟩ := Completion.bound here
      cases o with
      | none => simp at here
      | some flow => exact checked here
    · simp at here
  · obtain ⟨o, _, here⟩ := Completion.bound here
    cases o with
    | none => simp at here
    | some flow => exact checked here

theorem hasData_of {q : Packet} (mem : q ∈ im.initial_packets.val) (data : kindOf q.kind = .data) : hasData im q.flow = true := by
  refine List.any_eq_true.mpr ⟨q, mem, ?_⟩
  cases kind : q.kind <;> simp_all [kindOf, HostArm.forward, image.PacketKind.is_data]

/-- **What the closures of the two loops read** (`Noting`). -/
theorem Accepted.noting (a : Accepted HPCC SPRAY SWIFT im last) :
    Noting (reads (token im)) (reads (sprayedPath im)) (reads (held im)) (reads (replyBytes im)) (reads (hasData im)) im () () () () () where
  paths q _ := rfl
  live q mem travels := by simp [reads, a.live q mem travels]
  computes q mem is f found := by
    obtain ⟨mem, id⟩ := Wiring.flow_known found
    exact a.flows.timer (by simpa [slice_val] using mem) (by rw [id]; simpa [reads, token] using is)
  resident q mem data := by simp [reads, hasData_of mem data]
  counted s ms g mg busy size total := by
    have left := a.unfinished s ms g mg busy
    have asked := a.asked s ms g mg
    have whole {r : image.RateGenerator} {n : U64} (own : openLoop g = some r) (run : validate.source.rate_remaining g r = ok (.Ok n)) :
        g.bytes_emitted.val % r.packet_size_bytes.val = 0 ∧ g.bytes_emitted.val < r.total_bytes.val :=
      ⟨(rate_edge run).resolve_left (left _ own).ne, left _ own⟩
    unfold Asked at asked
    cases kind : g.kind <;> simp only [kind] at asked <;> simp only [fixedOf, kind, reduceCtorEq, false_or, or_false, false_implies]
    all_goals
      rintro ⟨rfl, rfl⟩
      exact whole (by simp [openLoop, kind]) asked.choose_spec
  answered := a.answered

/-- **The checks of the senders and receivers**, as the theorems about the steps of a run ask for them. -/
theorem Accepted.checked (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.Checked im := { a with silent := a.staging.notices }

/-- **The premises of `whole_run` about the image.** -/
theorem Accepted.premises (a : Accepted HPCC SPRAY SWIFT im last) : Admissible HPCC SPRAY SWIFT im ∧ Staging im (marked im) := by
  have screened : Screened HPCC SPRAY im :=
    { a with
      few := fun plan is => (a.few plan is).1
      scan := a.events
      routed := a.flows.routed
      homed := a.ports
      carried := a.packets.carried
      places := a.positions
      marks := ⟨a.packets.marks, a.inputs⟩ }
  refine ⟨?_, a.staging⟩
  have last := a.transport
  cases SWIFT with
  | false => exact { screened with ticks := last }
  | true =>
    obtain ⟨rfl, rfl, unpaced, sided, drained⟩ := last
    exact ⟨rfl, rfl, { screened with unpaced, sided, drained }⟩

/-- **The monitors watch the lanes that the driver claims**: those of `monitors::pause` in an image without credits,
    those of `monitors::grants` in an image without PFC. -/
theorem Accepted.watching (a : Accepted HPCC SPRAY SWIFT im last) :
    (Creditless im → Watching im (pauseClaims im)) ∧ (Pauseless im → Watching im (grantClaims im)) :=
  ⟨fun plain => ⟨a.policy, pauses_watched plain, a.away⟩, fun plain => ⟨a.policy, grants_watched plain, a.away⟩⟩

/-- **The validator noted each hop that a packet can take**, on the fixed routes and on all paths of a sprayed flow. -/
theorem Accepted.walks (a : Accepted HPCC SPRAY SWIFT im last) : Wiring.Walks notebook last im := by
  obtain ⟨_, _, _, _, _, _, _, _, listed, first, second⟩ := a.packets
  have passed : Start.Passed im (imagePath im) := by
    have := a.premises.1
    cases SWIFT with
    | false => exact this.toPassed
    | true => exact this.2.2.toPassed
  refine walks_of passed.single notes a.noting (fun plan is => ?_) first second
  exact {
    hops := listed (by rw [is]; rfl)
    ids := passed.packets
    links := fun i l at' => by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
      have := DispatchProof.link_ids_dense a.linkIds i (by simpa [slice_val] using inside)
      simpa [slice_val, eq] using this
    woven := a.spraying.woven plan is
    seated := a.spraying.seated plan is
    narrow := (a.few plan is).2
    early := a.early }

end DispatchProof.Accept
