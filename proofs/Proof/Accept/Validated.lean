import Proof.Accept.FalconMode
import Proof.Accept.ControlSources
import Proof.Accept.TcpClaims
import Proof.Accept.Notes
import Proof.Accept.Rows
import Proof.Accept.Records
import Proof.Accept.NsccRows
import Proof.Accept.Receivers
import Proof.Accept.TcpRows
import Proof.Accept.StageRows
import Proof.Accept.SenderRows
import Proof.Accept.MonitorRows
import Proof.Accept.ArrivalRows
import Proof.Accept.NoticeRows
import Proof.Accept.CardRows
import Proof.Accept.SprayRows
import Proof.Accept.OptionRows
import Proof.Accept.BbrRows
import Proof.Accept.CutDelays
import Proof.Dispatch.WholeRun
import Proof.Dispatch.MonitorLanes

/-! # What the validator checked, as one premise

`Accepted` lists the calls of `validate_passes` ([validate.rs](../../../executor/src/validate.rs)) that the first
theorem about a whole run needs. `Accepted.premises` proves all premises of `whole_run` about the image from it, and
`Accepted.walks` those about the paths of the packets.

A field is one of two kinds.
* *Return*: an extracted function returned `Ok` for a whole table of the image. A closure that the function calls
  is one of [Readers.lean](Readers.lean), or any closure if the proof reads nothing of it.
* *Rows*: the extracted check of one row returned `Ok` for each row. The loop and the lookup around it are in
  `validate.rs`, and are not extracted.

No field states a comparison that stands only in the text of `validate.rs`, but for three facts about flows with BBR: `BbrRow.apart`,
`BbrRows.silent` and `BbrRows.entering`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live
open DispatchProof.Start DispatchProof.Model DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf flowOf receiversOf)

/-- `flows::check` returned `Ok`, where `carrier` read the stage of the flow's sender. -/
def RoutedBy (im : Image) : Prop :=
  ∃ (E A : Type) (sender : core.ops.function.FnMut A image.FlowDescriptor (core.result.Result Unit E)) (a a' : A),
    validate.flows.check sender (reads (carrier im)) im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a () = ok (.Ok (), a')

/-- `packets::check` and then `packets::senders` returned `Ok`, and in an image that trims `packets::shortened` noted the hops of a cut packet.
    They left the notes `last`. All have one closure for the hops of a flow. It is called only for an image with a spray plan, and then it lists what `route_hops` does. -/
def Noted (im : Image) (last : Notes) : Prop :=
  ∃ (E F P : Type) (frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E))
    (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))) (f : F) (p : P) (first second : Notes)
    (config : Option trim.TrimConfig),
    (im.spray.isSome = true → ∀ f ∈ im.flows.val, ∀ back all, hops.call p (f, back) = ok all → routeHops im f back = some all.val) ∧
    validate.packets.check (reads (token im)) (reads (ownToken im)) frame (wayOf im hops p) noting
      im.links.deref im.flows.deref im.initial_packets.deref () () f () ⟨[], []⟩ = ok (.Ok (), first) ∧
    validate.packets.senders hops (reads (replyBytes im)) (reads (hasData im)) noting
      im.links.deref im.flows.deref im.host_states.deref im.spray.isSome p () () first = ok (.Ok (), second) ∧
    image.SimulationImage.trim_config im = ok config ∧ match config with
      | none => last = second
      | some c => validate.packets.shortened hops noting im.links.deref im.flows.deref im.host_states.deref im.spray.isSome c.size_bytes p second = ok last

/-- Additional validator rows for the shared handlers. When no
Falcon sender exists only the empty tables and packets matter. -/
structure FalconChecks (im : Image) : Prop where
  /-- Receiver lookup in the selective branch of `validate_roce_packets`. -/
  selectiveReplies : OnSpec.Falcon.Active im → ∀ q ∈ im.initial_packets.val,
    ((∃ h, q.kind = .RoceSelectiveAck h) ∨ ∃ h, q.kind = .RoceSelectiveNack h) →
      ∃ s ∈ im.host_states.val, ∃ p, ReceiverAt s q.flow p ∧
        ∃ g r trim first, validate.selective.packet q g r p trim first none = ok (.Ok ())
  falcons : FalconRows im
  attempts : OnSpec.Falcon.Active im → TcpClaims.Checked im ∧ TcpClaims.ControlRows im

theorem FalconChecks.off {im : Image}
    (send : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ h, g.kind ≠ .Falcon h)
    (recv : ∀ s ∈ im.host_states.val, (receiversOf s).falcon = [])
    (wire : ∀ q ∈ im.initial_packets.val, SwitchArm.falconPacket q.kind = false) : FalconChecks im := by
  have no : ¬ OnSpec.Falcon.Active im := by
    rintro ⟨s, ms, g, mg, h, tag⟩
    exact send s ms g mg h tag
  exact ⟨fun has => (no has).elim, FalconRows.off send recv wire, fun has => (no has).elim⟩

/-- **The validator accepted the image** and left the notes `last`. The flags are those of the driver. -/
structure Accepted (HPCC SPRAY SWIFT TRIM : Bool) (im : Image) (last : Notes) : Prop extends FalconChecks im where
  /-- The validation pipeline reserves the largest time for the exclusive end of a run. -/
  finite : im.stop_time_ns.val < U64.max
  -- Returns.
  nodeIds : validate.structure.node_ids im.nodes.deref = ok (.Ok ())
  linkIds : validate.structure.link_ids im.links.deref = ok (.Ok ())
  links : validate.structure.links im.nodes.deref im.links.deref = ok (.Ok ())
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
  positions : ∃ (T1 : Type) (siblings : core.ops.function.Fn T1 (Raw × Raw) Bool) (s1 : T1),
    validate.placement.positions siblings im.initial_events.deref s1 = ok (.Ok ()) ∧ Siblings im (imagePath im) siblings s1
  driven : ∃ h options, scalar.handlers im = ok h ∧ scalar.port_options im = ok options ∧ flagsOf options h = (HPCC, SPRAY, SWIFT, TRIM)
  alone : ∃ used, validate.hpcc.alone im = ok (.Ok used)
  planned : Planned im
  -- Rows of `validate_generators` and of the checks of one transport.
  sends : Sends im
  asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Questioned im.stop_time_ns s.roce_selective g
  heard : Listened im
  bound : Bounded im
  received : Attended im
  carded : Carded im
  hpcc : scalar.image_has_hpcc im = ok true → OnSpec.HpccChecked im
  vetted : OnSpec.Vetted im
  constants : OnSpec.ConstantsAll im
  shaped : Shaped im
  depending : Depending im
  rested : Rested im
  timed : Timed im
  unstarted : Unstarted im
  attempted : Attempted im
  typed : Typed im
  streamed : Streamed im
  swifts : Swifts im
  fit : Fit im
  tokened : Tokened im
  hears : Hears im
  recorded : Recorded im
  kept : Kept im
  plain : Plain im
  replied : Replied im
  acknowledgments : AckPackets im
  controllers : NsccRows im
  durations : Durations im
  answered : Answered im
  -- Rows of `validate_packets_and_derive_delays`, `validate_events`, `validate_owned_service_state`, `validate_pfc` and `validate_spray_image`.
  awake : Awake im
  ticked : Ticked im
  arrivals : Arrivals im (imagePath im)
  tables : Tabled im
  numbered : Numbered im
  reserved : ∃ next : event.NodeId → U64, Nonempty (Reserved im.nodes.deref im.initial_events.deref im.initial_packets.deref next) ∧
    ∀ d ∈ im.nodes.val, (next d.id).val = originAt im d
  clocked : Clocked im
  ranked : Ranked im
  policy : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, QueueRole.Admitted q.drop_mark
  paused : Paused im
  metered : Metered im
  /-- A `BTreeSet` is in ascending order. -/
  sets : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, pfcOf q.pfc = some p → ∀ c ∈ p.paused_by_controller.val, SwitchArm.Ascending c
  sprayed : Sprayed im
  trimmed : ∃ config, Trimmed im config
  sacked : Sacked im
  bbrs : BbrRows im
  labelled : Labelled im

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- A saved NSCC ACK has a selective receiver, just like a new reply. -/
theorem Accepted.ack_receiver (a : Accepted HPCC SPRAY SWIFT TRIM im last) {q : Packet}
    (mem : q ∈ im.initial_packets.val) (ack : HostArm.nsccAck true q.kind = true) : Edges.SelectiveReply im q.flow := by
  obtain ⟨h, mh, p, _, ⟨table, has, mp, flow⟩, _⟩ := a.acknowledgments q mem ack
  refine ⟨h, mh, p.ack_size_bytes, ?_⟩
  simp only [Edges.selectiveRow, has, HostArm.recorded, Option.map_some, Option.getD_some]
  exact List.mem_map.mpr ⟨p, mp, by rw [flow]⟩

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

/-- A non-constant generator takes the routed branch. Its nonempty path
starts at the source and the route check visits the target only once. -/
theorem RoutedBy.different (by' : RoutedBy im) {notice : image.FlowDescriptor → Bool} (staging : Staging im notice) (single : Edges.Single im) {s : image.HostState} (ms : s ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) (kind : ∀ c, g.kind ≠ .Constant c) {f : image.FlowDescriptor}
    (mem : f ∈ im.flows.val) (id : f.id = g.flow) : f.route.val ≠ [] ∧ f.source ≠ f.target := by
  have plain : carrier im f = .Routes := by
    unfold carrier
    cases found : senderOf im f.id with
    | none => rfl
    | some p =>
      obtain ⟨h, host, listed⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      have own : p.1.flow = f.id := by simpa using List.find?_some found
      obtain rfl : p.1 = g := single h host p.1 (staged_generators h ▸ List.mem_map_of_mem listed) s ms g mg (own.trans id)
      have fixed : computes p = false := by
        obtain ⟨g', stage⟩ := p
        unfold staged at listed
        obtain ⟨k, low, eq⟩ := List.mem_mapIdx.mp listed
        cases eq
        cases there : h.stages.val[k]? with
        | none => simp [computes]
        | some o => cases o with
          | none => simp [computes]
          | some st => cases role : st.role with
            | Collective w => simp [computes, role]
            | Compute w =>
              obtain ⟨c, const, _⟩ := Check.compute (staging.computes h host (List.getElem?_eq_getElem low) there role)
              exact (kind c const).elim
      cases tag : p.1.kind <;> simp [fixed, notifies, tag]
      exact (kind _ tag).elim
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
  simp only [reads, plain, bind_ok] at here
  obtain ⟨b, empty, here⟩ := Completion.bound here
  cases b with
  | true => simp at here
  | false =>
  have used : f.route.val ≠ [] := by intro eq; simp [alloc.vec.Vec.is_empty, eq] at empty
  simp only [Bool.false_eq_true, ↓reduceIte] at here
  obtain ⟨r, checked, here⟩ := Completion.bound here
  cases r with
  | Err => simp at here
  | Ok =>
  refine ⟨used, ?_⟩
  obtain ⟨head, once⟩ := Route.distinct (by rw [slice_val]; exact used) checked
  cases path : f.route.val with
  | nil => exact absurd path used
  | cons x xs =>
    simp only [Route.lps, slice_val, path, List.map_cons, List.cons_append, List.head?_cons,
      Option.some.injEq, List.nodup_cons] at head once
    intro eq
    exact once.1 (List.mem_append_right _ (by simp [head, eq]))

/-- **The flow of a RoCE sender has a route** (`flows::flow`, the case `Routes`). A compute stage and a stage notice have a constant source. -/
theorem RoutedBy.routes (by' : RoutedBy im) {notice : image.FlowDescriptor → Bool} (staging : Staging im notice) (single : Edges.Single im) {s : image.HostState} (ms : s ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) {r : image.RoceGenerator} (kind : g.kind = .Roce r) {f : image.FlowDescriptor}
    (mem : f ∈ im.flows.val) (id : f.id = g.flow) : f.route.val ≠ [] := by
  exact (by'.different staging single ms mg (fun c is => by rw [is] at kind; cases kind) mem id).1

/-- `packets::check` accepted the packets. -/
theorem Noted.carried (noted : Noted im last) : Carried im := by
  obtain ⟨E, F, _, frame, _, f, _, first, _, _, _, run, _⟩ := noted
  exact ⟨E, _, _, F, _, _, _, _, frame, _, _, _, _, f, _, _, _, run, fun q _ is => token_sent (by simpa [reads] using is)⟩

/-- **Only data and the ACK of a DCTCP receiver have the ECN bit** (`placement::may_mark`). -/
theorem Noted.marks (noted : Noted im last) : ∀ d ∈ im.initial_packets.val, d.ecn_marked = true → (kindOf d.kind).carriesMark = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run, _⟩ := noted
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
  simp only [Bool.false_eq_true, ↓reduceIte] at here
  simp only [mark, ↓reduceIte] at here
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

theorem hasData_of {q : Packet} (mem : q ∈ im.initial_packets.val) (onward : HostArm.forward q.kind = true) : hasData im q.flow = true := by
  rw [hasData, Bool.or_eq_true]
  exact .inl (List.any_eq_true.mpr ⟨q, mem, by simp [onward]⟩)

/-- The checks of each sender combine its state with its card and stage. -/
theorem Accepted.asks (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  intro s ms g mg
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
  refine (a.asked s ms g mg).asked (a.carded.scheduled s ms i g at') (fun off pair => by
    obtain ⟨stage, there, off⟩ := gated_iff.mp off
    exact a.rested.asleep s ms i g stage at' there off pair) fun t kind => ?_
  obtain ⟨f, found⟩ := sourced_of (by simpa [slice_val] using (Slots.state_slots a.slots).1) a.sends s ms g mg
  exact ⟨_, a.bound.echoes s ms g mg t kind f found⟩

/-- The check of the sizes of a plan. -/
theorem plan_fits_iff (planes : U32) (choices : Usize) :
    validate.spray.plan_fits planes choices = ok true ↔ planes.val ≤ 2 ^ 15 ∧ choices.val ≤ 2 ^ 30 := by
  obtain ⟨most, one, size, _⟩ := Protocols.success (U32.ShiftLeft_IScalar_spec 1#u32 15#i32 (by decide) (by decide))
  obtain ⟨most', two, size', _⟩ := Protocols.success (Usize.ShiftLeft_IScalar_spec 1#usize 30#i32 (by decide)
    (by cases System.Platform.numBits_eq <;> simp_all))
  have big : most.val = 2 ^ 15 := by rw [size]; simp [U32.size_eq]
  have big' : most'.val = 2 ^ 30 := by
    rw [size']
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : (1 <<< 30 : ℕ) < 2 ^ 32) (by
      cases h : System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits]))
  unfold validate.spray.plan_fits
  simp only [one, two, bind_ok]
  rw [← big, ← big', ← UScalar.le_equiv, ← UScalar.le_equiv]
  by_cases few : planes ≤ most <;> simp [few]

/-- The hosts of the image have the states of the table, one each. -/
theorem Accepted.hosts (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Slots.Exact .Host im.nodes.val im.host_states.val.length := by
  simpa [slice_val] using (Slots.state_slots a.slots).1

/-- The number of an LP is its place in the table. -/
theorem Accepted.dense (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i := by
  intro i d at'
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  simpa [slice_val, eq] using node_ids_dense a.nodeIds i (by simpa [slice_val] using inside)

theorem Accepted.nodup (a : Accepted HPCC SPRAY SWIFT TRIM im last) : (im.nodes.val.map (·.id.val)).Nodup := by
  have : im.nodes.val.map (·.id.val) = List.range im.nodes.val.length := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact a.dense i _ (List.getElem?_eq_getElem (by simpa using h))
  rw [this]; exact List.nodup_range

/-- A flow has one sender. -/
theorem Accepted.lone (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Start.Lone im := Senders.lone a.nodup a.hosts a.sends

/-- A flow has one sender. -/
theorem Accepted.single (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Edges.Single im := HostArm.OneSender.single fun hi hj hp hq same => a.lone hi hj hp hq same

/-- **The flow of a Swift sender has a Swift receiver at its target.** -/
theorem Accepted.swift_target (a : Accepted HPCC SPRAY SWIFT TRIM im last) {t : image.HostState} (mt : t ∈ im.host_states.val) {g : image.FlowGeneratorState}
    (mg : g ∈ t.generators.val) {q : image.SwiftGenerator} (kind : g.kind = .Swift q) {f : image.FlowDescriptor} (found : flowOf im g.flow = some f) :
    ∃ d ∈ im.nodes.val, d.id = f.target ∧ d.kind = .Host ∧ ∃ s, im.host_states.val[d.state_slot.val]? = some s ∧ ∃ r ∈ (receiversOf s).swift, r.flow = g.flow :=
  a.answered.at_target a.hears a.hosts (by simpa [slice_val] using flow_ids_unique a.flowIds) mt mg kind found

/-- **What the closures of the two loops read** (`Noting`). -/
theorem Accepted.noting (a : Accepted HPCC SPRAY SWIFT TRIM im last) {P : Type}
    {hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))} {p : P} :
    Noting (reads (token im)) (wayOf im hops p) hops (reads (replyBytes im)) (reads (hasData im)) im () () p () () where
  paths q _ f taken run := by
    simp only [wayOf, reader] at run
    cases path : imagePath im q.id with
    | some way => rw [path] at run; exact (Start.same run).symm
    | none =>
      rw [path] at run
      dsimp only at run ⊢
      split at run
      · rename_i on
        obtain ⟨all, listed, run⟩ := Start.bound run
        rw [ite_eq_left on]
        exact ⟨all, (Start.same run).symm, listed⟩
      · rename_i off
        rw [ite_eq_right off]
        exact (Start.same run).symm
  computes q mem is f found := by
    obtain ⟨mem, id⟩ := Wiring.flow_known found
    exact a.flows.timer (by simpa [slice_val] using mem) (by rw [id]; simpa [reads, token] using is)
  resident q mem data := by simp [reads, hasData_of mem data]
  answered := answered_of a.lone a.hosts a.dense a.nodup a.answered a.hears a.received a.recorded a.plain (a.falcons.checked.sources a.lone)

theorem Accepted.unmixed (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Unmixed im := unmixed_of a.alone.choose_spec a.planned

theorem Accepted.fits (a : Accepted HPCC SPRAY SWIFT TRIM im last) {plan : spray.SprayImage} (is : im.spray = some plan) :
    validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len = ok true := (plan_checked (a.planned plan is)).2.2.2.1

/-- **The timer packets of an accepted image are those of its run**: of RoCE, of a sender with BBR, or of HPCC in a run with HPCC, and in a run
    with Swift none of HPCC. -/
theorem Accepted.timers (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    (SWIFT = false → ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token HPCC d.kind ∨ d.kind = .TcpPacingTimer) ∧
      (SWIFT = true → ∀ d ∈ im.initial_packets.val, d.kind ≠ .HpccPacingTimer) := by
  have driven := flags_of a.driven a.unmixed
  have flag := driven.hpcc
  have used := driven.swift
  constructor
  · rintro rfl d mem timer
    have ⟨tick, drain⟩ := swift_none used d mem
    have off := a.falcons.no_packets a.lone used d mem
    cases kind : d.kind <;> rw [kind] at timer tick drain off <;> cases timer
    · exact .inl (.inl rfl)
    · exact absurd rfl tick
    · exact absurd rfl drain
    · cases HPCC with
      | false => exact absurd kind ((hpcc_none flag).2 d mem).1
      | true => exact .inl (.inr ⟨rfl, rfl⟩)
    · cases off
    · cases off
    · exact .inr rfl
  · rintro rfl
    obtain rfl : HPCC = false := by cases HPCC with | false => rfl | true => exact nomatch (driven.alone rfl).2
    exact fun d mem => ((hpcc_none flag).2 d mem).1

/-- **The timers of the stages and the stage notices of an accepted image** (`Staging`). -/
theorem Accepted.staging (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Staging im (marked im) :=
  a.durations.staging fun hi hj hp hq same => Senders.lone a.nodup a.hosts a.sends hi hj hp hq same

/-- **A pending pacing timer fires at the host that owns it** (`senders::ticks_at`). -/
theorem Accepted.timer_owner (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
      ∃ f ∈ im.flows.val, f.id = q.flow ∧ e.target = match q.kind with | .SwiftDrainTimer | .FalconAckTimer => f.target | _ => f.source :=
  a.ticked.owner (packet_ids_nodup a.packetIds)

private theorem ordered {table : Slice hpcc.HpccPacketInt} (matched : Matched im table) :
    table.val.Pairwise (·.payload.val < ·.payload.val) := by
  obtain ⟨_, run, iff⟩ := HpccProof.live_int_is_sorted_iff table
  cases Start.same (matched.1.symm.trans run)
  exact List.pairwise_iff_getElem.mpr (iff.mp rfl)

/-- **The telemetry of each host and of each port is in the order of its packets, with one record for a packet** (`live_int_is_sorted`). -/
theorem Accepted.sorted (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    (∀ s ∈ im.host_states.val, (HostArm.recordsOf s.pfc).Pairwise (·.payload.val < ·.payload.val)) ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, (SwitchArm.recordsOf q.pfc).Pairwise (·.payload.val < ·.payload.val) := by
  refine ⟨fun s mem => ?_, fun s mem q queue => ?_⟩
  · obtain ⟨_, matched, is⟩ := a.tables.hosts s mem; exact is ▸ ordered matched
  · obtain ⟨_, matched, is⟩ := a.tables.switches s mem q queue; exact is ▸ ordered matched

/-- **A packet in transmission has its arrival among the events.** -/
theorem Accepted.arriving (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ e ∈ im.initial_events.val, e.kind = .TxComplete →
      ∃ f ∈ im.initial_events.val, f.kind = .RemoteArrival ∧ f.payload = e.payload := by
  obtain ⟨_, _, _, run, _⟩ := a.positions
  have arrives := (Placed.positions run).arrives
  simp only [slice_val] at arrives
  intro e mem kind
  obtain ⟨f, listed, comes, id⟩ := arrives e mem kind
  exact ⟨f, listed, comes, UScalar.eq_of_val_eq id⟩

/-- **The packets of a TCP flow are its segments** (`Sequenced`). -/
theorem Accepted.sequenced (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Sequenced im := a.typed.sequenced a.streamed a.fit

/-- **A TCP receiver is at the target of its flow**, with SACK and without (`validate_generators` compares the two for each receiver of the
    table). -/
theorem Accepted.aimed (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s,
    im.host_states.val[d.state_slot.val]? = some s → ∀ r ∈ (HostArm.tcpRows s.tcp_receivers).val, ∀ f, HostArm.flowOf im r.flow = some f → f.target = d.id :=
  a.bound.aimed

/-- **A TCP flow has bytes to send** (`tcp::positive_sizes`). -/
theorem Accepted.positive (a : Accepted HPCC SPRAY SWIFT TRIM im last) : HostArm.Positive im := by
  intro s ms g mg t kind
  have asked := a.asked s ms g mg
  simp only [Questioned, kind] at asked
  exact (sized asked.1).1

theorem Accepted.bounds (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Bound im :=
  { a.bound with
    segments := a.typed.segments a.fit a.swifts (a.falcons.senders a.lone) a.lone, paused := a.metered.sound a.sets, ascending := a.carded.ascending, positive := a.positive, ranged := a.sacked.ranged }

/-- **What `validate_spray_image` checked**, as the theorems about a sprayed run ask for it. -/
theorem Accepted.spraying (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Sprayable im :=
  a.sprayed.sprayable ⟨a.dense, a.hosts.1⟩ a.linkIds
    (fun plan is => ⟨(plan_checked (a.planned plan is)).2.2.2.2.1, ((plan_fits_iff _ _).mp (a.fits is)).1,
      (plan_checked (a.planned plan is)).2.2.2.2.2.1⟩) (packet_ids_nodup a.packetIds)
    fun plan is h mh g mg f at' row has =>
      (a.labelled plan is h mh g mg f at' row has).imp (fun ⟨sender, kind, _⟩ => ⟨sender, kind⟩)
        (fun ⟨handle, _, kind, _⟩ => ⟨handle, kind⟩)

/-- **A sender with BBR that has sent data and has no timer has nothing in flight.** It has all its ACKs, or it waits for the time of its next
    packet (`bbr::waits`). -/
theorem Accepted.settled (a : Accepted HPCC SPRAY SWIFT TRIM im last) {s : image.HostState} (ms : s ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) {t : image.TcpGenerator} (kind : g.kind = .Tcp t)
    (later : g.next_emission.status = .Scheduled → t.next_sequence = 0#u64)
    (off : t.active_timer = none) (sent : t.next_sequence.val ≠ 0) : t.bytes_in_flight.val = 0 := by
  have asks := a.asks s ms g mg
  simp only [Asked, kind] at asks
  obtain ⟨left, _, _, _, status, _⟩ := asks
  obtain ⟨d, md, host, at'⟩ := host_of a.hosts ms
  obtain ⟨i, there⟩ := List.getElem?_of_mem mg
  cases now : g.next_emission.status with
  | Finished =>
    by_contra some'
    have : ¬t.bytes_in_flight = 0#u64 := fun is => some' (congrArg UScalar.val is)
    unfold validate.tcp.status at status
    simp [now, this] at status
  | Stopped => simp [validate.tcp.status, now] at status
  | Scheduled => exact absurd (congrArg UScalar.val (later now)) sent
  | Blocked =>
    by_cases awake : ∀ stage, s.stages.val[i]? = some (some stage) → stage.activated = true
    · rcases (a.attempted d md host s at' i g t there kind (UScalar.cast .U64 im.nodes.len) (by simp)).2 now awake with paced | ⟨e, run⟩
      · exact congrArg UScalar.val paced.idle.1
      · cases off.symm.trans (attempts_read run).1
    · push_neg at awake
      obtain ⟨stage, own, asleep⟩ := awake
      obtain ⟨_, run⟩ := a.unstarted s ms i g t stage there own (by simpa using asleep) kind
      exact congrArg UScalar.val (pristine_of run).2.2.2.2.2.1

/-- **The row and the scoreboard of each sender agree with it.** -/
theorem Accepted.boards (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ h ∈ im.host_states.val, HostArm.Boarded h.generators.val (HostArm.scores h.tcp_receivers) :=
  a.bbrs.boards a.hosts a.sacked (fun h mh g mg t kind => by
    have counted := (a.asks h mh g mg).counted
    unfold HostArm.Counted at counted
    rw [kind] at counted
    exact counted.2.2.2.2.2) a.lone fun s ms g mg t kind later => a.settled ms mg kind later

/-- **Each timer packet of the image has an owner**, or it is of the kind of a compute stage. -/
theorem Noted.timer (noted : Noted im last) : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer →
    ∃ f : image.FlowDescriptor, flowOf im d.flow = some f ∧ ownToken im (d, f) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run, _⟩ := noted
  intro d mem timer
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each d mem
  have token : image.PacketKind.is_timer_token d.kind = ok true := by cases k : d.kind <;> rw [k] at timer <;> first | rfl | cases timer
  unfold Judged validate.packets.packet at here
  obtain ⟨own, _, here⟩ := Completion.bound here
  cases own with
  | true =>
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
        | true => cases k : d.kind with
          | Data => rw [k] at timer; cases timer
          | _ => rw [k] at kind; exact nomatch Completion.same kind
      · simp at is
    · simp at is
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at here
  simp only [token, bind_ok, reads, ↓reduceIte] at here
  split at here
  all_goals
    obtain ⟨o, look, here⟩ := Completion.bound here
    cases o with
    | none => simp at here
    | some f =>
    refine ⟨f, flow_at_iff look rfl, ?_⟩
    cases owns : ownToken im (d, f) with
    | true => rfl
    | false =>
    exfalso
    simp only [owns, Bool.false_eq_true, ↓reduceIte] at here
    split at here
    · obtain ⟨may, _, here⟩ := Completion.bound here
      split at here <;> simp_all
    · simp_all

/-- **Each timer packet of the image has an owner**, or it is of the kind of a compute stage. -/
theorem Noted.owned (noted : Noted im last) : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer →
    ∃ f : image.FlowDescriptor, f.id = d.flow ∧ ownToken im (d, f) = true := by
  intro d mem timer
  obtain ⟨f, found, owns⟩ := noted.timer d mem timer
  exact ⟨f, (Wiring.flow_known found).2, owns⟩

/-- **Each departure event has its token, and each token its sender.** -/
theorem Accepted.ticking (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Start.Ticking im :=
  a.bbrs.ticking a.hosts a.lone fun d mem kind => by
    obtain ⟨f, id, owns⟩ := a.packets.owned d mem (by rw [kind]; rfl)
    exact id ▸ ownToken_bbr kind owns

end DispatchProof.Accept
