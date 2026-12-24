import Proof.Accept.Notes
import Proof.Accept.Rows
import Proof.Accept.Records
import Proof.Accept.Receivers
import Proof.Accept.TcpRows
import Proof.Accept.StageRows
import Proof.Accept.SenderRows
import Proof.Accept.MonitorRows
import Proof.Accept.ArrivalRows
import Proof.Accept.NoticeRows
import Proof.Accept.LinkRows
import Proof.Accept.SprayRows
import Proof.Dispatch.WholeRun
import Proof.Dispatch.MonitorLanes
import Proof.Dispatch.OnSpec.Checked

/-! # What the validator checked, as one premise

`Accepted` lists the calls of `validate_passes` ([validate.rs](../../../executor/src/validate.rs)) that the first
theorem about a whole run needs. `Accepted.premises` proves all premises of `whole_run` about the image from it, and
`Accepted.walks` those about the paths of the packets.

A field is one of two kinds.
* *Return*: an extracted function returned `Ok` for a whole table of the image. A closure that the function calls
  is one of [Readers.lean](Readers.lean), or any closure if the proof reads nothing of it.
* *Rows*: the extracted check of one row returned `Ok` for each row. The loop and the lookup around it are in
  `validate.rs`, and are not extracted.

No field states a comparison that stands only in the text of `validate.rs`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live
open DispatchProof.Start DispatchProof.Model DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf flowOf Idle fixedOf receiversOf)

/-- `flows::check` returned `Ok`, where `carrier` read the stage of the flow's sender. -/
def RoutedBy (im : Image) : Prop :=
  ∃ (E A : Type) (sender : core.ops.function.FnMut A image.FlowDescriptor (core.result.Result Unit E)) (a a' : A),
    validate.flows.check sender (reads (carrier im)) im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a () = ok (.Ok (), a')

/-- `packets::check` and then `packets::senders` returned `Ok` and left the notes `last`. Both have one closure for the
    hops of a flow. It is called only for an image with a spray plan, and then it lists what `for_each_forward_hop` does. -/
def Noted (im : Image) (last : Notes) : Prop :=
  ∃ (E F P : Type) (frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E))
    (hops : core.ops.function.Fn P image.FlowDescriptor (alloc.vec.Vec (event.LinkId × event.NodeId))) (f : F) (p : P) (first : Notes),
    (im.spray.isSome = true → ∀ f ∈ im.flows.val, ∀ all, hops.call p f = ok all → forwardHops im f = some all.val) ∧
    validate.packets.check (reads (token im)) (reads (ownToken im)) frame (wayOf im hops p) noting
      im.links.deref im.flows.deref im.initial_packets.deref () () f () ⟨[], []⟩ = ok (.Ok (), first) ∧
    validate.packets.senders hops (reads (replyBytes im)) (reads (hasData im)) noting
      im.links.deref im.flows.deref im.host_states.deref im.spray.isSome p () () first = ok (.Ok (), last)

/-- The least packet and the length of an open-loop source: a token bucket or plain DCQCN. -/
def openLoop (g : image.FlowGeneratorState) : Option image.RateGenerator :=
  match g.kind with
  | .Rate r => some r
  | .Dcqcn d => some d.rate
  | _ => none

/-- The flags of `ScalarRun` that `run_scalar_event_loop` takes for each choice of `scalar::handlers`: HPCC, spraying and Swift. -/
def flagsOf : scalar.Handlers → Bool × Bool × Bool
  | .Static => (false, false, false)
  | .Swift => (false, false, true)
  | .Hpcc => (true, false, false)
  | .Spray => (false, true, false)

/-- **An image does not need two sets of handlers** (`hpcc::alone`, `spray::plan`). -/
def Unmixed (im : Image) : Prop :=
  (scalar.image_has_swift im = ok true → scalar.image_has_hpcc im = ok false) ∧
    (im.spray.isSome = true → scalar.image_has_swift im = ok false ∧ scalar.image_has_hpcc im = ok false)

theorem unmixed_of {used : Bool} (alone : validate.hpcc.alone im = ok (.Ok used)) (planned : Planned im) : Unmixed im := by
  refine ⟨fun swift => ?_, fun on => ?_⟩
  · obtain ⟨hpcc, is⟩ : ∃ b, scalar.image_has_hpcc im = ok b := by
      unfold validate.hpcc.alone at alone
      obtain ⟨b, is, _⟩ := Start.bound alone
      exact ⟨b, is⟩
    cases hpcc with
    | false => exact is
    | true => exact nomatch Start.same (swift.symm.trans (alone_checked alone is).2)
  · obtain ⟨plan, is⟩ := Option.isSome_iff_exists.mp on
    exact ⟨(plan_checked (planned plan is)).1, (plan_checked (planned plan is)).2.1⟩

/-- The choice of the driver says which handlers the image needs. -/
theorem flags_of {im : Image} {HPCC SPRAY SWIFT : Bool} (driven : ∃ h, scalar.handlers im = ok h ∧ flagsOf h = (HPCC, SPRAY, SWIFT))
    (unmixed : Unmixed im) : scalar.image_has_hpcc im = ok HPCC ∧ SPRAY = im.spray.isSome ∧ (HPCC = true → SPRAY = false) ∧
      (SWIFT = true → HPCC = false ∧ SPRAY = false) ∧ scalar.image_has_swift im = ok SWIFT := by
  obtain ⟨h, run, is⟩ := driven
  unfold scalar.handlers at run
  obtain ⟨swift, one, run⟩ := Start.bound run
  cases swift with
  | true =>
    cases Start.same run
    cases is
    refine ⟨unmixed.1 one, ?_, nofun, fun _ => ⟨rfl, rfl⟩, one⟩
    cases on : im.spray.isSome with
    | false => rfl
    | true => exact nomatch Start.same (one.symm.trans (unmixed.2 on).1)
  | false =>
  obtain ⟨hpcc, two, run⟩ := Start.bound run
  cases hpcc with
  | true =>
    cases Start.same run
    cases is
    refine ⟨two, ?_, fun _ => rfl, nofun, one⟩
    cases on : im.spray.isSome with
    | false => rfl
    | true => exact nomatch Start.same (two.symm.trans (unmixed.2 on).2)
  | false =>
  cases on : im.spray with
  | none =>
    rw [on] at run
    cases Start.same (show ok scalar.Handlers.Static = ok h from run)
    cases is
    exact ⟨two, rfl, nofun, nofun, one⟩
  | some =>
    rw [on] at run
    cases Start.same (show ok scalar.Handlers.Spray = ok h from run)
    cases is
    exact ⟨two, rfl, nofun, nofun, one⟩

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
  positions : ∃ (T1 : Type) (siblings : core.ops.function.Fn T1 (Raw × Raw) Bool) (s1 : T1),
    validate.placement.positions siblings im.initial_events.deref s1 = ok (.Ok ()) ∧ Siblings im (imagePath im) siblings s1
  driven : ∃ h, scalar.handlers im = ok h ∧ flagsOf h = (HPCC, SPRAY, SWIFT)
  alone : ∃ used, validate.hpcc.alone im = ok (.Ok used)
  planned : Planned im
  -- Rows of `validate_generators` and of the checks of one transport.
  sends : Sends im
  asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, openLoop g = none → Questioned s.roce_selective g
  heard : Listened im
  bound : Bounded im
  received : Attended im
  parking : Parking im
  hpcc : scalar.image_has_hpcc im = ok true → OnSpec.HpccChecked im
  vetted : OnSpec.Vetted im
  constants : OnSpec.ConstantsAll im
  rates : OnSpec.RatesAll im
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
  plain : Plain im
  replied : Replied im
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
  paced : Paced im
  ranked : Ranked im
  policy : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, QueueRole.Admitted q.drop_mark
  paused : Paused im
  metered : Metered im
  /-- A `BTreeSet` is in ascending order. -/
  sets : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, pfcOf q.pfc = some p → ∀ c ∈ p.paused_by_controller.val, SwitchArm.Ascending c
  sprayed : Sprayed im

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
  exact ⟨E, _, _, F, _, _, _, _, frame, _, _, _, _, f, _, _, _, run, fun q _ is => token_sent (by simpa [reads] using is)⟩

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

/-- **The counts of an open-loop source agree** (`source::rate`, `dcqcn::sender`). -/
theorem Accepted.counted (a : Accepted HPCC SPRAY SWIFT im last) : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ r, openLoop g = some r →
    SourceProof.Counted g r := by
  intro s ms g mg r own
  unfold openLoop at own
  split at own <;> cases own
  · obtain ⟨_, _, _, _, _, _, _, run⟩ := a.rates s ms g mg r ‹_›
    exact SourceProof.rate_counted _ _ _ _ run
  · obtain ⟨_, _, _, _, _, _, _, run⟩ := a.bound.rated s ms g mg _ ‹_›
    exact DcqcnProof.sender_counted _ _ _ _ ‹_› run

/-- The checks of each sender, with those of an open-loop source. -/
theorem Accepted.asks (a : Accepted HPCC SPRAY SWIFT im last) : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  intro s ms g mg
  cases own : openLoop g with
  | none =>
    refine (a.asked s ms g mg own).asked fun t kind => ?_
    obtain ⟨f, found⟩ := sourced_of (by simpa [slice_val] using (Slots.state_slots a.slots).1) a.sends s ms g mg
    exact ⟨_, a.bound.echoes s ms g mg t kind f found⟩
  | some r =>
    have counted := (a.counted s ms g mg r own).1
    unfold openLoop at own
    unfold Asked
    split at own <;> cases own <;> rename_i kind <;> simp only [kind] <;> exact counted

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
theorem Accepted.hosts (a : Accepted HPCC SPRAY SWIFT im last) : Slots.Exact .Host im.nodes.val im.host_states.val.length := by
  simpa [slice_val] using (Slots.state_slots a.slots).1

/-- The number of an LP is its place in the table. -/
theorem Accepted.dense (a : Accepted HPCC SPRAY SWIFT im last) : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i := by
  intro i d at'
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  simpa [slice_val, eq] using node_ids_dense a.nodeIds i (by simpa [slice_val] using inside)

theorem Accepted.nodup (a : Accepted HPCC SPRAY SWIFT im last) : (im.nodes.val.map (·.id.val)).Nodup := by
  have : im.nodes.val.map (·.id.val) = List.range im.nodes.val.length := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact a.dense i _ (List.getElem?_eq_getElem (by simpa using h))
  rw [this]; exact List.nodup_range

/-- A flow has one sender. -/
theorem Accepted.lone (a : Accepted HPCC SPRAY SWIFT im last) : Start.Lone im := Senders.lone a.nodup a.hosts a.sends

/-- **The flow of a Swift sender has a Swift receiver at its target.** -/
theorem Accepted.swift_target (a : Accepted HPCC SPRAY SWIFT im last) {t : image.HostState} (mt : t ∈ im.host_states.val) {g : image.FlowGeneratorState}
    (mg : g ∈ t.generators.val) {q : image.SwiftGenerator} (kind : g.kind = .Swift q) {f : image.FlowDescriptor} (found : flowOf im g.flow = some f) :
    ∃ d ∈ im.nodes.val, d.id = f.target ∧ d.kind = .Host ∧ ∃ s, im.host_states.val[d.state_slot.val]? = some s ∧ ∃ r ∈ (receiversOf s).swift, r.flow = g.flow :=
  a.answered.at_target a.hears a.hosts (by simpa [slice_val] using flow_ids_unique a.flowIds) mt mg kind found

/-- **What the closures of the two loops read** (`Noting`). -/
theorem Accepted.noting (a : Accepted HPCC SPRAY SWIFT im last) {P : Type}
    {hops : core.ops.function.Fn P image.FlowDescriptor (alloc.vec.Vec (event.LinkId × event.NodeId))} {p : P} :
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
  counted s ms g mg busy size total := by
    have whole {r : image.RateGenerator} (own : openLoop g = some r) :
        g.bytes_emitted.val % r.packet_size_bytes.val = 0 ∧ g.bytes_emitted.val < r.total_bytes.val := by
      obtain ⟨⟨n, run⟩, ends⟩ := a.counted s ms g mg r own
      have left : g.bytes_emitted.val ≠ r.total_bytes.val := fun all => busy (ends.mpr all)
      exact ⟨(rate_edge run).resolve_left left, Nat.lt_of_le_of_ne (rate_within run) left⟩
    cases kind : g.kind <;> simp only [fixedOf, kind, reduceCtorEq, false_or, or_false, false_implies]
    all_goals
      rintro ⟨rfl, rfl⟩
      exact whole (by simp [openLoop, kind])
  answered := answered_of a.lone a.hosts a.dense a.nodup a.answered a.hears a.received a.recorded a.plain

theorem Accepted.unmixed (a : Accepted HPCC SPRAY SWIFT im last) : Unmixed im := unmixed_of a.alone.choose_spec a.planned

theorem Accepted.fits (a : Accepted HPCC SPRAY SWIFT im last) {plan : spray.SprayImage} (is : im.spray = some plan) :
    validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len = ok true := (plan_checked (a.planned plan is)).2.2.2.1

/-- **The timer packets of an accepted image are those of its run**: of RoCE, or of HPCC in a run with HPCC, and in a run with Swift none of HPCC. -/
theorem Accepted.timers (a : Accepted HPCC SPRAY SWIFT im last) :
    (SWIFT = false → ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token HPCC d.kind) ∧
      (SWIFT = true → ∀ d ∈ im.initial_packets.val, d.kind ≠ .HpccPacingTimer) := by
  obtain ⟨flag, _, _, swift, used⟩ := flags_of a.driven a.unmixed
  constructor
  · rintro rfl d mem timer
    have ⟨tick, drain⟩ := swift_none used d mem
    cases kind : d.kind <;> rw [kind] at timer tick drain <;> cases timer
    · exact .inl rfl
    · exact absurd rfl tick
    · exact absurd rfl drain
    · cases HPCC with
      | false => exact absurd kind ((hpcc_none flag).2 d mem).1
      | true => exact .inr ⟨rfl, rfl⟩
  · rintro rfl
    obtain ⟨rfl, _⟩ := swift rfl
    exact fun d mem => ((hpcc_none flag).2 d mem).1

/-- **The timers of the stages and the stage notices of an accepted image** (`Staging`). -/
theorem Accepted.staging (a : Accepted HPCC SPRAY SWIFT im last) : Staging im (marked im) :=
  a.durations.staging fun hi hj hp hq same => Senders.lone a.nodup a.hosts a.sends hi hj hp hq same

/-- **The stages of an accepted image can start**: `Startable` follows from the checks of each stage and of each packet. -/
theorem Accepted.startable (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.Startable im := by
  obtain ⟨joined, within⟩ := a.depending.joined a.hosts a.sends a.nodup a.shaped
  exact {
    joined, within
    staffed := a.staging.staffed
    idle := a.rested.idle fun s ms g mg q kind => by simpa only [Asked, kind] using a.asks s ms g mg
    unsent := a.awake.unsent }

/-- **A pending pacing timer fires at the host that owns it** (`senders::ticks_at`). -/
theorem Accepted.timer_owner (a : Accepted HPCC SPRAY SWIFT im last) :
    ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
      ∃ f ∈ im.flows.val, f.id = q.flow ∧ e.target = match q.kind with | .SwiftDrainTimer => f.target | _ => f.source :=
  a.ticked.owner (packet_ids_nodup a.packetIds)

private theorem ordered {table : Slice hpcc.HpccPacketInt} (matched : Matched im table) :
    table.val.Pairwise (·.payload.val < ·.payload.val) := by
  obtain ⟨_, run, iff⟩ := HpccProof.live_int_is_sorted_iff table
  cases Start.same (matched.1.symm.trans run)
  exact List.pairwise_iff_getElem.mpr (iff.mp rfl)

/-- **The telemetry of each host and of each port is in the order of its packets, with one record for a packet** (`live_int_is_sorted`). -/
theorem Accepted.sorted (a : Accepted HPCC SPRAY SWIFT im last) :
    (∀ s ∈ im.host_states.val, (HostArm.recordsOf s.pfc).Pairwise (·.payload.val < ·.payload.val)) ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, (SwitchArm.recordsOf q.pfc).Pairwise (·.payload.val < ·.payload.val) := by
  refine ⟨fun s mem => ?_, fun s mem q queue => ?_⟩
  · obtain ⟨_, matched, is⟩ := a.tables.hosts s mem; exact is ▸ ordered matched
  · obtain ⟨_, matched, is⟩ := a.tables.switches s mem q queue; exact is ▸ ordered matched

/-- **No number of a stage's timer is given again** (`PacketsApart`). -/
theorem Accepted.apart (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.PacketsApart im := by
  obtain ⟨_, _, _, run, _⟩ := a.positions
  exact apart_of a.numbered a.timed (a.arrivals.lanes (packet_ids_nodup a.packetIds)) (by simpa [slice_val] using flow_ids_unique a.flowIds) a.dense
    (by simpa only [slice_val] using (Placed.positions run).timer)

/-- **A packet in transmission has its arrival among the events.** -/
theorem Accepted.arriving (a : Accepted HPCC SPRAY SWIFT im last) :
    ∀ e ∈ im.initial_events.val, e.kind = .TxComplete →
      ∃ f ∈ im.initial_events.val, f.kind = .RemoteArrival ∧ f.payload = e.payload := by
  obtain ⟨_, _, _, run, _⟩ := a.positions
  have arrives := (Placed.positions run).arrives
  simp only [slice_val] at arrives
  intro e mem kind
  obtain ⟨f, listed, comes, id⟩ := arrives e mem kind
  exact ⟨f, listed, comes, UScalar.eq_of_val_eq id⟩

/-- **The packets of a TCP flow are its segments** (`Sequenced`). -/
theorem Accepted.sequenced (a : Accepted HPCC SPRAY SWIFT im last) : Sequenced im := a.typed.sequenced a.streamed a.fit

theorem Accepted.bounds (a : Accepted HPCC SPRAY SWIFT im last) : Bound im :=
  { a.bound with segments := a.typed.segments a.fit a.swifts a.lone, paused := a.metered.sound a.sets, waits := a.parking.sound a.asks }

/-- **What `validate_spray_image` checked**, as the theorems about a sprayed run ask for it. -/
theorem Accepted.spraying (a : Accepted HPCC SPRAY SWIFT im last) : Sprayable im :=
  a.sprayed.sprayable ⟨a.dense, a.hosts.1⟩ a.linkIds
    (fun plan is => ⟨(plan_checked (a.planned plan is)).2.2.2.2.1, ((plan_fits_iff _ _).mp (a.fits is)).1,
      (plan_checked (a.planned plan is)).2.2.2.2.2.1⟩) (packet_ids_nodup a.packetIds)

/-- **The premises of `whole_run` about the image.** -/
theorem Accepted.premises (a : Accepted HPCC SPRAY SWIFT im last) : Admissible HPCC SPRAY SWIFT im ∧ Staging im (marked im) := by
  obtain ⟨flag, moded, alone, swift, _⟩ := flags_of a.driven a.unmixed
  have hosts := a.hosts
  have dense := a.dense
  have screened : Screened HPCC SPRAY im :=
    { a with
      flag, moded, alone
      lanes := a.arrivals.lanes (packet_ids_nodup a.packetIds)
      stands := a.arrivals.stands
      asked := a.asks
      heard := a.heard.heard a.hears a.hosts a.lone
      bound := a.bounds
      sequenced := a.sequenced
      spraying := a.spraying
      few := fun plan is => by simpa using ((plan_fits_iff _ _).mp (a.fits is)).2
      scan := a.events
      routed := a.flows.routed
      homed := a.ports
      carried := a.packets.carried
      places := a.positions
      marks := ⟨a.packets.marks, inputs_data (a.arrivals.lanes (packet_ids_nodup a.packetIds)) (packet_ids_nodup a.packetIds)⟩
      tokens := Senders.tokens a.tokened
      claims := a.ticked.claims
      made := by obtain ⟨_, ⟨reserved⟩, counts⟩ := a.reserved; exact a.numbered.allocated.made reserved counts
      unreleased := a.unstarted.unreleased
      issued := a.attempted.issued a.unstarted hosts dense fun s ms g mg t kind => by
        have asks := a.asks s ms g mg
        simp only [Asked, kind] at asks
        obtain ⟨left, _, _, _, status, _⟩ := asks
        exact ⟨left, status⟩
      separate := separate_of a.recorded a.plain a.replied a.alone.choose_spec hosts dense fun q mq is => by
        cases HPCC with
        | true => exact flag
        | false => have := (hpcc_none flag).2 q mq; rcases is with ⟨h, is⟩ | ⟨h, is⟩ <;> simp_all
      apart := by rintro rfl; exact (alone_checked a.alone.choose_spec flag).1 }
  refine ⟨?_, a.staging⟩
  cases SWIFT with
  | false => exact { screened with ticks := a.timers.1 rfl }
  | true =>
    obtain ⟨rfl, rfl⟩ := swift rfl
    exact ⟨rfl, rfl, { screened with
      unpaced := a.timers.2 rfl
      sided := a.hears.sided screened.exact.1 a.sends
      drained := drained_of a.vetted }⟩

/-- **The checks of the pairs with selective records**: the set of a class holds exactly the pairs that wait for the link. -/
theorem Accepted.recovery (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.Recovery im := by
  have p := a.premises.1
  cases SWIFT with
  | false => exact ⟨a.received.sound, a.parking.recovers p.toPassed p.bound⟩
  | true => obtain ⟨_, _, p⟩ := p; exact ⟨a.received.sound, a.parking.recovers p.toPassed p.bound⟩

/-- **The checks of the senders and receivers**, as the theorems about the steps of a run ask for them. -/
theorem Accepted.checked (a : Accepted HPCC SPRAY SWIFT im last) : OnSpec.Checked im :=
  { a with recovery := a.recovery, silent := a.staging.notices, numbered := a.apart, stages := a.startable }

/-- **The monitors watch the lanes that the driver claims**: those of `monitors::pause` in an image without credits,
    those of `monitors::grants` in an image without PFC. -/
theorem Accepted.watching (a : Accepted HPCC SPRAY SWIFT im last) :
    (Creditless im → Watching im (pauseClaims im)) ∧ (Pauseless im → Watching im (grantClaims im)) :=
  ⟨fun plain => ⟨a.policy, pauses_watched plain⟩, fun plain => ⟨a.policy, grants_watched plain⟩⟩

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
    narrow := ((plan_fits_iff _ _).mp (a.fits is)).1 }

end DispatchProof.Accept
