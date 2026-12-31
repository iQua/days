import Proof.Accept.Accepted
import Proof.Accept.Transports
import Proof.Accept.SenderFacts

/-! # The premises of `whole_run` about one compiled image, together

`accepted` joins the facts about the image `compiled` of the open namespace: the validator accepted it (`Accepted`),
so the premises of `whole_run` about the image hold (`Accepted.premises`, `Accepted.walks`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring
open HostArm (kindOf)

set_option hygiene false in
/-- The checks of the stages. -/
macro "durations_premise" : command => `(
theorem durations : Durations compiled := by
  constructor
  · intro h mh
    revert h
    pairs
    look [Staged]
    repeat' with_reducible apply And.intro
    all_goals first | (compute; done) | (compute; split <;> first | (simp; done) | exact absurd rfl ‹_›)
  · pairs
    look [] <;> (repeat' with_reducible apply And.intro) <;> compute)

/-- **An image for which `whole_run` has its premises about the image is accepted**, if the calls of `Accepted` that the
    premises do not list returned too. The main lane proved the premises of two such images. -/
theorem accepted_of {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes} (off : im.spray = none) (p : Admissible HPCC SPRAY SWIFT im) {claimed : List (Nat × Nat × Nat)}
    (watching : Watching im claimed) (listened : Listened im) (received : Attended im) (carded : Carded im) (vetted : OnSpec.Vetted im) (constants : OnSpec.ConstantsAll im)
    (shaped : Shaped im) (depending : Depending im) (rested : Rested im) (awake : Awake im) (timed : Timed im) (numbered : Numbered im)
    (durations : Durations im) (flows : RoutedBy im) (packets : Noted im last)
    (answered : Answered im) (links : validate.structure.links im.nodes.deref im.links.deref = ok (.Ok ()))
    (trimmed : ∃ config, Trimmed im config) (queued : Queued im) (sacked : Sacked im) (labelled : Labelled im)
    (alone : ∃ used, validate.hpcc.alone im = ok (.Ok used)) (tokened : Start.Tokened im) (hears : Hears im) (ticked : Ticked im) (paused : Paused im)
    (unstarted : Unstarted im) (attempted : Attempted im) (recorded : Recorded im) (kept : Kept im) (own_origins : Local im) (crossed : Crossed im (imagePath im)) (plain : Plain im) (replied : Replied im) 
    (driven : ∃ h options, scalar.handlers im = ok h ∧ scalar.port_options im = ok options ∧ flagsOf options h = (HPCC, SPRAY, SWIFT, TRIM))
    (questioned : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Questioned im.stop_time_ns s.roce_selective g)
    (typed : Typed im) (streamed : Streamed im) (swifts : Swifts im) (metered : Metered im) (calm : ∀ q ∈ im.initial_packets.val, ∀ h, HostArm.kindOf q.kind ≠ .pfc h)
    (acknowledgments : AckPackets im) (controllers : NsccRows im) (falcon : FalconChecks im)
    (hpcc : HPCC = true → OnSpec.HpccChecked im := by exact nofun)
    (bbrs : BbrRows im := by exact .off (by look [HostArm.scores])) : Accepted HPCC SPRAY SWIFT TRIM im last := by
  have screened : Screened HPCC SPRAY im := by
    cases SWIFT with
    | false => exact p.toScreened
    | true => obtain ⟨rfl, p⟩ := p; exact p.toScreened
  exact { screened, watching, falcon with
    bbrs, flows, packets, received, carded, vetted, constants, shaped, depending, rested, awake, timed, numbered, durations, answered, alone, tokened, hears, ticked, paused, unstarted, attempted, recorded, kept, plain, replied, acknowledgments, controllers, driven, typed, streamed, swifts, metered, links, trimmed, sacked, labelled
    arrivals := arrivals_of screened.lanes screened.stands calm queued own_origins crossed
    heard := listened
    asked := questioned
    bound := screened.bound.toBounded
    clocked := ⟨screened.paced.stamped, screened.paced.first⟩
    sets := fun s ms q mq p is => (screened.bound.paused s ms q mq p is).sets
    ports := screened.homed
    hpcc := fun on => hpcc (by simpa using screened.flag.symm.trans on)
    events := screened.scan
    positions := screened.places
    planned := fun plan is => by rw [off] at is; cases is
    sprayed := .off off }

set_option hygiene false in
/-- `scalar::handlers` returns for the image, with the flags of the run. -/
macro "handlers_chosen" : tactic => `(tactic| (
  refine ⟨?chosen, ?options, ?run, ?ports, ?flags⟩
  case run => compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]; rfl
  case ports =>
    compute [core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    rfl
  case flags => rfl))

/-- Images run by a different transport still have their empty Falcon
tables and the packet tags checked. -/
macro "no_falcon" : tactic => `(tactic| (
  apply FalconChecks.off
  · look []
  · look [HostArm.receiversOf, HostArm.falconReceivers]
  · look [SwitchArm.falconPacket]))

/-- The old examples have no NSCC sender. Check the lookup for every RoCE sender. -/
macro "plain_controllers" : tactic => `(tactic| (
  unfold NsccRows
  each [List.zipIdx_cons, List.zipIdx_nil]
  all_goals first | trivial | rfl))

set_option hygiene false in
/-- Join the facts of the open namespace. The arguments are the facts that depend on a spray plan. -/
macro "accepted_with" packets:term:max paths:term:max spraying:term:max : term => `({
    finite := by rw [U64.max_eq]; decide
    nodeIds := node_ids
    linkIds := link_ids
    links := links_ok
    flowIds := flow_ids
    packetIds := packet_ids
    slots := slots
    flows := routed
    ports := homed
    packets := $packets
    events := scanned
    services := services
    owners := owners
    positions := ⟨_, never _, (), places, fun _ _ _ _ => by simp [never]⟩
    driven := by handlers_chosen
    alone := alone
    planned := by first | exact plan_accepted | exact fun _ is => absurd (show none = some _ from is) (by simp)
    sends := sends
    asked := questioned
    heard := listened
    bound := bound.toBounded
    sets := fun s ms q mq p is => (bound.paused s ms q mq p is).sets
    received := received
    carded := carded
    hpcc := by first | exact fun _ => hpcc_checked | exact fun on => absurd (flag.symm.trans on) (by simp)
    vetted := vetted
    constants := constants
    numbered := numbered
    shaped := shaped
    depending := depending
    rested := rested
    awake := awake
    timed := timed
    unstarted := unstarted
    attempted := attempted
    typed := typed
    streamed := streamed
    swifts := swifts
    metered := metered
    fit := fit
    tokened := tokened
    hears := hears
    recorded := recorded
    kept := kept
    plain := plain
    replied := replied
    acknowledgments := by look [AckPackets, HostArm.nsccAck]
    controllers := by first | exact nscc_checked | plain_controllers
    toFalconChecks := by first | exact falcon_checked | no_falcon
    durations := durations
    answered := answered
    ticked := ticked
    arrivals := by rw [show imagePath compiled = fun _ => none from $paths]; exact arrivals_of lanes stands calm queued own_origins crossed
    tables := tables
    reserved := reserved
    clocked := clocked
    ranked := ranked
    policy := policy
    paused := paused
    sprayed := $spraying
    trimmed := trimmed
    sacked := sacked
    bbrs := by first | exact bbr_rows | exact .off (by look [HostArm.scores])
    labelled := labelled })

set_option hygiene false in
/-- `∃ last, Accepted _ false false false compiled last`, from the facts of the open namespace. -/
macro "accepted" : tactic => `(tactic| (
  obtain ⟨last, packetChecks⟩ := noted
  exact ⟨last, accepted_with packetChecks (imagePath_off rfl) (.off rfl)⟩))

set_option hygiene false in
/-- The same with a spray plan. -/
macro "accepted_spray" : tactic => `(tactic| (
  obtain ⟨last, packetChecks⟩ := noted
  exact ⟨last, accepted_with packetChecks image_paths sprayed⟩))

end DispatchProof.Accept
