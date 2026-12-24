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
    premises do not list returned too. The main lane proved the premises of three such images. -/
theorem accepted_of {HPCC SPRAY SWIFT : Bool} {im : Image} {last : Notes} (off : im.spray = none) (p : Admissible HPCC SPRAY SWIFT im) {claimed : List (Nat × Nat × Nat)}
    (watching : Watching im claimed) (received : OnSpec.Attended im) (parking : Parking im) (vetted : OnSpec.Vetted im) (constants : OnSpec.ConstantsAll im)
    (rates : OnSpec.RatesAll im) (shaped : Shaped im) (depending : Depending im) (rested : Rested im) (awake : Awake im) (timed : Timed im) (numbered : Numbered im)
    (durations : Durations im) (flows : RoutedBy im) (packets : Noted im last)
    (answered : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
      ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf im g.flow = some f →
        ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val)
    (alone : ∃ used, validate.hpcc.alone im = ok (.Ok used)) (tokened : Start.Tokened im) (hears : Hears im) (ticked : Ticked im) (paused : Paused im)
    (unstarted : Unstarted im) (attempted : Attempted im) (recorded : Recorded im) (plain : Plain im) (replied : Replied im) (driven : ∃ h, scalar.handlers im = ok h ∧ flagsOf h = (HPCC, SPRAY, SWIFT))
    (questioned : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Questioned s.roce_selective g)
    (typed : Typed im) (streamed : Streamed im) (swifts : Swifts im) (metered : Metered im) (calm : ∀ q ∈ im.initial_packets.val, ∀ h, HostArm.kindOf q.kind ≠ .pfc h)
    (hpcc : HPCC = true → OnSpec.HpccChecked im := by exact nofun) : Accepted HPCC SPRAY SWIFT im last := by
  have screened : Screened HPCC SPRAY im := by
    cases SWIFT with
    | false => exact p.toScreened
    | true => obtain ⟨rfl, rfl, p⟩ := p; exact p.toScreened
  exact { screened, watching with
    flows, packets, received, parking, vetted, constants, rates, shaped, depending, rested, awake, timed, numbered, durations, answered, alone, tokened, hears, ticked, paused, unstarted, attempted, recorded, plain, replied, driven, typed, streamed, swifts, metered
    arrivals := arrivals_of screened.lanes screened.stands calm
    asked := fun s ms g mg _ => questioned s ms g mg
    bound := screened.bound.toBounded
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
  refine ⟨?chosen, ?run, ?flags⟩
  case run => compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]; rfl
  case flags => rfl))

set_option hygiene false in
/-- Join the facts of the open namespace. The arguments are the facts that depend on a spray plan. -/
macro "accepted_with" packets:term:max paths:term:max spraying:term:max : term => `({
    nodeIds := node_ids
    linkIds := link_ids
    flowIds := flow_ids
    packetIds := packet_ids
    slots := slots
    flows := routed
    ports := homed
    packets := $packets
    events := scanned
    services := services
    owners := owners
    positions := ⟨_, _, never _, never _, (), (), places, fun _ _ _ _ => by simp [never]⟩
    driven := by handlers_chosen
    alone := alone
    planned := by first | exact plan_accepted | exact fun _ is => absurd (show none = some _ from is) (by simp)
    sends := sends
    asked := fun s ms g mg _ => questioned s ms g mg
    heard := heard
    bound := bound.toBounded
    sets := fun s ms q mq p is => (bound.paused s ms q mq p is).sets
    received := received
    parking := parking
    hpcc := by first | exact fun _ => hpcc_checked | exact fun on => absurd (flag.symm.trans on) (by simp)
    vetted := vetted
    constants := constants
    numbered := numbered
    rates := rates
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
    plain := plain
    replied := replied
    durations := durations
    answered := answered
    ticked := ticked
    arrivals := by rw [show imagePath compiled = fun _ => none from $paths]; exact arrivals_of lanes stands calm
    tables := tables
    reserved := reserved
    paced := paced
    ranked := ranked
    policy := policy
    paused := paused
    sprayed := $spraying })

set_option hygiene false in
/-- `∃ last, Accepted _ false false compiled last`, from the facts of the open namespace. -/
macro "accepted" : tactic => `(tactic| (
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_with packets (imagePath_off rfl) (.off rfl)⟩))

set_option hygiene false in
/-- The same with a spray plan. -/
macro "accepted_spray" : tactic => `(tactic| (
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_with packets image_paths sprayed⟩))

end DispatchProof.Accept
