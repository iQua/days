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

/-- What the validator checks of one sender with a stage. -/
def Staged (im : Image) (p : image.FlowGeneratorState × Option image.CollectiveStage) : Prop := ∀ r, p.2 = some r →
  match r.role with
  | .Compute w => validate.senders.compute_timer p.1 w.duration_ns = ok true
  | .Collective _ => ∀ c, p.1.kind = .Constant c → ∀ f ∈ im.flows.val, f.id = p.1.flow → marked im f = true ∧
      ∃ lane ∈ im.channels.val.zipIdx, ∃ l, im.links.val[lane.1.link.val]? = some l ∧ l.id = lane.1.link ∧
        lane.1.source = l.source ∧ lane.1.target = l.target ∧ (lane.1.source, lane.1.target) = (f.source, f.target) ∧
        lane.1.min_delay_ns = c.first_departure_ns

theorem staging_of {im : Image} (each : ∀ h ∈ im.host_states.val, ∀ p ∈ h.generators.val.zip h.stages.val, Staged im p)
    (notices : ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → ∃ h ∈ im.host_states.val,
      ∃ p ∈ h.generators.val.zip h.stages.val, ∃ r w, p.2 = some r ∧ r.role = .Collective w ∧ p.1.flow = q.flow) :
    Staging im (marked im) where
  computes h mh _ _ _ _ g s role := by
    have := each h mh _ (paired g s) _ rfl
    simpa [role] using this
  marks h mh _ _ _ _ _ g s role kind f mf id := by
    have := each h mh _ (paired g s) _ rfl
    simp only [role] at this
    exact (this _ kind f mf id).1
  lane h mh _ _ _ _ _ g s role kind f mf id := by
    have := each h mh _ (paired g s) _ rfl
    simp only [role] at this
    obtain ⟨_, ⟨d, i⟩, mem, l, link, own, source, target, ends, least⟩ := this _ kind f mf id
    have there := List.mem_zipIdx_iff_getElem?.mp mem
    exact ⟨i, d, ⟨d, l, there, link, own, source, target, ends⟩, there, least⟩
  notices q mq kind := by
    obtain ⟨h, mh, p, mp, r, w, stage, role, flow⟩ := notices q mq kind
    obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp mp
    obtain ⟨g, s⟩ := List.getElem?_zip_eq_some.mp there
    exact ⟨h, mh, k, p.1, r, w, g, by rw [s, stage], role, flow⟩

set_option hygiene false in
/-- The checks of the stages. -/
macro "staging_premise" : command => `(
theorem staging : Staging compiled (marked compiled) := by
  apply staging_of
  · intro h mh
    revert h
    pairs
    look [Staged, marked, senderOf, staged, notifies]
    repeat' with_reducible apply And.intro
    all_goals first | (compute; done) | (compute; split <;> first | (simp; done) | exact absurd rfl ‹_›)
  · pairs
    look [])

/-- **An image for which `whole_run` has its premises about the image is accepted**, if the calls of `Accepted` that the
    premises do not list returned too. The main lane proved the premises of three such images. -/
theorem accepted_of {HPCC SPRAY SWIFT : Bool} {im : Image} {last : Notes} (off : im.spray = none) (p : Admissible HPCC SPRAY SWIFT im) {claimed : List (Nat × Nat × Nat)}
    (watching : Watching im claimed) (recovery : OnSpec.Recovery im) (vetted : OnSpec.Vetted im) (constants : OnSpec.ConstantsAll im)
    (rates : OnSpec.RatesAll im) (shaped : Shaped im) (depending : Depending im) (rested : Rested im) (awake : Awake im) (timed : Timed im) (numbered : Numbered im)
    (staging : Staging im (marked im)) (flows : RoutedBy im) (packets : Noted im last)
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
    flows, packets, recovery, vetted, constants, rates, shaped, depending, rested, awake, timed, numbered, staging, answered, alone, tokened, hears, ticked, paused, unstarted, attempted, recorded, plain, replied, driven, typed, streamed, swifts, metered
    arrivals := arrivals_of screened.lanes screened.stands calm
    asked := fun s ms g mg _ => questioned s ms g mg
    bound := screened.bound.toBounded
    sets := fun s ms q mq p is => (screened.bound.paused s ms q mq p is).sets
    ports := screened.homed
    hpcc := fun on => hpcc (by simpa using screened.flag.symm.trans on)
    events := screened.scan
    positions := screened.places
    planned := fun plan is => by rw [off] at is; cases is }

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
    recovery := recovery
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
    staging := staging
    answered := answered
    ticked := ticked
    arrivals := by rw [show imagePath compiled = fun _ => none from $paths]; exact arrivals_of lanes stands calm
    tables := tables
    reserved := reserved
    paced := paced
    ranked := ranked
    policy := policy
    paused := paused
    spraying := $spraying })

set_option hygiene false in
/-- `∃ last, Accepted _ false false compiled last`, from the facts of the open namespace. -/
macro "accepted" : tactic => `(tactic| (
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_with packets (imagePath_off rfl) (.off rfl)⟩))

set_option hygiene false in
/-- The same with a spray plan. -/
macro "accepted_spray" : tactic => `(tactic| (
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_with packets image_paths sprayable⟩))

end DispatchProof.Accept
