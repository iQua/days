import Proof.Accept.Accepted
import Proof.Accept.Transports

/-! # The premises of `whole_run` about one compiled image, together

`accepted` joins the facts about the image `compiled` of the open namespace: the validator accepted it (`Accepted`),
so the premises of `whole_run` about the image hold (`Accepted.premises`, `Accepted.walks`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring
open HostArm (kindOf)

/-- Without a spray plan no packet waits for a choice. -/
theorem early_off {im : Image} (off : im.spray = none) : ∀ q ∈ im.initial_packets.val, HostArm.sprays im q = true → imagePath im q.id = none →
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ ¬HostArm.Idle g ∧ (HostArm.fixedOf g).2.least ≤ q.size_bytes.val :=
  fun q _ on => by obtain ⟨_, _, _, is, _⟩ := sprays_iff.mp on; rw [off] at is; cases is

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

theorem parents_none {joins : Slice event.FlowId} : HostArm.parents joins .None = [] := by
  unfold HostArm.parents image.StagePredecessors.join_run
  simp [Std.Array.empty]

theorem parents_one {joins : Slice event.FlowId} {flow : event.FlowId} : HostArm.parents joins (.One flow) = [flow] := rfl

/-- `Startable`, from one check for each stage and one for each sender with a stage. -/
theorem startable_of {im : Image} (staffed : HostArm.Staffed im)
    (stages : ∀ h ∈ im.host_states.val, ∀ o ∈ h.stages.val, ∀ r, o = some r →
      ((HostArm.parents im.stage_joins.deref r.dependencies.local).Nodup ∧ (HostArm.parents im.stage_joins.deref r.dependencies.inbound).Nodup) ∧
        (StageProof.current r.dependencies).finished ≤ (StageProof.required r.dependencies).finished ∧
        ∀ f ∈ HostArm.parents im.stage_joins.deref r.dependencies.local, 
          ((h.generators.val.zip h.stages.val).any fun p => decide (p.1.flow = f) && p.2.isSome) = true)
    (waiting : ∀ h ∈ im.host_states.val, ∀ p ∈ h.generators.val.zip h.stages.val, ∀ t, p.2 = some t → t.activated = false →
      (∀ r, p.1.kind = .Roce r → (r.window_parked = false ∧ r.pacer_armed = false ∧ p.1.bytes_emitted.val ≤ r.snd_una.val) ∧
        ∀ q ∈ im.initial_packets.val, OnSpec.travels q = true → p.1.flow ≠ q.flow) ∧
      ∀ r, p.1.kind = .Hpcc r → (r.pacer_armed = false ∧ r.window_parked = false ∧ p.1.next_emission.status = .Blocked ∧
          p.1.bytes_emitted.val ≤ r.snd_una.val ∧ r.snd_una.val < r.pacer.total_bytes.val) ∧
        ∀ q ∈ im.initial_packets.val, OnSpec.travels q = true → p.1.flow ≠ q.flow)
    (free : ∀ h ∈ im.host_states.val, ∀ l, h.pfc = some l → ∀ w ∈ l.pause_parked.val, w.entries = []) : OnSpec.Startable im where
  staffed := staffed
  joined :=
    { listing := fun h mh p r at' => (stages h mh _ (List.mem_of_getElem? at') r rfl).1
      owned := fun h mh p r at' f mem => by
        obtain ⟨x, inside, both⟩ := List.any_eq_true.mp ((stages h mh _ (List.mem_of_getElem? at') r rfl).2.2 f mem)
        obtain ⟨flow, some'⟩ := Bool.and_eq_true_iff.mp both
        have flow := of_decide_eq_true flow
        obtain ⟨t, stage⟩ := Option.isSome_iff_exists.mp some'
        obtain ⟨q, there⟩ := List.mem_iff_getElem?.mp inside
        obtain ⟨g, s⟩ := List.getElem?_zip_eq_some.mp there
        exact ⟨q, x.1, t, g, flow, by rw [s, stage]⟩ }
  within h mh p r at' := (stages h mh _ (List.mem_of_getElem? at') r rfl).2.1
  idle h mh i g off at' pair := by
    obtain ⟨t, stage, off⟩ := off
    have rests := waiting h mh _ (paired at' stage) t rfl off
    rcases pair with ⟨r, kind⟩ | ⟨q, kind⟩
    · obtain ⟨parked, armed, sent⟩ := (rests.1 r kind).1
      exact .inl ⟨r, kind, parked, armed, sent⟩
    · obtain ⟨armed, parked, status, sent, more⟩ := (rests.2 q kind).1
      refine .inr ⟨q, kind, fun history => ?_, sent, more⟩
      change HpccProof.pacerOf g.next_emission.status _ q = _
      simp [HpccProof.pacerOf, armed, parked, show g.next_emission.status = _ from status]
  unparked h mh i g q _ _ _ l link w mem inside := by
    simp [DispatchProof.HostArm.members, free h mh l link w mem] at inside
  unsent q mq moves h mh i g off at' pair := by
    obtain ⟨t, stage, off⟩ := off
    have rests := waiting h mh _ (paired at' stage) t rfl off
    rcases pair with ⟨r, kind⟩ | ⟨r, kind⟩
    · exact (rests.1 r kind).2 q mq moves
    · exact (rests.2 r kind).2 q mq moves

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
    look []
theorem startable : OnSpec.Startable compiled := by
  refine startable_of staging.staffed ?_ ?_ ?_
  · look [parents_none, parents_one, StageProof.current, StageProof.required]
  · intro h mh
    revert h
    pairs
    look [OnSpec.travels, OnSpec.Carrying, HostArm.kindOf]
  · look [])

/-- **An image for which `whole_run` has its premises about the image is accepted**, if the calls of `Accepted` that the
    premises do not list returned too. The main lane proved the premises of three such images. -/
theorem accepted_of {HPCC SPRAY SWIFT : Bool} {im : Image} {last : Notes} (off : im.spray = none) (p : Admissible HPCC SPRAY SWIFT im) {claimed : List (Nat × Nat × Nat)}
    (watching : Watching im claimed) (recovery : OnSpec.Recovery im) (vetted : OnSpec.Vetted im) (constants : OnSpec.ConstantsAll im)
    (numbered : OnSpec.PacketsApart im)
    (rates : OnSpec.RatesAll im) (stages : OnSpec.Startable im) (staging : Staging im (marked im)) (flows : RoutedBy im) (packets : Noted im last)
    (answered : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
      ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf im g.flow = some f →
        ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val)
    (either : Creditless im ∨ Pauseless im) (live : ∀ q ∈ im.initial_packets.val, (SwitchArm.factsOf q).travels → held im q.id = true)
    (unfinished : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ¬HostArm.Idle g → ∀ r, openLoop g = some r →
      g.bytes_emitted.val < r.total_bytes.val)
    (hpcc : HPCC = true → OnSpec.HpccChecked im := by exact nofun) : Accepted HPCC SPRAY SWIFT im last := by
  have screened : Screened HPCC SPRAY im := by
    cases SWIFT with
    | false => exact p.toScreened
    | true => obtain ⟨rfl, rfl, p⟩ := p; exact p.toScreened
  exact { screened, watching with
    flows, packets, recovery, vetted, constants, numbered, rates, stages, staging, answered, either, live, unfinished
    ports := screened.homed
    hpcc := fun on => hpcc (by simpa using screened.flag.symm.trans on)
    events := screened.scan
    positions := screened.places
    inputs := screened.marks.inputs
    few := fun plan is => by rw [off] at is; cases is
    early := early_off off
    transport := by
      cases SWIFT with
      | false => exact p.ticks
      | true => exact ⟨p.1, p.2.1, p.2.2.unpaced, p.2.2.sided, p.2.2.drained⟩ }

set_option hygiene false in
/-- Join the facts of the open namespace. The arguments are the facts that depend on a spray plan. -/
macro "accepted_with" packets:term:max paths:term:max spraying:term:max early:term:max : term => `({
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
    flag := flag
    sends := sends
    asked := asked
    heard := heard
    bound := bound
    recovery := recovery
    hpcc := by first | exact fun _ => hpcc_checked | exact fun on => absurd (flag.symm.trans on) (by simp)
    vetted := vetted
    constants := constants
    numbered := .of (by decide +kernel)
    rates := rates
    stages := startable
    unreleased := unreleased
    issued := issued
    sequenced := sequenced
    fit := fit
    tokens := tokens
    claims := claims
    separate := separate
    staging := staging
    answered := answered
    inputs := inputs
    lanes := lanes
    named := named
    stands := by rw [show imagePath compiled = fun _ => none from $paths]; exact stands
    tables := tables
    made := made
    reserved := reserved
    paced := paced
    ranked := ranked
    policy := policy
    either := either
    spraying := $spraying
    moded := rfl
    apart := by first | (simp; done) | look []
    alone := by first | exact fun _ => rfl | exact nofun
    transport := ticks
    one := one_queue
    few := few
    early := $early
    away := away
    live := live
    unfinished := unfinished })

set_option hygiene false in
/-- `∃ last, Accepted _ false false compiled last`, from the facts of the open namespace. -/
macro "accepted" : tactic => `(tactic| (
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_with packets (imagePath_off rfl) (.off rfl) (early_off rfl)⟩))

set_option hygiene false in
/-- The same with a spray plan. -/
macro "accepted_spray" : tactic => `(tactic| (
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_with packets image_paths sprayable early⟩))

end DispatchProof.Accept
