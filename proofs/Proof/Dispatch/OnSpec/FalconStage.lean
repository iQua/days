import Proof.Dispatch.OnSpec.FalconPlace

/-! # A waiting pair starts at the release of its stage

Follow the position backward through the batch of launches. If the
stage was already live, every launch in this batch was for another
sender. Otherwise the release supplies the first tick of this one. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

variable {gs' : List image.FlowGeneratorState} {stages' : Records}

/-- Only the position of this particular pair matters here. -/
def BesidePair (p : Pair) (now : U64) (gs gs' : List image.FlowGeneratorState) (stages stages' : Records) : Prop :=
  ∀ g h, gs'[p.place]? = some g → g.kind = .Falcon h →
    (gs[p.place]? = some g ∧ (OnSpec.Dormant stages p.place ↔ OnSpec.Dormant stages' p.place)) ∨
    ∃ g₀ h₀, gs[p.place]? = some g₀ ∧ g₀.kind = .Falcon h₀ ∧ OnSpec.Dormant stages p.place ∧
      ¬OnSpec.Dormant stages' p.place ∧ g = startingFalcon g₀ h₀ now

theorem Beside.pair (same : Beside now gs gs' stages stages') :
    BesidePair p now gs gs' stages stages' := same p.place

theorem BesidePair.other (ne : i ≠ p.place)
    (same : Beside now (gs.set i g') gs' stages stages') : BesidePair p now gs gs' stages stages' := by
  have rule := same p.place
  rw [List.getElem?_set_ne ne] at rule
  exact rule

theorem Waiting.starts (ready : Waiting p stop g h tx) (early : now.val ≤ stop) :
    Known now.val stop 0 (startingFalcon g h now) { h with pacer_armed := true } tx p.config p.power
      (FalconSpec.Sender.init p.config now.val stop false) := by
  have started : scalar.stage.start_roce g none g.flow now =
      ok (Option.some ⟨g.flow, .PacingTimer, h.pacing_timer_payload, now⟩, startingFalcon g h now, none) := by
    unfold scalar.stage.start_roce
    rw [ready.ready.kind]
    rfl
  obtain ⟨_, rfl, _, _, known⟩ := ready.ready.starts ready.config ready.some early ready.early started
  exact known

/-- The result of a stage batch. -/
inductive Release (p : Pair) (stop t : Nat) : Phase → Phase → Prop
  | same {x : Phase} : Release p stop t x x
  | start : Release p stop t .sleeping (.active t 0 (FalconSpec.Sender.init p.config t stop false))

theorem Release.follows {y : Phase} (last : Release p stop T x' y) (first : SendRule p stop T x x') :
    SendRule p stop T x y := by
  cases last with
  | same => exact first
  | start => cases first; exact .start

theorem Sending.batch (old : Sending p stop u x gs stages ends)
    (loc : Located p owner gs') (home : owner = p.source)
    (early : now.val ≤ stop) (since : Since u now.val)
    (batch : BesidePair p now gs gs' stages stages')
    (same : senderAt ends' p.flow = senderAt ends p.flow) :
    ∃ y, Release p stop now.val x y ∧ Sending p stop u y gs' stages' ends' := by
  obtain ⟨g, h, tx, was, _, tag, found, phase⟩ := old
  obtain ⟨z, h', get, flow, kind⟩ := loc.has home
  have read := same.trans found
  rcases batch z h' get kind with ⟨at', gate⟩ | ⟨g₀, h₀, at', kind₀, off, active, rfl⟩
  · cases was.symm.trans at'
    cases tag.symm.trans kind
    refine ⟨_, .same, g, h, tx, get, flow, tag, read, ?_⟩
    cases phase with
    | active on running => exact .active (mt gate.mpr on) running
    | waiting off ready => exact .waiting (gate.mp off) ready
  · cases was.symm.trans at'
    cases tag.symm.trans kind₀
    cases phase with
    | active on _ => exact (on off).elim
    | waiting _ ready =>
      have started := ready.starts early
      exact ⟨_, .start, _, _, tx, get, flow, started.stands.kind, read,
        .active active ⟨started, since, .inl (fun _ _ => Nat.zero_le _)⟩⟩

theorem Sending.active (old : Sending p stop m x gs stages ends) (get : gs[p.place]? = some g)
    (kind : g.kind = .Falcon h) (on : x.awake ∨ ¬OnSpec.Dormant stages p.place ∨ h.pacer_armed = true ∨ h.timer_ns.isSome = true) :
    ∃ T at_ s tx, x = .active T at_ s ∧ senderAt ends p.flow = some tx ∧
      ¬OnSpec.Dormant stages p.place ∧ Running p stop m g h tx T at_ s := by
  obtain ⟨z, z', tx, was, _, tag, read, phase⟩ := old
  cases get.symm.trans was
  cases kind.symm.trans tag
  cases phase with
  | active gate now => exact ⟨_, _, _, tx, rfl, read, gate, now⟩
  | waiting gate ready =>
    rcases on with on | on | on | on
    · exact (on rfl).elim
    · exact (on gate).elim
    · cases ready.quiet.symm.trans on
    · rw [ready.ready.timer] at on; cases on

end DispatchProof.OnSpec.Falcon
