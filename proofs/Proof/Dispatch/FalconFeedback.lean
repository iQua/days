import Proof.Dispatch.FalconExchange
import Proof.Dispatch.FalconReaction
import Proof.Dispatch.FalconReplyState

/-! # The feedback arm at a Falcon sender

The prefix supplies the owner, the saved deadline and the structure of the
live window. The statement about a final reply is only about the absence
of a timeout when the pair releases the stages that wait for it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

def Finishes (s : falcon.FalconSender) (now : U64) : Prop :=
  ∀ {table reply spray out s'}, falcon.on_reply s table reply now spray = ok (.Ok out, s') →
    out.completed = true → FalconCovered s' ∧ falcon.due_ns s' = ok none

def ReplySupport (model : SimulationImage HostRoles) (mark : Mark) (cut : Option Nat) (before : MachineState HostRoles) : Prop :=
  ∀ {slot : Nat} {a : Raw} {host : image.HostState} {g : image.FlowGeneratorState}
      {h : image.FalconHandle} {s : falcon.FalconSender},
    let n : NodeDescriptor := ⟨a.target.val, .host, slot⟩
    n ∈ model.nodes → IsLeastEligible (FelSpec.Eligible model.stopTimeNs cut) (project mark a) before.pending →
    (before.localState n).privateState.rest.state = erase host →
    g ∈ host.generators.val → g.kind = .Falcon h → FalconProof.senderAt host.swift_receivers g.flow = some s →
    FalconOwner model a.target.val g.flow h.pacing_timer_payload ∧
    Deadline s h.timer_ns a.key.time_ns.val model.stopTimeNs ∧
    (Idle g → FalconCovered s) ∧ Finishes s a.key.time_ns

theorem ReplySupport.ready {model : SimulationImage HostRoles} {mark : Mark} {cut : Option Nat}
    {before : MachineState HostRoles} {x : Rust} {node : image.NodeDescriptor} {a : Raw}
    {p : image.PacketDescriptor} {spray : Bool}
    (support : ReplySupport model mark cut before)
    (stop : model.stopTimeNs = x.image.stop_time_ns.val)
    (mem : (⟨a.target.val, .host, node.state_slot.val⟩ : NodeDescriptor) ∈ model.nodes)
    (live : IsLeastEligible (FelSpec.Eligible model.stopTimeNs cut) (project mark a) before.pending)
    (state : ∀ s, (states x.hosts)[node.state_slot.val]? = some s →
      (before.localState ⟨a.target.val, .host, node.state_slot.val⟩).privateState.rest.state = erase s) :
    ReplyReady model spray x node a p := by
  intro host g pos out ends here at' flow heard receivers bits
  obtain ⟨k, header, b, h, table, tx, g₁, result, tx', t, g', last,
    word, opt, kind, scale, put, note, step, settle, byteCount, eq⟩ := heard
  rw [← flow] at put
  have found := put.changed.1
  rw [senderAt_withoutBitmaps] at found
  obtain ⟨who, old, over, done⟩ := support mem live (state host here) (List.mem_of_getElem? at') kind found
  have time : a.key.time_ns.val ≤ model.stopTimeNs := live.2.1.1
  obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
  obtain ⟨h', moved⟩ := settled_of (time.trans_eq stop) settle
  have stayed : Idle g → FalconCovered tx' := fun idle => (reply_keeps step).2 (over idle) ▸ over idle
  have tick := moved.handle
  have pin : h'.pacing_timer_payload = h.pacing_timer_payload := congrArg (·.pacing_timer_payload) tick
  have new : Deadline tx' h'.timer_ns a.key.time_ns.val model.stopTimeNs := by rw [stop]; exact moved.due
  obtain ⟨renew, _, token, sup, ended⟩ := Reaction.mk.inj eq
  refine ⟨⟨?_, ?_, (fun q is => by cases kind.symm.trans is), ?_, ?_, ?_, ?_, ?_, ?_⟩, receivers, bits, ?_⟩
  · rw [renew]; exact moved.fixed kind
  · rw [renew]; exact fun idle => (moved.finished stayed).mpr (stayed idle)
  · rw [token]; simp [tokenIn, fixedOf, kind]
  · rw [renew]
  · rw [renew]; exact fun _ _ => rfl
  · rw [renew]; exact fun _ good => good
  · rw [renew]; simp [Counted, moved.kind]
  · rw [ended, renew]
    intro finished
    have complete : result.completed = true := by
      by_contra other
      exact finished (by simp [ending, other])
    obtain ⟨covered, absent⟩ := done step complete
    have off := new.unique (show Deadline tx' none a.key.time_ns.val model.stopTimeNs from ⟨_, absent, rfl⟩)
    exact ⟨(moved.finished stayed).mpr covered, by simp [armedOf, moved.kind, off]⟩
  · intro seq
    change HostExchange _ _ _ _ _ _ _ (armedOf out.toRenewal.selective out.toRenewal.generator)
      (falconArm out.token out.superseded)
      ((emits a seq (asks _ out.token out.toRenewal.tick out.toRenewal.deadline)).filter _)
    rw [renew, token, sup]
    simp only [armedOf, kind, moved.kind, pin]
    exact falcon_exchange who time put old new moved.replaces seq

def FalconFeedback (x : Rust) (_ : image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e said header, packets x a.payload.val = some e ∧ Into.FalconSays e.descriptor.kind said header

theorem falcon_feedback {image : SimulationImage (family (Role Kept))} {SPRAY TRIM : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {scope : MachineState HostRoles → Prop}
    (support : ∀ {s}, scope s → ReplySupport image fix.marks d.cut s)
    (stop : image.stopTimeNs = net.stop_time_ns.val)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (enters : Into.Enters d (Into.swiftly SPRAY TRIM))
    (includes : ∀ {input a plan timer}, heardBy fix.content fix.carried (falconHears image.nodes SPRAY) .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image (Answers image replies) fix.marks .HostRemoteArrival scope FalconFeedback := by
  refine reactions (hears := falconHears image.nodes SPRAY) owned ids distinct includes once listed armed
    run given begin' sized ?_ buf held rest'
  intro x y before n a old children prior there sync live mem is own role' ran
  obtain ⟨e, said, header, stored, word⟩ := is
  have real := sync.valid.2.2.1
  have still := run.still there
  have host := hosted_by (Prod.mk.inj role').1
  have member : (⟨a.target.val, .host, n.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes := by
    simpa [descriptor, role, host, own] using mem
  refine ⟨_, _, .inl rfl, rfl, falcon_heard (sentBits := sentBits) ids mem host real
    (still.image.symm ▸ still) own stored word ?_
    (Into.falcon_feedback enters host (arrives role') real.store stored word ran)⟩
  refine ReplySupport.ready (support prior) (by rw [still.image, stop]) member live ?_
  intro s at'
  rw [eq_of_heq (host_state member rfl sync at')]; rfl

end DispatchProof.HostArm
