import Proof.Dispatch.OnSpec.NsccCall

/-! # Active and stale timers and incoming feedback -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

/-- A call writes the selected pair or a different pair in the same table.
    No other sender can have the selected flow. -/
theorem paired {i : Nat}
    (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (left : Left g.flow input.privateState.rest.state.roce_selective new)
    (awake : ¬OnSpec.Dormant input.privateState.rest.state.stages.val i)
    (doStep : ∀ {H budget at_ q r s n},
      h = .active H budget at_ q →
      Current p run.net.stop_time_ns.val m input.privateState.rest.state.roce_selective g r s n H budget at_ q →
      input.privateState.rest.state.generators.val[p.place]? = some g →
      ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place →
      Updated p run.net.stop_time_ns.val a.key.time_ns.val u (.active H budget at_ q)
        input.privateState.rest.state.generators.val input.privateState.rest.state.stages.val new) :
    Progress p run.net.stop_time_ns.val a.key.time_ns.val u ⟨id, .host, slot⟩ h new.selective
      (input.privateState.rest.state.generators.val.set i new.generator) input.privateState.rest.state.stages.val input.privateState.waiting := by
  have receiver := c.old.receiver.beside left
  by_cases own : g.flow = p.flow
  · obtain ⟨home, rfl, _⟩ := c.loc.unique at' own
    obtain ⟨_, _, _, _, _, _, _, eq, old⟩ := (c.old.sender home).current at' awake
    obtain ⟨_, rule, written⟩ := doStep eq old at' awake
    subst h
    exact ⟨_, ⟨rule, fun ne => absurd home ne⟩, fun _ => written, receiver.later rule.extendsHistory,
      c.old.queue.later c.step rule.extendsHistory⟩
  exact ⟨_, .still, fun here => ((c.old.sender here).beside at' own left).moves c.step, receiver,
    c.old.queue.later c.step (List.suffix_refl _)⟩

theorem alarms
    (call : Alarm.Alarms run.image (Renews (tokenFlow run.image) tickQp) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res ∨
      Alarm.Alarms run.image (Renews (tokenFlow run.image) anyQp) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u h id slot a mark input res := by
  apply c.finish
  · intro e mem remote
    rcases call with call | call <;> rcases call.children e mem with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans remote
  rcases call with tick | timeout
  · obtain ⟨i, g, cls, new, at', _, _, does, _, left, awake, _, _, _, rfl, fires⟩ := pair_tick c.now c.stands tick
    rw [fires.state]
    simp only [MovedTo, alloc.vec.Vec.set_val_eq]
    exact c.paired at' left awake fun _ old was on => (old.tick c.step rfl was on does left).updated
  · rcases pair_timeout c.now c.stands timeout with
      ⟨i, g, new, at', _, _, does, left, awake, _, _, _, rfl, fires⟩ | ⟨_, _, _, _, _, _, fires⟩
    · rw [fires.state]
      simp only [MovedTo, alloc.vec.Vec.set_val_eq]
      exact c.paired at' left awake fun _ old was on => (old.expires c.step rfl was on does left).updated
    · rw [fires.state]; exact c.quiet

/-- At feedback, any end-of-flow notification is counted after the
    controller is written. Other senders may start at this same event. -/
theorem answers (remote : a.kind = .RemoteArrival)
    (does : PairPlans run.net run.values.content run.values.carried a input plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) : MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, i, g, o, port, after, token, first, brings, at', own, does, left, _, rfl, _, rfl, _, how⟩ := does
  have awake := c.heeds.quiet remote _ brings (answers_feedback does) _ _ at' own (answers_pair does)
  have mid := c.paired at' left awake fun eq old was on =>
    (old.answers c.step rfl was on own (by have was := c.arrived remote brings; rw [eq] at was; exact was) does left).updated
      (by rw [← old.recovery]; rfl) (by rw [← old.recovery]; rfl)
  rcases how with ⟨_, rfl⟩ | ⟨_, i, board, ms, _, feeds, _, rfl⟩
  · simpa only [MovedTo, alloc.vec.Vec.set_val_eq] using mid
  · refine c.fed loc feeds fun _ => ?_
    simpa only [MovedTo, alloc.vec.Vec.set_val_eq] using mid

end AtCall

end DispatchProof.OnSpec.Nscc
