import Proof.Dispatch.OnSpec.HistoryQueue

/-! # A switch step of a history

At service the outgoing packet is read back from the same active slot
that the next LP observes. A link-control event can go ahead of that
service but cannot carry a data, feedback or cut packet. -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly SwitchArrive

variable {H M A Y X : Type} {r : Setting H M A Y} {C : History (r := r) X}
    {s t : MachineState Rows} {h : X} {id slot : Nat} {a : Raw} {mark : Bool}
    {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

structure Switching (W : image.PacketDescriptor → Prop) : Prop extends AtQueue W where
  control : ∀ {d}, ¬Carrying (kindOf d.kind) → W d
  sent : ∀ {y i d}, W (unmarked (transmitted y i d)) → W d

abbrev switchFrame (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) :
    Frame Rows := ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩

theorem switch (step : Crossing r s (switchFrame id slot a mark input res) t) (old : C.At s h)
    (same : C.record h (switchFrame id slot a mark input res) h)
    (keeps : Switching (C.onWire h)) (listed : Listed r.image r.values.identity)
    (call : bodies r arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    C.Advances t h (switchFrame id slot a mark input res) h := by
  have before : ∀ time d, some (time, d) ∈ input.privateState.waiting → C.onWire h d := old.input step
  rcases at_switch rfl call with call | call | call
  · obtain ⟨priv, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, eq⟩ := pick
      subst res
      refine ⟨same, ?_, fun _ mem => by cases mem⟩
      intro time d mem
      simp only [switchFrame, idleFrame, Private.spend_waiting] at mem
      exact before time d mem
    · rename_i i _
      obtain ⟨service, due, arr, next, leaves, first, _, eq⟩ := pick
      obtain ⟨stamp, packet, there, _⟩ := leaves.packet
      have seen := before stamp packet (List.mem_of_getElem? there)
      refine ⟨same, ?_, fun e child remote d carried => ?_⟩
      · subst res
        intro time d mem
        simp only [switchFrame, serveFrame, Private.launch_waiting] at mem
        exact before time d (List.mem_of_mem_eraseIdx mem)
      have sent : e ∈ res.children := child
      rw [eq] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases List.mem_append.mp inside with ahead | pair
      · have lane := (first _ (Option.mem_toList.mp ahead)).lane
        exact keeps.control fun data => lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))
      have payload : x.wire.payload = service.payload.val := by
        simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl <;> rfl
      have busy : res.nextState.committedService[priv.before (r.port.slot a)]? = some x.wire.payload := by
        rw [eq, payload]
        exact priv.engage_at _ _
      have onLink : res.nextState.privateState.serving[priv.before (r.port.slot a)]? = some (some (stamp, packet)) := by
        rw [eq]
        have sends : (r.port.select priv.layout a).sends .switch priv.waiting[i]?.toList a = [some (stamp, packet)] := by
          cases l : priv.layout <;> rw [there] <;> rfl
        simp only [serveFrame, sends]
        exact priv.launch_at _ _ _ _ _ _ _ step.service_count
      obtain ⟨y, written⟩ := step.served_at child remote carried busy onLink
      exact keeps.sent (written ▸ seen)
  · obtain ⟨priv, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
    refine ⟨same, before, fun e mem remote => ?_⟩
    change e ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  · obtain ⟨priv, q, busy, marks, l, call⟩ := call
    have seen : Shows (C.onWire h) (r.values.content a.payload.val a.target.val) :=
      fun time _ got => old.arrives step.live call.remote ⟨time, got⟩
    have added := seen.landsAt keeps.toAtQueue call.does
    refine ⟨same, ?_, fun e child remote d carried => ?_⟩
    · have read := call.read
      subst input
      change ∀ time d, some (time, d) ∈ res.nextState.privateState.waiting → C.onWire h d
      rw [call.result]
      intro time d mem
      change some (time, d) ∈ l.waiting priv.waiting at mem
      unfold Landing.waiting at mem
      split at mem
      · rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
        · exact added _ _ eq.symm
        · exact before _ _ was
      exact before _ _ mem
    · have sent : e ∈ res.children := child
      rw [call.result] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases call.sends x inside with woken | first
      · change kind x.event.kind = _ at remote
        rw [woken.kind] at remote; cases remote
      · exact keeps.control fun data => first.lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))

end DispatchProof.OnSpec.History
