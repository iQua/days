import Proof.Dispatch.LandingAt
import Proof.Dispatch.AdaptiveIngress
import Proof.Dispatch.Uncontrolled

/-! # Admission after a routing decision

The switch may have just revised the path. Its queue and ledger still
have the values at entry. Check admission at the index it now reads. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (kindOf Listed pathsOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {TRIM : Bool}
  {course : Course} {fits : SwitchArm.Facts → Prop}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

theorem adaptive_ports (off : SwitchReady.Uncontrolled x) (still : HostArm.Still x.image x)
    (tuned : Tuned image x.image TRIM)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : AtQueue x.image fix x a node.state_slot.val R e) :
    ∀ i p, R.ports[i]? = some p →
      onCredit (atPort R i) = false ∧ Admitting image TRIM a.target.val (atPort R i) := by
  have old : (x.switch_states.val.mapIdx (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image))[node.state_slot.val]? =
      some R := F.old
  rw [List.getElem?_mapIdx] at old
  obtain ⟨s, read, rfl⟩ := Option.map_eq_some_iff.mp old
  intro i p at'
  change (s.queues.val.map (portRow fix.sent node.state_slot.val))[i]? = some p at at'
  rw [List.getElem?_map] at at'
  obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp at'
  have qs : (localPort fix.sent x node.state_slot.val i s).queues = [erase q] := (atPort_read found).1
  have credit := off _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? found)
  refine ⟨?_, admitting tuned still member rfl read found qs⟩
  change onCredit (localPort fix.sent x node.state_slot.val i s) = false
  simp [onCredit, qs, erase, creditOf_unrecorded, credit]

/-- A non-control packet follows the queue branch. Incoming PFC frames
    use the separate branch in `Uncontrolled.arrival`. -/
theorem unmonitored_queue (off : SwitchReady.Uncontrolled x) (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (present : packets x a.payload.val = some e)
    (routed : e.descriptor.kind.is_control_frame = ok false)
    (run : scalar.switch.TransitionState.switch_remote_arrival false true TRIM x node a before = ok (.Ok (), y, out)) :
    (∀ h, e.descriptor.kind ≠ .Pfc h) ∧ (∀ h, e.descriptor.kind ≠ .CreditReturn h) ∧
      scalar.switch.TransitionState.queued_arrival false true TRIM x node a e.descriptor before = ok (.Ok (), y, out) := by
  rcases off.arrival whole store present run with ⟨_, kind, _⟩ | queue
  · simp [kind, RustTime.image.PacketKind.is_control_frame] at routed
  · exact queue

theorem adaptive_took (off : SwitchReady.Uncontrolled x) (still : HostArm.Still x.image x)
    (tuned : Tuned image x.image TRIM) (rooted : Rooted image x.image)
    (controls : Controls image x.image course fits) (classes : Classed x.image)
    (ways : (factsOf e.descriptor).travels → Ingress true x fix a e.descriptor)
    (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : AtQueue x.image fix x a node.state_slot.val R e)
    (ports : PerPort (Ported false TRIM image x.image) a.key.time_ns.val ((hostStorage fix.sent).table x) R)
    (slot : ∀ s j, scalar.TransitionState.switch_port x node a.payload = ok (.Ok (s, j)) → fix.slot a = j.val)
    (notice : kindOf e.descriptor.kind ≠ .stageNotify) (token : kindOf e.descriptor.kind ≠ .rocePacingTimer)
    (run : scalar.switch.TransitionState.switch_remote_arrival false true TRIM x node a before = ok (.Ok (), y, out)) :
    ∃ N l seq, TouchedPorts image course fits fix.sent (Ported false TRIM image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      landingsAt (pathsOf fix.chosen) fix.content fix.carried fix.slot .switch
        (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq = some l := by
  have knows : ∀ k, Ported false TRIM image x.image k → ∀ v, k.queues = [v] → Telemetric false v.pfc :=
    fun _ h v eq => (h.2.1 v eq).2.1
  rcases off.arrival real.whole real.store F.stored run with ⟨header, kind, frame⟩ | ⟨pfc, credit, step⟩
  · obtain ⟨i, p, N, l, seq, addressed, found, T, does⟩ :=
      paused_took_at (image := image) (course := course) (fits := fits) (HPCC := false)
        ported_paused real F ports (fun h => by cases h) knows kind frame
    exact ⟨N, _, seq, T.all found ports (fun _ _ _ h => h), pause_read F kind addressed found does⟩
  have props := adaptive_ports off still tuned member F
  have suited := fun i p hit => (props i p hit).2
  have goes : (factsOf e.descriptor).travels := queueing_travels pfc credit notice token
  cases mode : SwitchReady.paused (atPort R (fix.slot a)) with
  | true =>
    obtain ⟨_, j, p, N, l, seq, selected, found, T, does⟩ :=
      metered_touched_at controls classes real empty owner member F ports (fun h => by cases h) knows
        (fun s j selected p found => ported_metered (ports _ _ found).configured (by rw [← slot s j selected]; exact mode))
        (fun _ _ found => rooted.homed_at still member F.old found) suited goes (ways goes) step
    have at' := slot _ _ selected
    rw [at'] at mode
    have full : TouchedAt image course fits fix.sent (Ported false TRIM image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N j.val p e l seq before out :=
      { T with good := metered_ported T.good T.lines.controls }
    refine ⟨N, _, seq, full.all found ports (fun _ _ _ h => h), landing_read F at' found (props _ _ found).1 pfc credit ?_⟩
    rwa [queueingAt, ite_eq_left mode]
  | false =>
    obtain ⟨_, j, p, N, l, seq, selected, found, T, does⟩ :=
      bare_touched (course := course) (fits := fits) real empty owner F ports (fun h => by cases h) knows
        (fun s j selected p found => ported_bare (ports _ _ found).configured (props _ _ found).1
          (by rw [← slot s j selected]; exact mode)) suited goes step
    have at' := slot _ _ selected
    rw [at'] at mode
    have full : TouchedAt image course fits fix.sent (Ported false TRIM image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N j.val p e l seq before out :=
      { T with good := bare_ported T.good }
    refine ⟨N, _, seq, full.all found ports (fun _ _ _ h => h), landing_read F at' found (props _ _ found).1 pfc credit ?_⟩
    rw [queueingAt, mode, ite_eq_right Bool.false_ne_true]
    exact does

end DispatchProof.SwitchArrive
