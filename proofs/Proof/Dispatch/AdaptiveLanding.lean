import Proof.Dispatch.LandingAt
import Proof.Dispatch.AdaptivePrepare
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

theorem plain_ports (off : SwitchReady.Uncontrolled x) (still : HostArm.Still x.image x)
    (tuned : Tuned image x.image TRIM)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : AtQueue x.image fix x a node.state_slot.val R e)
    (ports : PerPort (Ported false TRIM image x.image) a.key.time_ns.val ((hostStorage fix.sent).table x) R) :
    PerPort (fun k => Bare k ∧ Steady false k) a.key.time_ns.val ((hostStorage fix.sent).table x) R ∧
      ∀ i p, R.ports[i]? = some p → Admitting image TRIM a.target.val (atPort R i) := by
  have old : (x.switch_states.val.mapIdx (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image))[node.state_slot.val]? =
      some R := F.old
  rw [List.getElem?_mapIdx] at old
  obtain ⟨s, read, rfl⟩ := Option.map_eq_some_iff.mp old
  constructor <;> intro i p at' <;>
    change (s.queues.val.map (portRow fix.sent node.state_slot.val))[i]? = some p at at' <;>
    rw [List.getElem?_map] at at' <;>
    obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp at' <;>
    have qs : (localPort fix.sent x node.state_slot.val i s).queues = [erase q] := (atPort_read found).1
  · obtain ⟨pause, credit⟩ := off _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? found)
    have previous := ports _ _ (port_read found)
    refine { previous with configured := ported_bare previous.configured ?_ ?_ }
    · change onCredit (localPort fix.sent x node.state_slot.val i s) = false
      simp [onCredit, qs, erase, creditOf_unrecorded, credit]
    · change SwitchReady.paused (localPort fix.sent x node.state_slot.val i s) = false
      simp [SwitchReady.paused, qs, erase, pfcOf_unrecorded, pause]
  · exact admitting tuned still member rfl read found qs

/-- On a switch without link control the only successful branch
    of the arrival handler is the one that reads the output queue. -/
theorem unmonitored_queue (off : SwitchReady.Uncontrolled x) (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (present : packets x a.payload.val = some e)
    (run : scalar.switch.TransitionState.switch_remote_arrival false true TRIM x node a before = ok (.Ok (), y, out)) :
    (∀ h, e.descriptor.kind ≠ .Pfc h) ∧ (∀ h, e.descriptor.kind ≠ .CreditReturn h) ∧
      scalar.switch.TransitionState.queued_arrival false true TRIM x node a e.descriptor before = ok (.Ok (), y, out) := by
  unfold scalar.switch.TransitionState.switch_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  obtain ⟨e', stored, rfl⟩ := HostArm.packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored.symm.trans present)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases is : e'.descriptor.kind with
  | Pfc header => rw [is] at run; exact False.elim (off.pause run)
  | CreditReturn header => rw [is] at run; exact False.elim (off.credit whole run)
  | _ =>
    rw [is] at run
    exact ⟨(fun _ no => by cases no), (fun _ no => by cases no), run⟩

theorem adaptive_took (off : SwitchReady.Uncontrolled x) (still : HostArm.Still x.image x)
    (tuned : Tuned image x.image TRIM)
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
  obtain ⟨pfc, credit, step⟩ := unmonitored_queue off real.whole real.store F.stored run
  obtain ⟨all, suited⟩ := plain_ports off still tuned member F ports
  have goes : (factsOf e.descriptor).travels := queueing_travels pfc credit notice token
  obtain ⟨_, index, p, N, l, seq, selected, found, T, does⟩ :=
    bare_touched (course := course) (fits := fits) real empty owner F all (fun h => by cases h) suited goes step
  have full := T.all found all (fun _ _ _ h => h)
  refine ⟨N, _, seq, ?_, landing_read F (slot _ _ selected) found (all _ _ found).configured.1 pfc credit does⟩
  refine { full with ports := ?_ }
  intro t waiting serving i w at'
  have after := full.ports t waiting serving i w at'
  exact { after with configured := bare_ported after.configured }

end DispatchProof.SwitchArrive
