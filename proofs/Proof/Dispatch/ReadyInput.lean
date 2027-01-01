import Proof.Dispatch.ReadyAt
import Proof.Dispatch.PortRead

/-! # Local hypotheses for a switch ready token -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (Paths)
open scoped HostArm

structure ReadyInput (bits : SentBits) (sprayed trim : Bool) (good : Kept → Prop) (via : Paths)
    (x : Rust) (a : Raw) (r : Row Kept) : Prop where
  unique : r.wire.Nodup
  ports : PerPort good a.key.time_ns.val ((hostStorage bits).table x) r
  fitted : ∀ i p, r.ports[i]? = some p → Fitted trim (atPort r i)
  chosen : Routing.adaptive x.image = false → Chosen sprayed via x r.queue

variable {bits : SentBits} {sprayed trim : Bool} {good : Kept → Prop} {via : Paths} {x : Rust}
    {a : Raw} {r : Row Kept} {p : PortRow} {i slot : Nat} {net : image.SimulationImage}
    {q : image.SwitchQueueState}

theorem names_at {j : Nat} {w : PortRow} (ports : PerPort good a.key.time_ns.val ((hostStorage bits).table x) r)
    (found : r.ports[j]? = some w) : Named x w.queue := by
  have names := (ports j w found).clock.named
  rw [List.map_append, List.map_append] at names
  exact (List.append_inj names (by simp [waitingView])).1

theorem ReadyInput.one (F : ReadyInput bits sprayed trim good via x a r) (one : r.layout = none)
    (off : Routing.adaptive x.image = false) :
    Fitted trim r.rest ∧ (r.queue.Nodup ∧ Named x r.queue ∧ Chosen sprayed via x r.queue) ∧
      Lines r.rest r.cursor (seenIn x r.queue) := by
  have hit : r.ports[0]? = some (fieldsOf r) := by rw [fields_one one]; rfl
  have fit := F.fitted _ _ hit
  have lines := (F.ports _ _ hit).lined
  rw [atPort_one one] at fit lines
  exact ⟨fit, ⟨(List.nodup_append.mp F.unique).1, names_at F.ports hit, F.chosen off⟩, lines⟩

theorem port_tuning (still : HostArm.Still net x)
    (old : ((hostStorage bits).rows x .switch)[slot]? = some r) (found : r.ports[i]? = some p)
    (queues : (atPort r i).queues = [q]) :
    ∃ ws, (HostArm.wires net.switch_states.val)[slot]? = some ws ∧
      (q.egress_link, q.pfc.isSome, tuningOf q) ∈ ws := by
  have read : (x.switch_states.val.mapIdx (row bits x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? = some r := old
  rw [List.getElem?_mapIdx] at read
  obtain ⟨s, here, rfl⟩ := Option.map_eq_some_iff.mp read
  change (s.queues.val.map (portRow bits slot))[i]? = some p at found
  rw [List.getElem?_map] at found
  obtain ⟨w, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain rfl := List.singleton_inj.mp (queues.symm.trans (atPort_read hit).1)
  rw [← still.switches, HostArm.wires, List.getElem?_map, here, Option.map_some]
  exact ⟨_, rfl, List.mem_map.mpr ⟨_, List.mem_of_getElem? hit,
    by rw [tuningOf_erase]; simp only [erase, unrecorded_isSome]⟩⟩

theorem fitted_at {image : SimulationImage (family (Role H))} (tuned : Tuned image net trim)
    (still : HostArm.Still net x) (old : ((hostStorage bits).rows x .switch)[slot]? = some r)
    (ports : PerPort good a.key.time_ns.val ((hostStorage bits).table x) r)
    (found : r.ports[i]? = some p) : Fitted trim (atPort r i) := by
  refine ⟨(ports _ _ found).lined.controls, fun off q one => ?_⟩
  obtain ⟨_, here, mem⟩ := port_tuning still old found one
  obtain ⟨plain, noTrim, _⟩ := tuned.plain off _ (List.mem_of_getElem? here) _ mem
  simpa only [tuningOf, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using And.intro plain noTrim

end DispatchProof.SwitchReady
