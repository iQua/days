import Proof.Dispatch.Wired

/-! # No route comes back to an LP

The validator refuses a route that visits an LP twice. So the next LP of a packet is never the LP that sends it. A worker needs this for the
telemetry records of HPCC: it sends a record only together with a message, and an event for the same LP is no message. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof
open DispatchProof.HostArm (linkOf pathVia forward)
open DispatchProof.Wiring (path_trip link_known flow_known trip steps_on Tabled)
open DispatchProof.Route (lps sourceOf)

variable {im : image.SimulationImage}

/-- Each link is at the place of its ID, and no route visits an LP twice. -/
structure Straight (im : image.SimulationImage) : Prop where
  links : ∀ j (h : j < im.links.deref.val.length), (im.links.deref.val[j]'h).id.val = j
  routes : ∀ f ∈ im.flows.deref.val, (lps im.links.deref f.route.val f.target).Nodup ∧ (lps im.links.deref f.reverse_route.val f.source).Nodup

theorem Straight.source (T : Straight im) {id : event.LinkId} {l : image.LinkDescriptor} (found : linkOf im id = some l) : sourceOf im.links.deref id = l.source := by
  obtain ⟨mem, rfl⟩ := link_known found
  obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
  simp only [sourceOf, T.links j h, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

/-- **The next LP of a packet is another LP.** -/
theorem Straight.away (T : Straight im) {egress : event.LinkId} {l : image.LinkDescriptor} {t : event.NodeId} {packet : image.PacketDescriptor} (path : pathVia im none egress packet = some (l, t)) : t ≠ l.source := by
  obtain ⟨here, f, found, inside, next⟩ := path_trip path
  obtain ⟨-, rfl⟩ := link_known here
  obtain ⟨front, back, eq⟩ := steps_on (T.source here) inside (terminal := (trip none f (forward packet.kind)).2) (t := t) (by
    split at next
    · rename_i id atNext
      rw [atNext]
      obtain ⟨m, look, rfl⟩ := Option.map_eq_some_iff.mp next
      exact T.source look
    · rename_i atEnd
      rw [atEnd]
      exact Option.some.inj next)
  have nodup : ((lps im.links.deref (trip none f (forward packet.kind)).1 (trip none f (forward packet.kind)).2).map (·.val)).Nodup := by
    refine List.Nodup.map_on (fun _ _ _ _ eq => UScalar.eq_of_val_eq eq) ?_
    have both := T.routes f (flow_known found).1
    cases forward packet.kind
    · exact both.2
    · exact both.1
  rw [eq] at nodup
  intro is
  rw [is] at nodup
  simp [List.nodup_append] at nodup

/-- **Each accepted image is like this.** -/
theorem Straight.of {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S} {t : Tables d image} (tabled : Tabled d image im t) : Straight im := by
  have dense := link_ids_dense t.ids
  rw [tabled.links] at dense
  refine ⟨dense, fun f mem => ?_⟩
  have one : ∀ route start terminal, (route, start, terminal) ∈ [(f.route, f.source, f.target), (f.reverse_route, f.target, f.source)] →
      (lps im.links.deref route.val terminal).Nodup := by
    intro route start terminal is
    by_cases empty : route.val = []
    · simp [lps, empty]
    · have view : route.deref.val = route.val := by simp only [alloc.vec.Vec.deref, Slice.from_val]
      rw [← view] at empty ⊢
      exact (Route.distinct empty ((tabled.routes f mem route start terminal is).resolve_left (by rw [← view]; exact empty))).2
  exact ⟨one _ _ _ (.head _), one _ _ _ (.tail _ (.head _))⟩

end RoundProof
