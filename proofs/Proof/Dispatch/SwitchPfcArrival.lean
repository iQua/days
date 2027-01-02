import Proof.Dispatch.SwitchPfcKept
import Proof.Dispatch.SwitchPfcDropped

/-! # The shipped arrival at a PFC port does what `meteredArrival` says -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf linkOf flowOf)
open scoped HostArm
open ControlFrame (frameOf)

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
  {good : Kept → Prop} {HPCC SPRAY TRIM : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- Agreement on the incoming link is enough to identify the monitor.
    Later switches are free to change the rest of the path. -/
def Ingress (sprayed : Bool) (x : Rust) (fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath))
    (a : Raw) (d : RustTime.image.PacketDescriptor) : Prop :=
  ∀ v, HostArm.decodes sprayed x d = ok v → ∀ link l, linkOf x.image link = some l → l.source = a.target →
    ∀ f, flowOf x.image d.flow = some f →
      enteredOver x.image v a.target (some link) f d.kind =
        enteredOver x.image (HostArm.pathsOf fix.chosen d.id) a.target (some link) f d.kind

theorem metered_touched_at (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (input : AtQueue x.image fix x a node.state_slot.val R e)
    (all : PerPort good a.key.time_ns.val ((hostStorage fix.sent).table x) R)
    (solo : HPCC = true → R.ports.length = 1)
    (knows : ∀ k, good k → ∀ v, k.queues = [v] → Telemetric HPCC v.pfc)
    (meter : ∀ slot j, scalar.TransitionState.switch_port x node a.payload = ok (.Ok (slot, j)) →
      ∀ p, R.ports[j.val]? = some p → Metered HPCC image x.image (atPort R j.val))
    (homes : ∀ i p, R.ports[i]? = some p → Homed x.image a.target (atPort R i))
    (tuned : ∀ i p, R.ports[i]? = some p → Admitting image TRIM a.target.val (atPort R i))
    (goes : (factsOf e.descriptor).travels) (ways : Ingress SPRAY x fix a e.descriptor)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ slot index p N l seq, scalar.TransitionState.switch_port x node a.payload = ok (.Ok (slot, index)) ∧
      R.ports[index.val]? = some p ∧
      TouchedAt image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N index.val p e l seq before out ∧
      (meteredArrivalAt index.val R.rest.queues (HostArm.pathsOf fix.chosen) (atPort R index.val)
        p.wake p.busy.isNone (seenIn x p.queue) (some (e.sourceTime, e.descriptor)) a seq).map
          (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  obtain ⟨slot, index, s, q, slotted, selected, read, portRead, credit, look, _, steps⟩ :=
    arrival_steps_at real.whole run
  rw [← slotted] at input
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans input.old)
  have F := focused input all read portRead (fun hp => by simpa only [row, List.length_map] using solo hp) knows
  have port := meter _ _ selected _ (port_read portRead)
  have home := homes _ _ (port_read portRead)
  have suited := tuned _ _ (port_read portRead)
  have queues : (localPort fix.sent x slot.val index.val s).queues = [erase q] := (atPort_read portRead).1
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (F.lines.controls _ queues)
  obtain ⟨adm, ⟨p, which⟩, known, _⟩ := port.1 _ queues
  have adm : QueueRole.Admitted q.drop_mark := adm
  replace which : pfcOf q.pfc = some p := (pfcOf_unrecorded _).symm.trans which
  replace known : Telemetric HPCC q.pfc := telemetric_unrecorded.mp known
  have plain : trimOf q.pfc = none := by
    cases k : trimOf q.pfc with
    | none => rfl
    | some port =>
      rcases c : q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rw [c] at k mix which <;> cases k
      · cases which
      · exact absurd ((mix nofun).1.symm.trans which) nofun
  rw [credit_read known, watched_free which] at look
  obtain ⟨o, w, full, w1, z2, z3, decide', crossed, traced, record, goesOn, ends'⟩ := steps (same look).symm
  obtain ⟨link, desc, egress, found, source⟩ := home _ queues
    (by
      have ctl : pfcOf (erase q).pfc = some p := (pfcOf_unrecorded _).trans which
      cases h : (erase q).pfc <;> simp [h, pfcOf] at ctl ⊢)
  have incoming : ∀ v, HostArm.decodes SPRAY x e.descriptor = ok v → ∀ f, flowOf x.image e.descriptor.flow = some f →
      enteredOver x.image v node.id q.egress_link f e.descriptor.kind =
        enteredOver x.image (HostArm.pathsOf fix.chosen e.descriptor.id) node.id q.egress_link f e.descriptor.kind := by
    change q.egress_link = some link at egress
    rw [owner, egress]
    exact fun v d => ways v d link desc found source
  obtain ⟨s', mid, q', p', f, lane, place, rate, b, b', count, v, v', T⟩ :=
    weighed_at read portRead which known adm plain incoming decide'
  refine ⟨slot, index, portRow fix.sent slot.val q, ?_⟩
  cases hold : o.kept with
  | true =>
    obtain ⟨N, l, seq, effect, does⟩ :=
      metered_kept_at controls classes real empty owner member slotted read portRead F port home suited goes
        which T crossed traced record hold (goesOn hold)
    exact ⟨N, l, seq, selected, port_read portRead, effect, does⟩
  | false =>
    obtain ⟨z4, drop, run⟩ := ends' hold
    obtain ⟨N, l, seq, effect, does⟩ :=
      metered_dropped_at (course := course) (fits := fits) real empty owner slotted read portRead F port suited goes
        which T crossed traced record hold drop run
    exact ⟨N, l, seq, selected, port_read portRead, effect, does⟩

theorem metered_one {qs : List RustTime.image.SwitchQueueState} (one : qs.length ≤ 1)
    (via k wake idle waiting content a seq) :
    meteredArrivalAt 0 qs via k wake idle waiting content a seq =
      meteredArrival via k wake idle waiting content a seq := by
  unfold meteredArrival meteredArrivalAt
  simp only [meteredPlan_one one, meteredPlan_one (qs := []) (by decide)]

/-- **An arrival at a PFC port does what `meteredArrival` says**, with the pause frame that it
    sends: at FIFO, strict priority, WFQ, DRR and WRR, with tail drop and with the ECN ramp. -/
theorem metered_touched (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Metered HPCC image x.image R.rest)
    (home : Homed x.image a.target R.rest) (suited : Suited image TRIM a.target.val R.rest)
    (goes : (factsOf e.descriptor).travels)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (meteredArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  have one := switch_layout real ordinary F.old
  obtain ⟨p, ps⟩ := R.singleton one
  obtain ⟨queue, busy, sent, wake, service, _⟩ := R.single ps
  have all : PerPort (Metered HPCC image x.image) a.key.time_ns.val ((hostStorage fix.sent).table x) R :=
    F.per_port one port
  obtain ⟨_, j, w, N, l, seq, _, found, T, does⟩ :=
    metered_touched_at controls classes real empty owner member F.toAtQueue all
      (fun _ => R.layout_length.mp one) (fun _ h v eq => (h.1 v eq).2.2.1)
      (fun _ _ _ _ found => (all _ _ found).configured)
      (by intro i _ _; rw [atPort_one one]; exact home)
      (by intro i _ _; rw [atPort_one one]; exact suited.admitting)
      goes (by intro v h; rw [F.ways goes _ h]; intros; rfl) run
  have localResult := T.one one found
  have size := (List.getElem?_eq_some_iff.mp found).1
  rw [ps] at size found
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ size)
  obtain rfl : w = p := List.mem_singleton.mp (List.mem_of_getElem? found)
  have length : R.rest.queues.length = 1 := by
    have count := R.layout_length.mp one
    obtain ⟨s, rfl⟩ := row_of F.old
    simpa only [row, List.length_map] using count
  rw [zero, atPort_one one, metered_one length.le] at does
  exact ⟨N, l, seq, localResult, by rw [queue, busy, wake]; exact does⟩

end DispatchProof.SwitchArrive
