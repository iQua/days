import Proof.Dispatch.OnSpec.NsccBook

/-! # NSCC records between calls

The sender has a fixed position in its source host. A step of another
pair may update that pair's controller in the very same map. A receiver
may also update its own counter. Neither write affects this sender. -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {stop : Nat} {m u : MachineState Rows} {h : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : RoceSelectiveSenderState} {n : nscc.NsccSender}
    {gens gens' : List image.FlowGeneratorState} {stages stages' : Records} {new : Renewal}
    {H H' : Nscc.Sent} {budget at_ : Nat} {q : NsccSpec.Sender}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows}

/-- The active pair selected by the card, a timer or feedback. -/
structure Current (p : Pair) (stop : Nat) (m : MachineState Rows) (sel : Option HostSelectiveRoceState)
    (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender)
    (H : Nscc.Sent) (budget at_ : Nat) (q : NsccSpec.Sender) : Prop where
  flow : g.flow = p.flow
  kind : g.kind = .Roce r
  record : recordFor sel g.flow = some s
  control : controlFor sel g.flow = some n
  recovery : conf r s = p.conf
  config : configOf n.config = p.control
  known : Known g r s n stop H budget at_ q
  clock : Occupied m p.source.id at_

theorem Sender.current (old : Sender p stop m h sel gens stages) (at' : gens[p.place]? = some g)
    (awake : ¬OnSpec.Dormant stages p.place) :
    ∃ H budget at_ q r s n, h = .active H budget at_ q ∧ Current p stop m sel g r s n H budget at_ q := by
  obtain ⟨_, r, s, n, there, flow, kind, recd, ctrl, c, k, phase⟩ := old
  cases there.symm.trans at'
  cases phase with
  | sleeping off => exact absurd off awake
  | active _ known clock => exact ⟨_, _, _, _, r, s, n, rfl, flow, kind, recd, ctrl, c, k, known, clock⟩

theorem Current.after {g₀ : image.FlowGeneratorState} {r' s' n' budget' at_' q'}
    (old : Current p stop m sel g r s n H budget at_ q) (at' : gens[p.place]? = some g)
    (awake : ¬OnSpec.Dormant stages p.place)
    (left : Left g.flow sel new) (write : WrotePair sel new.selective g.flow s' (some n'))
    (config : n'.config = n.config) (moved : SelectiveProof.Moved g₀ r s new.generator r' s')
    (known : Known new.generator r' s' n' stop H' budget' at_' q') (time : Occupied u p.source.id at_') :
    Sender p stop u (.active H' budget' at_' q') new.selective (gens.set p.place new.generator) stages := by
  refine ⟨new.generator, r', s', n', List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1,
    left.own.trans old.flow, known.holds.kind, ?_, ?_, (moved.same_config _).trans old.recovery, ?_, .active awake known time⟩
  · rw [left.own]; exact write.record
  · rw [left.own]; exact write.control
  · rw [config, old.config]

theorem Sender.beside {i : Nat} (old : Sender p stop m h sel gens stages) (at' : gens[i]? = some g)
    (other : g.flow ≠ p.flow) (left : Left g.flow sel new) :
    Sender p stop m h new.selective (gens.set i new.generator) stages := by
  obtain ⟨our, r, s, n, there, flow, kind, recd, ctrl, c, k, phase⟩ := old
  have ne : i ≠ p.place := by rintro rfl; cases at'.symm.trans there; exact other flow
  have ne' : our.flow ≠ g.flow := fun same => other (same.symm.trans flow)
  exact ⟨our, r, s, n, by rw [List.getElem?_set_ne ne, there], flow, kind,
    (left.others _ ne').trans recd, (left.controls _ ne').trans ctrl, c, k, phase⟩

theorem Sender.retain (old : Sender p stop m h sel gens stages)
    (before : ∀ g r, gens[p.place]? = some g → g.kind = .Roce r → gens'[p.place]? = some g)
    (same : recordFor sel' p.flow = recordFor sel p.flow) (same' : controlFor sel' p.flow = controlFor sel p.flow)
    (gates : OnSpec.Dormant stages' p.place ↔ OnSpec.Dormant stages p.place) :
    Sender p stop m h sel' gens' stages' := by
  obtain ⟨g, r, s, n, at', flow, kind, recd, ctrl, c, k, phase⟩ := old
  exact ⟨g, r, s, n, before g r at' kind, flow, kind, (flow.symm ▸ same : recordFor sel' g.flow = _).trans recd,
    (flow.symm ▸ same' : controlFor sel' g.flow = _).trans ctrl, c, k, (propext gates).symm ▸ phase⟩

theorem Sender.sourced (old : Sender p stop m h sel gens stages) (path : Path Sourced gens gens')
    (pair : ∃ g', gens'[p.place]? = some g' ∧ QueuePair g') : Sender p stop m h sel gens' stages := by
  obtain ⟨g', there, is⟩ := pair
  refine old.retain (fun g _ at' _ => ?_) rfl rfl Iff.rfl
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨was, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  have steps := (List.forall₂_iff_get.mp path).2 p.place was inside
  simp only [List.get_eq_getElem] at steps
  rcases Relation.ReflTransGen.cases_tail steps with eq | ⟨_, _, last⟩
  · rw [← eq]; exact List.getElem?_eq_getElem inside
  · exact absurd is last.other

theorem Peer.kept (old : Peer p H sel) (same : sel'.map (·.receivers) = sel.map (·.receivers))
    (counts : receivedFor sel' p.flow = receivedFor sel p.flow) : Peer p H sel' := by
  intro table is i row selected
  rw [is] at same
  obtain ⟨was, has, eq⟩ := Option.map_eq_some_iff.mp same.symm
  obtain ⟨count, present, heard⟩ := old was has i row (by unfold Selects; rw [eq]; exact selected)
  exact ⟨count, counts.trans present, heard⟩

theorem Peer.beside (old : Peer p H sel) {flow} (left : Left flow sel new) : Peer p H new.selective :=
  old.kept left.receivers (left.received _)

theorem Sender.received {table table' : HostSelectiveRoceState} {flow rows counted}
    (old : Sender p stop m h (some table) gens stages)
    (put : SelectiveProof.ReceiverPut table flow rows counted table') : Sender p stop m h (some table') gens stages :=
  old.retain (fun _ _ at' _ => at') (recordFor_rows (by unfold HostSelectiveRoceState.senders; rw [put.rows])) (put.control _) Iff.rfl

end DispatchProof.OnSpec.Nscc
