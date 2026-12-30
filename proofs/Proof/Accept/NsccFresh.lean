import Proof.Accept.NsccValidation

/-! # Deriving the empty history from the validator

The image supplies a count of packets emitted. The sender check identifies
this count with the high ordinal in its recovery record. No history is
required when it is zero. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective
open Start (Image)
open HostArm (recordFor recordFor_of controlFor receivedFor)
open OnSpec.Nscc (CanStart Sender Peer Watched)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

namespace NsccSource

variable {e : NsccSource im} {s : RoceSelectiveSenderState} {n : nscc.NsccSender}
  {p : RoceSelectiveReceiverState} {bytes rate : U64} {i : RoceProof.Inventory RoceSelectiveReceiverState}

/-- While the stage sleeps, a call on another flow may change the
    surrounding table. A release needs only these same two lookups. -/
theorem begins (pair : OnSpec.Nscc.Paired e.generator e.roce)
    (check : OnSpec.Nscc.Checked e.generator e.roce s n p bytes rate i)
    (stop : i.stop = im.stop_time_ns) (off : i.gated = true) :
    CanStart (e.pair s n) im.stop_time_ns.val e.generator e.roce s n := by
  have asleep := check.dormant pair off
  refine ⟨asleep.fresh, ?_⟩
  intro sel sel' host now child g' recovery controller run
  cases sel with
  | none => cases controller
  | some h =>
  obtain ⟨o, found⟩ := HostArm.record_search_ends (some h) e.generator.flow
  obtain rfl := (recordFor_of found).symm.trans recovery
  obtain ⟨back, write⟩ := HostArm.mut_found found
  rw [Option.map_some, controller] at write
  have limits := check.limits pair
  rw [stop] at limits
  obtain ⟨r', n', h', kind, rfl, control, config, _, _, known, _⟩ := asleep.known limits write run now.val
  obtain ⟨_, _, _, same, eq, _⟩ := asleep.starts write run
  cases kind.symm.trans same
  refine ⟨r', n', kind, control, ?_, congrArg configOf config, known⟩
  rw [eq]; rfl

/-- An awake pair starts at time zero with the controller's initial
    specification state. The stage of a sleeping pair supplies its clock later. -/
theorem Found.sender (found : e.Found s n) (pair : OnSpec.Nscc.Paired e.generator e.roce)
    (check : OnSpec.Nscc.Checked e.generator e.roce s n p bytes rate i)
    (stop : i.stop = im.stop_time_ns) (gate : i.gated = gated (stageAt e.host.stages.val e.index))
    (silent : s.high_ord.val = 0) :
    ∀ m, Sender (e.pair s n) im.stop_time_ns.val m (e.first s n) e.host.roce_selective e.host.generators.val e.host.stages.val := by
  intro m
  refine ⟨_, _, s, n, e.atIndex, rfl, e.kind, found.record, found.control, rfl, rfl, ?_⟩
  unfold first
  rw [← gate]
  cases off : i.gated with
  | true => exact .sleeping (gated_iff.mp (gate.symm.trans off)) (begins pair check stop off)
  | false =>
    have known := check.known pair silent off 0
    rw [stop] at known
    exact .active (fun dormant => Bool.false_ne_true (off.symm.trans (gate.trans (gated_iff.mpr dormant))))
      known (.inl fun _ _ => Nat.zero_le _)

end NsccSource

/-- A pair with NSCC has two checked rows and fits the timestamp field.
    If it has sent no packets, its sender, receiver and packets start with
    the empty history. The counts and the time limit refer to the same run. -/
theorem Accepted.nscc_rows (a : Accepted HPCC SPRAY SWIFT TRIM im last) (e : NsccSource im) :
    ∃ s n, e.Found s n ∧ im.stop_time_ns.val ≤ NsccProof.maxTimeNs ∧
      (e.generator.packets_emitted.val = 0 → e.Fresh s n) := by
  have ms := List.mem_of_getElem? e.slot
  have mg := List.mem_of_getElem? e.atIndex
  obtain ⟨mode, config, state⟩ := a.bound.pairs e.host ms e.generator mg e.roce e.kind
  have pair : OnSpec.Nscc.Paired e.generator e.roce :=
    ⟨e.kind, e.mode, mode, RoceProof.controller_ready mode config (checked_controller state)⟩
  have calls := a.controllers e.host ms (e.generator, e.index) (List.mem_zipIdx_iff_getElem?.mpr e.atIndex)
  simp only [e.kind, e.mode] at calls
  obtain ⟨s, n, look, ctrl, target, mt, p, bytes, peer, read, ⟨i, rate, gate, stop, same, run⟩, packets⟩ := calls
  obtain ⟨p', check⟩ := OnSpec.Nscc.validated (reads i.ticks) (reads i.timers) i () () (fun _ => rfl) (fun _ => rfl) run
  cases same.symm.trans check.peer
  have found : e.Found s n := ⟨recordFor_of look, ctrl⟩
  refine ⟨s, n, found, stop ▸ check.controller.early, fun silent => ?_⟩
  have empty := check.state.packets.symm.trans silent
  refine ⟨found.sender pair check stop gate empty, ?_, ?_⟩
  · intro other mo table has j r chosen
    obtain ⟨rfl, rfl⟩ := NsccSource.peer_once a mt mo peer has chosen
    exact ⟨bytes, read, check.hears empty⟩
  · intro q mq own watched
    obtain ⟨_, _, _, ran⟩ := packets q mq own watched
    exact OnSpec.Nscc.no_copy e.kind e.mode check.state.paced.mtu empty watched ran

end DispatchProof.Accept
