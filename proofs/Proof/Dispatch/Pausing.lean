import Proof.Dispatch.HostPick
import Proof.Dispatch.SourceStore

/-! # A pause or resume frame at a port, as a host and a switch take it

The frame enters or leaves the controller set of one class (`Commands`). When the set becomes empty, a switch port may serve
the first queued packet whose class is open (`firstClear`). A host asks its card instead. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What the frame does to the controller sets**: the shipped `apply` and `commit` for the
    set of the frame's class. `change` holds the gate bits after the frame, and whether it
    released the class. -/
def Commands (a : event.Event) (header : image.PfcHeader) (sets : Paused) (change : scalar.pfc.Change)
    (sets' : Paused) : Prop :=
  ∃ old row bits held new, sets.val[header.priority.val]? = some old ∧ setOps.members old = ok row ∧
    scalar.pfc.reception.mask setOps sets = ok bits ∧ scalar.pfc.apply row bits 0#u64 a header = ok change ∧
    scalar.pfc.commit setOps old change.record = ok (held, new) ∧
    sets'.val = sets.val.set header.priority.val new

/-- The state and the frame fix it. -/
theorem Commands.once {a : event.Event} {header : image.PfcHeader} {sets one two : Paused}
    {change change' : scalar.pfc.Change} (first : Commands a header sets change one)
    (second : Commands a header sets change' two) : change = change' ∧ one = two := by
  obtain ⟨old, row, bits, held, new, at', members, mask, apply, commit, is⟩ := first
  obtain ⟨old', row', bits', held', new', at2, members', mask', apply', commit', is'⟩ := second
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  obtain rfl : row = row' := by simpa using members.symm.trans members'
  obtain rfl : bits = bits' := by simpa using mask.symm.trans mask'
  obtain rfl : change = change' := by simpa using apply.symm.trans apply'
  obtain ⟨rfl, rfl⟩ : held = held' ∧ new = new' := by simpa using commit.symm.trans commit'
  exact ⟨rfl, (Array.eq_iff ..).mpr (is.trans is'.symm)⟩

/-- The gate bits leave the packet's class open. -/
def clear (net : image.SimulationImage) (bits : Array Bool 8#usize) (packet : Seen) : Bool :=
  packet.all fun p => (flowAt net p.2.flow).all fun f =>
    (bits.val[PfcControl.Admission.packetClass f p.2.kind]?).all (!·)

/-- **The first queued packet whose class is open.** -/
def firstClear (net : image.SimulationImage) (bits : Array Bool 8#usize) (queue : List Nat) (seen : List Seen) :
    Option Nat :=
  ((queue.zip seen).find? fun q => clear net bits q.2).map (·.1)

end DispatchProof.HostArm
