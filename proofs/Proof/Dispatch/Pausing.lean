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

/-- The report traces the frame and ends its packet. -/
theorem ended_in {x y : Rust} {receipt : scalar.pfc.reception.Receipt}
    (run : scalar.pfc.reception.Receipt.finish scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink
      receipt x = ok (.Ok (), y)) :
    receipt.result = .Ok () ∧ ∃ trace, scalar.TransitionState.mark_terminal_mode false
      { x with mechanism_transitions := trace } receipt.terminal = ok (.Ok (), y) := by
  unfold scalar.pfc.reception.Receipt.finish at run
  obtain ⟨mode, _, rest⟩ := bound run
  clear run
  obtain ⟨x1, traced, run⟩ := bound rest
  clear rest
  obtain ⟨trace, rfl⟩ : ∃ trace, x1 = { x with mechanism_transitions := trace } := by
    cases mode with
    | Summary => cases same traced; exact ⟨x.mechanism_transitions, rfl⟩
    | Full =>
      change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push _ _ = _ at traced
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push at traced
      obtain ⟨_, _, traced⟩ := bound traced
      cases same traced
      exact ⟨_, rfl⟩
  obtain ⟨⟨r, x3⟩, mark, rest⟩ := bound run
  clear run
  cases r with
  | Err e => simp [uncurry] at rest
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at rest
  have eq := same rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨good, rfl⟩ := eq
  have mark' : scalar.TransitionState.mark_terminal_mode false { x with mechanism_transitions := trace } receipt.terminal
      = ok (.Ok (), x3) := by
    change scalar.TransitionState.mark_terminal _ _ = _ at mark
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  exact ⟨good, trace, mark'⟩

/-- **The report of the frame**: the trace, if there is one, and then the end of its packet. -/
theorem finished {x y : Rust} {receipt : scalar.pfc.reception.Receipt}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.pfc.reception.Receipt.finish scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink
      receipt x = ok (.Ok (), y)) :
    receipt.result = .Ok () ∧ ∃ trace ps, y = { x with packets := ps, mechanism_transitions := trace } ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) receipt.terminal.val false = .ok (packets y) := by
  obtain ⟨good, trace, ran⟩ := ended_in run
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired (x := { x with mechanism_transitions := trace }) store ran
  exact ⟨good, trace, ps, rfl, store1, ends⟩

end DispatchProof.HostArm
