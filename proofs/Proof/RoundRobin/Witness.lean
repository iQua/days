import Proof.RoundRobin.WitnessInputs

/-! The CI oracle is a typed projection of two admitted Scalar cuts.
A comparison includes the PFC rows and children, both scheduler states
and every column of the DRR or WRR record. -/

namespace RoundProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open PfcControl Switch.Witness
open HostRole.Witness (FlowRow flowRow eventRow)
open Reception.Witness.Fifo (flow0 flow1)

structure StateRow where
  drr : Bool
  shares : List Nat
  cursor : Nat
  counters : List Nat
  deriving DecidableEq

structure Row where
  drr : Bool
  parent : Nat
  node : Nat
  queue : Nat
  classes : Nat
  shares : List Nat
  before : List Nat
  cursor : Nat
  eligible : List (List Nat)
  payload : Nat
  after : List Nat
  next : Nat
  skips : Option Nat
  deriving DecidableEq

structure Sample where
  cut : Cut
  initial : StateRow
  finalState : StateRow
  row : Row
  deriving DecidableEq

structure Capture where
  flows : List FlowRow
  bypass : Sample
  resume : Sample
  deriving DecidableEq

def state (s : RoundSpec.State) : StateRow :=
  ⟨decide (s.kind = .drr), s.shares, s.cursor, s.counters⟩

def Case.sample (c : Case) (cut : Cut) : Sample :=
  let s := c.physical
  let offered := RoundSpec.offered (mask s.holders) (trafficOf s.waiting)
  let initial := state c.initial
  let post := state c.result.after
  ⟨cut, initial, post, initial.drr, 2, s.e.target.val, 0, initial.shares.length,
    initial.shares, initial.counters, initial.cursor,
    offered.map (fun p => [p.id, p.flow, p.sizeBytes]), c.result.selected.id,
    post.counters, post.cursor, if initial.drr then some c.result.skipped else none⟩

def captured : Capture :=
  ⟨[flowRow flow0, flowRow flow1], paused.sample bypassCut, exhausted.sample resumeCut⟩

/-- The parent index names the dispatch among the three parents at the
timestamp. The flattened events also include the completion's child. -/
def Checked (c : Case) (x : Sample) : Prop :=
  let s := c.physical
  let pre := x.cut.before
  let post := x.cut.after
  Applied c ∧ x = c.sample x.cut ∧
  x.cut.events[3]? = some (eventRow s.e) ∧
  pre.queue ++ x.cut.arrivals = s.waiting.map dataRow ∧
  pre.holders = (sets s.holders).val.map (fun a => a.values.map UScalar.val) ∧
  pre.meters = c.buffer.ingresses.val.map meterRow ∧
  RoundSpec.ready c.initial (mask s.holders) (trafficOf s.waiting) = .ok (some c.result) ∧
  post.queue = (s.waiting.eraseIdx s.chosen.position.val).map dataRow ∧
  post.busy = some c.result.selected.id ∧ post.ready = false

def Realized (x : Capture) : Prop :=
  x.flows = [flowRow flow0, flowRow flow1] ∧ Checked paused x.bypass ∧ Checked exhausted x.resume

theorem applies : Realized captured := by
  refine ⟨rfl, ⟨applied (.inl rfl), rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩,
    ⟨applied (.inr rfl), rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩⟩
  · have offered : RoundSpec.offered (mask paused.physical.holders)
        (trafficOf paused.physical.waiting) =
        [⟨91, 1, 1000⟩, ⟨109, 1, 1000⟩, ⟨127, 1, 1000⟩,
         ⟨145, 1, 1000⟩, ⟨163, 1, 1000⟩, ⟨181, 1, 1000⟩] := by
      simp [RoundSpec.offered, SwitchRole.contenders, mask, paused, bypass, trafficOf,
        Switch.traffic, bypassQueue, thirdQueue, Reception.Witness.Fifo.pause,
        held, LeanGuard.Days.Semantics.Pfc.eligible, Std.HashMap.getD_insert]
      rfl
    rw [RoundSpec.ready, offered]
    change RoundSpec.choose ⟨.drr, [500, 600], 1, [300, 0]⟩
      [⟨90, 0, 1000⟩, ⟨91, 1, 1000⟩, ⟨109, 1, 1000⟩, ⟨127, 1, 1000⟩,
       ⟨145, 1, 1000⟩, ⟨163, 1, 1000⟩, ⟨181, 1, 1000⟩] _ = _
    simp only [RoundSpec.choose, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [Drr.decompose _ _ _ _ _ _ (by simp [Drr.WellFormed])]
    rfl
  · have offered : RoundSpec.offered (mask exhausted.physical.holders)
        (trafficOf exhausted.physical.waiting) =
        [⟨72, 0, 1000⟩, ⟨73, 1, 1000⟩, ⟨90, 0, 1000⟩, ⟨91, 1, 1000⟩,
         ⟨109, 1, 1000⟩, ⟨127, 1, 1000⟩, ⟨145, 1, 1000⟩] := by
      simp [RoundSpec.offered, SwitchRole.contenders, mask, exhausted, resume, trafficOf,
        Switch.traffic, drainQueue, secondQueue, Reception.BoundedSet.empty,
        LeanGuard.Days.Semantics.Pfc.eligible, Std.HashMap.getD_insert]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [RoundSpec.ready, offered]
    change RoundSpec.choose ⟨.wrr, [2, 3], 1, [0, 3]⟩ _ _ = _
    simp only [RoundSpec.choose, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [Wrr.schedule_refines _ _ _ _ _ (by simp [Wrr.Valid])]
    rfl

end RoundProof.Witness
