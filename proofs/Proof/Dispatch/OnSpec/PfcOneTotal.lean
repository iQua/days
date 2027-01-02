import Proof.Dispatch.OnSpec.PfcOneGate
import Proof.Dispatch.OnSpec.DepthRun

/-! # Waiting bytes on the one-port path -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y}
    {a : Raw} {seq : U64} {v : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {m : Bool} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {id slot : Nat} {h : model.TransitionHandler}

def SingleTotal (v : RoleState Rows .switch) : Prop :=
  v.privateState.layout = none → Totals v.privateState.rest v.privateState.waiting

structure SinglePort (t : Nat) (v : RoleState Rows .switch) : Prop where
  port : OnSpec.Port t v
  credit : onCredit v.privateState.rest = false
  busy : v.committedService.length ≤ 1
  length : v.privateState.waiting.length = v.serviceQueue.length
  policy : ∀ q, v.privateState.rest.queues = [q] → QueueRole.Admitted q.drop_mark

theorem SingleTotal.step (off : r.HPCC = false) (local' : SinglePort a.key.time_ns.val v)
    (call : AtSwitch r h (⟨id, .switch, slot⟩ : NodeDescriptor) a m v seq rows req res)
    (counts : Totals v.privateState.rest v.privateState.waiting) :
    Totals res.nextState.privateState.rest res.nextState.privateState.waiting := by
  obtain ⟨port, credit, busy, length, policy⟩ := local'
  obtain ⟨q, one⟩ := port.single
  rcases call with serve | finish | ⟨priv, ids, active, marks, l, land⟩
  · obtain ⟨priv, ids, marks, _, _, _, _, _, _, rfl, _, _, _, move⟩ := (Serves.one port.layout).mp serve
    split at move
    · obtain ⟨_, rfl⟩ := move
      have layout : priv.layout = none := port.layout
      simp only [idleFrame, Private.spend, layout]
      exact counts
    · rename_i i pick
      obtain ⟨s, due, arr, next, leaves, _, _, rfl⟩ := move
      obtain ⟨time, d, there, _⟩ := leaves.packet
      have owes : (switched (HostArm.pathsOf r.values.chosen)).owes priv.rest priv.waiting i a := by
        rw [← leaves.parent]
        exact leaves.handed.2.2
      obtain ⟨after, start⟩ := starts_at (r := r) one (port.lined.controls _ one) credit off pick leaves.at' there owes
      change Totals (r.port.start .switch priv.rest priv.waiting i a) (priv.waiting.eraseIdx i)
      rcases start with ⟨_, picked, rest⟩ | ⟨low, _, p, p', lane, prior, signals, which, _, _, rest⟩
      · rw [rest]; exact counts.picked one picked there
      · have empty : high q.pfc = [] := high_pause (port.lined.controls _ one) which
        obtain ⟨n, read, size⟩ := counts.low one empty
        obtain ⟨left, debited, total⟩ := debit_data there read size
        rw [rest]
        exact counts.updated one which empty (after := after) (p' := p') rfl left debited total
  · have kept : res.nextState.privateState.waiting = v.privateState.waiting := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := finish
      rfl
    rw [kept]
    rcases switch_ends port finish with ⟨u, _, after, _, _, same, _, _, change, _⟩ | ⟨_, change⟩
    · rw [change]
      obtain ⟨orig, eq, totals⟩ := counts
      cases List.singleton_inj.mp (eq.symm.trans same)
      exact ⟨_, rfl, totals⟩
    · rw [change]; exact counts
  · obtain ⟨b, step, bring⟩ := single_gate one credit busy land.does
    have bound : ∀ i, b.place = some i → i ≤ v.privateState.waiting.length := by
      rw [length, land.read]
      intro i pos
      apply land.within
      rw [bring, Landing.bring, pos]
    have ok := gate_totals port policy counts step bound
    rw [land.read] at ok
    rw [land.result, bring]
    unfold Landing.bring
    split <;> exact ok

end DispatchProof.OnSpec
