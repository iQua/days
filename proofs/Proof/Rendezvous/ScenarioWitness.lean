import Proof.Rendezvous.ScenarioFlows

/-! The last captured row is the rank-zero compute following `ring`.
Use both original keys returned by `entries::entry`, the exits from the
same plan as the captured tasks, and both successor folds. -/

namespace RendezvousScenario

open Aeneas Aeneas.Std Result RustEndpoints RendezvousSpec RendezvousProof
open RendezvousProof.Successor
open RustEndpoints.scenario.compile
open RustEndpoints.scenario.compile.rendezvous_join (Exit)
open CollectiveProof (keysOf Waits)
open RendezvousWitness (stamp)

def finish : Snapshot := [[108, 0, 0, 0, 0], [0, 3, 0, 100], [60, 63, 66, 69, 107], []]

/-- Only these two map lookups are needed by this row. -/
def findExit (x y : Exit) : Lookup := fun k =>
  match lookup k with
  | some i => if i = 7#u32 then some x else if i = 11#u32 then some y else none
  | none => none

def Rewritten (find : Lookup) (w : Waits) (sample : Snapshot) : Prop :=
  ∃ base t mid total a b n,
    entries.timer (.ComputeStage 0#u64 0#u32) 0#u64 (0#u64, 3#u32, 0#u32) 100#u64 w = ok base ∧
    base.compute = some t ∧
    (keysOf t.local).foldlM (fun l k => rendezvous_join.send l k (find k)) .None = ok mid ∧
    (keysOf t.inbound).foldlM (fun (v, l, r) k => rendezvous_join.receive l r v k (find k))
      (UScalar.cast .U128 t.inbound_predecessor_bytes, mid, .None) = ok (total, a, b) ∧
    rendezvous_join.narrow total = ok (.Ok n) ∧
    snapshot { base with
      compute := some { t with «local» := a, inbound := b, inbound_predecessor_bytes := n } } = sample

private theorem rewritten {x y : Exit} (xs : x.stamp = stamp) (ys : y.stamp = stamp)
    (hx : ExitIs cfg ring 7 x) (hy : ExitIs cfg ring 11 y)
    (w : Waits) (hw : FinishEntry w) : Rewritten (findExit x y) w finish := by
  let find := findExit x y
  have good : Valid find := by
    intro k z hit
    unfold find findExit at hit
    split at hit
    · split at hit
      · cases hit; exact ⟨_, _, _, hx⟩
      · split at hit
        · cases hit; exact ⟨_, _, _, hy⟩
        · contradiction
    · contradiction
  obtain ⟨_, hl, hr, bytes⟩ := hw
  have first : find (message 7) = some x := rfl
  have second : find (message 11) = some y := rfl
  have ack : (keysOf w.1).flatMap (completion find pos) =
      (ring.ackedOwn cfg 7).map (address stamp pos) := by
    simp only [hl, List.flatMap_cons, List.flatMap_nil, List.append_nil, completion, first,
      hx.completion, xs]
  have localCopy : (keysOf w.2.1).flatMap (copies find pos) =
      (ring.deliveredOwn cfg 11).map (address stamp pos) := by
    simp only [hr, List.flatMap_cons, List.flatMap_nil, List.append_nil, copies, second, hy.own, ys]
  have wire : (keysOf w.2.1).flatMap (incoming find pos) = [] := by
    simp only [hr, List.flatMap_cons, List.flatMap_nil, List.append_nil, incoming, second, hy.incoming]
    rfl
  have old : ((keysOf w.2.1).map (before find)).sum = 3000 := by
    simp only [hr, List.map_singleton, List.sum_singleton, before, second, hy.before]
    rfl
  have new : ((keysOf w.2.1).map (after find)).sum = 0 := by
    simp only [hr, List.map_singleton, List.sum_singleton, after, second, hy.after]
    rfl
  obtain ⟨mid, total, a, b, sent, received, own, inc, _, fits⟩ := replace_all good pos w.1 w.2.1 w.2.2
    (by rw [ack, localCopy]; change 4 + 1 < Usize.max; scalar_tac)
    (by rw [wire]; change 0 < Usize.max; scalar_tac) (by rw [old, bytes])
  rw [bytes, old, new] at fits
  rw [ack, localCopy] at own
  rw [wire] at inc
  rcases fits with ⟨n, narrow, value, _⟩ | ⟨_, bad⟩
  · refine ⟨_, _, mid, total, a, b, n, rfl, rfl, sent, received, narrow, ?_⟩
    simp only [snapshot, ids, own, inc, value]
    rfl
  · omega

def Finished (ms : Slice RMessage) (p : RPlan) (sample : Snapshot) : Prop :=
  ∃ w x y, FinishEntry w ∧
    rendezvous_join.Stamp.exit stamp config p ms 7#u32 3000#u64 = ok (.Ok x) ∧
    rendezvous_join.Stamp.exit stamp config p ms 11#u32 3000#u64 = ok (.Ok y) ∧
    Rewritten (findExit x y) w sample

theorem finished {ms : Slice RMessage} {p : RPlan} (desc : Describes ring ms.val)
    (planned : Planned cfg ring p) : Finished ms p finish := by
  obtain ⟨w, hw⟩ := finish_entry
  obtain ⟨a, ax, ar⟩ := exit_spec config valid ring p planned ms desc 7#u32
    (by decide) 0 3 rfl (by decide) stamp 3000#u64 rfl
  obtain ⟨b, by', br⟩ := exit_spec config valid ring p planned ms desc 11#u32
    (by decide) 2 3 rfl (by decide) stamp 3000#u64 rfl
  cases a with
  | Err e => cases e <;> contradiction
  | Ok x =>
    cases b with
    | Err e => cases e <;> contradiction
    | Ok y =>
      obtain ⟨xs, _, hx⟩ := ar
      obtain ⟨ys, _, hy⟩ := br
      exact ⟨w, x, y, hw, ax, by', rewritten xs ys hx hy w hw⟩

def captured := [firstGrant, lastGrant, firstData, lastData, firstTimer, lastTimer, finish]

def Realized : List Snapshot → Prop
  | [g₀, g₁, d₀, d₁, c₀, c₁, f] =>
    CollectiveProof.Admitted ringKey 9000#u64 ∧
    rendezvous.options (some requested) ringKey.algorithm ringKey.flow_count = ok (.Ok (some config)) ∧
    ∃ ms p v, Lowered ms p v ∧ Samples v.val g₀ g₁ d₀ d₁ c₀ c₁ ∧ Finished ms p f
  | _ => False

theorem applies : Realized captured := by
  obtain ⟨ms, p, v, h⟩ := lowers
  obtain ⟨_, desc, _, planned, same, _⟩ := id h
  obtain ⟨key, options, _⟩ := admitted
  exact ⟨key, options, ms, p, v, h, samples same, finished desc planned⟩

end RendezvousScenario
