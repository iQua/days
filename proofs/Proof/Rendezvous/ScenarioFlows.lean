import Proof.Rendezvous.ScenarioEntries
import Proof.Rendezvous.Windows
import Proof.Collective.TaskIdentity

/-! Project the flows returned by the Rust steps to the fields captured
in the validated image. Flow numbers are the observed key order of this
ring only. The compiler resolves each list to sorted IDs. -/

namespace RendezvousScenario

open Aeneas Aeneas.Std Result RustEndpoints RendezvousSpec RendezvousProof
open RustEndpoints.scenario.compile
open CollectiveProof (SKey PKeys keysOf Waits)
open CollectiveWitness (usize_ge)
open RendezvousWitness (stamp)

abbrev Snapshot := List (List Nat)

def number : rendezvous.StagePlace → Nat
  | .Message _ => 0
  | .Chunk p =>
    (match p.task with | .Cts => 0 | .Data => 36 | .Copy => 72) + 3 * p.chunk.val + p.connection.val

def idOf : SKey → Nat
  | .Collective _ _ p => number p
  | .Compute _ rank => 108 + rank.val

def sorted (xs : List Nat) := xs.insertionSort (· ≤ ·)
def ids (keys : PKeys) := sorted ((keysOf keys).map idOf)

def expected (atoms : List Atom) :=
  sorted ((retained cfg atoms).map fun a => number (placeOf pos a))

private theorem sorted_perm {xs ys : List Nat} (h : xs.Perm ys) : sorted xs = sorted ys :=
  ((List.perm_insertionSort _ xs).trans (h.trans (List.perm_insertionSort _ ys).symm)).eq_of_pairwise'
    (List.pairwise_insertionSort (· ≤ ·) xs) (List.pairwise_insertionSort (· ≤ ·) ys)

def tag (p : rendezvous.StagePlace) : List Nat :=
  let task := CollectiveProof.taskTag config p
  [match task.task with | .Cts => 6 | .Data => 7 | _ => 0, task.connection.val, task.chunk.val,
    task.slots.val, task.consumes.toNat]

/-- A record is its ID, hosts, priority and inbound bytes, its role fields,
and the two lists of predecessor IDs. -/
def snapshot (f : FlowInput) : Snapshot :=
  let id := match f.key with
    | .CollectiveStage _ _ p => number p
    | .ComputeStage _ r => 108 + r.val
    | _ => 0
  let header := [id, f.source.val, f.target.val, f.priority.val]
  match f.compute, f.collective with
  | some t, none => [header ++ [t.inbound_predecessor_bytes.val],
      [t.compute_id.val, t.group_size.val, t.rank.val, t.duration_ns.val], ids t.local, ids t.inbound]
  | none, some r =>
    let tag := match f.key with
      | .CollectiveStage _ _ p => tag p
      | _ => []
    [header ++ [r.inbound_predecessor_bytes.val], tag ++ [r.chunk_offset_bytes.val, r.chunk_bytes.val],
      ids r.local, ids r.inbound]
  | _, _ => []

/-- Input rows before expansion. No local-message wait is possible in this topology. -/
def inputs : Slice FlowInput :=
  Slice.from (rows.map fun r => {
    key := .CollectiveStage stamp.collective stamp.duplicate_ordinal (.Message r.stage.position),
    source := ringKey.sources.val[r.stage.position.rank.val]!,
    target := ringKey.sources.val[r.target.val]!, priority := ringKey.priority,
    traffic := { ringKey.traffic with termination := .Bytes r.stage.chunk_bytes },
    collective := some r.stage, compute := none }) (by
      rw [List.length_map]; change 12 ≤ Usize.max; scalar_tac)

def waitCall (s : RStage) :=
  rendezvous_join.Stamp.waits groupTable stamp inputs s groups ringKey { tables := none }

/-- Before each call the cursor includes only data already sent for this
message. The copy rank counts earlier timers in the same lowering order. -/
structure AtStep (i : Nat) (o : Out) (cursor : U64) (rank : U32) : Prop where
  output : (ring.outs cfg)[i]? = some o
  offset : cursor.val = (original o.message).offset +
    (((ring.outs cfg).take i).map fun p =>
      if p.message == o.message && !granting p.atom then p.bytes else 0).sum
  prior : ((ring.outs cfg).take i |>.map fun x => copying x.atom).count true = rank.val
  source : o.source < ringKey.sources.val.length
  target : o.target < ringKey.sources.val.length
  known : o.message < ring.stages.length
  position : CollectiveProof.PosIs (pos o.message) ring.stages[o.message].pos
  sender : ring.stages[o.message].pos.rank < ringKey.sources.val.length
  incoming : retained cfg o.incoming = o.incoming
  left : (retained cfg o.own).length ≤ 5
  right : o.incoming.length ≤ 4

private theorem waits {ss : List RStage} (same : List.Forall₂ (Same cfg ring) ss (ring.outs cfg))
    {i o cursor rank} (step : AtStep i o cursor rank) :
    ∃ s w, ss[i]? = some s ∧ Same cfg ring s o ∧ waitCall s = ok (.Ok w) ∧
      ids w.1 = expected o.own ∧ ids w.2.1 = expected o.incoming ∧
      w.2.2.val = demand cfg ring o := by
  obtain ⟨hi, ho⟩ := List.getElem?_eq_some_iff.mp step.output
  have lt : i < ss.length := same.length_eq.symm ▸ hi
  have stage : Same cfg ring ss[i] o := ho ▸ same.get lt hi
  have mem : o ∈ ring.outs cfg := ho ▸ List.getElem_mem hi
  have l := retained_perm (by decide) stage.own (.inl stage.merged)
  have r := retained_perm (by decide) stage.incoming (.inr step.incoming)
  have bytes : load cfg ring ss[i].inbound.val = demand cfg ring o := by
    rw [load, (r.map (ring.weight cfg)).sum_eq, step.incoming]; rfl
  obtain ⟨result, call, joined⟩ := stage_waits linked stage mem stamp pos inputs
    (by rintro n ⟨_, _, h⟩; cases h) groupTable groups ringKey { tables := none } step.source _
    (no_parent o _) (by
      rintro a b t eq
      cases eq
      rw [l.length_eq, r.length_eq, step.incoming]
      have := step.left
      have := step.right
      simp only [keysOf, List.length_nil, Nat.zero_add]
      have := usize_ge
      omega)
  cases result with
  | Err e =>
    cases e <;> try contradiction
    have big : 2 ^ 64 ≤ 0 + load cfg ring ss[i].inbound.val := joined
    rw [← stage.inboundBytes] at big
    have := U64.le_max ss[i].inbound_bytes
    omega
  | Ok w =>
    obtain ⟨hl, hr, hv⟩ := joined
    refine ⟨_, w, List.getElem?_eq_getElem lt, stage, call, ?_, ?_, ?_⟩
    · rw [ids, hl, List.map_append, List.map_map]
      exact sorted_perm (l.map _)
    · rw [ids, hr, List.map_append, List.map_map]
      exact sorted_perm (r.map _)
    · rw [hv, bytes]; exact Nat.zero_add _

def input (o : Out) (cursor : U64) :=
  { (row o.message).stage with chunk_offset_bytes := cursor }

def groupKeys : Slice CollectiveKey := Slice.from [ringKey] (by scalar_tac)

def Tagged (o : Out) (f : FlowInput) : Prop :=
  if copying o.atom then f.collective = none
  else
    let t := CollectiveProof.taskTag config (placeOf pos o.atom)
    rendezvous_join.identity f.key groupKeys = ok (some t) ∧ t.slots.val = 4 ∧ t.consumes = true

/-- Read the stage at its position in the actual output of `lower`, then
use the waits it returns in the call that emits this flow. -/
def Emits (ss : List RStage) (i : Nat) (o : Out) (cursor : U64) (rank : U32)
    (sample : Snapshot) : Prop :=
  AtStep i o cursor rank ∧ ∃ s w f next n, ss[i]? = some s ∧ Same cfg ring s o ∧
    waitCall s = ok (.Ok w) ∧
    rendezvous_join.Stamp.flow stamp ringKey config s (input o cursor) w (36#u32, rank) =
      ok (f, next, n) ∧ Tagged o f ∧ snapshot f = sample

private theorem wire {ss : List RStage} (same : List.Forall₂ (Same cfg ring) ss (ring.outs cfg))
    (i : Nat) (o : Out) (cursor : U64) (rank : U32) (step : AtStep i o cursor rank)
    (network : copying o.atom = false) (room : cursor.val + o.bytes ≤ U64.max) :
    Emits ss i o cursor rank
      [[number (placeOf pos o.atom), ringKey.sources.val[o.source]!.val,
        ringKey.sources.val[o.target]!.val,
        if granting o.atom then cfg.priority 3 else 3, demand cfg ring o],
       tag (placeOf pos o.atom) ++ [if granting o.atom then 0 else cursor.val, o.bytes],
       expected o.own, expected o.incoming] := by
  obtain ⟨s, w, atIndex, stage, call, own, incoming, bytes⟩ := waits same step
  obtain ⟨next, f, made, _, key, src, dst, priority, _, size, coll, compute⟩ :=
    flow_spec config ring s o stage network ringKey 9000#u64 rfl step.source step.target
      stamp pos (input o cursor) rfl step.known step.position step.sender (fun _ => room)
      w 36#u32 rank
  refine ⟨step, s, w, f, _, _, atIndex, stage, call, made, ?_, ?_⟩
  · rw [Tagged, network, ite_eq_right (by decide), key]
    obtain ⟨slots, on⟩ := CollectiveProof.tag_slots config (placeOf pos o.atom) (by decide)
    exact ⟨CollectiveProof.identity_spec groupKeys 0#u64 0#u64 (placeOf pos o.atom) (by decide),
      slots, on.mpr (by decide)⟩
  simp only [snapshot, compute, key, coll, src, dst, priority, bytes, own, incoming, size]
  split <;> rfl

private theorem timer {ss : List RStage} (same : List.Forall₂ (Same cfg ring) ss (ring.outs cfg))
    (i k j : Nat) (cursor : U64) (rank : U32)
    (step : AtStep i (ring.task cfg k (.copy j)) cursor rank)
    (lt : rank.val < 36) :
    let o := ring.task cfg k (.copy j)
    let receiver := ringKey.sources.val[(ring.line k).target]!.val
    Emits ss i o cursor rank
      [[number (placeOf pos o.atom), receiver, receiver, 0, demand cfg ring o],
       [2 ^ 61, 36, rank.val, 50], expected o.own, expected o.incoming] := by
  obtain ⟨s, w, atIndex, stage, call, own, incoming, bytes⟩ := waits same step
  obtain ⟨_, id, next, f, _, _, iv, _, _, made, _, key, src, dst, priority, _, coll, compute⟩ :=
    consumption_spec config ring k j s stage ringKey step.source stamp (by decide)
      (input (ring.task cfg k (.copy j)) cursor) w 36#u32 rank lt
  refine ⟨step, s, w, f, _, _, atIndex, stage, call, made, coll, ?_⟩
  simp only [snapshot, key, compute, coll, dst, src, priority, bytes, iv, own, incoming]
  rfl

def firstGrant : Snapshot := [[0, 1, 0, 6, 0], [6, 0, 0, 4, 1, 0, 64], [], []]
def lastGrant : Snapshot := [[35, 0, 2, 6, 0], [6, 2, 11, 4, 1, 0, 64], [95], []]
def firstData : Snapshot := [[36, 0, 1, 3, 64], [7, 0, 0, 4, 1, 0, 1000], [], [0]]
def lastData : Snapshot :=
  [[71, 2, 0, 3, 256], [7, 2, 11, 4, 1, 8000, 1000], [53, 56, 59, 62, 97], [26, 29, 32, 35]]
def firstTimer : Snapshot := [[72, 1, 1, 0, 1000], [2 ^ 61, 36, 0, 50], [], [36]]
def lastTimer : Snapshot := [[107, 0, 0, 0, 1000], [2 ^ 61, 36, 35, 50], [104], [71]]

/-- Before the final sort the tasks occur in blocks of 36 per connection,
CTS first, then data, then timers. The last data chunk is at 6000 + 2000. -/
def Samples (ss : List RStage) (g₀ g₁ d₀ d₁ c₀ c₁ : Snapshot) : Prop :=
  Emits ss 0 (ring.task cfg 0 (.cts 0)) 0#u64 0#u32 g₀ ∧
  Emits ss 83 (ring.task cfg 2 (.cts 11)) 6000#u64 24#u32 g₁ ∧
  Emits ss 12 (ring.task cfg 0 (.data 0)) 0#u64 0#u32 d₀ ∧
  Emits ss 95 (ring.task cfg 2 (.data 11)) 8000#u64 24#u32 d₁ ∧
  Emits ss 24 (ring.task cfg 0 (.copy 0)) 3000#u64 0#u32 c₀ ∧
  Emits ss 107 (ring.task cfg 2 (.copy 11)) 9000#u64 35#u32 c₁

set_option maxRecDepth 10000 in
theorem samples {ss : List RStage} (same : List.Forall₂ (Same cfg ring) ss (ring.outs cfg)) :
    Samples ss firstGrant lastGrant firstData lastData firstTimer lastTimer := by
  refine ⟨wire same 0 (ring.task cfg 0 (.cts 0)) 0#u64 0#u32 ?_ rfl (by rw [U64.max_eq]; decide),
    wire same 83 (ring.task cfg 2 (.cts 11)) 6000#u64 24#u32 ?_ rfl (by rw [U64.max_eq]; decide),
    wire same 12 (ring.task cfg 0 (.data 0)) 0#u64 0#u32 ?_ rfl (by rw [U64.max_eq]; decide),
    wire same 95 (ring.task cfg 2 (.data 11)) 8000#u64 24#u32 ?_ rfl (by rw [U64.max_eq]; decide),
    timer same 24 0 0 3000#u64 0#u32 ?_ (by decide),
    timer same 107 2 11 9000#u64 35#u32 ?_ (by decide)⟩
  all_goals exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, ⟨rfl, rfl, rfl, rfl⟩,
    by decide, by decide, by decide, by decide⟩

end RendezvousScenario
