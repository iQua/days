import Proof.Collective.Entries
import Proof.Rendezvous.Lower

/-! Relate a row of the algorithm's stage table to a message in the exchange.
The key lookup returns the index in this collective, so an unmatched key comes
from another group. We need only its answers and the destination-rank lookup. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RendezvousSpec
open RustEndpoints.scenario.compile
open CollectiveProof (PKeys SKey keysOf)

private theorem count_keys (keys : PKeys) :
    ∃ n, rendezvous_join.count keys = ok n ∧ n.val = (keysOf keys).length := by
  cases keys <;> exact ⟨_, rfl, rfl⟩

/-- Roots enter at their host. A non-root also enters there if some wait is external. -/
def takesEntry (index : SKey → Option U32) (s : CollectiveStageInput) : Bool :=
  let keys := keysOf s.local ++ keysOf s.inbound
  keys.isEmpty || keys.any (fun k => (index k).isNone)

private theorem lost_key (index : SKey → Option U32) (ks : List SKey) :
    (ks.filterMap index).length ≠ ks.length ↔ ks.any (fun k => (index k).isNone) = true := by
  rw [Ne, List.filterMap_length_eq_length]
  simp

theorem message_refines (index : SKey → Option U32) (s : CollectiveStageInput)
    (target : U32) (routed : Bool) (own incoming : alloc.vec.Vec U32)
    (localKeys : own.val = (keysOf s.local).filterMap index)
    (inboundKeys : incoming.val = (keysOf s.inbound).filterMap index) :
    rendezvous_join.message s target routed own incoming = ok {
      channel := s.position.channel, source := s.position.rank, target, bytes := s.chunk_bytes,
      routed, entry := takesEntry index s, «local» := own, inbound := incoming } := by
  obtain ⟨a, ha, av⟩ := count_keys s.local
  obtain ⟨b, hb, bv⟩ := count_keys s.inbound
  have al : alloc.vec.Vec.len own ≠ a ↔
      (keysOf s.local).any (fun k => (index k).isNone) = true := by
    rw [Ne, UScalar.eq_equiv, av, ← lost_key, ← localKeys]; rfl
  have bl : alloc.vec.Vec.len incoming ≠ b ↔
      (keysOf s.inbound).any (fun k => (index k).isNone) = true := by
    rw [Ne, UScalar.eq_equiv, bv, ← lost_key, ← inboundKeys]; rfl
  have root : takesEntry index s = true ↔
      (own.val.length = 0 ∧ incoming.val.length = 0) ∨
      alloc.vec.Vec.len own ≠ a ∨ alloc.vec.Vec.len incoming ≠ b := by
    rw [al, bl]
    simp only [takesEntry, List.any_append, Bool.or_eq_true, List.isEmpty_iff,
      List.append_eq_nil_iff]
    by_cases e : (keysOf s.local).any (fun k => (index k).isNone) = true
    · simp [e]
    by_cases f : (keysOf s.inbound).any (fun k => (index k).isNone) = true
    · simp [f]
    have l := not_ne_iff.mp (mt (lost_key index (keysOf s.local)).mp e)
    have r := not_ne_iff.mp (mt (lost_key index (keysOf s.inbound)).mp f)
    simp [e, f, localKeys, inboundKeys, l, r]
  simp only [rendezvous_join.message, alloc.vec.Vec.is_empty, alloc.vec.Vec.length,
    ha, hb, bind_ok, decide_eq_true_eq, bne_iff_ne]
  split_ifs <;> congr 2 <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [root, bne_iff_ne] <;> tauto

/-- Lookup results carried into the call to `message`. -/
structure Row where
  stage : CollectiveStageInput
  target : U32
  routed : Bool
  own : alloc.vec.Vec U32
  incoming : alloc.vec.Vec U32

def Row.call (r : Row) :=
  rendezvous_join.message r.stage r.target r.routed r.own r.incoming

def Row.output (index : SKey → Option U32) (r : Row) : RMessage :=
  { channel := r.stage.position.channel, source := r.stage.position.rank, target := r.target,
    bytes := r.stage.chunk_bytes, routed := r.routed, entry := takesEntry index r.stage,
    «local» := r.own, inbound := r.incoming }

/-- The host map, locality and binary search in the sorted stage rows.
`index` identifies the original keys that belong to this collective. -/
structure StageTable (D : Exchange) (index : SKey → Option U32) (rows : List Row) : Prop where
  length : rows.length = D.stages.length
  lookups : ∀ r ∈ rows, r.own.val = (keysOf r.stage.local).filterMap index ∧
    r.incoming.val = (keysOf r.stage.inbound).filterMap index
  atRow : ∀ i (h : i < rows.length) (h' : i < D.stages.length),
    let r := rows[i]
    let s := D.stages[i]
    CollectiveProof.PosIs r.stage.position s.pos ∧ r.target.val = s.target ∧
    r.stage.chunk_bytes.val = s.bytes ∧ r.routed = D.crosses s.pos.rank s.target ∧
    takesEntry index r.stage = D.entry i ∧
    ((keysOf r.stage.local).filterMap index).map (·.val) = D.acked i ∧
    ((keysOf r.stage.inbound).filterMap index).map (·.val) = D.delivered i

theorem messages_describe (D : Exchange) (index : SKey → Option U32) (rows : List Row)
    (table : StageTable D index rows) :
    (∀ r ∈ rows, r.call = ok (r.output index)) ∧
      Describes D (rows.map (Row.output index)) := by
  refine ⟨?_, by simpa using table.length, ?_⟩
  · intro r hr
    obtain ⟨hl, hi⟩ := table.lookups r hr
    exact message_refines index r.stage r.target r.routed r.own r.incoming hl hi
  · intro i h h'
    have hi : i < rows.length := by simpa using h
    obtain ⟨pos, target, bytes, routed, entry, own, incoming⟩ := table.atRow i hi h'
    obtain ⟨hl, hd⟩ := table.lookups _ (List.getElem_mem hi)
    rw [← hl] at own
    rw [← hd] at incoming
    simp only [List.getElem_map, Row.output]
    obtain ⟨_, channel, rank, _⟩ := pos
    exact ⟨channel, rank, target, bytes, routed, entry, own, incoming⟩

/-- Compose the extracted row builder and the original lowering, including its refusals. -/
theorem lower_stages {N : Type} (NI : RustEndpoints.scenario.compile.rendezvous.Numbers N)
    (read : N → U32 × U32 × U32 → Option U32) (ht : Table NI read) (c : RConfig)
    (hv : (configOf c).valid = true) (D : Exchange) (hd : Linked D)
    (index : SKey → Option U32) (rows : List Row) (table : StageTable D index rows)
    (few : rows.length < 2 ^ 32) (n : N) (empty : ∀ k, read n k = none) :
    ∃ ms : Slice RMessage, List.Forall₂ (fun (r : Row) m => r.call = ok m)
        rows ms.val ∧ Describes D ms.val ∧
      ∃ result n', RustEndpoints.scenario.compile.rendezvous.lower NI c ms n = ok (result, n') ∧
        Lowers (configOf c) D result := by
  obtain ⟨calls, desc⟩ := messages_describe D index rows table
  let ms : Slice RMessage := Slice.from (rows.map (Row.output index)) (by
    simp only [List.length_map]
    scalar_tac)
  have hm : Describes D ms.val := by simpa only [ms, Slice.from_val] using desc
  refine ⟨ms, ?_, hm, lower_refines NI read ht c hv D hd ms hm (by simpa [ms] using few) n empty⟩
  simp only [ms, Slice.from_val]
  clear hm ms desc table few
  induction rows with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at calls
    exact .cons calls.1 (ih calls.2)

end RendezvousProof
