import Proof.Recursive.Records
import Proof.Recursive.ReadBack

/-! Both predecessor runs remain addressable after later records.
The initialized counters and every admitted progress cut expose exactly
the prerequisites of the corresponding edge. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (Plan Group)
open TreeProof (JoinTable Scanned progress toRun Accounted)
open StageRelease (Counted members)
open RecursiveWitness (indexed stageOf)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge} {w : Waits}
    {key : Key} {k : U32} {v : RecursiveProof.Slots} {S : U64}
    {idf : SKey → Nat} {total : Nat → Nat} {j out : JoinTable} {d : Dependencies}

theorem stored_scans (h : Stored idf w j out d) :
    ∃ mid, Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length := by
  obtain ⟨_,_,_,mid,ha,hb⟩ := h
  exact ⟨mid.length, by simpa [fvals] using TreeProof.stored_scans ha,
    by simpa [fvals] using TreeProof.stored_scans hb⟩

/-- Absolute flow IDs of the two actual runs, including the inline forms. -/
def Reads (idf : SKey → Nat) (acks inbound : List SKey) (n : Nat)
    (t : List Nat) (d : Dependencies) : Prop :=
  FlowSpec.Ascending (acks.map idf) (members t (toRun d.local)) ∧
  FlowSpec.Ascending (inbound.map idf) (members t (toRun d.inbound)) ∧
  d.inbound_predecessor_bytes.val = n

def Activated (idf : SKey → Nat) (total : Nat → Nat) (acks inbound : List SKey)
    (n : Nat) (t : List Nat) (d : Dependencies) : Prop :=
  Reads idf acks inbound n t d ∧
  Counted t (progress d d.local_completed d.inbound_bytes_received)
    (fun _ => false) (fun _ => 0) total ∧
  ∀ done received finished frontier,
    Counted t (progress d done received) finished frontier total →
    ((progress d done received).prerequisites_complete = ok true ↔
      (∀ k ∈ acks, finished (idf k) = true) ∧
      (∀ k ∈ inbound, frontier (idf k) = total (idf k)))

theorem activated (hw : Exact P depth ord q p ent) (he : e ∈ edges p)
    (wait : WaitsAre stamp ent (stage p e) w)
    (sizes : Accounted idf total (required P depth ord q p stamp e).2 (demand P depth q p e))
    (h : Stored idf w j out d) (suffix : List Nat) :
    let keys := required P depth ord q p stamp e
    Activated idf total keys.1 keys.2 (demand P depth q p e) (fvals out.val ++ suffix) d := by
  obtain ⟨l,i,n⟩ := required_keys hw he wait
  obtain ⟨req,rec,done,mid,hl,hi⟩ := h
  obtain ⟨left,right,lmem,imem⟩ := TreeProof.joined_membership hl hi suffix
  rw [← i, ← n] at sizes
  dsimp only
  rw [← l,← i,← n]
  refine ⟨⟨⟨left.1,fun x => (lmem x).trans List.mem_map.symm⟩,
    ⟨right.1,fun x => (imem x).trans List.mem_map.symm⟩,by rw [req]⟩,?_,?_⟩
  · have perm : (members (fvals out.val ++ suffix) (toRun d.inbound)).Perm
        ((keysOf w.2.1).map idf) :=
      (List.perm_ext_iff_of_nodup (right.1.imp fun h => Nat.ne_of_lt h) sizes.1).mpr
        (fun x => (imem x).trans List.mem_map.symm)
    exact StageRelease.initial left right done rec (by
      change d.inbound_predecessor_bytes.val = _
      dsimp only [progress]
      rw [req,(perm.map total).sum_eq,sizes.2])
  · intro a b finished frontier cut
    rw [cut.release_iff]
    simp only [progress, lmem, imem, forall_exists_index, and_imp]
    grind

theorem ascending_unique {xs a b : List Nat} (ha : FlowSpec.Ascending xs a)
    (hb : FlowSpec.Ascending xs b) : a = b := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (Nat.lt_asymm lt gt).elim)
    ha.1 hb.1 ?_
  exact (List.perm_ext_iff_of_nodup (ha.1.imp Nat.ne_of_lt) (hb.1.imp Nat.ne_of_lt)).mpr
    fun x => (ha.2 x).trans (hb.2 x).symm

/-- The checker receives the exact identity produced by record. The
absolute endpoint bindings and the lookup of each singleton in its group
are handled separately by judge_coverage and indexed_resolved. -/
theorem stored_passes (h : Setup p key k v stamp S) (he : e ∈ edges p)
    {i : Identity} (eq : forImport i = stageOf p stamp.collective_id e)
    (hosts : List Nat) (fabric : Bool) :
    RecursiveProof.Passed k v
      { indexed p hosts stamp.collective_id fabric e with stage := forImport i } := by
  rw [eq]
  have hm := RecursiveWitness.indexed_matches (id := stamp.collective_id) (hosts := hosts)
    (fabric := fabric) h.fits he
  exact (RecursiveProof.passed_iff h.fits hm.row.toRowBounds h.depth h.slots).mpr hm

end RecursiveCompiler
