import Proof.Trees.Conformance
import Proof.Trees.Release
import Proof.Trees.Storage

/-! The resolved dependency words are those tested by the executor. A cut
only changes the two progress counters. The table may have grown while the
compiler recorded later flows in canonical order. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof TreeSpec
open StageRelease

def toRun : days_executor.image.StagePredecessors → RustTrees.image.StagePredecessors
  | .None => .None
  | .One f => .One f
  | .Join x n => .Join x n

def progress (d : days_executor.image.StageDependencies) (done : U32) (received : U64) :
    RustTrees.image.StageDependencies :=
  ⟨toRun d.local, toRun d.inbound, d.inbound_predecessor_bytes, received, done⟩

private theorem stored_members {keys : List SKey} {idf : SKey → Nat} {pre post : List Nat}
    {dep : days_executor.image.StagePredecessors}
    (h : FlowSpec.Stored (keys.map idf) pre (predOf dep) post) (suffix : List Nat) :
    Run (post ++ suffix) (toRun dep) ∧
      ∀ i, i ∈ members (post ++ suffix) (toRun dep) ↔ ∃ k ∈ keys, idf k = i := by
  have eq : predOf dep = pred (toRun dep) := by cases dep <;> rfl
  rw [eq] at h
  simpa only [List.mem_map] using stored_run h suffix

variable {idf : SKey → Nat} {p : Profile} {stamp : Stamp} {e : Edge} {w : Waits}
    {j out : JoinTable} {ident : days_executor.image.CollectiveStageIdentity}
    {d : days_executor.image.StageDependencies}

theorem joined_membership {mid : List Nat}
    (hl : FlowSpec.Stored ((keysOf w.1).map idf) (fvals j.val) (predOf d.local) mid)
    (hi : FlowSpec.Stored ((keysOf w.2.1).map idf) mid (predOf d.inbound) (fvals out.val))
    (suffix : List Nat) :
    let t := fvals out.val ++ suffix
    Run t (toRun d.local) ∧ Run t (toRun d.inbound) ∧
      (∀ i, i ∈ members t (toRun d.local) ↔ ∃ k ∈ keysOf w.1, idf k = i) ∧
      (∀ i, i ∈ members t (toRun d.inbound) ↔ ∃ k ∈ keysOf w.2.1, idf k = i) := by
  have extension : ∃ tail, fvals out.val = mid ++ tail := by
    obtain ⟨xs,_,hx⟩ := hi
    match xs with
    | [] | [_] => exact ⟨[], by simpa using hx.2⟩
    | _ :: _ :: _ => exact ⟨_,hx.2⟩
  obtain ⟨tail,ht⟩ := extension
  have left := stored_members hl (tail ++ suffix)
  rw [← List.append_assoc, ← ht] at left
  have right := stored_members hi suffix
  exact ⟨left.1,right.1,left.2,right.2⟩

theorem stored_membership (h : Stored idf p stamp e w j out ident d) (suffix : List Nat) :
    let t := fvals out.val ++ suffix
    Run t (toRun d.local) ∧ Run t (toRun d.inbound) ∧
      (∀ i, i ∈ members t (toRun d.local) ↔ ∃ k ∈ keysOf w.1, idf k = i) ∧
      (∀ i, i ∈ members t (toRun d.inbound) ↔ ∃ k ∈ keysOf w.2.1, idf k = i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mid,hl,hi⟩ := h
  exact joined_membership hl hi suffix

/-- The image validator equates the declared total with the sum of
the referenced flow sizes. No assumption on equality of stripe sizes is used. -/
theorem stored_initial (h : Stored idf p stamp e w j out ident d) (suffix : List Nat)
    (total : Nat → Nat)
    (sizes : w.2.2.val = ((members (fvals out.val ++ suffix) (toRun d.inbound)).map total).sum) :
    Counted (fvals out.val ++ suffix) (progress d d.local_completed d.inbound_bytes_received)
      (fun _ => false) (fun _ => 0) total := by
  obtain ⟨hl,hi,_⟩ := stored_membership h suffix
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,req,rec,done,_⟩ := h
  exact initial hl hi done rec (by change d.inbound_predecessor_bytes.val = _; rw [req]; exact sizes)

/-- Release at an arbitrary consistent cut is equivalent to the exact key
predicate of the compiler, even after sorting, deduplication and appends. -/
theorem stored_ready (h : Stored idf p stamp e w j out ident d) (suffix : List Nat)
    {done : U32} {received : U64} {finished : Nat → Bool} {frontier total : Nat → Nat}
    (cut : Counted (fvals out.val ++ suffix) (progress d done received) finished frontier total) :
    (progress d done received).prerequisites_complete = ok true ↔
      (∀ k ∈ keysOf w.1, finished (idf k) = true) ∧
      (∀ k ∈ keysOf w.2.1, frontier (idf k) = total (idf k)) := by
  obtain ⟨_,_,hl,hi⟩ := stored_membership h suffix
  rw [cut.release_iff]
  simp only [progress, hl, hi, forall_exists_index, and_imp]
  grind

open DependencySpec (Group Plan)

variable {P : Plan} {depth : String → Nat} {q : Group}
  {ord : String → U64} {ent : Entries}

/-- Local completions apply at an entry. Relays take only the broadcast. -/
noncomputable def requiredLocal (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (e : Edge) : List SKey :=
  if e.entry p then (entryModel P depth q q.hosts[e.source p]!).1.map (toR ord)
  else []

/-- Inbound keys in compiler order, before resolving and sorting the IDs. -/
noncomputable def requiredKeys (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (stamp : Stamp) (p : Profile) (e : Edge) : List SKey :=
  (if e.entry p then
    (((entryModel P depth q q.hosts[e.source p]!).2.map Prod.fst).map (toR ord))
   else []) ++ (e.waits p).map (stageKey stamp p)

private theorem joined_bytes {own ins : PKeys} {xs : List SKey} {n : Nat}
    (h : Joined () own ins xs (e.join p n) (.Ok w)) :
    w.1 = own ∧ keysOf w.2.1 = xs ∧ w.2.2.val =
      (if e.entry p then n else 0) + (e.waits p).length * (e.stripe p).2 := by
  let t := (if e.entry p then n else 0) + (e.waits p).length * (e.stripe p).2
  change Joined () own ins xs (if t < 2^64 then some t else none) (.Ok w) at h
  by_cases ht : t < 2^64
  · rw [ite_eq_left ht] at h
    obtain ⟨_,_,eq,k,b,_⟩ := h
    cases core.result.Result.Ok.inj eq
    exact ⟨rfl,k,b⟩
  · rw [ite_eq_right ht] at h
    cases h

theorem required_keys (hv : p.Valid) (he : e ∈ edges p)
    (hw : ExactEntries P depth ord q p ent) (h : WaitsFor stamp p ent () e (.Ok w)) :
    keysOf w.1 = requiredLocal P depth ord q p e ∧
    keysOf w.2.1 = requiredKeys P depth ord q stamp p e ∧
      w.2.2.val = gateDemand P depth q p e := by
  unfold WaitsFor at h
  unfold requiredLocal requiredKeys gateDemand
  cases gate : e.entry p with
  | false =>
    simp only [gate, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨own,rest⟩ := joined_bytes h
    simp [gate,own,keysOf] at rest ⊢
    exact rest
  | true =>
    have out := (hw _ (endpoints hv he).1).1
    simp only [gate, ↓reduceIte] at h
    cases eq : ent (e.source p) with
    | Err => rw [eq] at h; cases h
    | Ok val =>
      rw [eq] at out h
      obtain ⟨lo,ins,size⟩ := out_ok out
      obtain ⟨own,rest⟩ := joined_bytes h
      simp [gate,own,lo,ins,size] at rest ⊢
      exact rest

/-- The live predicate uses exactly the specified prerequisites, including
local sends inherited through a predecessor with no outgoing messages. -/
theorem release_spec (hv : p.Valid) (he : e ∈ edges p)
    (hw : ExactEntries P depth ord q p ent) (hwt : WaitsFor stamp p ent () e (.Ok w))
    (h : Stored idf p stamp e w j out ident d) (suffix : List Nat)
    {done : U32} {received : U64} {finished : Nat → Bool} {frontier total : Nat → Nat}
    (cut : Counted (fvals out.val ++ suffix) (progress d done received) finished frontier total) :
    (progress d done received).prerequisites_complete = ok true ↔
      (∀ k ∈ requiredLocal P depth ord q p e, finished (idf k) = true) ∧
      (∀ k ∈ requiredKeys P depth ord q stamp p e, frontier (idf k) = total (idf k)) := by
  obtain ⟨own,keys,_⟩ := required_keys hv he hw hwt
  rw [stored_ready h suffix cut, own, keys]

/-- A sufficient flow table contract for initializing both counters. The
input can mix earlier groups and internal child results of different sizes. -/
def Accounted (idf : SKey → Nat) (total : Nat → Nat) (keys : List SKey) (n : Nat) : Prop :=
  (keys.map idf).Nodup ∧ ((keys.map idf).map total).sum = n

theorem counted_initial (hv : p.Valid) (he : e ∈ edges p)
    (hw : ExactEntries P depth ord q p ent) (hwt : WaitsFor stamp p ent () e (.Ok w))
    (h : Stored idf p stamp e w j out ident d) (suffix : List Nat)
    {total : Nat → Nat}
    (sizes : Accounted idf total (requiredKeys P depth ord q stamp p e)
      (gateDemand P depth q p e)) :
    Counted (fvals out.val ++ suffix) (progress d d.local_completed d.inbound_bytes_received)
      (fun _ => false) (fun _ => 0) total := by
  obtain ⟨_,keys,n⟩ := required_keys hv he hw hwt
  rw [← keys, ← n] at sizes
  obtain ⟨_,hi,_,mem⟩ := stored_membership h suffix
  have perm : (members (fvals out.val ++ suffix) (toRun d.inbound)).Perm
      ((keysOf w.2.1).map idf) :=
    (List.perm_ext_iff_of_nodup (hi.1.imp fun h => Nat.ne_of_lt h) sizes.1).mpr
      (fun i => (mem i).trans List.mem_map.symm)
  exact stored_initial h suffix total (by rw [(perm.map total).sum_eq,sizes.2])

end TreeProof
