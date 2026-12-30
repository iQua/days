import Proof.Recursive.Activation

/-! Common storage obligations for arbitrary typed stages. The identifier
table, prefix, suffix and progress cut are independent of the schedule. -/

namespace CollectiveStorage

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open RecursiveCompiler (Stored Rejected Identity Input Dependencies Activated)
open TreeProof (BoundEntry JoinTable Accounted progress toRun)
open StageRelease (members)

def assembled (s : Input) : Identity :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.position.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.position.rank, phase := s.position.phase, step := s.position.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := none }

private theorem pred_eq (ks : PKeys) : predKeys ks = keysOf ks := by cases ks <;> rfl

variable {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}
    {s : Input} {w : Waits} {j out : JoinTable} {d : Dependencies}

theorem resolve (hi : IdsOk II ids known idf) (bound : BoundEntry known limit w)
    (loc : s.local = w.1) (ins : s.inbound = w.2.1) (bytes : s.inbound_predecessor_bytes = w.2.2)
    (j : JoinTable) (room : j.val.length + limit ≤ Usize.max) :
    (∃ i d out, scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧
      i = assembled s ∧ Stored idf w j out d) ∨
    (Rejected II ids idf s w j ∧ U32.max < j.val.length + limit) := by
  obtain ⟨⟨a,b⟩,len,known0⟩ := bound
  have known' : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k := by
    rw [loc, ins, pred_eq, pred_eq]; exact known0
  have many : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ [] := by
    rw [loc, ins]
    rintro ks (eq|eq) nil
    · have he := a (by rw [eq]; exact nil)
      rw [eq] at he; cases he
    · have he := b (by rw [eq]; exact nil)
      rw [eq] at he; cases he
  have space : j.val.length + (predKeys s.local).length + (predKeys s.inbound).length ≤
      j.val.length + limit := by rw [loc, ins, pred_eq, pred_eq]; omega
  obtain ⟨res, out, run, post⟩ := record_spec II ids hi s none known' many j (space.trans room)
  cases res with
  | Ok data =>
    obtain ⟨ident,deps⟩ := data
    obtain ⟨plain,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := post ident deps rfl
    rw [loc, ins, pred_eq, pred_eq] at h16
    refine .inl ⟨ident,deps,out,run,?_,h13.trans bytes,h14,h15,h16⟩
    unfold assembled
    rw [← plain,← h1,← h2,← h3,← h4,← h5,← h6,← h7,← h8,← h9,← h10,← h11,← h12]
  | Err err =>
    refine .inr ⟨⟨err,out,run,?_⟩,?_⟩
    · rw [← loc, ← ins]
      exact TreeProof.record_failure hi known' many j (space.trans room) run
    · by_contra! small
      obtain ⟨_,_,_,okRun⟩ := TreeProof.record_fits hi s known' many j (space.trans small)
      rw [okRun] at run
      cases Result.ok_injective run

theorem activate {acks inbound : List SKey} {n : Nat}
    (l : keysOf w.1 = acks) (i : keysOf w.2.1 = inbound) (bytes : w.2.2.val = n)
    (sizes : Accounted idf total inbound n)
    (h : Stored idf w j out d) (suffix : List Nat) :
    Activated idf total acks inbound n (fvals out.val ++ suffix) d := by
  obtain ⟨req,rec,done,mid,hl,hi⟩ := h
  obtain ⟨left,right,lmem,imem⟩ := TreeProof.joined_membership hl hi suffix
  rw [← i, ← bytes] at sizes
  rw [← l,← i,← bytes]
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

end CollectiveStorage
