import Proof.TcpLedger.Pairing
import Proof.TcpLedger.Seed

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger RustTcpLedger.image RustTcpLedger.tcp_ledger
open LeanGuard.Shared.Witness
open private Ledger from LeanGuard.Days.TcpWitness

variable {R : PacketDescriptor → Packet → Prop}

private theorem insert_rows (w : Ledger) (k : Nat) (p : Packet) :
    (w.insert k p).toList =
      (w.toList.filter fun e => decide (e.1 < k)) ++
        (k, p) :: (w.toList.filter fun e => decide (k < e.1)) := by
  let lo := w.toList.filter fun e => decide (e.1 < k)
  let hi := w.toList.filter fun e => decide (k < e.1)
  have hbefore : ∀ x ∈ lo, x.1 < k := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hafter : ∀ x ∈ hi, k < x.1 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hnew : (lo ++ (k, p) :: hi).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨(keys_ordered w).filter _, ⟨hafter, (keys_ordered w).filter _⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hbefore x hx
    · exact Nat.lt_trans (hbefore x hx) (hafter y hy)
  have he := keys_ordered (w.insert k p)
  have nodup : ∀ {xs : Entries}, xs.Pairwise (fun x y => x.1 < y.1) → xs.Nodup := by
    intro xs hxs
    rw [List.nodup_iff_pairwise_ne]
    exact hxs.imp (fun {x y} hlt heq => (Nat.ne_of_lt hlt) (congrArg Prod.fst heq))
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim) he hnew
  apply (List.perm_ext_iff_of_nodup (nodup he) (nodup hnew)).mpr
  rintro ⟨a, v⟩
  simp only [lo, hi, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq,
    _root_.Std.TreeMap.mem_toList_iff_getElem?_eq_some, _root_.Std.TreeMap.getElem?_insert,
    compare_eq_iff_eq, Prod.mk.injEq]
  split <;> grind

private theorem pair_append {a b : Segments} {c d : Entries}
    (h : Paired R a c) (h' : Paired R b d) : Paired R (a ++ b) (c ++ d) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx ih

theorem paired_insert {xs : Segments} {w : Ledger} {p : PacketDescriptor} {q : Packet}
    (h : Paired R xs w.toList) (k : U64)
    (hb : p.size_bytes.val = q.bytes) (hr : R p q) :
    Paired R (update k (some p) xs) (w.insert k.val q).toList := by
  rw [insert_rows]
  simp only [update, Option.map_some, Option.toList_some, List.append_assoc, List.singleton_append]
  refine pair_append (paired_filter ?_ h) (.cons ⟨rfl, hb, hr⟩ (paired_filter ?_ h))
  all_goals intro x y hxy; simp [hxy.1]

private theorem lookup_mem {xs : Segments} {k : U64} {p : PacketDescriptor}
    (h : lookup k xs = some p) : (k, p) ∈ xs := by
  obtain ⟨⟨a, v⟩, ha, hv⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hk, pre, tail, he, _⟩ := List.find?_eq_some_iff_append.mp ha
  have heq : a = k := (UScalar.eq_equiv _ _).mpr (of_decide_eq_true hk)
  change v = p at hv
  subst a
  subst v
  rw [he]
  simp

private theorem paired_mem {xs : Segments} {ys : Entries} {x : U64 × PacketDescriptor}
    (h : Paired R xs ys) (hx : x ∈ xs) : ∃ y ∈ ys, Related R x y := by
  induction h with
  | nil => simp at hx
  | @cons a b xs ys hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨y, hy, hr⟩ := ih ht
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- The same map insertion used at TcpWitness.initial and TcpWitness.send.
    A repeated segment may carry a new descriptor, but its size must agree. -/
theorem seed_insert_refines (R : PacketDescriptor → Packet → Prop)
    (bank : Bank) (w : Ledger) (p : PacketDescriptor) (header : TcpDataHeader) (q : Packet)
    (ho : Ordered bank) (h : Paired R (atFlow bank p.flow) w.toList)
    (hk : p.kind = .TcpData header) (hb : p.size_bytes.val = q.bytes)
    (hr : R {p with ecn_marked := false} q)
    (hsame : ∀ e ∈ w.toList, e.1 = header.sequence.val → e.2.bytes = q.bytes) :
    ∃ out, seed_segment bank p = ok (.Ok (), out) ∧ Ordered out ∧
      Paired R (atFlow out p.flow) (w.insert header.sequence.val q).toList ∧
      ∀ other, other ≠ p.flow → atFlow out other = atFlow bank other := by
  let xs := atFlow bank p.flow
  let next := update header.sequence (some {p with ecn_marked := false}) xs
  refine ⟨update p.flow (some next) bank, ?_, update_ordered _ _ _ ho, ?_, ?_⟩
  · rw [seed_tcp bank p header hk ho (paired_order h)]
    cases hhit : lookup header.sequence (atFlow bank p.flow) with
    | none => rfl
    | some prior =>
      obtain ⟨e, he, hp, hs, _⟩ := paired_mem h (lookup_mem hhit)
      have heq : prior.size_bytes = p.size_bytes :=
        (UScalar.eq_equiv _ _).mpr (hs.trans ((hsame e he hp.symm).trans hb.symm))
      simp only [ite_eq_left heq]
      rfl
  · unfold atFlow
    rw [(update_spec _ _ _).2.1]
    exact paired_insert h header.sequence hb hr
  · intro other hne
    unfold atFlow
    rw [lookup_other p.flow other _ bank ho hne]

end TcpLedgerProof
