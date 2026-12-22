import Proof.Nvls.Exits

/-! Append precisely the sends and receipts of this rank in stripe
order. The insert flag controls both deduplication and accounting. A
checked addition can refuse exactly when the final sum cannot fit. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group nvlsPosition nvlsProfile sentAt receivedAt
  nvlsSentAt nvlsReceivedAt nvlsWidth)

variable {p : Profile} {a : Rail} {ord : String → U64} {P : Plan} {table : Table}

private def outgoing (p : Profile) (a : Rail) (nm : String) (r : Nat) (ks : List Nat) :=
  (ks.flatMap fun j => if r = p.head j then p.returns j else []).map fun e =>
    DependencySpec.Key.stage nm (nvlsPosition p a.width e)

private def incoming (p : Profile) (a : Rail) (nm : String) (r : Nat) (ks : List Nat) :=
  (ks.filterMap fun j => if r = p.head j then none else some (Action.deliver j r)).map fun e =>
    (DependencySpec.Key.stage nm (nvlsPosition p a.width e), (p.range e.index).2)

private def receipt (p : Profile) (a : Rail) (nm : String) (r j : Nat) :=
  (label p a nm j (NvlsSpec.step (p.head j) r),(p.range j).2)

private theorem head_out (h : p.valid = true) (a : Rail) (nm : String) {r j : Nat}
    (eq : r = p.head j) (ks : List Nat) :
    outgoing p a nm r (j::ks) = (List.range' 1 (p.ranks-1)).map (label p a nm j) ++
      outgoing p a nm r ks := by
  unfold outgoing
  rw [List.flatMap_cons,ite_eq_left eq,List.map_append,returns_in_order h]

private theorem peer_in (p : Profile) (a : Rail) (nm : String) {r j : Nat}
    (ne : r ≠ p.head j) (ks : List Nat) :
    incoming p a nm r (j::ks) = receipt p a nm r j :: incoming p a nm r ks := by
  unfold incoming
  rw [List.filterMap_cons,ite_eq_right ne]
  rfl

private theorem foldL_append (d : Bool) (l a b : List DKey) :
    foldL d l (a ++ b) = foldL d (foldL d l a) b := by
  induction a generalizing l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,foldL,ih]

private def loop (o : U64) (n : U32) (t : Table) (r : U32) (d : Bool) (j : U32) (w : Waits) :=
  scenario.compile.nvls.completion_loop r d w.1 w.2.1 w.2.2 t o o n j

private theorem loop_spec (h : p.valid = true) (pl : Placed p a table)
    (inj : Inj ord (KeyOk P)) (nm : String) (n r : U32)
    (hn : n.val = p.ranks) (d : Bool) (k : Nat) (j : U32) (count : j.val + k = p.stripes)
    (own : StOk P (outgoing p a nm r.val (List.range' j.val k),
      incoming p a nm r.val (List.range' j.val k)))
    (st : St) (w : Waits) (rel : Rel ord st w) (good : StOk P st)
    (roomL : (foldL d st.1 (outgoing p a nm r.val (List.range' j.val k))).length + 1 < Usize.max)
    (roomI : (foldI d st.2 (incoming p a nm r.val (List.range' j.val k))).length + 1 < Usize.max) :
    ∃ res, loop (ord nm) n table r d j w = ok res ∧
      Out ord (foldL d st.1 (outgoing p a nm r.val (List.range' j.val k)),
        foldI d st.2 (incoming p a nm r.val (List.range' j.val k))) res := by
  have sk := pl.stripes
  induction k generalizing j st w with
  | zero =>
    have stop : ¬ j < table.stripes := by scalar_tac
    rw [loop,scenario.compile.nvls.completion_loop.eq_def,ite_eq_right stop]
    exact ⟨_,rfl,out_ok rel⟩
  | succ k ih =>
    have hj : j.val < p.stripes := by omega
    have lt : j < table.stripes := by scalar_tac
    obtain ⟨s,read,atSlot⟩ := pl.read j hj
    obtain ⟨j',inc,jv⟩ := next_word hj (by have := stripes_bound h; omega)
    have startI : st.2.length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldI_prefix _ _ _).length_le 1) roomI
    rw [loop,scenario.compile.nvls.completion_loop.eq_def,ite_eq_left lt]
    simp only [lift,bind_ok,read]
    rw [List.range'_succ,← jv] at own roomL roomI ⊢
    by_cases head : r.val = p.head j.val
    · have same : r = s.head := UScalar.eq_of_val_eq (head.trans atSlot.head.symm)
      have inEq : incoming p a nm r.val (j.val::List.range' j'.val k) =
          incoming p a nm r.val (List.range' j'.val k) := by
        unfold incoming
        rw [List.filterMap_cons,ite_eq_left head]
      rw [head_out h a nm head,inEq] at own ⊢
      rw [head_out h a nm head,foldL_append] at roomL
      rw [inEq] at roomI
      rw [foldL_append,ite_eq_left same]
      have use : ∀ u ∈ (List.range' 1 (p.ranks-1)).map (label p a nm j.val), KeyOk P u :=
        fun u hu => own.1 u (List.mem_append_left _ hu)
      have rest : StOk P (outgoing p a nm r.val (List.range' j'.val k),
          incoming p a nm r.val (List.range' j'.val k)) :=
        ⟨fun u hu => own.1 u (List.mem_append_right _ hu),own.2⟩
      have low := ranks_two h
      have one : (1#u32).val = 1 := rfl
      obtain ⟨l,insert,keys⟩ := sent_spec h atSlot inj nm n hn d (p.ranks-1) 1#u32
        (by omega) (by rw [one];exact use) w.1 st.1 rel.1 good.1 (by
          rw [one]
          exact lt_of_le_of_lt (Nat.add_le_add_right (foldL_prefix _ _ _).length_le 1) roomL)
      rw [one] at keys
      unfold mark at insert
      simp only [scenario.compile.nvls.sent,insert,bind_ok,inc]
      exact ih j' (by omega) rest (_,st.2) (l,w.2) ⟨keys,rel.2⟩
        ⟨foldL_ok d _ _ good.1 use,good.2⟩ roomL roomI
    · have diff : r ≠ s.head := by rw [ne_eq,UScalar.eq_equiv,atSlot.head]; exact head
      have outEq : outgoing p a nm r.val (j.val::List.range' j'.val k) =
          outgoing p a nm r.val (List.range' j'.val k) := by
        unfold outgoing
        rw [List.flatMap_cons,ite_eq_right head,List.nil_append]
      rw [outEq,peer_in p a nm head] at own ⊢
      rw [outEq] at roomL
      rw [peer_in p a nm head,foldI] at roomI
      rw [foldI,ite_eq_right diff]
      let m := receipt p a nm r.val j.val
      have known := own.2 m.1 (List.mem_map_of_mem List.mem_cons_self)
      have rest : StOk P (outgoing p a nm r.val (List.range' j'.val k),
          incoming p a nm r.val (List.range' j'.val k)) :=
        ⟨own.1,fun u hu => own.2 u (List.mem_cons_of_mem _ hu)⟩
      obtain ⟨i,step,iv⟩ := step_refines s.head r
      have key := label_eq atSlot ord nm n i
      rw [atSlot.head] at iv
      rw [iv] at key
      change _ = ok (toR ord m.1) at key
      simp only [scenario.compile.nvls.deliver,mark,bind_ok] at key
      obtain ⟨fresh,ib,ii,hf,ki⟩ := insert_toR inj w.2.1 (st.2.map Prod.fst)
        rel.2.1 good.2 m.1 known d (by simpa using startI)
      rw [← insI_keys] at ki
      simp only [step,scenario.compile.nvls.deliver,bind_ok,key,ii,uncurry_apply_pair]
      have okNew : StOk P (st.1,insI d st.2 m) :=
        ⟨good.1,foldI_ok d [m] st.2 good.2 (by simpa using known)⟩
      by_cases freshKey : fresh = true
      · have size_eq : s.chunk.2.val = m.2 := congrArg Prod.snd atSlot.part
        have sum : isum (insI d st.2 m) = w.2.2.val + s.chunk.2.val := by
          rw [insI_fresh _ _ _ (hf.mp freshKey),rel.2.2,size_eq]
          simp [isum]
        rw [ite_eq_left freshKey,show s.chunk = (s.chunk.1,s.chunk.2) from rfl]
        simp only [uncurry_apply_pair]
        obtain ⟨fits,over⟩ := add_spec w.2.2 s.chunk.2
        by_cases small : w.2.2.val + s.chunk.2.val ≤ U64.max
        · obtain ⟨b,add,bv⟩ := fits small
          simp only [add,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc]
          exact ih j' (by omega) rest (st.1,insI d st.2 m) (w.1,ib,b)
            ⟨rel.1,ki,bv.trans sum.symm⟩ okNew roomL roomI
        · have exceeds : U64.max < isum (foldI d (insI d st.2 m)
              (incoming p a nm r.val (List.range' j'.val k))) :=
            lt_of_lt_of_le (by rw [sum]; omega) (isum_prefix (foldI_prefix _ _ _))
          simp only [over (by omega),core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨.Err (),by simp,fun h => False.elim ((not_le.mpr exceeds) h),fun _ => rfl⟩
      · have old : d = true ∧ m.1 ∈ st.2.map Prod.fst := by
          by_contra unused; exact freshKey (hf.mpr unused)
        rw [ite_eq_right freshKey,inc,bind_ok]
        exact ih j' (by omega) rest (st.1,insI d st.2 m) (w.1,ib,w.2.2) ⟨rel.1,ki,by
          change w.2.2.val = isum (insI d st.2 m)
          rw [insI_stale _ _ _ old,rel.2.2]⟩ okNew roomL roomI

theorem completion_spec {q : Group} {C : CollectiveSpec.Collective} {key : Key} {S : U64}
    (h : Shape p a key) (ha : C.algorithm = .nvls) (_hs : key.traffic.termination = .Bytes S)
    (_hn : C.n = p.ranks) (_ht : S.val = p.total)
    (prof : nvlsProfile C = p ∧ nvlsWidth C = a.width) : NvlsCompletion q C key := by
  refine ⟨by rw [prof.1]; exact h.valid,by rw [prof.1,prof.2]; exact h.bound,?_⟩
  intro _ ord P inj r _ own d st w rel good roomL roomI
  obtain ⟨t,plan,pl⟩ := h.plan
  have cast : (UScalar.cast .U32 key.flow_count).val = p.ranks := by
    have hi := rank_bound h.valid
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h.ranks]; scalar_tac),h.ranks]
  simp only [OwnOk,sentAt,receivedAt,ha,prof.1,prof.2,nvlsSentAt,nvlsReceivedAt,
    Profile.sends,Profile.receipts,List.range_eq_range'] at own roomL roomI ⊢
  have result := loop_spec h.valid pl inj q.name (UScalar.cast .U32 key.flow_count)
    r cast d p.stripes 0#u32 (by simp) own st w rel good roomL roomI
  obtain ⟨l,i,b⟩ := w
  simp only [scenario.compile.nvls.completion,plan,bind_ok,lift]
  exact result

end NvlsCompiler
