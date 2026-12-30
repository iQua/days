import Proof.Broadcast.Waits
import Proof.Collective.Follow

/-! Completion at one rank of a named broadcast. The terminal can vary
between channels. Local and inbound keys are inserted independently,
and only fresh receipts increase the checked byte sum. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (Plan Group broadcastPosition broadcastProfile sentAt receivedAt
  broadcastSentAt broadcastReceivedAt)

variable {p : Profile} {ord : String → U64} {P : Plan}

private def mark (o : U64) (n : U32) : Stamp := ⟨o,0#u64,o,n⟩

private def label (nm : String) (e : Edge) : DKey := .stage nm (broadcastPosition e)

private theorem label_eq (ord : String → U64) (nm : String) (n k r j : U32) :
    scenario.compile.broadcast.key (mark (ord nm) n) k r j =
      ok (toR ord (label nm ⟨k.val,r.val,j.val⟩)) := by
  simp [scenario.compile.broadcast.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key,scenario.compile.broadcast.position,
    toR,label,broadcastPosition,phaseOf,mark,u32_of_val]

private def outgoing (p : Profile) (nm : String) (k r : Nat) :=
  (sent p k r).toList.map (label nm)

private def item (p : Profile) (nm : String) (e : Edge) := (label nm e,(e.chunk p).2)

private def incoming (p : Profile) (nm : String) (k r : Nat) :=
  (received p k r).toList.map (item p nm)

private def localKeys (p : Profile) (nm : String) (r : Nat) (ks : List Nat) :=
  (ks.filterMap fun k => sent p k r).map (label nm)

private def inboundKeys (p : Profile) (nm : String) (r : Nat) (ks : List Nat) :=
  (ks.filterMap fun k => received p k r).map (item p nm)

private theorem local_next (nm : String) (r k a : Nat) :
    localKeys p nm r (List.range' k (a+1)) =
      outgoing p nm k r ++ localKeys p nm r (List.range' (k+1) a) := by
  simp only [localKeys,outgoing,List.range'_succ,List.filterMap_cons]
  cases sent p k r <;> rfl

private theorem inbound_next (nm : String) (r k a : Nat) :
    inboundKeys p nm r (List.range' k (a+1)) =
      incoming p nm k r ++ inboundKeys p nm r (List.range' (k+1) a) := by
  simp only [inboundKeys,incoming,List.range'_succ,List.filterMap_cons]
  cases received p k r <;> rfl

private def visitLocal (o : U64) (n k r dist : U32) (send d : Bool) (l : PKeys) :
    Result PKeys := do
  if send then
    let j ← dist + 1#u32
    let sk ← scenario.compile.broadcast.key (mark o n) k r j
    let (_, l') ← scenario.compile.entries.insert l sk d
    ok l'
  else ok l

private theorem visitLocal_spec (hv : p.valid = true) (inj : Inj ord (KeyOk P))
    (nm : String) (n k r dist : U32) (hr : r.val < p.ranks)
    (hd : dist.val = distance (p.ring k.val) p.ranks p.root r.val)
    (d : Bool) (st : St) (w : Waits) (rel : Rel ord st w) (good : StOk P st)
    (known : ∀ u ∈ outgoing p nm k.val r.val, KeyOk P u)
    (room : st.1.length + 1 < Usize.max) :
    ∃ l, visitLocal (ord nm) n k r dist
        (decide (successor (p.ring k.val) p.ranks r.val ≠ p.root)) d w.1 = ok l ∧
      Rel ord (foldL d st.1 (outgoing p nm k.val r.val),st.2) (l,w.2) := by
  by_cases stop : successor (p.ring k.val) p.ranks r.val = p.root
  · refine ⟨w.1,by simp [visitLocal,stop],?_⟩
    simpa [outgoing,sent,stop,foldL] using rel
  obtain ⟨j,add,jv⟩ := next_word (x := dist)
    (by rw [hd]; exact distance_lt _ _ hr) (rank_bound hv)
  let u := label nm ⟨k.val,r.val,j.val⟩
  have one : outgoing p nm k.val r.val = [u] := by simp [outgoing,sent,stop,u,jv,hd]
  rw [one] at known ⊢
  obtain ⟨_,l,ins,_,keys⟩ := insert_toR inj w.1 st.1 rel.1 good.1 u
    (known _ List.mem_cons_self) d room
  refine ⟨l,?_,keys,rel.2⟩
  have key := label_eq ord nm n k r j
  unfold u at ins
  simp only [visitLocal,decide_eq_true stop,↓reduceIte,add,key,ins,bind_ok,uncurry_apply_pair]

private abbrev Run := Result (core.result.Result Waits Unit)

private def visitInbound (key : Key) (o : U64) (n c k r root prev dist : U32)
    (d : Bool) (w : Waits) (next : Waits → Run) : Run := do
  if r != root then
    let sk ← scenario.compile.broadcast.key (mark o n) k prev dist
    let (fresh, i) ← scenario.compile.entries.insert w.2.1 sk d
    if fresh then
      let total ← scenario.compile.stages.total_bytes key
      let c' ← lift (UScalar.cast .U64 c)
      let k' ← lift (UScalar.cast .U64 k)
      let (_, size) ← scenario.compile.stages.collective_chunk_bounds total c' k'
      let sum ← scenario.compile.entries.add w.2.2 size
      let cf ← core.result.Result.Insts.CoreOpsTry.branch sum
      match cf with
      | core.ops.control_flow.ControlFlow.Continue bytes => next (w.1,i,bytes)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Waits (core.convert.FromSame scenario.compile.entries.Overflow) residual
    else next (w.1,i,w.2.2)
  else next w

private theorem visitInbound_spec {key : Key} {S : U64}
    (inj : Inj ord (KeyOk P)) (nm : String) (n c k r root prev dist : U32)
    (hc : c.val = p.rings.length) (hk : k.val < p.rings.length)
    (rt : root.val = p.root) (pv : prev.val = predecessor (p.ring k.val) p.ranks r.val)
    (hd : dist.val = distance (p.ring k.val) p.ranks p.root r.val)
    (hs : key.traffic.termination = .Bytes S) (ht : S.val = p.total)
    (d : Bool) (st : St) (w : Waits) (rel : Rel ord st w) (good : StOk P st)
    (known : ∀ u ∈ (incoming p nm k.val r.val).map Prod.fst, KeyOk P u)
    (room : st.2.length + 1 < Usize.max) (next : Waits → Run) (last : St)
    (pref : foldI d st.2 (incoming p nm k.val r.val) <+: last.2)
    (step : ∀ w', Rel ord (st.1,foldI d st.2 (incoming p nm k.val r.val)) w' →
      ∃ res, next w' = ok res ∧ Out ord last res) :
    ∃ res, visitInbound key (ord nm) n c k r root prev dist d w next = ok res ∧
      Out ord last res := by
  by_cases first : r.val = p.root
  · have eq : r = root := UScalar.eq_of_val_eq (first.trans rt.symm)
    simp only [incoming,received,first,↓reduceIte,Option.toList_none,List.map_nil,foldI] at step
    simpa [visitInbound,eq] using step w rel
  have ne : (r != root) = true := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv,rt]; exact first
  let m := item p nm ⟨k.val,prev.val,dist.val⟩
  have one : incoming p nm k.val r.val = [m] := by simp [incoming,received,first,m,pv,hd]
  rw [one] at known step pref
  simp only [foldI] at pref
  have recv := label_eq ord nm n k prev dist
  change scenario.compile.broadcast.key _ _ _ _ = ok (toR ord m.1) at recv
  obtain ⟨fresh,ib,ii,iffFresh,ki⟩ := insert_toR inj w.2.1 (st.2.map Prod.fst)
    rel.2.1 good.2 m.1 (known _ (List.mem_map_of_mem List.mem_cons_self)) d (by simpa using room)
  rw [← insI_keys] at ki
  simp only [visitInbound,ne,↓reduceIte,recv,ii,bind_ok,uncurry_apply_pair]
  by_cases entered : fresh = true
  · obtain ⟨off,size,chunk,pair⟩ := stripe_refines S c k (by rwa [hc])
    have size_eq : size.val = m.2 := by
      rw [hc,ht] at pair
      exact congrArg Prod.snd pair
    have sum : isum (insI d st.2 m) = w.2.2.val + size.val := by
      rw [insI_fresh _ _ _ (iffFresh.mp entered),rel.2.2,size_eq]
      simp [isum]
    simp only [entered,↓reduceIte,total_bytes_eq key S hs,lift,chunk,bind_ok,uncurry_apply_pair]
    obtain ⟨fits,over⟩ := add_spec w.2.2 size
    by_cases small : w.2.2.val + size.val ≤ U64.max
    · obtain ⟨bytes,add,bv⟩ := fits small
      simp only [add,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      exact step (w.1,ib,bytes) ⟨rel.1,ki,bv.trans sum.symm⟩
    · have exceeds : U64.max < isum last.2 :=
        lt_of_lt_of_le (by rw [sum]; omega) (isum_prefix pref)
      simp only [over (by omega),core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨.Err (),by simp,fun h => False.elim ((not_le.mpr exceeds) h),fun _ => rfl⟩
  · have already : d = true ∧ m.1 ∈ st.2.map Prod.fst := by
      by_contra h; exact entered (iffFresh.mpr h)
    simp only [entered]
    exact step (w.1,ib,w.2.2) ⟨rel.1,ki,by
      change w.2.2.val = isum (insI d st.2 m)
      rw [insI_stale _ _ _ already,rel.2.2]⟩

private theorem foldL_append (d : Bool) (l a b : List DKey) :
    foldL d l (a ++ b) = foldL d (foldL d l a) b := by
  induction a generalizing l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,foldL,ih]

private theorem foldI_append (d : Bool) (l a b : List (DKey × Nat)) :
    foldI d l (a ++ b) = foldI d (foldI d l a) b := by
  induction a generalizing l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,foldI,ih]

private def loop (key : Key) (o : U64) (n root c : U32)
    (lanes : Slice Channel) (r : U32) (d : Bool) (k : U32) (w : Waits) : Run :=
  scenario.compile.broadcast.completion_loop key.issue_order key.algorithm key.flow_count key.sources
    key.sinks key.priority key.traffic key.name key.after key.shape key.chunk key.rendezvous r d w.1 w.2.1 w.2.2
    root lanes c o o n k

private theorem loop_spec {key : Key} {S : U64} {lanes : Slice Channel} {root c : U32}
    (hv : p.valid = true) (ch : Channels p lanes) (rt : root.val = p.root)
    (hc : c.val = p.rings.length) (hs : key.traffic.termination = .Bytes S) (ht : S.val = p.total)
    (inj : Inj ord (KeyOk P)) (nm : String) (n r : U32)
    (hn : n.val = p.ranks) (hr : r.val < p.ranks) (d : Bool)
    (a : Nat) (k : U32) (ha : k.val + a = p.rings.length)
    (own : StOk P (localKeys p nm r.val (List.range' k.val a),
      inboundKeys p nm r.val (List.range' k.val a)))
    (st : St) (w : Waits) (rel : Rel ord st w) (good : StOk P st)
    (roomL : (foldL d st.1 (localKeys p nm r.val (List.range' k.val a))).length + 1 < Usize.max)
    (roomI : (foldI d st.2 (inboundKeys p nm r.val (List.range' k.val a))).length + 1 < Usize.max) :
    ∃ res, loop key (ord nm) n root c lanes r d k w = ok res ∧
      Out ord (foldL d st.1 (localKeys p nm r.val (List.range' k.val a)),
        foldI d st.2 (inboundKeys p nm r.val (List.range' k.val a))) res := by
  induction a generalizing k st w with
  | zero =>
    have stop : ¬ k < c := by scalar_tac
    rw [loop,scenario.compile.broadcast.completion_loop.eq_def,ite_eq_right stop]
    exact ⟨_,rfl,out_ok rel⟩
  | succ a ih =>
    have hk : k.val < p.rings.length := by omega
    have lt : k < c := by scalar_tac
    obtain ⟨peer,prev,dist,hop,pv,qv,dv⟩ := hop_refines hv ch hn rt hk hr
    obtain ⟨j,inc,jv⟩ := next_word hk (channel_bound hv)
    have startL : st.1.length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldL_prefix _ _ _).length_le 1) roomL
    have startI : st.2.length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldI_prefix _ _ _).length_le 1) roomI
    rw [local_next,inbound_next] at own ⊢
    rw [local_next,foldL_append] at roomL
    rw [inbound_next,foldI_append] at roomI
    rw [foldL_append,foldI_append]
    have outOk : ∀ u ∈ outgoing p nm k.val r.val, KeyOk P u :=
      fun u hu => own.1 u (List.mem_append_left _ hu)
    have inOk : ∀ u ∈ (incoming p nm k.val r.val).map Prod.fst, KeyOk P u := by
      intro u hu
      apply own.2 u
      rw [List.map_append]; exact List.mem_append_left _ hu
    have rest : StOk P (localKeys p nm r.val (List.range' j.val a),
        inboundKeys p nm r.val (List.range' j.val a)) := by
      rw [jv]
      constructor
      · exact fun u hu => own.1 u (List.mem_append_right _ hu)
      · intro u hu
        apply own.2 u
        rw [List.map_append]; exact List.mem_append_right _ hu
    let next (w' : Waits) : Run := do
      let j' ← k + 1#u32
      loop key (ord nm) n root c lanes r d j' w'
    obtain ⟨l,scan,keys⟩ := visitLocal_spec hv inj nm n k r dist hr dv d st w rel good outOk startL
    have step : loop key (ord nm) n root c lanes r d k w =
        visitInbound key (ord nm) n c k r root prev dist d (l,w.2) next := by
      rw [loop,scenario.compile.broadcast.completion_loop.eq_def]
      simp only [lt,↓reduceIte,hop,bind_ok,uncurry_apply_pair,forwards_refines,pv,rt]
      unfold visitLocal mark at scan
      rw [scan,bind_ok]
      rfl
    rw [step]
    have local_ok := foldL_ok d _ _ good.1 outOk
    refine visitInbound_spec inj nm n c k r root prev dist hc hk rt qv dv hs ht d
      (_,st.2) _ keys ⟨local_ok,good.2⟩ inOk startI next _ (foldI_prefix _ _ _) ?_
    intro w' rel'
    simp only [next,inc,bind_ok]
    rw [← jv] at roomL roomI ⊢
    exact ih j (by omega) rest _ w' rel'
      ⟨local_ok,foldI_ok d _ _ good.2 inOk⟩ roomL roomI

theorem completion_spec {q : Group} {C : CollectiveSpec.Collective} {key : Key} {S : U64}
    (h : Shape p key) (ha : C.algorithm = .broadcast) (hs : key.traffic.termination = .Bytes S)
    (hn : C.n = p.ranks) (ht : S.val = p.total) (prof : broadcastProfile C = p) :
    BroadcastCompletion q C key := by
  refine ⟨by rw [prof]; exact h.valid,?_⟩
  intro _ ord P inj r hr own d st w rel good roomL roomI
  obtain ⟨root,lanes,plan,rt,ch⟩ := h.plan
  obtain ⟨c,count,cv⟩ := channels_refines h.valid ch
  have cast : (UScalar.cast .U32 key.flow_count).val = p.ranks := by
    have hi := rank_bound h.valid
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h.ranks]; scalar_tac),h.ranks]
  rw [hn] at hr
  simp only [OwnOk,sentAt,receivedAt,ha,prof,broadcastSentAt,broadcastReceivedAt,
    sends,receipts,List.range_eq_range'] at own roomL roomI ⊢
  have result := loop_spec h.valid ch rt cv hs ht inj q.name (UScalar.cast .U32 key.flow_count)
    r cast hr d p.rings.length 0#u32 (by simp) own st w rel good roomL roomI
  obtain ⟨l,i,b⟩ := w
  simp only [scenario.compile.broadcast.completion,plan,count,bind_ok,uncurry_apply_pair,lift]
  exact result

end BroadcastCompiler
