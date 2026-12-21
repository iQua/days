import Proof.Trees.Expand
import Proof.Trees.Heads
import Proof.Trees.Completion
import Proof.Collective.Identities

/-! From the executor crate's concrete adjacency vector to the compiler crate's
borrow of that vector, then through the call which chooses the collective ID.
The two Charon roots see the same Rust fields under different module names. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof

def asBranch (b : RustTrees.trees.Branch) : Branch := ⟨b.parent, b.children⟩

variable {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch}
    {pair : alloc.vec.Vec RustTrees.trees.Branch} {S : U64}

/-- Field-for-field transport at the crate boundary. -/
theorem shape_of_pair (hv : p.Valid) (hf : p.fits = true) (hp : PairOk p pair)
    (ha : key.algorithm = .TreeAllReduce) (hr : key.flow_count.val = p.ranks)
    (hc : c.val = p.channels) (hs : key.shape = some (.Trees c bs))
    (hb : bs.val = pair.val.map asBranch) : Shape p key c bs := by
  refine ⟨hv, hf, ha, hr, hc, hs, ?_⟩
  intro k r h
  obtain ⟨b, atB, up, down⟩ := hp.atRank k r h
  exact ⟨asBranch b, by rw [hb, List.getElem?_map, atB]; rfl, up, down⟩

/-- The profile determines every slot, including the padding. -/
theorem pair_unique (h : Shape p key c bs) (len : bs.val.length = 2 * p.ranks)
    (hp : PairOk p pair) : bs.val = pair.val.map asBranch := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * p.ranks
  · obtain ⟨k,r,hk,hr,eq⟩ : ∃ k r : Nat, k < 2 ∧ r < p.ranks ∧ i = k * p.ranks + r := by
      by_cases hsmall : i < p.ranks
      · exact ⟨0,i,by decide,hsmall,by simp⟩
      · exact ⟨1,i-p.ranks,by decide,by omega,by omega⟩
    obtain ⟨⟨a, xs⟩, h1, hup, hdown⟩ := h.atRank k r hr
    obtain ⟨⟨b, ys⟩, h2, vup, vdown⟩ := hp.atRank k r hr
    rw [Nat.mod_eq_of_lt hk] at h1 h2
    rw [eq, h1, List.getElem?_map, h2, Option.map_some]
    have e : a = b := (UScalar.eq_equiv _ _).mpr (hup.trans vup.symm)
    have es : xs.val.map (·.val) = ys.val.map (·.val) := hdown.trans vdown.symm
    have ea : xs.val = ys.val := by
      have := congrArg (List.map u32) es
      simpa [Function.comp_def, u32_of_val] using this
    have : xs = ys := Aeneas.Std.Array.ext xs ys ea
    rw [e, this]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map, hp.length]; omega)]

def stampOf (key : Key) (o d i : U64) : Stamp :=
  ⟨o, d, i, UScalar.cast .U32 key.flow_count⟩

theorem setup (h : Shape p key c bs) (hA : Admitted key S)
    (ht : S.val = p.total) (hc : key.chunk = .EqualRemainderLast) (o d i : U64) :
    Setup p key c bs (stampOf key o d i) S := by
  refine ⟨h, ?_, hA.sources.trans h.ranks, hA.bytes, ht, hc⟩
  have := (bounds h.fits).2.2.2.2.2.2.1
  simp only [stampOf]
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h.ranks]; scalar_tac), h.ranks]

def outcome : core.result.Result Flows Unit →
    core.result.Result Flows scenario.compile.identities.Unexpanded
  | .Ok f => .Ok f
  | .Err _ => .Err .Join

/-- The real collective call, including the selected layout, duplicate ordinal,
resolved entries and translation of both entry and internal addition overflow. -/
theorem call_refines {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (flows : Flows) (o d i : U64) (layout : Layout)
    (hL : GI.collective groups o = ok (key, layout))
    (R : scenario.compile.entries.AfterRanks)
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (h : Setup p key c bs (stampOf key o d i) S)
    (ent : Nat → core.result.Result Waits Unit)
    (hE : EntriesOk (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
      (RootsOf groups key R) p ent ())
    (room : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ res, scenario.compile.identities.collective GI groups flows key (o,d,i) = ok (outcome res) ∧
      Lowered p key S (stampOf key o d i) ent () (edges p) flows.val (vals res) := by
  obtain ⟨res, he, hrun⟩ := expand_refines h hE layout flows room
  refine ⟨res, ?_, hrun⟩
  obtain ⟨hn,hc,_,ht,_,_,hs,_⟩ := bounds h.fits
  have ha : ¬ (key.flow_count.val ≤ 1 ∨ S.val = 0) := by rw [h.ranks, h.total]; omega
  have hb : ¬ U32.max < key.flow_count.val := by rw [h.ranks, U32.max_eq]; omega
  rw [collective_call_spec GI groups flows key o d i S (total_bytes_eq key S h.bytes) R hR key layout hL,
    ite_eq_right ha, ite_eq_right hb]
  unfold stampOf at he
  rw [he, bind_ok]
  cases res <;> rfl

end TreeProof
