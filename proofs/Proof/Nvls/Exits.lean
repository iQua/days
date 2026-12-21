import Proof.Nvls.Geometry
import Proof.Collective.Follow

/-! At the owning rank the multicast keys are consecutive in nonhead
order. At other ranks the only exit for this stripe is one receipt. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group nvlsPosition nvlsProfile sentAt receivedAt
  nvlsSentAt nvlsReceivedAt nvlsWidth)

variable {p : Profile} {a : Rail} {ord : String → U64} {P : Plan} {j : Nat}
    {s : Slot} {table : Table}

theorem Placed.read (h : Placed p a table) (k : U32) (hk : k.val < p.stripes) :
    ∃ slot, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Slot)
      table.slots (UScalar.cast .Usize k) = ok slot ∧ At p a k.val slot := by
  obtain ⟨slot,read,eq⟩ := success (alloc.vec.Vec.index_usize_spec table.slots
    (UScalar.cast .Usize k) (by rw [U32.cast_Usize_val_eq, alloc.vec.Vec.length,h.count]; exact hk))
  refine ⟨slot,read,?_⟩
  simp only [eq,U32.cast_Usize_val_eq]
  exact h.slots _ _

theorem next_word {x : U32} {bound : Nat} (lo : x.val < bound) (hi : bound < 2^32) :
    ∃ y : U32, x + 1#u32 = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y,call,value⟩ := success (U32.add_spec (x := x) (y := 1#u32) (by scalar_tac))
  exact ⟨y,call,value⟩

theorem steps_in_order (n h : Nat) (hh : h < n) :
    (peers n h).map (NvlsSpec.step h) = List.range' 1 (n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lt : h < n
    · rw [show peers (n+1) h = peers n h ++ [n] by
        simp [peers,List.range_succ,show n ≠ h by omega]]
      rw [List.map_append,ih lt,List.map_singleton,NvlsSpec.step,ite_eq_right (by omega)]
      rw [Nat.add_sub_cancel,show n = n-1+1 by omega,List.range'_concat]
      simp [show 1 + (n-1) = n by omega]; omega
    · have eq : h = n := by omega
      subst h
      have keep : ∀ i ∈ List.range n, (i != n) = true :=
        fun _ hi => bne_iff_ne.mpr (Nat.ne_of_lt (List.mem_range.mp hi))
      rw [peers,List.range_succ,List.filter_append,List.filter_eq_self.mpr keep]
      simp only [bne_self_eq_false,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true,
        List.filter_nil,List.append_nil,Nat.add_sub_cancel]
      have same : (List.range n).map (NvlsSpec.step n) = (List.range n).map Nat.succ :=
        List.map_congr_left fun i hi => by rw [NvlsSpec.step,ite_eq_left (List.mem_range.mp hi)]
      rw [same]
      apply List.ext_getElem (by simp)
      intro i _ _
      simp [Nat.add_comm]

def mark (o : U64) (n : U32) : Stamp :=
  { collective := o, duplicate_ordinal := 0#u64, collective_id := o, group_size := n }

def label (p : Profile) (a : Rail) (nm : String) (j step : Nat) : DKey :=
  .stage nm ⟨.broadcast,a.width + j,p.head j,step⟩

theorem label_eq (hs : At p a j s) (ord : String → U64) (nm : String) (n i : U32) :
    (do let pos ← scenario.compile.nvls.deliver s i
        scenario.compile.nvls.key (mark (ord nm) n) pos) =
      ok (toR ord (label p a nm j i.val)) := by
  simp [scenario.compile.nvls.key,scenario.compile.nvls.deliver,
    toR,label,phaseOf,mark,← hs.channel,← hs.head,u32_of_val]

theorem returns_in_order (h : p.valid = true) (a : Rail) (nm : String) (j : Nat) :
    ((p.returns j).map fun e => DependencySpec.Key.stage nm (nvlsPosition p a.width e)) =
    (List.range' 1 (p.ranks-1)).map (label p a nm j) := by
  rw [← steps_in_order _ _ (head_lt h j),Profile.returns,List.map_map,List.map_map]
  rfl

theorem sent_spec (h : p.valid = true) (hs : At p a j s)
    (inj : Inj ord (KeyOk P)) (nm : String) (n : U32) (hn : n.val = p.ranks)
    (d : Bool) (k : Nat) (i : U32) (hi : i.val + k = p.ranks)
    (own : ∀ t ∈ (List.range' i.val k).map (label p a nm j), KeyOk P t)
    (l : PKeys) (L : List DKey) (rel : keysOf l = L.map (toR ord))
    (good : ∀ t ∈ L, KeyOk P t)
    (room : (foldL d L ((List.range' i.val k).map (label p a nm j))).length + 1 < Usize.max) :
    ∃ out, scenario.compile.nvls.sent_loop (mark (ord nm) n) s d l i = ok out ∧
      keysOf out = (foldL d L ((List.range' i.val k).map (label p a nm j))).map (toR ord) := by
  induction k generalizing i l L with
  | zero =>
    have stop : ¬ i < n := by scalar_tac
    rw [scenario.compile.nvls.sent_loop.eq_def]
    simp [mark,stop,rel,foldL]
  | succ k ih =>
    have lt : i < n := by scalar_tac
    have room' : L.length + 1 < Usize.max :=
      lt_of_le_of_lt (Nat.add_le_add_right (foldL_prefix _ _ _).length_le 1) room
    simp only [List.range'_succ,List.map_cons,foldL] at own room ⊢
    have here := own _ List.mem_cons_self
    obtain ⟨fresh,l',ins,_,ks⟩ := insert_toR inj l L rel good _ here d room'
    obtain ⟨i',inc,iv⟩ := next_word (x := i) (by omega : i.val < p.ranks) (rank_bound h)
    have known : ∀ u ∈ insL d L (label p a nm j i.val), KeyOk P u := by
      intro u hu
      rcases mem_insL hu with mem | rfl
      · exact good u mem
      · exact here
    have rest : ∀ u ∈ (List.range' i'.val k).map (label p a nm j), KeyOk P u := by
      rw [iv]; exact fun u hu => own u (List.mem_cons_of_mem _ hu)
    rw [← iv] at room ⊢
    obtain ⟨out,call,eq⟩ := ih i' (by omega) rest l' _ ks known room
    refine ⟨out,?_,eq⟩
    rw [scenario.compile.nvls.sent_loop.eq_def,ite_eq_left (show i < (mark (ord nm) n).group_size from lt)]
    have key := label_eq hs ord nm n i
    simp only [scenario.compile.nvls.deliver,bind_ok] at key
    simp only [scenario.compile.nvls.deliver,bind_ok,key,ins,uncurry_apply_pair,inc,call]

end NvlsCompiler
