import Proof.Dispatch.TcpJoins

/-! # The shared ledger of sent TCP segments

`tcp_sent_segments` is one table for the whole run, keyed by flow. A host's row
reads the entries of the flows that it sends. Each operation of the ledger
changes the entries of one flow only (`Aside`), so a host that does not send that
flow keeps its row. `Ordered` says that the table is sorted by flow. The new
table is sorted, and every operation keeps it. -/

namespace DispatchProof.TcpLedger

open Aeneas Aeneas.Std Result RustTime
open Completion TcpSend

variable {V : Type}

private theorem compared (a b : event.FlowId) :
    event.FlowId.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) := by
  simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

/-- The entries are in ascending order of their flows. -/
def Ordered (es : List (event.FlowId × V)) : Prop := es.Pairwise (·.1.val < ·.1.val)

/-- `fs` and `es` have the same entries for every flow but `flow`. -/
def Aside (flow : event.FlowId) (es fs : List (event.FlowId × V)) : Prop :=
  ∀ keep : event.FlowId → Bool, keep flow = false → fs.filter (keep ·.1) = es.filter (keep ·.1)

theorem Aside.refl (flow : event.FlowId) (es : List (event.FlowId × V)) : Aside flow es es :=
  fun _ _ => rfl

theorem Aside.trans {flow : event.FlowId} {es fs gs : List (event.FlowId × V)} (one : Aside flow es fs)
    (two : Aside flow fs gs) : Aside flow es gs :=
  fun keep off => (two keep off).trans (one keep off)

/-- `split` finds the flow's entry, or there is none. -/
private theorem split (k : event.FlowId) (es : List (event.FlowId × V)) :
    (Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok none ∧ ∀ e ∈ es, e.1.val ≠ k.val) ∨
    ∃ before w after, Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es =
      ok (some (before, k, w, after)) ∧ es = before ++ (k, w) :: after := by
  induction es with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k.val = t.val
    · obtain rfl : k = t := UScalar.eq_of_val_eq eq
      refine .inr ⟨[], w, es, ?_, rfl⟩
      simp only [Entries.split, bind_ok, compared, Nat.compare_eq_eq.mpr]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (Nat.compare_eq_eq.mp h)
      rcases ih with ⟨run, absent⟩ | ⟨before, v, after, run, rfl⟩
      · refine .inl ⟨?_, ?_⟩
        · simp only [Entries.split, bind_ok, compared, run]
        · intro e mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact fun h => eq h.symm
          · exact absent e mem
      · refine .inr ⟨(t, w) :: before, v, after, ?_, rfl⟩
        simp only [Entries.split, bind_ok, compared, run]

/-- `cut` separates the smaller flows from the others. -/
private theorem cut (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.cut ok event.FlowId.Insts.CoreCmpOrd.cmp k es =
      ok (es.filter (·.1.val < k.val), es.filter (k.val ≤ ·.1.val)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Entries.cut, bind_ok, compared, ih, List.filter_cons]
    rcases Nat.lt_trichotomy k.val e.1.val with less | eq | more
    · rw [Nat.compare_eq_lt.mpr less]
      simp [Nat.not_lt.mpr less.le, less.le]
    · rw [Nat.compare_eq_eq.mpr eq]
      simp [eq]
    · rw [Nat.compare_eq_gt.mpr more]
      simp [more, Nat.not_le.mpr more]

/-- In a sorted table the smaller flows come first. -/
private theorem parts {k : event.FlowId} {es : List (event.FlowId × V)} (sorted : Ordered es) :
    es.filter (·.1.val < k.val) ++ es.filter (k.val ≤ ·.1.val) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    by_cases less : e.1.val < k.val
    · simp only [List.filter_cons, less, decide_true, ite_true, Nat.not_le.mpr less, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, ih rest]
    · have none : es.filter (·.1.val < k.val) = [] := List.filter_eq_nil_iff.mpr fun x mem => by
        have := first x mem; simp only [decide_eq_true_eq]; omega
      have all : es.filter (k.val ≤ ·.1.val) = es := List.filter_eq_self.mpr fun x mem => by
        have := first x mem; simp only [decide_eq_true_eq]; omega
      simp only [List.filter_cons, less, decide_false, Bool.false_eq_true, ite_false, Nat.not_lt.mp less,
        decide_true, ite_true, none, all, List.nil_append]

private theorem swapped {flow : event.FlowId} {before after : List (event.FlowId × V)} (v w : V) :
    Aside flow (before ++ (flow, v) :: after) (before ++ (flow, w) :: after) := fun keep off => by
  simp [List.filter_cons, off]

private theorem ordered_swap {flow : event.FlowId} {before after : List (event.FlowId × V)} {v : V} (w : V)
    (sorted : Ordered (before ++ (flow, v) :: after)) : Ordered (before ++ (flow, w) :: after) := by
  unfold Ordered at *
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at *
  obtain ⟨one, ⟨two, three⟩, four⟩ := sorted
  refine ⟨one, ⟨two, three⟩, fun a mem b inside => ?_⟩
  rcases inside with rfl | inside
  · exact four a mem (flow, v) (.inl rfl)
  · exact four a mem b (.inr inside)

/-! ## The shipped operations -/

abbrev Table := alloc.collections.btree.map.BTreeMap event.FlowId
  (alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global) alloc.alloc.Global

/-- **`queue_or_default`** lends one flow's segments. The write-back changes that
    flow's entry only. -/
theorem lends {l : Table} {flow : event.FlowId} {q back} (sorted : Ordered l.entries)
    (run : ledger.queue_or_default l flow = ok (q, back)) :
    ∀ q', Aside flow l.entries (back q').entries ∧ Ordered (back q').entries := by
  change alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    l flow = _ at run
  unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    alloc.collections.btree.map.BTreeMap.entry at run
  rcases split flow l.entries with ⟨look, absent⟩ | ⟨before, w, after, look, eq⟩
  · simp only [look, bind_ok, cut, uncurry, alloc.collections.btree.map.entry.Entry.or_default,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default] at run
    cases same run
    intro q'
    simp only [alloc.collections.btree.map.entry.Entry.close]
    have whole := parts (k := flow) sorted
    refine ⟨fun keep off => ?_, ?_⟩
    · conv_rhs => rw [← whole]
      simp [List.filter_cons, off]
    · unfold Ordered
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_filter, List.mem_cons,
        decide_eq_true_eq]
      refine ⟨sorted.filter _, ⟨fun b inside => ?_, sorted.filter _⟩, fun a mem b inside => ?_⟩
      · exact Nat.lt_of_le_of_ne inside.2 fun h => absent b inside.1 h.symm
      · rcases inside with rfl | inside
        · exact mem.2
        · exact Nat.lt_of_lt_of_le mem.2 inside.2
  · simp only [look, bind_ok, uncurry, alloc.collections.btree.map.entry.Entry.or_default] at run
    cases same run
    intro q'
    simp only [alloc.collections.btree.map.entry.Entry.close]
    rw [eq] at sorted ⊢
    exact ⟨swapped _ q', ordered_swap q' sorted⟩

/-- **`seed_segment` records one segment of its flow.** -/
theorem seeded {l l' : Table} {packet : image.PacketDescriptor} {r} (sorted : Ordered l.entries)
    (run : tcp_ledger.seed_segment ledger l packet = ok (r, l')) :
    Aside packet.flow l.entries l'.entries ∧ Ordered l'.entries := by
  unfold tcp_ledger.seed_segment at run
  split at run
  case h_3 header kind =>
    obtain ⟨⟨q, back⟩, lend, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨r', q'⟩, _, run⟩ := bound run
    cases same run
    exact lends sorted lend q'
  all_goals
    cases same run
    exact ⟨.refl _ _, sorted⟩

private theorem attempted {flow : event.FlowId} (ps : Slice image.PacketDescriptor)
    (own : ∀ p ∈ ps.val, p.flow = flow) {l' : Table} :
    ∀ (n : Nat) (l : Table) (i : Usize), ps.val.length - i.val = n → i.val ≤ ps.val.length →
      Ordered l.entries → scalar.tcp.record_attempts_loop ledger l ps i = ok (.Ok (), l') →
      Aside flow l.entries l'.entries ∧ Ordered l'.entries := by
  intro n
  induction n with
  | zero =>
    intro l i size le sorted run
    rw [scalar.tcp.record_attempts_loop] at run
    rw [ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    cases same run
    exact ⟨.refl _ _, sorted⟩
  | succ n more =>
    intro l i size le sorted run
    have lt : i.val < ps.val.length := by omega
    rw [scalar.tcp.record_attempts_loop] at run
    rw [ite_eq_left (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt, bind_ok] at run
    obtain ⟨⟨r, m⟩, seed, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨j, add, run⟩ := bound run
    obtain ⟨j', add', step⟩ := Protocols.success
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain rfl := same (add.symm.trans add')
    change j.val = i.val + 1 at step
    obtain ⟨one, sorted'⟩ := seeded sorted seed
    rw [own _ (List.getElem_mem lt)] at one
    obtain ⟨two, last⟩ := more m j (by omega) (by omega) sorted' run
    exact ⟨one.trans two, last⟩

/-- **`record_attempts` changes the entries of its flow only.** -/
theorem recorded_attempts {l l' : Table} {flow : event.FlowId} {ps : Slice image.PacketDescriptor}
    (sorted : Ordered l.entries) (own : ∀ p ∈ ps.val, p.flow = flow)
    (run : scalar.tcp.record_attempts ledger l ps = ok (.Ok (), l')) :
    Aside flow l.entries l'.entries ∧ Ordered l'.entries :=
  attempted ps own _ l 0#usize rfl (by simp) sorted run

/-! ## The packets of a plan -/

private theorem fresh_flow {owner nodes flow now : Nat} : ∀ (sizes : List Nat) (seq cursor : Nat),
    ∀ d ∈ TcpHost.fresh owner nodes flow now seq cursor sizes, d.flow = flow
  | [], _, _, _, mem => by cases mem
  | n :: ns, seq, cursor, d, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · exact fresh_flow ns _ _ d mem

/-- Every packet of a plan belongs to the sender's flow. -/
theorem planned_flow {x : TcpProof.Host.Source} {s t : TcpProof.Host.Sender} {cursor count c a : U64}
    {r : TcpProof.Host.Retry} {enable : Bool} {ps : TcpProof.Host.Packets}
    (batch : TcpProof.Host.BatchResult x s cursor count r enable t c a ps) :
    ∀ p ∈ ps.val, p.flow = x.flow := by
  intro p mem
  obtain ⟨i, at', rfl⟩ := List.getElem_of_mem mem
  have lt : i < (TcpProof.Host.batch x s r enable cursor).length := batch.data.length_eq ▸ at'
  have carried := (List.forall₂_iff_get.mp batch.data).2 i at' lt
  have one : TcpProof.Host.carries ps.val[i] = some (TcpProof.Host.batch x s r enable cursor)[i] := carried.1
  have flow : (TcpProof.Host.batch x s r enable cursor)[i].flow = x.flow.val := by
    have mem := List.getElem_mem lt
    revert mem
    generalize (TcpProof.Host.batch x s r enable cursor)[i] = d
    intro mem
    unfold TcpProof.Host.batch TcpHost.burst at mem
    cases r with
    | none => exact fresh_flow _ _ _ d mem
    | some pair =>
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact fresh_flow _ _ _ d mem
  apply UScalar.eq_of_val_eq
  rw [← flow]
  unfold TcpProof.Host.carries at one
  split at one
  · exact congrArg TcpHost.Data.flow (Option.some.inj one)
  · cases one

/-- **A host that does not send the flow keeps its row.** Validation gives each
    flow one generator, at the flow's source host. -/
theorem row_kept {sentBits : Model.SentBits} {l l' : Table} {flow : event.FlowId}
    (aside : Aside flow l.entries l'.entries) {s : image.HostState}
    (none : ∀ g ∈ s.generators.val, g.flow ≠ flow) (indices : List stage_index.HostStageSlot)
    (net : image.SimulationImage) (slot : Nat) :
    HostArm.row sentBits indices l' net slot s = HostArm.row sentBits indices l net slot s := by
  have off : (s.generators.val.any fun g => decide (g.flow = flow)) = false := by
    simpa [List.any_eq_false] using none
  have same := aside (fun f => s.generators.val.any fun g => decide (g.flow = f)) off
  simp only [HostArm.row]
  rw [same]

end DispatchProof.TcpLedger
