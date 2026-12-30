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
open HostArm (kindOf)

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
  simp [off]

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
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default] at run
    cases same run
    intro q'
    simp only [alloc.collections.btree.map.entry.Entry.close]
    have whole := parts (k := flow) sorted
    refine ⟨fun keep off => ?_, ?_⟩
    · conv_rhs => rw [← whole]
      simp [off]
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

/-! ## One host's part of the ledger

A host's row has the entries of its own flows. The shipped operations give the
same answer on this part as on the whole table, and what they leave in it is the
same. So a host's step is a function of its row. -/

/-- The entries of the flows that `keep` accepts. -/
def slice (keep : event.FlowId → Bool) (l : Table) : Table := ⟨l.entries.filter (keep ·.1)⟩

private theorem find_slice {keep : event.FlowId → Bool} {k : event.FlowId} (on : keep k = true)
    (es : List (event.FlowId × V)) :
    Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp k (es.filter (keep ·.1)) =
      Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k.val = t.val
    · obtain rfl : k = t := UScalar.eq_of_val_eq eq
      simp only [List.filter_cons, on, ite_true, Entries.find, bind_ok, compared, Nat.compare_eq_eq.mpr]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (Nat.compare_eq_eq.mp h)
      by_cases kept : keep t = true
      · simp only [List.filter_cons, kept, ite_true, Entries.find, bind_ok, compared, ih]
      · simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false, Entries.find, bind_ok, compared, ih]

/-- **The segment to repeat is in the host's part.** -/
theorem select_slice {keep : event.FlowId → Bool} {flow : event.FlowId} (on : keep flow = true) (l : Table)
    (retry : Option U64) :
    scalar.tcp.select ledger (slice keep l) flow retry = scalar.tcp.select ledger l flow retry := by
  have get : ledger.queue (slice keep l) flow = ledger.queue l flow := find_slice on l.entries
  cases retry with
  | none => rfl
  | some k =>
    unfold scalar.tcp.select
    exact congrArg (fun o => Bind.bind o _) get

private theorem split_at {k : event.FlowId} {w : V} {after : List (event.FlowId × V)} :
    ∀ before : List (event.FlowId × V), (∀ e ∈ before, e.1.val < k.val) →
      Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k (before ++ (k, w) :: after) =
        ok (some (before, k, w, after))
  | [], _ => by simp only [List.nil_append, Entries.split, bind_ok, compared, Nat.compare_eq_eq.mpr]
  | (t, v) :: before, below => by
    have less : t.val < k.val := below (t, v) List.mem_cons_self
    simp only [List.cons_append, Entries.split, bind_ok, compared, Nat.compare_eq_gt.mpr less,
      split_at before fun e mem => below e (List.mem_cons_of_mem _ mem)]

/-- `queue_or_default` lends the same segments from the host's part. -/
theorem lends_slice {keep : event.FlowId → Bool} {l : Table} {flow : event.FlowId} {q back}
    (on : keep flow = true) (sorted : Ordered l.entries)
    (run : ledger.queue_or_default l flow = ok (q, back)) :
    ∃ back', ledger.queue_or_default (slice keep l) flow = ok (q, back') ∧
      ∀ v, back' v = slice keep (back v) := by
  change alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    l flow = _ at run
  change ∃ back', alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    (slice keep l) flow = _ ∧ _
  unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    alloc.collections.btree.map.BTreeMap.entry at run ⊢
  rcases split flow l.entries with ⟨look, absent⟩ | ⟨before, w, after, look, eq⟩
  · have look' : Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp flow (slice keep l).entries = ok none := by
      rcases split flow (slice keep l).entries with ⟨look', _⟩ | ⟨b, w, a, _, eq⟩
      · exact look'
      · have mem : (flow, w) ∈ (slice keep l).entries := by rw [eq]; simp
        exact absurd rfl (absent _ (List.mem_filter.mp mem).1)
    simp only [look, look', bind_ok, cut, uncurry, alloc.collections.btree.map.entry.Entry.or_default,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default] at run ⊢
    cases same run
    refine ⟨_, rfl, fun v => ?_⟩
    simp only [alloc.collections.btree.map.entry.Entry.close, slice, List.filter_append, List.filter_cons, on,
      ite_true, List.filter_filter, Bool.and_comm]
  · have below : ∀ e ∈ before, e.1.val < flow.val := by
      intro e mem
      rw [eq] at sorted
      exact (List.pairwise_append.mp sorted).2.2 e mem (flow, w) List.mem_cons_self
    have parts : (slice keep l).entries = before.filter (keep ·.1) ++ (flow, w) :: after.filter (keep ·.1) := by
      simp only [slice, eq, List.filter_append, List.filter_cons, on, ite_true]
    have look' := split_at (w := w) (after := after.filter (keep ·.1)) (before.filter (keep ·.1))
      fun e mem => below e (List.mem_filter.mp mem).1
    rw [← parts] at look'
    simp only [look, look', bind_ok, uncurry, alloc.collections.btree.map.entry.Entry.or_default] at run ⊢
    cases same run
    refine ⟨_, rfl, fun v => ?_⟩
    simp only [alloc.collections.btree.map.entry.Entry.close, slice, List.filter_append, List.filter_cons, on,
      ite_true]

theorem seeded_slice {keep : event.FlowId → Bool} {l l' : Table} {packet : image.PacketDescriptor} {r}
    (on : keep packet.flow = true) (sorted : Ordered l.entries)
    (run : tcp_ledger.seed_segment ledger l packet = ok (r, l')) :
    tcp_ledger.seed_segment ledger (slice keep l) packet = ok (r, slice keep l') := by
  unfold tcp_ledger.seed_segment at run ⊢
  split at run
  case h_3 header kind =>
    obtain ⟨⟨q, back⟩, lend, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨r', q'⟩, record, run⟩ := bound run
    cases same run
    obtain ⟨back', lend', eq⟩ := lends_slice on sorted lend
    have step : (do
        let p ← ledger.queue_or_default (slice keep l) packet.flow
        let t ← tcp_ledger.record ledger.SegmentsInst p.1 packet header.sequence
        ok (t.1, p.2 t.2)) = ok (r, slice keep (back q')) := by
      rw [lend', bind_ok]
      refine (congrArg (fun o => Bind.bind o fun t => ok (t.1, back' t.2)) record).trans ?_
      simp only [bind_tc_ok, eq]
    exact step
  all_goals
    cases same run
    rfl

private theorem attempted_slice {keep : event.FlowId → Bool} {flow : event.FlowId}
    (ps : Slice image.PacketDescriptor) (own : ∀ p ∈ ps.val, p.flow = flow) (on : keep flow = true) {l' : Table} :
    ∀ (n : Nat) (l : Table) (i : Usize), ps.val.length - i.val = n → i.val ≤ ps.val.length →
      Ordered l.entries → scalar.tcp.record_attempts_loop ledger l ps i = ok (.Ok (), l') →
      scalar.tcp.record_attempts_loop ledger (slice keep l) ps i = ok (.Ok (), slice keep l') := by
  intro n
  induction n with
  | zero =>
    intro l i size le sorted run
    rw [scalar.tcp.record_attempts_loop] at run ⊢
    rw [ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run ⊢
    cases same run
    rfl
  | succ n more =>
    intro l i size le sorted run
    have lt : i.val < ps.val.length := by omega
    rw [scalar.tcp.record_attempts_loop] at run ⊢
    rw [ite_eq_left (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run ⊢
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt, bind_ok] at run ⊢
    obtain ⟨⟨r, m⟩, seed, run⟩ := bound run
    have mine := own _ (List.getElem_mem lt)
    rw [seeded_slice (by rw [mine]; exact on) sorted seed]
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨j, add, run⟩ := bound run
    obtain ⟨j', add', step⟩ := Protocols.success
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain rfl := same (add.symm.trans add')
    change j.val = i.val + 1 at step
    rw [add, bind_ok]
    exact more m j (by omega) (by omega) (seeded sorted seed).2 run

/-- **The ledger after a send is the same function of the host's part.** -/
theorem recorded_slice {keep : event.FlowId → Bool} {l l' : Table} {flow : event.FlowId}
    {ps : Slice image.PacketDescriptor} (sorted : Ordered l.entries) (own : ∀ p ∈ ps.val, p.flow = flow)
    (on : keep flow = true) (run : scalar.tcp.record_attempts ledger l ps = ok (.Ok (), l')) :
    scalar.tcp.record_attempts ledger (slice keep l) ps = ok (.Ok (), slice keep l') :=
  attempted_slice ps own on _ l 0#usize rfl (by simp) sorted run

/-! ## Acknowledged segments

`acknowledge_segments` borrows the flow's segments, takes the acknowledged bytes away,
and drops the flow's entry when none is left. -/

private theorem others_filter (k : event.FlowId) : ∀ es : List (event.FlowId × V),
    Entries.others ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok (es.filter (·.1.val ≠ k.val))
  | [] => rfl
  | (t, w) :: es => by
    simp only [Entries.others, bind_ok, compared, others_filter k es]
    by_cases eq : k.val = t.val
    · simp [eq]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (Nat.compare_eq_eq.mp h)
      cases c : compare k.val t.val <;> simp_all [eq_comm]

private theorem found (k : event.FlowId) : ∀ es : List (event.FlowId × V),
    ∃ o, Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok o
  | [] => ⟨_, rfl⟩
  | (t, w) :: es => by
    obtain ⟨o, rest⟩ := found k es
    simp only [Entries.find, bind_ok, compared, rest]
    cases compare k.val t.val <;> exact ⟨_, rfl⟩

private theorem removed (l : Table) (flow : event.FlowId) :
    ledger.remove_flow l flow = ok ⟨l.entries.filter (·.1.val ≠ flow.val)⟩ := by
  change alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.remove_flow
    l flow = _
  unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.remove_flow
    alloc.collections.btree.map.BTreeMap.remove Entries.remove
  obtain ⟨o, look⟩ := found flow l.entries
  have look : Entries.find core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow l.entries = ok o := look
  have rest : Entries.others core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow l.entries = _ :=
    others_filter flow l.entries
  simp only [look, rest, bind_ok, uncurry]

/-- The shipped loan of one flow's segments. -/
local notation "lent" => alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_mut

/-- What an acknowledgment borrows: nothing, or the flow's segments with their place. -/
private theorem borrowed (l : Table) (flow : event.FlowId) :
    (lent l flow = ok (none, fun _ => l) ∧ ∀ e ∈ l.entries, e.1.val ≠ flow.val) ∨
    ∃ before w after back, lent l flow = ok (some w, back) ∧ l.entries = before ++ (flow, w) :: after ∧
      ∀ v, back (some v) = ⟨before ++ (flow, v) :: after⟩ := by
  unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_mut
    alloc.collections.btree.map.BTreeMap.get_mut
  rcases split flow l.entries with ⟨look, absent⟩ | ⟨before, w, after, look, eq⟩
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow l.entries = _ := look
    exact .inl ⟨by simp only [look, bind_ok], absent⟩
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow l.entries = _ := look
    refine .inr ⟨before, w, after, fun
      | none => l
      | some v => ⟨before ++ (flow, v) :: after⟩, by
        simp only [look, bind_ok]; congr; funext v; cases v <;> rfl, eq, fun _ => rfl⟩

/-- **`acknowledge_segments` changes the segments of its flow only.** -/
theorem acknowledged {l l' : Table} {flow : event.FlowId} {ack : U64} {r} (sorted : Ordered l.entries)
    (run : tcp_ledger.acknowledge_segments ledger l flow ack = ok (r, l')) :
    Aside flow l.entries l'.entries ∧ Ordered l'.entries := by
  unfold tcp_ledger.acknowledge_segments at run
  rcases borrowed l flow with ⟨none', absent⟩ | ⟨before, w, after, back, lend, eq, put⟩
  · simp only [none', bind_ok] at run
    cases same run
    exact ⟨Aside.refl flow l.entries, sorted⟩
  · simp only [lend, bind_ok] at run
    obtain ⟨⟨r1, v⟩, _, run⟩ := bound run
    have old : l = ⟨before ++ (flow, w) :: after⟩ := by cases l; exact congrArg _ eq
    have swap : Aside flow l.entries (back (some v)).entries ∧ Ordered (back (some v)).entries := by
      rw [put, old]; exact ⟨swapped w v, ordered_swap v (eq ▸ sorted)⟩
    obtain ⟨c, _, run⟩ := bound run
    cases c with
    | Break e =>
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact swap
    | Continue u =>
    obtain ⟨b, _, run⟩ := bound run
    split at run
    · simp only [show ∀ l, alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.remove_flow l flow = _ from fun l => removed l flow, bind_ok] at run
      cases same run
      refine ⟨swap.1.trans fun keep off => ?_, swap.2.filter _⟩
      rw [List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      by_cases eq : e.1 = flow
      · simp [eq, off]
      · simp [show ¬e.1.val = flow.val from fun h => eq (UScalar.eq_of_val_eq h)]
    · cases same run
      exact swap

/-- **The host's part gives the same answer.** -/
theorem acknowledged_slice {keep : event.FlowId → Bool} {l l' : Table} {flow : event.FlowId} {ack : U64} {r}
    (on : keep flow = true) (sorted : Ordered l.entries)
    (run : tcp_ledger.acknowledge_segments ledger l flow ack = ok (r, l')) :
    tcp_ledger.acknowledge_segments ledger (slice keep l) flow ack = ok (r, slice keep l') := by
  unfold tcp_ledger.acknowledge_segments at run ⊢
  dsimp only at run ⊢
  rcases borrowed l flow with ⟨none', absent⟩ | ⟨before, w, after, back, lend, eq, put⟩
  · have none2 : lent (slice keep l) flow = ok (none, fun _ => slice keep l) := by
      rcases borrowed (slice keep l) flow with ⟨it, _⟩ | ⟨b, w, a, _, _, eq, _⟩
      · exact it
      · -- An entry of the part is an entry of the table, which has none.
        exact absurd rfl (absent (flow, w) (List.mem_filter.mp
          (show (flow, w) ∈ (slice keep l).entries by rw [eq]; simp)).1)
    simp only [none', none2, bind_ok] at run ⊢
    cases same run; rfl
  · have below : ∀ e ∈ before, e.1.val < flow.val := by
      intro e mem
      rw [eq] at sorted
      exact (List.pairwise_append.mp sorted).2.2 e mem (flow, w) List.mem_cons_self
    obtain ⟨back', lend', put'⟩ : ∃ back', lent (slice keep l) flow = ok (some w, back') ∧
        ∀ v, back' (some v) = slice keep (back (some v)) := by
      have part : (slice keep l).entries = before.filter (keep ·.1) ++ (flow, w) :: after.filter (keep ·.1) := by
        simp only [slice, eq, List.filter_append, List.filter_cons, on, ite_true]
      have look := split_at (w := w) (after := after.filter (keep ·.1)) (before.filter (keep ·.1))
        fun e mem => below e (List.mem_filter.mp mem).1
      rw [← part] at look
      unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_mut
        alloc.collections.btree.map.BTreeMap.get_mut
      have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow
        (slice keep l).entries = _ := look
      refine ⟨fun
        | none => slice keep l
        | some v => ⟨before.filter (keep ·.1) ++ (flow, v) :: after.filter (keep ·.1)⟩, by
          simp only [look, bind_ok]; congr; funext v; cases v <;> rfl,
        fun v => ?_⟩
      rw [put]
      simp only [slice, List.filter_append, List.filter_cons, on, ite_true]
    simp only [lend, bind_ok] at run
    simp only [lend', bind_ok]
    obtain ⟨⟨r1, v⟩, step, run⟩ := bound run
    simp only [step, bind_ok, uncurry] at run ⊢
    obtain ⟨c, branch, run⟩ := bound run
    simp only [branch, bind_ok] at run ⊢
    cases c with
    | Break e =>
      dsimp only at run ⊢
      obtain ⟨r2, back2, run⟩ := bound run
      simp only [back2, bind_ok] at run ⊢
      cases same run
      rw [put']
    | Continue u =>
    dsimp only at run ⊢
    obtain ⟨b, empty, run⟩ := bound run
    simp only [empty, bind_ok] at run ⊢
    cases b with
    | true =>
      simp only [ite_true, show ∀ l, alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.remove_flow
        l flow = _ from fun l => removed l flow, bind_ok] at run ⊢
      cases same run
      simp only [put', slice]
      rw [List.filter_comm]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run ⊢
      cases same run
      rw [put']

/-! ## Where the recorded segments end

Every operation keeps the segments of a flow within its bytes, if the segments that it
records are. An acknowledgment may cut the first one, which then ends where it ended. -/

abbrev Queue := alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global

/-- A data segment that is not empty and ends within `total` bytes. -/
def Inside (total : U64) (p : image.PacketDescriptor) : Prop :=
  1 ≤ p.size_bytes.val ∧ ∃ h, p.kind = .TcpData h ∧ h.sequence.val + p.size_bytes.val ≤ total.val

/-- The same for the recorded segments of one flow, by their sequence numbers in the table. -/
def Bounded (total : U64) (q : Queue) : Prop :=
  ∀ s ∈ q.entries, 1 ≤ s.2.size_bytes.val ∧ s.1.val + s.2.size_bytes.val ≤ total.val

/-- **The recorded segments of `flow` are not empty and end within `total` bytes.** -/
def Within (flow : event.FlowId) (total : U64) (l : Table) : Prop := ∀ e ∈ l.entries, e.1 = flow → Bounded total e.2

private theorem equal {a b : U64} : core.cmp.impls.OrdU64.cmp a b = .eq → a = b := fun same =>
  UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp (by simpa [core.cmp.impls.OrdU64.cmp] using same))

private theorem split_mem {k : U64} : ∀ {es : List (U64 × V)} {before t w after},
    Entries.split ok (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) k es = ok (some (before, t, w, after)) →
      t = k ∧ es = before ++ (t, w) :: after
  | [], _, _, _, _, run => by cases same run
  | (u, v) :: es, before, t, w, after, run => by
    simp only [Entries.split, bind_ok] at run
    cases order : core.cmp.impls.OrdU64.cmp k u with
    | eq => rw [order] at run; cases same run; exact ⟨(equal order).symm, rfl⟩
    | _ =>
      rw [order] at run
      dsimp only at run
      obtain ⟨found, rest, run⟩ := bound run
      cases found with
      | none => cases same run
      | some p =>
        obtain ⟨b, t', w', a⟩ := p
        cases same run
        obtain ⟨eq, rfl⟩ := split_mem rest
        exact ⟨eq, rfl⟩

private theorem placed_mem {k : U64} {v : V} : ∀ {es fs : List (U64 × V)},
    Entries.place (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) k v es = ok fs → ∀ s ∈ fs, s = (k, v) ∨ s ∈ es
  | [], _, run, s, mem => by cases same run; exact .inl (List.mem_singleton.mp mem)
  | e :: es, _, run, s, mem => by
    simp only [Entries.place, bind_ok] at run
    split at run
    · cases same run
      exact List.mem_cons.mp mem
    · obtain ⟨tail, rest, run⟩ := bound run
      cases same run
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr List.mem_cons_self
      · exact (placed_mem rest s mem).imp id (List.mem_cons_of_mem _)

/-- `insert` adds one segment. -/
private theorem inserted {total : U64} {q q' : Queue} {k : U64} {p : image.PacketDescriptor} {o}
    (old : Bounded total q) (new : 1 ≤ p.size_bytes.val ∧ k.val + p.size_bytes.val ≤ total.val)
    (run : ledger.SegmentsInst.insert q k p = ok (o, q')) : Bounded total q' := by
  have run : (do
      let r ← Entries.insert (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) k p q.entries
      ok (r.1, (⟨r.2⟩ : Queue))) = ok (o, q') := run
  obtain ⟨⟨o', es⟩, put, run⟩ := bound run
  cases same run
  unfold Entries.insert at put
  obtain ⟨found, look, put⟩ := bound put
  intro s mem
  change s ∈ es at mem
  cases found with
  | none =>
    obtain ⟨placed, place, put⟩ := bound put
    cases same put
    rcases placed_mem place s mem with rfl | mem
    · exact new
    · exact old s mem
  | some f =>
    obtain ⟨before, t, w, after⟩ := f
    cases same put
    obtain ⟨rfl, eq⟩ := split_mem look
    unfold Bounded at old
    rw [eq] at old
    rcases List.mem_append.mp mem with inside | inside
    · exact old s (List.mem_append_left _ inside)
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact new
      · exact old s (List.mem_append_right _ (List.mem_cons_of_mem _ inside))

private theorem cut_mem {k : U64} : ∀ {es : List (U64 × V)} {r},
    Entries.cut ok (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) k es = ok r →
      (∀ s ∈ r.1, s ∈ es) ∧ ∀ s ∈ r.2, s ∈ es
  | [], _, run => by cases same run; simp
  | e :: es, _, run => by
    simp only [Entries.cut, bind_ok] at run
    obtain ⟨tail, rest, run⟩ := bound run
    obtain ⟨low, high⟩ := cut_mem rest
    split at run <;> cases same run
    · refine ⟨fun s mem => ?_, fun s mem => List.mem_cons_of_mem _ (high s mem)⟩
      exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ List.mem_cons_self) fun mem => List.mem_cons_of_mem _ (low s mem)
    · refine ⟨fun s mem => List.mem_cons_of_mem _ (low s mem), fun s mem => ?_⟩
      exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ List.mem_cons_self) fun mem => List.mem_cons_of_mem _ (high s mem)

/-- `acknowledge` drops segments, and may cut one. -/
private theorem acknowledge_bounded {total : U64} {q q' : Queue} {flow : event.FlowId} {ack : U64} {r}
    (old : Bounded total q) (run : tcp_ledger.acknowledge ledger.SegmentsInst q flow ack = ok (r, q')) :
    Bounded total q' := by
  unfold tcp_ledger.acknowledge at run
  obtain ⟨⟨high, low⟩, split', run⟩ := bound run
  have split' : (do
      let parts ← Entries.cut ok (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) ack q.entries
      ok ((⟨parts.2⟩ : Queue), (⟨parts.1⟩ : Queue))) = ok (high, low) := split'
  obtain ⟨parts, cuts, split'⟩ := bound split'
  cases same split'
  obtain ⟨inLow, inHigh⟩ := cut_mem cuts
  have above : Bounded total ⟨parts.2⟩ := fun s mem => old s (inHigh s mem)
  simp only [uncurry] at run
  obtain ⟨⟨o, rest⟩, pop, run⟩ := bound run
  have pop : ok (parts.1.getLast?, (⟨parts.1.dropLast⟩ : Queue)) = ok (o, rest) := pop
  cases same pop
  have below : Bounded total ⟨parts.1.dropLast⟩ := fun s mem => old s (inLow s (List.dropLast_subset _ mem))
  simp only [uncurry] at run
  cases last : parts.1.getLast? with
  | none => rw [last] at run; cases same run; exact above
  | some p =>
    rw [last] at run
    dsimp only at run
    obtain ⟨sequence, packet⟩ := p
    have was := old _ (inLow _ (List.mem_of_getLast? last))
    obtain ⟨gone, sub, run⟩ := bound run
    have sum := UScalar.sub_equiv ack sequence
    rw [show ack - sequence = ok gone from sub] at sum
    simp only [Result.match.ok] at sum
    have was : 1 ≤ packet.size_bytes.val ∧ sequence.val + packet.size_bytes.val ≤ total.val := was
    split at run
    · rename_i part
      have part : gone.val < packet.size_bytes.val := part
      obtain ⟨left, sub', run⟩ := bound run
      have sum' := UScalar.sub_equiv packet.size_bytes gone
      rw [show packet.size_bytes - gone = ok left from sub'] at sum'
      simp only [Result.match.ok] at sum'
      split at run
      case h_3 header kind =>
        obtain ⟨o1, _, run⟩ := bound run
        cases o1 with
        | none =>
          obtain ⟨⟨_, more⟩, put, run⟩ := bound run
          cases same run
          exact inserted above ⟨by dsimp only; omega, by dsimp only; omega⟩ put
        | some original =>
          dsimp only at run
          split at run <;> cases same run
          · exact below
          · exact above
      all_goals exact absurd run (by simp)
    · cases same run; exact above

/-- **`acknowledge_segments` keeps the segments of a flow within its bytes.** -/
theorem acknowledged_within {l l' : Table} {flow f : event.FlowId} {total : U64} {ack : U64} {r}
    (old : Within f total l) (run : tcp_ledger.acknowledge_segments ledger l flow ack = ok (r, l')) :
    Within f total l' := by
  unfold tcp_ledger.acknowledge_segments at run
  rcases borrowed l flow with ⟨none', absent⟩ | ⟨before, w, after, back, lend, eq, put⟩
  · simp only [none', bind_ok] at run
    cases same run
    exact old
  · simp only [lend, bind_ok] at run
    obtain ⟨⟨r1, v⟩, step, run⟩ := bound run
    have swap : Within f total (back (some v)) := by
      rw [put]
      have old : ∀ e ∈ before ++ (flow, w) :: after, e.1 = f → Bounded total e.2 := eq ▸ old
      intro e mem own
      rcases List.mem_append.mp mem with inside | inside
      · exact old e (List.mem_append_left _ inside) own
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact acknowledge_bounded (old (flow, w) (List.mem_append_right _ List.mem_cons_self) own) step
        · exact old e (List.mem_append_right _ (List.mem_cons_of_mem _ inside)) own
    obtain ⟨c, _, run⟩ := bound run
    cases c with
    | Break e =>
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact swap
    | Continue u =>
    obtain ⟨b, _, run⟩ := bound run
    split at run
    · simp only [show ∀ l, alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.remove_flow l flow = _ from fun l => removed l flow, bind_ok] at run
      cases same run
      exact fun e mem => swap e (List.mem_filter.mp mem).1
    · cases same run
      exact swap

/-- `queue_or_default` lends the segments of the flow, or none. -/
private theorem lent_within {l : Table} {flow f : event.FlowId} {total : U64} {q back} (old : Within f total l)
    (run : ledger.queue_or_default l flow = ok (q, back)) :
    (flow = f → Bounded total q) ∧ ∀ q', (flow = f → Bounded total q') → Within f total (back q') := by
  change alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    l flow = _ at run
  unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
    alloc.collections.btree.map.BTreeMap.entry at run
  rcases split flow l.entries with ⟨look, absent⟩ | ⟨before, w, after, look, eq⟩
  · simp only [look, bind_ok, cut, uncurry, alloc.collections.btree.map.entry.Entry.or_default,
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default] at run
    cases same run
    refine ⟨fun _ s mem => (nomatch mem), fun q' new e mem own => ?_⟩
    simp only [alloc.collections.btree.map.entry.Entry.close, List.mem_append, List.mem_cons, List.mem_filter] at mem
    rcases mem with inside | rfl | inside
    · exact old e inside.1 own
    · exact new own
    · exact old e inside.1 own
  · simp only [look, bind_ok, uncurry, alloc.collections.btree.map.entry.Entry.or_default] at run
    cases same run
    have old : ∀ e ∈ before ++ (flow, q) :: after, e.1 = f → Bounded total e.2 := eq ▸ old
    refine ⟨fun own => old (flow, q) (by simp) own, fun q' new e mem own => ?_⟩
    simp only [alloc.collections.btree.map.entry.Entry.close, List.mem_append, List.mem_cons] at mem
    rcases mem with inside | rfl | inside
    · exact old e (by simp [inside]) own
    · exact new own
    · exact old e (by simp [inside]) own

theorem seeded_within {l l' : Table} {f : event.FlowId} {total : U64} {packet : image.PacketDescriptor} {r}
    (old : Within f total l) (new : Inside total packet)
    (run : tcp_ledger.seed_segment ledger l packet = ok (r, l')) : Within f total l' := by
  obtain ⟨full, header, kind, ends⟩ := new
  unfold tcp_ledger.seed_segment at run
  simp only [kind] at run
  obtain ⟨⟨q, back⟩, lend, run⟩ := bound run
  obtain ⟨mine, put⟩ := lent_within old lend
  simp only [uncurry] at run
  obtain ⟨⟨r', q'⟩, record, run⟩ := bound run
  cases same run
  refine put q' fun own => ?_
  unfold tcp_ledger.record at record
  obtain ⟨⟨o, q1⟩, insert, record⟩ := bound record
  have now := inserted (mine own) (p := { packet with ecn_marked := false }) ⟨full, ends⟩ insert
  simp only [uncurry] at record
  cases o with
  | none => cases same record; exact now
  | some original => dsimp only at record; split at record <;> cases same record <;> exact now

private theorem attempted_within {f : event.FlowId} {total : U64} (ps : Slice image.PacketDescriptor)
    (new : ∀ p ∈ ps.val, Inside total p) {l' : Table} :
    ∀ (n : Nat) (l : Table) (i : Usize), ps.val.length - i.val = n → Within f total l →
      scalar.tcp.record_attempts_loop ledger l ps i = ok (.Ok (), l') → Within f total l' := by
  intro n
  induction n with
  | zero =>
    intro l i size old run
    rw [scalar.tcp.record_attempts_loop] at run
    rw [ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    cases same run
    exact old
  | succ n more =>
    intro l i size old run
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
    obtain ⟨j', add', step⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain rfl := same (add.symm.trans add')
    change j.val = i.val + 1 at step
    exact more m j (by omega) (seeded_within old (new _ (List.getElem_mem lt)) seed) run

/-- **`record_attempts` keeps the segments of a flow within its bytes.** -/
theorem recorded_within {l l' : Table} {f : event.FlowId} {total : U64} {ps : Slice image.PacketDescriptor}
    (old : Within f total l) (new : ∀ p ∈ ps.val, Inside total p)
    (run : scalar.tcp.record_attempts ledger l ps = ok (.Ok (), l')) : Within f total l' :=
  attempted_within ps new _ l 0#usize rfl old run

/-- **The segment to repeat is within the flow.** -/
theorem select_within {l : Table} {flow : event.FlowId} {total : U64} {retry : Option U64} {at' size : U64}
    (old : Within flow total l) (run : scalar.tcp.select ledger l flow retry = ok (.Ok (some (at', size)))) :
    1 ≤ size.val ∧ at'.val + size.val ≤ total.val := by
  cases retry with
  | none => cases same run
  | some k =>
    unfold scalar.tcp.select at run
    obtain ⟨o, look, run⟩ := bound run
    cases o with
    | none => cases same run
    | some q =>
      obtain ⟨o, look', run⟩ := bound run
      cases o with
      | none => cases same run
      | some p =>
        cases same run
        have mem : ∀ {K W : Type} {cmp : K → K → Result Ordering} {k : K} {w : W} {es : List (K × W)},
            Entries.find ok cmp k es = ok (some w) → ∃ t, (t, w) ∈ es ∧ cmp k t = ok .eq := by
          intro K W cmp k w es
          induction es with
          | nil => intro run; cases same run
          | cons e es ih =>
            intro run
            simp only [Entries.find, bind_ok] at run
            obtain ⟨order, is, run⟩ := bound run
            split at run
            · cases same run; exact ⟨e.1, List.mem_cons_self, is⟩
            · obtain ⟨t, mem, eq⟩ := ih run; exact ⟨t, List.mem_cons_of_mem _ mem, eq⟩
        obtain ⟨f, inside, eq⟩ := mem (show Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp flow l.entries = _ from look)
        obtain ⟨t, inside', eq'⟩ := mem (show Entries.find ok (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) at' q.entries = _ from look')
        rw [compared] at eq
        obtain rfl := UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp (same eq))
        obtain rfl := equal (same eq')
        exact old _ inside rfl _ inside'


/-! ## The packets of the table

An acknowledgment removes segments and may cut one, which keeps its id. A record brings the id
of its packet. -/

/-- One segment of the table comes from the old segments `q` of its flow, or it is one of `ps`. -/
private def Stems (flow : event.FlowId) (q : List (U64 × image.PacketDescriptor)) (ps : List image.PacketDescriptor)
    (s : U64 × image.PacketDescriptor) : Prop :=
  (∃ t ∈ q, t.2.id = s.2.id ∧ t.2.flow = s.2.flow ∧ t.2.ecn_marked = s.2.ecn_marked ∧ kindOf t.2.kind = kindOf s.2.kind) ∨
  ∃ p ∈ ps, p.id = s.2.id ∧ p.flow = flow ∧ s.2.flow = flow ∧ s.2.ecn_marked = false ∧ kindOf p.kind = .data ∧ kindOf s.2.kind = .data

/-- **From `l` to `l'` the table took at most the packets `ps`**, each among the segments of its flow
    and without its CE bit. Only data gets into the table. -/
def Adds (l l' : Table) (ps : List image.PacketDescriptor) : Prop :=
  ∀ e ∈ l'.entries, ∀ s ∈ e.2.entries,
    (∃ f ∈ l.entries, f.1 = e.1 ∧ ∃ t ∈ f.2.entries, t.2.id = s.2.id ∧ t.2.flow = s.2.flow ∧ t.2.ecn_marked = s.2.ecn_marked ∧ kindOf t.2.kind = kindOf s.2.kind) ∨
    ∃ p ∈ ps, p.id = s.2.id ∧ p.flow = e.1 ∧ s.2.flow = e.1 ∧ s.2.ecn_marked = false ∧ kindOf p.kind = .data ∧ kindOf s.2.kind = .data

theorem Adds.refl (l : Table) (ps : List image.PacketDescriptor) : Adds l l ps :=
  fun e mem s inside => .inl ⟨e, mem, rfl, s, inside, rfl, rfl, rfl, rfl⟩

theorem Adds.trans {l m n : Table} {ps qs : List image.PacketDescriptor} (one : Adds l m ps) (two : Adds m n qs) :
    Adds l n (ps ++ qs) := by
  intro e mem s inside
  rcases two e mem s inside with ⟨f, memF, flow, t, insideF, id', flow', bit⟩ | ⟨p, mem', more⟩
  · rcases one f memF t insideF with ⟨g, memG, flowG, u, insideG, idG, flowG', bitG, bitT'⟩ | ⟨p, mem', idP, flowP, flowT, bitT⟩
    · exact .inl ⟨g, memG, flowG.trans flow, u, insideG, idG.trans id', flowG'.trans flow', bitG.trans bit.1, bitT'.trans bit.2⟩
    · exact .inr ⟨p, List.mem_append_left _ mem', idP.trans id', flowP.trans flow, (flow'.symm.trans flowT).trans flow, bit.1.symm.trans bitT.1, bitT.2.1, bit.2.symm.trans bitT.2.2⟩
  · exact .inr ⟨p, List.mem_append_right _ mem', more⟩

theorem Adds.more {l m : Table} {ps qs : List image.PacketDescriptor} (one : Adds l m ps) (sub : ∀ p ∈ ps, p ∈ qs) : Adds l m qs :=
  fun e mem s inside => (one e mem s inside).imp_right fun ⟨p, mem', more⟩ => ⟨p, sub p mem', more⟩

/-- One flow's segments change, and the others stay. -/
private theorem adds_of {l l' : Table} {flow : event.FlowId} {q : List (U64 × image.PacketDescriptor)} {ps : List image.PacketDescriptor}
    (source : ∀ s ∈ q, ∃ e ∈ l.entries, e.1 = flow ∧ s ∈ e.2.entries)
    (rest : ∀ e ∈ l'.entries, e ∈ l.entries ∨ e.1 = flow ∧ ∀ s ∈ e.2.entries, Stems flow q ps s) : Adds l l' ps := by
  intro e mem s inside
  rcases rest e mem with old | ⟨rfl, all⟩
  · exact .inl ⟨e, old, rfl, s, inside, rfl, rfl, rfl, rfl⟩
  · rcases all s inside with ⟨t, mem', same⟩ | new
    · obtain ⟨f, memF, flow, insideF⟩ := source t mem'
      exact .inl ⟨f, memF, flow, t, insideF, same⟩
    · exact .inr new

/-- `insert` puts one segment among the others. -/
private theorem inserted_mem {q q' : Queue} {k : U64} {p : image.PacketDescriptor} {o}
    (run : ledger.SegmentsInst.insert q k p = ok (o, q')) : ∀ s ∈ q'.entries, s = (k, p) ∨ s ∈ q.entries := by
  have run : (do
      let r ← Entries.insert (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) k p q.entries
      ok (r.1, (⟨r.2⟩ : Queue))) = ok (o, q') := run
  obtain ⟨⟨o', es⟩, put, run⟩ := bound run
  cases same run
  unfold Entries.insert at put
  obtain ⟨found, look, put⟩ := bound put
  intro s mem
  change s ∈ es at mem
  cases found with
  | none =>
    obtain ⟨placed, place, put⟩ := bound put
    cases same put
    exact placed_mem place s mem
  | some f =>
    obtain ⟨before, t, w, after⟩ := f
    cases same put
    obtain ⟨rfl, eq⟩ := split_mem look
    rw [eq]
    rcases List.mem_append.mp mem with inside | inside
    · exact .inr (List.mem_append_left _ inside)
    · exact (List.mem_cons.mp inside).imp_right fun inside => List.mem_append_right _ (List.mem_cons_of_mem _ inside)

/-- `acknowledge` keeps segments, and may cut one. -/
private theorem acknowledge_stems {q q' : Queue} {flow f : event.FlowId} {ack : U64} {r}
    (run : tcp_ledger.acknowledge ledger.SegmentsInst q flow ack = ok (r, q')) : ∀ s ∈ q'.entries, Stems f q.entries [] s := by
  have part : ∀ s ∈ q.entries, Stems f q.entries [] s := fun s mem => .inl ⟨s, mem, rfl, rfl, rfl, rfl⟩
  unfold tcp_ledger.acknowledge at run
  obtain ⟨⟨high, low⟩, split', run⟩ := bound run
  have split' : (do
      let parts ← Entries.cut ok (fun a b => ok (core.cmp.impls.OrdU64.cmp a b)) ack q.entries
      ok ((⟨parts.2⟩ : Queue), (⟨parts.1⟩ : Queue))) = ok (high, low) := split'
  obtain ⟨parts, cuts, split'⟩ := bound split'
  cases same split'
  obtain ⟨inLow, inHigh⟩ := cut_mem cuts
  have above : ∀ s ∈ (⟨parts.2⟩ : Queue).entries, Stems f q.entries [] s := fun s mem => part s (inHigh s mem)
  simp only [uncurry] at run
  obtain ⟨⟨o, rest⟩, pop, run⟩ := bound run
  have pop : ok (parts.1.getLast?, (⟨parts.1.dropLast⟩ : Queue)) = ok (o, rest) := pop
  cases same pop
  have below : ∀ s ∈ (⟨parts.1.dropLast⟩ : Queue).entries, Stems f q.entries [] s :=
    fun s mem => part s (inLow s (List.dropLast_subset _ mem))
  simp only [uncurry] at run
  cases last : parts.1.getLast? with
  | none => rw [last] at run; cases same run; exact above
  | some p =>
    rw [last] at run
    dsimp only at run
    obtain ⟨sequence, packet⟩ := p
    have here := inLow _ (List.mem_of_getLast? last)
    obtain ⟨gone, sub, run⟩ := bound run
    split at run
    · obtain ⟨left, sub', run⟩ := bound run
      split at run
      case h_3 header kind =>
        obtain ⟨o1, _, run⟩ := bound run
        cases o1 with
        | none =>
          obtain ⟨⟨_, more⟩, put, run⟩ := bound run
          cases same run
          intro s mem
          rcases inserted_mem put s mem with rfl | old
          · exact .inl ⟨_, here, rfl, rfl, rfl, by rw [kind]; rfl⟩
          · exact above s old
        | some original =>
          dsimp only at run
          split at run <;> cases same run
          · exact below
          · exact above
      all_goals exact absurd run (by simp)
    · cases same run; exact above

/-- **`acknowledge_segments` brings no packet into the table.** -/
theorem acknowledged_adds {l l' : Table} {flow : event.FlowId} {ack : U64} {r}
    (run : tcp_ledger.acknowledge_segments ledger l flow ack = ok (r, l')) : Adds l l' [] := by
  unfold tcp_ledger.acknowledge_segments at run
  rcases borrowed l flow with ⟨none', absent⟩ | ⟨before, w, after, back, lend, eq, put⟩
  · simp only [none', bind_ok] at run
    cases same run
    exact .refl _ _
  · simp only [lend, bind_ok] at run
    obtain ⟨⟨r1, v⟩, step, run⟩ := bound run
    have here : (flow, w) ∈ l.entries := by rw [eq]; simp
    have source : ∀ s ∈ w.entries, ∃ e ∈ l.entries, e.1 = flow ∧ s ∈ e.2.entries := fun s mem => ⟨_, here, rfl, mem⟩
    have rest : ∀ e ∈ (back (some v)).entries, e ∈ l.entries ∨ e.1 = flow ∧ ∀ s ∈ e.2.entries, Stems flow w.entries [] s := by
      rw [put, eq]
      intro e mem
      rcases List.mem_append.mp mem with inside | inside
      · exact .inl (List.mem_append_left _ inside)
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact .inr ⟨rfl, acknowledge_stems step⟩
        · exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
    obtain ⟨c, _, run⟩ := bound run
    cases c with
    | Break e =>
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact adds_of source rest
    | Continue u =>
    obtain ⟨b, _, run⟩ := bound run
    split at run
    · simp only [show ∀ l, alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.remove_flow l flow = _ from fun l => removed l flow, bind_ok] at run
      cases same run
      exact adds_of source fun e mem => rest e (List.mem_filter.mp mem).1
    · cases same run
      exact adds_of source rest

/-- **`seed_segment` brings at most its packet into the table.** -/
theorem seeded_adds {l l' : Table} {packet : image.PacketDescriptor} {r}
    (run : tcp_ledger.seed_segment ledger l packet = ok (r, l')) : Adds l l' [packet] := by
  unfold tcp_ledger.seed_segment at run
  split at run
  case h_3 header kind =>
    obtain ⟨⟨q, back⟩, lend, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨r', q'⟩, record, run⟩ := bound run
    cases same run
    have rows : (∀ s ∈ q.entries, ∃ e ∈ l.entries, e.1 = packet.flow ∧ s ∈ e.2.entries) ∧
        ∀ q', ∀ e ∈ (back q').entries, e ∈ l.entries ∨ e = (packet.flow, q') := by
      change alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
        l packet.flow = _ at lend
      unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_or_default
        alloc.collections.btree.map.BTreeMap.entry at lend
      rcases split packet.flow l.entries with ⟨look, absent⟩ | ⟨before, w, after, look, eq⟩
      · simp only [look, bind_ok, cut, uncurry, alloc.collections.btree.map.entry.Entry.or_default,
          alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default] at lend
        cases same lend
        refine ⟨fun s mem => (nomatch mem), fun q' e mem => ?_⟩
        simp only [alloc.collections.btree.map.entry.Entry.close, List.mem_append, List.mem_cons, List.mem_filter] at mem
        rcases mem with inside | rfl | inside
        · exact .inl inside.1
        · exact .inr rfl
        · exact .inl inside.1
      · simp only [look, bind_ok, uncurry, alloc.collections.btree.map.entry.Entry.or_default] at lend
        cases same lend
        refine ⟨fun s mem => ⟨(packet.flow, q), by rw [eq]; simp, rfl, mem⟩, fun q' e mem => ?_⟩
        simp only [alloc.collections.btree.map.entry.Entry.close, List.mem_append, List.mem_cons] at mem
        rcases mem with inside | rfl | inside
        · exact .inl (by rw [eq]; simp [inside])
        · exact .inr rfl
        · exact .inl (by rw [eq]; simp [inside])
    obtain ⟨source, rest⟩ := rows
    unfold tcp_ledger.record at record
    obtain ⟨⟨o, q1⟩, insert, record⟩ := bound record
    have all : ∀ s ∈ q1.entries, Stems packet.flow q.entries [packet] s := fun s mem => by
      rcases inserted_mem insert s mem with rfl | old
      · exact .inr ⟨packet, List.mem_cons_self, rfl, rfl, rfl, rfl, by rw [kind]; rfl, by rw [kind]; rfl⟩
      · exact .inl ⟨s, old, rfl, rfl, rfl, rfl⟩
    have done : Adds l (back q1) [packet] := adds_of source fun e mem => (rest q1 e mem).imp_right fun eq => by subst eq; exact ⟨rfl, all⟩
    simp only [uncurry] at record
    cases o with
    | none => cases same record; exact done
    | some original => dsimp only at record; split at record <;> cases same record <;> exact done
  all_goals
    cases same run
    exact .refl _ _

private theorem attempted_adds (ps : Slice image.PacketDescriptor) {l' : Table} :
    ∀ (n : Nat) (l : Table) (i : Usize), ps.val.length - i.val = n →
      scalar.tcp.record_attempts_loop ledger l ps i = ok (.Ok (), l') → Adds l l' ps.val := by
  intro n
  induction n with
  | zero =>
    intro l i size run
    rw [scalar.tcp.record_attempts_loop] at run
    rw [ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    cases same run
    exact .refl _ _
  | succ n more =>
    intro l i size run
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
    obtain ⟨j', add', step⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain rfl := same (add.symm.trans add')
    change j.val = i.val + 1 at step
    refine ((seeded_adds seed).trans (more m j (by omega) run)).more fun p mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · rw [List.mem_singleton.mp mem]; exact List.getElem_mem lt
    · exact mem

/-- **`record_attempts` brings at most its packets into the table.** -/
theorem recorded_adds {l l' : Table} {ps : Slice image.PacketDescriptor}
    (run : scalar.tcp.record_attempts ledger l ps = ok (.Ok (), l')) : Adds l l' ps.val :=
  attempted_adds ps _ l 0#usize rfl run

/-- **The table of a run has each packet at one flow, after a call that recorded `ps`.** The
    packets `ps` are stored now and wait in `queue`. A packet is in the store since before the call, or its id is new. -/
theorem _root_.DispatchProof.HostArm.SentOnce.step {x y : Completion.Rust} {ps : List image.PacketDescriptor} {below : Nat → Prop}
    {queue : List Nat} (once : HostArm.SentOnce x) (issued : ∀ p, HostArm.SentHas x p → below p)
    (adds : Adds x.tcp_sent_segments y.tcp_sent_segments ps)
    (kept : ∀ p r', SwitchArm.packets y p = some r' →
      (∃ r, SwitchArm.packets x p = some r ∧ r.descriptor.flow = r'.descriptor.flow) ∨ ¬below p)
    (stored : ∀ p ∈ ps, (∃ r, SwitchArm.packets y p.id.val = some r ∧ r.descriptor.flow = p.flow) ∧ p.id.val ∈ queue) :
    HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ queue := by
  -- The store has the flow of each packet of the table.
  have flows : ∀ e ∈ y.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, ∀ r, SwitchArm.packets y s.2.id.val = some r →
      r.descriptor.flow = e.1 := by
    intro e mem s inside r now
    rcases adds e mem s inside with ⟨f, memF, flow, t, insideF, id', _⟩ | ⟨p, mem', id', flow, _⟩
    · rcases kept _ r now with ⟨r0, was, eq⟩ | new
      · rw [← id'] at was
        exact (eq.symm.trans (once.stored f memF t insideF r0 was)).trans flow
      · exact absurd (issued _ ⟨f, memF, t, insideF, congrArg (·.val) id'⟩) new
    · obtain ⟨⟨r1, at', eq⟩, _⟩ := stored p mem'
      rw [id', now] at at'
      obtain rfl := Option.some.inj at'
      exact eq.trans flow
  refine ⟨⟨fun e mem s inside => ?_, fun e mem f mem' s inside t inside' same => ?_, flows⟩, ?_⟩
  · rcases adds e mem s inside with ⟨f, memF, flow, t, insideF, _, flow', bit⟩ | ⟨_, _, _, _, own, bit, _, data⟩
    · obtain ⟨own, plain⟩ := once.own f memF t insideF
      exact ⟨(flow'.symm.trans own).trans flow, bit.1.symm.trans plain.1, bit.2.symm.trans plain.2⟩
    · exact ⟨own, bit, data⟩
  · have new : ∀ e ∈ y.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, ∀ f ∈ y.tcp_sent_segments.entries, ∀ t ∈ f.2.entries,
        s.2.id = t.2.id → (∃ p ∈ ps, p.id = s.2.id ∧ p.flow = e.1) → e.1 = f.1 := by
      rintro e _ s _ f memF t insideF same ⟨p, mem', id', flow⟩
      obtain ⟨⟨r, now, eq⟩, _⟩ := stored p mem'
      rw [id', same] at now
      exact (flow.symm.trans eq.symm).trans (flows f memF t insideF r now)
    rcases adds e mem s inside with ⟨e0, mem0, flow0, s0, inside0, id0, _⟩ | ⟨p, mem', id', flow, _⟩
    · rcases adds f mem' t inside' with ⟨f0, memF0, flowF, t0, insideF0, idF, _⟩ | ⟨p, memP, id', flow, _⟩
      · exact (flow0.symm.trans (once.one e0 mem0 f0 memF0 s0 inside0 t0 insideF0 ((id0.trans same).trans idF.symm))).trans flowF
      · exact (new f mem' t inside' e mem s inside same.symm ⟨p, memP, id', flow⟩).symm
    · exact new e mem s inside f ‹_› t inside' same ⟨p, mem', id', flow⟩
  · rintro p ⟨e, mem, s, inside, rfl⟩
    rcases adds e mem s inside with ⟨f, memF, _, t, insideF, id', _⟩ | ⟨p, mem', id', _⟩
    · exact .inl ⟨f, memF, t, insideF, congrArg (·.val) id'⟩
    · exact .inr (id' ▸ (stored p mem').2)

/-- **What a call at the host `h` leaves in the table**, if the table was within the flows of
    the host's senders. Either nothing changed, or one TCP sender sent the segments `ps`. A
    sender that is done sends none. -/
def Logs (h : image.HostState) (l l' : Table) (ps : List image.PacketDescriptor) : Prop :=
  (∀ (i : Nat) (g : image.FlowGeneratorState) (t : image.TcpGenerator), h.generators.val[i]? = some g →
      g.kind = .Tcp t → Within g.flow t.total_bytes l) →
    (l' = l ∧ ps = []) ∨ ∃ (i : Nat) (g : image.FlowGeneratorState) (t : image.TcpGenerator),
      h.generators.val[i]? = some g ∧ g.kind = .Tcp t ∧ Aside g.flow l.entries l'.entries ∧ Ordered l'.entries ∧
        Within g.flow t.total_bytes l' ∧
          ∀ p ∈ ps, p.flow = g.flow ∧ Inside t.total_bytes p ∧ g.next_emission.status ≠ .Finished

end DispatchProof.TcpLedger
