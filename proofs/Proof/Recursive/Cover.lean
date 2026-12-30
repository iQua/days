import Proof.Recursive.Import
import Proof.Recursive.Slots
import Proof.Recursive.Admission

/-!
# Coverage of an imported recursive collective

Use the group's actual position keys. The common index resolves each flow
to its stage and transport, checks the byte amount and shape, rejects
duplicate positions and supplies exact group cardinality. The two optional
predecessors denote the results of the singleton lookups in the image.
An entry takes external waits checked separately in the common pass.

The scan below calls the extracted binder at each source and destination.
The transport field is the result of classifying the validated generator.
`none` denotes a notification, `some false` TCP and `some true` RoCE.
A shared fabric discriminant is required only for non-notifications.
-/

namespace RecursiveProof

open Aeneas Aeneas.Std Result Protocols RustRecursive RecursiveSpec

structure IndexedRow where
  stage : Stage
  source : U64
  target : U64
  peer : U32
  bytes : U64
  transport : Option Bool
  localAck : Option Stage
  inbound : Option Stage

def IndexedRow.edge (x : IndexedRow) := importedEdge x.stage

def IndexedRow.key (x : IndexedRow) :=
  (x.stage.collective_id,x.stage.phase,x.stage.channel.val,x.stage.rank.val,x.stage.step.val)

def IndexedRow.endpoints (x : IndexedRow) : List (Nat × U64) :=
  [(x.stage.rank.val,x.source),(x.peer.val,x.target)]

/-- The common stage and partition passes supply this information.
Neither correctness of the peer nor completeness of a phase is assumed. -/
structure Table (p : Profile) (id : U64) (n : U32) (total count : U64)
    (rows : List IndexedRow) : Prop where
  size : n.val = p.ranks
  bytes : total.val = p.total
  measured : count.val = rows.length
  unique : (rows.map IndexedRow.key).Nodup
  bounds : ∀ x ∈ rows, RowBounds p id x.stage
  payload : ∀ x ∈ rows, x.bytes = x.stage.chunk_bytes

def Waiting (id : U64) (x : IndexedRow) (a b : Edge) : Prop :=
  ∃ left right, x.localAck = some left ∧ x.inbound = some right ∧
    position id a left ∧ position id b right

structure Matching (p : Profile) (id : U64) (x : IndexedRow) : Prop where
  row : RowMatches p id x.edge x.stage
  destination : x.peer.val = x.edge.target p
  waits : ∀ a b, x.edge.waits p = some (a,b) → Waiting id x a b

def HostMap (p : Profile) (rows : List IndexedRow) (atRank : Nat → U64) : Prop :=
  (∀ r t, r < p.ranks → t < p.ranks → atRank r = atRank t → r = t) ∧
  ∀ x ∈ rows, x.source = atRank x.edge.rank ∧ x.target = atRank (x.edge.target p)

structure Schedule (p : Profile) (id : U64) (rows : List IndexedRow) : Prop where
  admitted : p.fits = true
  nonempty : 0 < p.depth
  cover : (rows.map IndexedRow.edge).Perm (edges p)
  matchesAt : ∀ x ∈ rows, Matching p id x
  payload : ∀ x ∈ rows, x.bytes.val = (x.edge.chunk p).2
  hosts : ∃ atRank, HostMap p rows atRank
  fabric : ∃ kind, ∀ x ∈ rows, x.transport = none ∨ x.transport = some kind

variable {p : Profile} {id total count : U64} {n k : U32} {v : Slots}
  {rows : List IndexedRow} {x : IndexedRow}

def Passed (k : U32) (v : Slots) (x : IndexedRow) : Prop :=
  validate.recursive.policy x.stage = ok true ∧
  (∃ slot, v.val[x.stage.rank.val]? = some slot ∧
    validate.recursive.row x.stage k slot = ok (some x.peer)) ∧
  (validate.recursive.entry x.stage = ok true ∨
    (validate.recursive.entry x.stage = ok false ∧
      ∃ left right, x.localAck = some left ∧ x.inbound = some right ∧
        validate.recursive.join x.stage k left right = ok true))

abbrev Hosts := Nat → Option U64

inductive Scan : Hosts → List (Nat × U64) → Hosts → Prop where
  | nil (t) : Scan t [] t
  | cons {t tail final r host next}
      (check : validate.recursive.bind (t r) host = ok (true,next))
      (rest : Scan (Function.update t r next) tail final) :
      Scan t ((r,host)::tail) final

def HostCheck (p : Profile) (rows : List IndexedRow) : Prop :=
  ∃ final, Scan (fun _ => none) (rows.flatMap IndexedRow.endpoints) final ∧
    none ∉ (List.range p.ranks).map final ∧ ((List.range p.ranks).map final).Nodup

def Consistent (rows : List IndexedRow) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows, ∀ a b, x.transport = some a → y.transport = some b → a = b

def Checked (p : Profile) (n : U32) (total count : U64) (rows : List IndexedRow) : Prop :=
  ∃ k v, validate.recursive.judge n total (p.op == .allReduce) count = ok (some k) ∧
    recursive.slots n = ok v ∧ (∀ x ∈ rows, Passed k v x) ∧
    HostCheck p rows ∧ Consistent rows

/-! ## Recording the two directed endpoints -/

theorem bind_refines (slot : Option U64) (host : U64) :
    validate.recursive.bind slot host =
      ok (decide (slot = none ∨ slot = some host),some (slot.getD host)) := by
  cases slot <;> simp [validate.recursive.bind]

theorem bind_success {slot next : Option U64} {host : U64} :
    validate.recursive.bind slot host = ok (true,next) ↔
      (slot = none ∨ slot = some host) ∧ next = some host := by
  rw [bind_refines,Result.ok.injEq, Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨same,eq⟩
    exact ⟨same,by rcases same with rfl | rfl <;> exact eq.symm⟩
  · rintro ⟨same,rfl⟩
    exact ⟨same,by rcases same with rfl | rfl <;> rfl⟩

variable {first final : Hosts} {xs ys : List (Nat × U64)}

/-- A cut of the position index can occur anywhere. Both pieces use the
same intermediate host table, including assignments from incoming links. -/
theorem scan_append :
    Scan first (xs ++ ys) final ↔ ∃ mid, Scan first xs mid ∧ Scan mid ys final := by
  induction xs generalizing first with
  | nil =>
    constructor
    · exact fun h => ⟨first,.nil _,h⟩
    · rintro ⟨_,h,rest⟩
      cases h
      exact rest
  | cons head tail ih =>
    constructor
    · intro h
      cases h with
      | cons check rest =>
        obtain ⟨m,l,r⟩ := ih.mp rest
        exact ⟨m,.cons check l,r⟩
    · rintro ⟨m,l,r⟩
      cases l with
      | cons check rest => exact .cons check (ih.mpr ⟨m,rest,r⟩)

/-- The final table records exactly the old values and all bindings in
the successfully scanned prefix. A conflicting host cannot overwrite one. -/
theorem Scan.lookup (h : Scan first xs final) (r : Nat) (host : U64) :
    final r = some host ↔ first r = some host ∨ (r,host) ∈ xs := by
  induction h with
  | nil => simp
  | @cons t tail final i value next check _ ih =>
    obtain ⟨same,rfl⟩ := bind_success.mp check
    rw [ih, List.mem_cons, Prod.mk.injEq]
    by_cases eq : r = i
    · subst i
      rcases same with old | old <;> simp [old,eq_comm]
    · simp [eq]

private theorem scan_exists (atRank : Nat → U64)
    (old : ∀ r, first r = none ∨ first r = some (atRank r))
    (pins : ∀ pin ∈ xs, pin.2 = atRank pin.1) : ∃ final, Scan first xs final := by
  induction xs generalizing first with
  | nil => exact ⟨_,.nil _⟩
  | cons pin tail ih =>
    obtain ⟨r,value⟩ := pin
    have eq : value = atRank r := pins _ (.head _)
    subst value
    obtain ⟨final,rest⟩ := ih (first := Function.update first r (some (atRank r)))
      (by intro i; by_cases hi : i = r <;> simp [hi,old i])
      (fun p h => pins p (.tail _ h))
    exact ⟨final,.cons (bind_success.mpr ⟨old r,rfl⟩) rest⟩

private theorem row_at_rank (pos : 0 < p.depth)
    (perm : (rows.map IndexedRow.edge).Perm (edges p)) {r : Nat} (hr : r < p.ranks) :
    ∃ x ∈ rows, x.edge.rank = r := by
  let e : Edge := ⟨p.op == .allGather,r,1⟩
  have mem : e ∈ edges p := by
    refine mem_edges.mpr ⟨?_,hr,by exact Nat.le_refl _,pos⟩
    cases op : p.op <;> simp [e,op,Op.phases]
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
  exact ⟨x,hx,congrArg Edge.rank eq⟩

private theorem final_at (scan : Scan (fun _ => none) (rows.flatMap IndexedRow.endpoints) final)
    (hx : x ∈ rows) :
    final x.edge.rank = some x.source ∧ final x.peer.val = some x.target :=
  ⟨(scan.lookup _ _).mpr (.inr (List.mem_flatMap.mpr ⟨x,hx,.head _⟩)),
    (scan.lookup _ _).mpr (.inr (List.mem_flatMap.mpr ⟨x,hx,.tail _ (.head _)⟩))⟩

/-- For every rank the source row fills a slot, possibly already bound by
a destination. Conversely every injective assignment reproduces the accepted
scan, independent of the order in which those two directions are seen. -/
theorem host_check_iff (h : p.fits = true) (pos : 0 < p.depth)
    (perm : (rows.map IndexedRow.edge).Perm (edges p))
    (valid : ∀ x ∈ rows, Matching p id x) :
    HostCheck p rows ↔ ∃ atRank, HostMap p rows atRank := by
  constructor
  · rintro ⟨final,scan,full,unique⟩
    let atRank := fun r => (final r).getD 0#u64
    have field : ∀ r < p.ranks, final r = some (atRank r) := by
      intro r hr
      have no : final r ≠ none := fun hz => full (List.mem_map.mpr ⟨r,List.mem_range.mpr hr,hz⟩)
      unfold atRank
      cases eq : final r
      · contradiction
      · rfl
    refine ⟨atRank,?_,?_⟩
    · intro r t hr ht eq
      exact (List.nodup_map_iff_inj_on List.nodup_range).mp unique r (List.mem_range.mpr hr)
        t (List.mem_range.mpr ht) (by rw [field r hr, field t ht,eq])
    · intro x hx
      obtain ⟨source,target⟩ := final_at scan hx
      have ok := valid x hx
      rw [field x.edge.rank (mem_edges.mp ok.row.edge).2.1] at source
      rw [ok.destination,field _ (target_lt h ok.row.edge)] at target
      exact ⟨Option.some.inj source.symm,Option.some.inj target.symm⟩
  · rintro ⟨atRank,distinct,links⟩
    have pins : ∀ pin ∈ rows.flatMap IndexedRow.endpoints, pin.2 = atRank pin.1 := by
      intro pin hp
      obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hp
      obtain ⟨source,target⟩ := links x hx
      simp [IndexedRow.endpoints] at mem
      rcases mem with rfl | rfl
      · exact source
      · exact target.trans (congrArg atRank (valid x hx).destination.symm)
    obtain ⟨final,scan⟩ := scan_exists atRank (first := fun _ => none) (fun _ => .inl rfl) pins
    have field : ∀ r < p.ranks, final r = some (atRank r) := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := row_at_rank pos perm hr
      rw [(final_at scan hx).1,(links x hx).1]
    refine ⟨final,scan,?_,List.Nodup.map_on ?_ List.nodup_range⟩
    · intro mem
      obtain ⟨r,hr,hole⟩ := List.mem_map.mp mem
      rw [field r (List.mem_range.mp hr)] at hole
      contradiction
    · intro r hr t ht eq
      rw [List.mem_range] at hr ht
      rw [field r hr,field t ht] at eq
      exact distinct r t hr ht (Option.some.inj eq)

theorem transport_iff :
    Consistent rows ↔ ∃ kind, ∀ x ∈ rows, x.transport = none ∨ x.transport = some kind := by
  constructor
  · intro same
    by_cases any : ∃ x ∈ rows, ∃ a, x.transport = some a
    · obtain ⟨x,hx,a,ha⟩ := any
      refine ⟨a,fun y hy => ?_⟩
      cases hb : y.transport with
      | none => exact .inl rfl
      | some b => exact .inr (congrArg some (same y hy x hx b a hb ha))
    · refine ⟨false,fun x hx => .inl ?_⟩
      cases eq : x.transport with
      | none => rfl
      | some a => exact False.elim (any ⟨x,hx,a,eq⟩)
  · rintro ⟨kind,same⟩ x hx y hy a b ha hb
    have ax := same x hx
    have by' := same y hy
    simp [ha] at ax
    simp [hb] at by'
    exact ax.trans by'.symm

/-! ## Reading each checked row -/

private theorem checked_target (h : p.fits = true) (bounds : RowBounds p id x.stage)
    (hk : k.val = p.depth) (slots : SlotsOk p v)
    (policy : validate.recursive.policy x.stage = ok true) :
    (∃ slot, v.val[x.stage.rank.val]? = some slot ∧
      validate.recursive.row x.stage k slot = ok (some x.peer)) ↔
      RowMatches p id x.edge x.stage ∧ x.peer.val = x.edge.target p := by
  obtain ⟨slot,index,hv⟩ := slots.atRank _ bounds.rankLt
  obtain ⟨out,eq,_,yes⟩ := row_refines h bounds policy hk hv
  simp only [index,Option.some.injEq,exists_eq_left',eq,Result.ok.injEq]
  exact yes x.peer

private theorem checked_waits (h : p.fits = true) (row : RowMatches p id x.edge x.stage)
    (hk : k.val = p.depth) :
    (validate.recursive.entry x.stage = ok true ∨
      (validate.recursive.entry x.stage = ok false ∧
        ∃ left right, x.localAck = some left ∧ x.inbound = some right ∧
          validate.recursive.join x.stage k left right = ok true)) ↔
      ∀ a b, x.edge.waits p = some (a,b) → Waiting id x a b := by
  rw [row.entry]
  cases hw : x.edge.waits p with
  | none => simp
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only [Option.isNone_some,Result.ok.injEq,Bool.false_eq_true,false_or,true_and,
      Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨left,right,l,r,pass⟩ _ _ ⟨rfl,rfl⟩
      obtain ⟨yes,eq,iff⟩ := join_refines h row hk hw left right
      rw [pass,Result.ok.injEq] at eq
      exact ⟨left,right,l,r,iff.mp eq.symm⟩
    · intro waits
      obtain ⟨left,right,l,r,pos⟩ := waits a b ⟨rfl,rfl⟩
      obtain ⟨yes,eq,iff⟩ := join_refines h row hk hw left right
      exact ⟨left,right,l,r,by rw [eq,iff.mpr pos]⟩

/-- The exact row decision in either direction. It reads the physical
slot vector at this rank and checks both singleton lookups on non-entries. -/
theorem passed_iff (h : p.fits = true) (bounds : RowBounds p id x.stage)
    (hk : k.val = p.depth) (slots : SlotsOk p v) :
    Passed k v x ↔ Matching p id x := by
  constructor
  · rintro ⟨policy,result,waits⟩
    obtain ⟨row,target⟩ := (checked_target h bounds hk slots policy).mp result
    exact ⟨row,target,(checked_waits h row hk).mp waits⟩
  · intro matched
    have policy := matched.row.policy_checked
    exact ⟨policy,(checked_target h bounds hk slots policy).mpr ⟨matched.row,matched.destination⟩,
      (checked_waits h matched.row hk).mpr matched.waits⟩

/-! ## Exact coverage -/

theorem edge_cover (es : List Edge) (unique : es.Nodup) (sub : es ⊆ edges p) :
    es.length = p.count ↔ es.Perm (edges p) := by
  rw [← edges_length]
  constructor
  · intro len
    apply (List.perm_ext_iff_of_nodup unique (edges_nodup p)).mpr
    intro e
    refine ⟨fun he => sub he,fun he => ?_⟩
    by_contra missing
    have longer := List.nodup_cons.mpr ⟨missing,unique⟩
    have := longer.length_le_of_subset (List.cons_subset.mpr ⟨he,sub⟩)
    rw [List.length_cons] at this
    omega
  · exact fun perm => perm.length_eq

private def edgeKey (id : U64) (e : Edge) := (id,phase e.gather,(0 : Nat),e.rank,e.step)

theorem Table.unique_edges (table : Table p id n total count rows)
    (valid : ∀ x ∈ rows, Matching p id x) : (rows.map IndexedRow.edge).Nodup := by
  have keys : (rows.map IndexedRow.edge).map (edgeKey id) = rows.map IndexedRow.key := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have m := (valid x hx).row
    simp only [Function.comp_apply,edgeKey,IndexedRow.key,m.group,m.tag,m.policy.1,m.rank,m.step]
  exact List.Nodup.of_map _ (keys.symm ▸ table.unique)

theorem Table.positions (table : Table p id n total count rows)
    (valid : ∀ x ∈ rows, Matching p id x) :
    count.val = p.count ↔ (rows.map IndexedRow.edge).Perm (edges p) := by
  have sub : rows.map IndexedRow.edge ⊆ edges p := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact (valid x hx).row.edge
  rw [← edge_cover _ (table.unique_edges valid) sub, List.length_map,table.measured]

private theorem judge_result (table : Table p id n total count rows) :
    ∃ out, validate.recursive.judge n total (p.op == .allReduce) count = ok out ∧
      out.map (·.val) = if p.fits = true ∧ 0 < p.depth ∧ count.val = p.count
        then some p.depth else none := by
  have shape : Profile.mk p.op n.val total.val = p := by rw [table.size,table.bytes]
  simpa only [shape] using judge_refines p.op n total count

/-- Under the common table contract, the actual checker decisions in
this group succeed exactly for a complete, consistently placed schedule.
The permutation conclusion does not depend on the order of the scan. -/
theorem judge_coverage (table : Table p id n total count rows) :
    Checked p n total count rows ↔ Schedule p id rows := by
  obtain ⟨out,judge,result⟩ := judge_result table
  constructor
  · rintro ⟨k,v,accept,built,passed,hosts,fabric⟩
    rw [accept,Result.ok.injEq] at judge
    rw [← judge,Option.map_some] at result
    split at result
    · rename_i good
      obtain ⟨h,pos,len⟩ := good
      have hk := Option.some.inj result
      obtain ⟨w,make,ok⟩ := slots_refines h n table.size
      rw [built,Result.ok.injEq] at make
      subst w
      have valid : ∀ x ∈ rows, Matching p id x :=
        fun x hx => (passed_iff h (table.bounds x hx) hk ok).mp (passed x hx)
      have perm := (table.positions valid).mp len
      refine ⟨h,pos,perm,valid,?_,(host_check_iff h pos perm valid).mp hosts,
        transport_iff.mp fabric⟩
      intro x hx
      rw [table.payload x hx,(valid x hx).row.bytes]
    · contradiction
  · intro schedule
    have h := schedule.admitted
    have pos := schedule.nonempty
    have valid := schedule.matchesAt
    have perm := schedule.cover
    have len := (table.positions valid).mpr perm
    rw [ite_eq_left ⟨h,pos,len⟩] at result
    obtain ⟨k,rfl,hk⟩ := Option.map_eq_some_iff.mp result
    obtain ⟨v,built,ok⟩ := slots_refines h n table.size
    exact ⟨k,v,judge,built,fun x hx => (passed_iff h (table.bounds x hx) hk ok).mpr (valid x hx),
      (host_check_iff h pos perm valid).mpr schedule.hosts,transport_iff.mpr schedule.fabric⟩

/-! ## Reference lookup in the position table -/

/-- Whenever a singleton dependency resolves to this collective, its
identity occurs in the indexed rows. This is a property of the flow index,
with no assumption about which predecessor rank or step it will return. -/
def Resolved (id : U64) (rows : List IndexedRow) : Prop :=
  ∀ x ∈ rows, ∀ s, (x.localAck = some s ∨ x.inbound = some s) →
    s.collective_id = id → ∃ y ∈ rows, y.stage = s

theorem Schedule.unique_edge (schedule : Schedule p id rows) {y : IndexedRow}
    (hx : x ∈ rows) (hy : y ∈ rows) (eq : x.edge = y.edge) : x = y := by
  have unique := schedule.cover.nodup_iff.mpr (edges_nodup p)
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ unique)).mp unique _ hx _ hy eq

/-- Both looked-up identities occur at their unique required rows. The
incoming transport payload is the exact byte threshold for this wait. -/
theorem Schedule.resolved_waits (schedule : Schedule p id rows) (lookup : Resolved id rows)
    (hx : x ∈ rows) {a b : Edge} (hw : x.edge.waits p = some (a,b)) :
    ∃ y ∈ rows, ∃ z ∈ rows, x.localAck = some y.stage ∧ x.inbound = some z.stage ∧
      y.edge = a ∧ z.edge = b ∧ y.source = x.source ∧ z.target = x.source ∧
      ∀ entry, x.edge.join p entry = some z.bytes.val := by
  have ok := schedule.matchesAt x hx
  obtain ⟨left,right,hl,hr,pl,pr⟩ := ok.waits a b hw
  obtain ⟨y,hy,rfl⟩ := lookup x hx left (.inl hl) pl.1
  obtain ⟨z,hz,rfl⟩ := lookup x hx right (.inr hr) pr.1
  have l : y.edge = a := position_decodes pl
  have r : z.edge = b := position_decodes pr
  obtain ⟨_,_,src,dst,_,_⟩ := waits_decrease schedule.admitted ok.row.edge hw
  obtain ⟨atRank,_,hosts⟩ := schedule.hosts
  refine ⟨y,hy,z,hz,hl,hr,l,r,?_,?_,?_⟩
  · rw [(hosts y hy).1,(hosts x hx).1,l,src]
  · rw [(hosts z hz).2,(hosts x hx).1,r,dst]
  · intro entry
    have nonfirst : x.edge.round p ≠ 1 := by
      intro first
      rw [(waits_none ok.row.edge).mpr first] at hw
      contradiction
    rw [join_eq schedule.admitted ok.row.edge,hw,schedule.payload z hz,r]
    simp [nonfirst]

end RecursiveProof

namespace RecursiveWitness

open Aeneas Aeneas.Std RecursiveSpec RecursiveProof

/-! Canonical typed identity for a bounded edge. Word projection is total.
The bounds below show that each projected field retains its exact value. -/

def word32 (x : Nat) : U32 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U32.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

def word64 (x : Nat) : U64 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U64.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

theorem word32_val {x : Nat} (h : x < 2^32) : (word32 x).val = x := by
  rw [word32, UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt h]

theorem word64_val {x : Nat} (h : x < 2^64) : (word64 x).val = x := by
  rw [word64, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt h]

def stageOf (p : Profile) (id : U64) (e : Edge) : Stage :=
  { collective_id := id, algorithm := algorithm p.op, channel := 0#u32
    group_size := word32 p.ranks, declared_total_bytes := word64 p.total
    rank := word32 e.rank, phase := phase e.gather, step := word32 e.step
    chunk_policy := .EqualRemainderLast, channel_policy := .Recursive
    chunk_offset_bytes := word64 (e.chunk p).1, chunk_bytes := word64 (e.chunk p).2
    rendezvous := none }

theorem stageOf_matches {p : Profile} {e : Edge} (h : p.fits = true) (he : e ∈ edges p)
    (id : U64) : RowMatches p id e (stageOf p id e) := by
  obtain ⟨_,n,_,_,t,_,_⟩ := (fits_iff p).mp h
  obtain ⟨_,r,lo,hi⟩ := mem_edges.mp he
  obtain ⟨_,size⟩ := chunk_bounds h he
  have k := depth_bound h
  have rank := word32_val (r.trans n)
  have step := word32_val (show e.step < 2^32 by omega)
  exact ⟨⟨rfl,rfl,word32_val n,word64_val t,rank.symm ▸ r,step.symm ▸ lo⟩,he,
    ⟨rfl,rfl,rfl⟩,rfl,rank,step,word64_val (by omega),word64_val (by omega)⟩

end RecursiveWitness
