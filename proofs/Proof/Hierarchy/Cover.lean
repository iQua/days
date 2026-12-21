import Proof.Hierarchy.Validate
import Proof.Hierarchy.Scan

/-!
# Coverage of an imported hierarchy

The common group index resolves each flow, rejects duplicate positions,
checks the rank and byte amount and supplies exact row counts. The peer
column records the output of the extracted row check. Each optional input
is the result of a singleton predecessor lookup. External predecessors at
entries are checked independently. A transport is a local notification
(`none`) or one of the two fabric discriminants (TCP and RoCE).

The slot scan calls the extracted binder in source then destination order.
The result is passed through the extracted placement loop. No permutation,
physical locality, prior-step source, unique channel or fabric agreement
is assumed in the table contract.
-/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols RustHierarchy HierarchySpec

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

structure Table (id : U64) (n : U32) (total count : U64) (rows : List IndexedRow) : Prop where
  measured : count.val = rows.length
  unique : (rows.map IndexedRow.key).Nodup
  group : ∀ x ∈ rows, x.stage.collective_id = id ∧ x.stage.algorithm = .HierarchicalAllReduce ∧
    x.stage.group_size = n ∧ x.stage.declared_total_bytes = total
  bounds : ∀ x ∈ rows, x.stage.rank.val < n.val ∧ 0 < x.stage.step.val
  payload : ∀ x ∈ rows, x.bytes = x.stage.chunk_bytes
  dense : ∀ x ∈ rows, x.source ≠ core.num.U64.MAX ∧ x.target ≠ core.num.U64.MAX

def Waiting (id : U64) (x : IndexedRow) (a b : Edge) : Prop :=
  ∃ left right, x.localAck = some left ∧ x.inbound = some right ∧
    position id a left ∧ position id b right

structure Matching (p : Profile) (stride : Nat) (id : U64) (x : IndexedRow) : Prop where
  row : RowMatches p stride id x.edge x.stage x.transport.isNone x.peer.val
  waits : ∀ a b, x.edge.waits p = some (a,b) → Waiting id x a b

abbrev Hosts := Nat → U64

def hostValues (p : Profile) (atRank : Hosts) :=
  (List.range p.ranks).map (fun r => (atRank r).val)

def HostMap (p : Profile) (stride : Nat) (rows : List IndexedRow) (atRank : Hosts) : Prop :=
  profile p stride (hostValues p atRank) = some p ∧
  ∀ x ∈ rows, x.source = atRank x.edge.rank ∧ x.target = atRank (x.edge.target p)

structure Schedule (p : Profile) (stride : Nat) (id : U64) (rows : List IndexedRow) : Prop where
  admitted : p.fits = true
  nonempty : 0 < p.steps
  cover : (rows.map IndexedRow.edge).Perm (edges p)
  matchesAt : ∀ x ∈ rows, Matching p stride id x
  payload : ∀ x ∈ rows, x.bytes.val = (x.edge.chunk p).2
  hosts : ∃ atRank, HostMap p stride rows atRank
  fabric : ∃ kind, ∀ x ∈ rows, x.transport = none ∨ x.transport = some kind

variable {p : Profile} {stride : Nat} {id total count : U64} {n channel : U32} {t : Shape}
  {rows : List IndexedRow} {x : IndexedRow}

def Passed (t : Shape) (x : IndexedRow) : Prop :=
  validate.hierarchy.policy x.stage = ok true ∧
  validate.hierarchy.row x.stage t x.transport.isNone = ok (some x.peer) ∧
  (validate.hierarchy.entry x.stage = ok true ∨
    (validate.hierarchy.entry x.stage = ok false ∧
      ∃ left right, x.localAck = some left ∧ x.inbound = some right ∧
        validate.hierarchy.join x.stage t left right = ok true))

inductive Scan : Hosts → List (Nat × U64) → Hosts → Prop where
  | nil (slots) : Scan slots [] slots
  | cons {slots tail final r host next}
      (check : validate.hierarchy.bind (slots r) host = ok (true,next))
      (rest : Scan (Function.update slots r next) tail final) :
      Scan slots ((r,host)::tail) final

def HostCheck (n channel : U32) (t : Shape) (rows : List IndexedRow) : Prop :=
  ∃ final hosts stride,
    Scan (fun _ => core.num.U64.MAX) (rows.flatMap IndexedRow.endpoints) final ∧
    (hosts : Slice U64).val = (List.range n.val).map final ∧
    channel / 65536#u32 = ok stride ∧ hierarchy.placed hosts t.1 stride = ok true

def Consistent (rows : List IndexedRow) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows, ∀ a b, x.transport = some a → y.transport = some b → a = b

def Checked (n : U32) (total count : U64) (rows : List IndexedRow) : Prop :=
  ∃ channel t, (∀ x ∈ rows, x.stage.channel = channel) ∧
    validate.hierarchy.judge n total channel count = ok (some t) ∧
    (∀ x ∈ rows, Passed t x) ∧ HostCheck n channel t rows ∧ Consistent rows

/-! ## Recording the two directed endpoints -/

theorem bind_refines (slot host : U64) :
    validate.hierarchy.bind slot host =
      ok (decide (slot = core.num.U64.MAX ∨ slot = host),
        if slot = core.num.U64.MAX then host else slot) := by
  by_cases empty : slot = core.num.U64.MAX <;> simp [validate.hierarchy.bind,empty]

theorem bind_success {slot next host : U64} :
    validate.hierarchy.bind slot host = ok (true,next) ↔
      (slot = core.num.U64.MAX ∨ slot = host) ∧ next = host := by
  rw [bind_refines,Result.ok.injEq,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨same,eq⟩
    refine ⟨same,?_⟩
    rw [← eq]
    rcases same with rfl | rfl <;> simp
  · rintro ⟨same,rfl⟩
    exact ⟨same,by rcases same with rfl | rfl <;> simp⟩

variable {first final : Hosts} {xs ys : List (Nat × U64)}

/-- A cut of the position index retains every binding already made. -/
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

theorem Scan.lookup (h : Scan first xs final) (r : Nat) (host : U64)
    (known : host ≠ core.num.U64.MAX) :
    final r = host ↔ first r = host ∨ (r,host) ∈ xs := by
  induction h with
  | nil => simp
  | @cons t tail final i value next check _ ih =>
    obtain ⟨same,rfl⟩ := bind_success.mp check
    rw [ih,List.mem_cons,Prod.mk.injEq]
    by_cases eq : r = i
    · subst i
      rcases same with old | old <;> simp [old,Ne.symm known,eq_comm]
    · simp [eq]

private theorem scan_exists (atRank : Hosts)
    (old : ∀ r, first r = core.num.U64.MAX ∨ first r = atRank r)
    (pins : ∀ pin ∈ xs, pin.2 = atRank pin.1) : ∃ final, Scan first xs final := by
  induction xs generalizing first with
  | nil => exact ⟨_,.nil _⟩
  | cons pin tail ih =>
    obtain ⟨r,value⟩ := pin
    have eq : value = atRank r := pins _ (.head _)
    subst value
    obtain ⟨final,rest⟩ := ih (first := Function.update first r (atRank r))
      (by intro i; by_cases hi : i = r <;> simp [hi,old i])
      (fun p h => pins p (.tail _ h))
    exact ⟨final,.cons (bind_success.mpr ⟨old r,rfl⟩) rest⟩

private theorem row_at_rank (pos : 0 < p.steps)
    (perm : (rows.map IndexedRow.edge).Perm (edges p)) {r : Nat} (hr : r < p.ranks) :
    ∃ x ∈ rows, x.edge.rank = r := by
  let edge : Edge := ⟨false,r,1⟩
  have mem : edge ∈ edges p := mem_edges.mpr ⟨hr,by exact Nat.le_refl _,pos⟩
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
  exact ⟨x,hx,congrArg Edge.rank eq⟩


private theorem final_at (table : Table id n total count rows)
    (scan : Scan (fun _ => core.num.U64.MAX) (rows.flatMap IndexedRow.endpoints) final)
    (hx : x ∈ rows) : final x.edge.rank = x.source ∧ final x.peer.val = x.target :=
  ⟨(scan.lookup _ _ (table.dense x hx).1).mpr (.inr (List.mem_flatMap.mpr ⟨x,hx,.head _⟩)),
    (scan.lookup _ _ (table.dense x hx).2).mpr
      (.inr (List.mem_flatMap.mpr ⟨x,hx,.tail _ (.head _)⟩))⟩

private theorem placed_table (h : p.fits = true) (size : n.val = p.ranks)
    (width : channel.val / 65536 = stride) (hg : t.1.val = p.localRanks) (atRank : Hosts) :
    (∃ hosts : Slice U64, ∃ w : U32,
      hosts.val = (List.range n.val).map atRank ∧
      channel / 65536#u32 = ok w ∧ hierarchy.placed hosts t.1 w = ok true) ↔
      profile p stride (hostValues p atRank) = some p := by
  obtain ⟨w,div,wv⟩ := success (U32.div_spec channel (y := 65536#u32) (by decide))
  change w.val = channel.val / 65536 at wv
  rw [width] at wv
  have len : (hostValues p atRank).length = p.ranks := by simp [hostValues]
  have test (hosts : Slice U64) (eq : hosts.val = (List.range n.val).map atRank) :
      hierarchy.placed hosts t.1 w = ok true ↔ profile p stride (hostValues p atRank) = some p := by
    rw [placed_refines,Result.ok.injEq,hg,wv,eq,size,List.map_map,placement_iff,profile_iff,
      and_iff_right h,and_iff_right len]
    rfl
  constructor
  · rintro ⟨hosts,m,eq,run,pass⟩
    rw [div,Result.ok.injEq] at run
    exact (test hosts eq).mp (run.symm ▸ pass)
  · intro valid
    have bound : ((List.range n.val).map atRank).length ≤ Usize.max := by
      rw [List.length_map,List.length_range]
      scalar_tac
    exact ⟨Slice.from _ bound,w,Slice.from_val _ _,div,(test _ (Slice.from_val _ bound)).mpr valid⟩

/-- Every source position fills its slot. Conversely the same rectangular
    assignment passes in either encounter order for a slot's two roles. -/
theorem host_check_iff (table : Table id n total count rows) (h : p.fits = true)
    (pos : 0 < p.steps) (size : n.val = p.ranks) (width : channel.val / 65536 = stride)
    (hg : t.1.val = p.localRanks) (perm : (rows.map IndexedRow.edge).Perm (edges p))
    (valid : ∀ x ∈ rows, Matching p stride id x) :
    HostCheck n channel t rows ↔ ∃ atRank, HostMap p stride rows atRank := by
  constructor
  · rintro ⟨final,hosts,w,scan,eq,div,placed⟩
    refine ⟨final,(placed_table h size width hg final).mp ⟨hosts,w,eq,div,placed⟩,?_⟩
    intro x hx
    obtain ⟨source,target⟩ := final_at table scan hx
    rw [(valid x hx).row.target] at target
    exact ⟨source.symm,target.symm⟩
  · rintro ⟨atRank,placement,links⟩
    have pins : ∀ pin ∈ rows.flatMap IndexedRow.endpoints, pin.2 = atRank pin.1 := by
      intro pin hp
      obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hp
      obtain ⟨source,target⟩ := links x hx
      simp [IndexedRow.endpoints] at mem
      rcases mem with rfl | rfl
      · exact source
      · exact target.trans (congrArg atRank (valid x hx).row.target.symm)
    obtain ⟨final,scan⟩ := scan_exists atRank (first := fun _ => core.num.U64.MAX)
      (fun _ => .inl rfl) pins
    have same : hostValues p final = hostValues p atRank := by
      apply List.map_congr_left
      intro r hr
      obtain ⟨x,hx,rfl⟩ := row_at_rank pos perm (List.mem_range.mp hr)
      rw [(final_at table scan hx).1,(links x hx).1]
    rw [← same] at placement
    obtain ⟨hosts,w,eq,div,placed⟩ := (placed_table h size width hg final).mpr placement
    exact ⟨final,hosts,w,scan,eq,div,placed⟩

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
    have ay := same y hy
    simp [ha] at ax
    simp [hb] at ay
    exact ax.trans ay.symm


/-! ## Exact row checks and group coverage -/

private theorem checked_target (h : p.fits = true)
    (bounds : RowBounds p stride id x.stage)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps))
    (policy : validate.hierarchy.policy x.stage = ok true) :
    validate.hierarchy.row x.stage t x.transport.isNone = ok (some x.peer) ↔
    RowMatches p stride id x.edge x.stage x.transport.isNone x.peer.val := by
  obtain ⟨out,row,spec⟩ := row_refines h bounds policy shape x.transport.isNone
  rw [row,Result.ok.injEq,IndexedRow.edge,← spec]
  cases out <;> simp [UScalar.eq_equiv]

private theorem checked_waits (h : p.fits = true)
    (row : RowMatches p stride id x.edge x.stage x.transport.isNone x.peer.val)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps)) :
    (validate.hierarchy.entry x.stage = ok true ∨
      (validate.hierarchy.entry x.stage = ok false ∧
        ∃ left right, x.localAck = some left ∧ x.inbound = some right ∧
          validate.hierarchy.join x.stage t left right = ok true)) ↔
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
      obtain ⟨yes,eq,iff⟩ := join_refines h row shape hw left right
      rw [pass,Result.ok.injEq] at eq
      exact ⟨left,right,l,r,iff.mp eq.symm⟩
    · intro waits
      obtain ⟨left,right,l,r,pos⟩ := waits a b ⟨rfl,rfl⟩
      obtain ⟨yes,eq,iff⟩ := join_refines h row shape hw left right
      exact ⟨left,right,l,r,by rw [eq,iff.mpr pos]⟩

theorem passed_iff (h : p.fits = true) (bounds : RowBounds p stride id x.stage)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps)) :
    Passed t x ↔ Matching p stride id x := by
  constructor
  · rintro ⟨policy,result,waits⟩
    have row := (checked_target h bounds shape policy).mp result
    exact ⟨row,(checked_waits h row shape).mp waits⟩
  · intro matched
    have policy := matched.row.policy_checked
    exact ⟨policy,(checked_target h bounds shape policy).mpr matched.row,
      (checked_waits h matched.row shape).mpr matched.waits⟩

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

private def edgeKey (id : U64) (channel : Nat) (e : Edge) :=
  (id,phase e.gather,channel,e.rank,e.step)

theorem Table.unique_edges (table : Table id n total count rows)
    (valid : ∀ x ∈ rows, Matching p stride id x) : (rows.map IndexedRow.edge).Nodup := by
  have keys : (rows.map IndexedRow.edge).map (edgeKey id (p.channel stride)) =
      rows.map IndexedRow.key := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have m := (valid x hx).row
    simp only [Function.comp_apply,edgeKey,IndexedRow.key,m.group,m.tag,m.channel,m.rank,m.step]
  exact List.Nodup.of_map _ (keys.symm ▸ table.unique)

theorem Table.positions (table : Table id n total count rows)
    (valid : ∀ x ∈ rows, Matching p stride id x) :
    count.val = p.count ↔ (rows.map IndexedRow.edge).Perm (edges p) := by
  have sub : rows.map IndexedRow.edge ⊆ edges p := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact (valid x hx).row.edge
  rw [← edge_cover _ (table.unique_edges valid) sub,List.length_map,table.measured]

private theorem Table.bounds_for (table : Table id n total count rows)
    (same : ∀ x ∈ rows, x.stage.channel = channel) (size : n.val = p.ranks)
    (declared : total.val = p.total) (code : channel.val = p.channel stride)
    (hx : x ∈ rows) : RowBounds p stride id x.stage := by
  obtain ⟨group,op,rankCount,bytes⟩ := table.group x hx
  obtain ⟨small,pos⟩ := table.bounds x hx
  exact ⟨group,op,by rw [rankCount,size],by rw [bytes,declared],by rw [same x hx,code],
    by rwa [← size],pos⟩

/-- Completeness follows from actual key uniqueness, exact stage count
    and the extracted upper bound on every step. Empty identity groups
    are absent from the imported partition index. -/
theorem judge_coverage (table : Table id n total count rows) :
    Checked n total count rows ↔
      ∃ (p : Profile) (stride : Nat), n.val = p.ranks ∧ total.val = p.total ∧
        Schedule p stride id rows := by
  constructor
  · rintro ⟨c,t,same,judge,each,hosts,consistent⟩
    let p := decoded n.val total.val c.val
    let stride := c.val / 65536
    obtain ⟨out,eq,value⟩ := judge_refines n total c count
    rw [judge,Result.ok.injEq] at eq
    subst out
    rw [Option.map_some] at value
    split at value
    · next accepted =>
      have shape : shapeVals t = (p.localRanks,p.servers,p.steps) := Option.some.inj value
      obtain ⟨_,h,size,pos,length⟩ := (recognizes_iff _ _ _ _).mp accepted
      have code : c.val = p.channel stride := (Nat.div_add_mod' c.val 65536).symm
      have valid : ∀ x ∈ rows, Matching p stride id x := by
        intro x hx
        exact (passed_iff h (table.bounds_for same size rfl code hx) shape).mp (each x hx)
      have perm := (table.positions valid).mp length
      have field : t.1.val = p.localRanks := congrArg Prod.fst shape
      refine ⟨p,stride,size,rfl,h,pos,perm,valid,?_,
        (host_check_iff (channel := c) table h pos size rfl field perm valid).mp hosts,
        transport_iff.mp consistent⟩
      intro x hx
      rw [table.payload x hx,(valid x hx).row.bytes]
    · contradiction
  · rintro ⟨p,stride,size,declared,schedule⟩
    obtain ⟨atRank,placement,_⟩ := schedule.hosts
    have rect := (profile_iff.mp placement).2.2
    let c := word32 (p.channel stride)
    have code : c.val = p.channel stride := word32_val (flatten_lt rect.limit
      (local_bound schedule.admitted))
    have same (x) (hx : x ∈ rows) : x.stage.channel = c := by
      rw [UScalar.eq_equiv,code,(schedule.matchesAt x hx).row.channel]
    have countEq := (table.positions schedule.matchesAt).mpr schedule.cover
    obtain ⟨decode,width⟩ := decode_channel schedule.admitted stride
    obtain ⟨out,eq,value⟩ := judge_refines n total c count
    have accepted : recognizes p.ranks p.total (p.channel stride) count.val = true := by
      rw [recognizes_iff,decode,width]
      exact ⟨rect.width,schedule.admitted,rfl,schedule.nonempty,countEq⟩
    rw [size,declared,code,decode,ite_eq_left accepted] at value
    obtain ⟨t,rfl,shape⟩ := Option.map_eq_some_iff.mp value
    have field : t.1.val = p.localRanks := congrArg Prod.fst shape
    have physical : c.val / 65536 = stride := by rw [code,width]
    refine ⟨c,t,same,eq,?_,(host_check_iff table schedule.admitted schedule.nonempty size
      physical field schedule.cover schedule.matchesAt).mpr schedule.hosts,
      transport_iff.mpr schedule.fabric⟩
    intro x hx
    have ok := schedule.matchesAt x hx
    exact (passed_iff schedule.admitted ok.row.toRowBounds shape).mpr ok


/-! ## Consequences at the actual indexed positions -/

/-- Port resolution supplies this independently of the algorithm. -/
def Resolved (id : U64) (rows : List IndexedRow) : Prop :=
  ∀ x ∈ rows, ∀ s, (x.localAck = some s ∨ x.inbound = some s) →
    s.collective_id = id → ∃ y ∈ rows, y.stage = s

theorem Schedule.unique_edge (schedule : Schedule p stride id rows) {y : IndexedRow}
    (hx : x ∈ rows) (hy : y ∈ rows) (eq : x.edge = y.edge) : x = y := by
  have unique := schedule.cover.nodup_iff.mpr (edges_nodup p)
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ unique)).mp unique _ hx _ hy eq

theorem Schedule.bounded (schedule : Schedule p stride id rows) (hx : x ∈ rows) :
    x.stage.rank.val < p.ranks ∧ x.peer.val < p.ranks := by
  have matched := (schedule.matchesAt x hx).row
  exact ⟨matched.rankLt,matched.target.symm ▸ target_lt schedule.admitted matched.edge⟩

theorem Schedule.locality (schedule : Schedule p stride id rows) (hx : x ∈ rows) :
    (x.source.val / stride = x.target.val / stride ↔ x.transport = none) ∧
      (x.source.val % stride = x.target.val % stride ↔ x.transport ≠ none) := by
  have m := (schedule.matchesAt x hx).row
  obtain ⟨atRank,placed,links⟩ := schedule.hosts
  have item (r) (hr : r < p.ranks) : hostAt (hostValues p atRank) r = (atRank r).val := by
    have bound : r < (List.range p.ranks).length := by simpa using hr
    simp [hostAt,hostValues,List.getElem?_eq_getElem bound]
  obtain ⟨locality,rail⟩ := target_locality placed m.edge
  rw [item _ (mem_edges.mp m.edge).1,item _ (target_lt schedule.admitted m.edge)] at locality rail
  rw [(links x hx).1,(links x hx).2,locality,rail]
  have carrier := m.carrier
  cases hv : x.transport <;> cases ha : x.edge.rail p <;> simp [hv,ha] at carrier ⊢

/-- Count actual notified and routed rows separately, using each
    transport's measured payload and allowing any index enumeration. -/
theorem Schedule.transport_totals (schedule : Schedule p stride id rows) (routed : Bool) :
    let chosen := rows.filter fun y => y.transport.isSome == routed
    chosen.length = 2 * p.ranks * (axisSize p routed - 1) ∧
      (chosen.map fun y => y.bytes.val).sum = traffic p routed := by
  intro chosen
  have same : ((rows.map IndexedRow.edge).filter fun e => e.rail p == routed) =
      chosen.map IndexedRow.edge := by
    rw [List.filter_map]
    apply congrArg (List.map IndexedRow.edge)
    apply List.filter_congr
    intro y hy
    have mode := (schedule.matchesAt y hy).row.carrier
    cases tr : y.transport <;> cases a : y.edge.rail p <;>
      simp [tr,a] at mode ⊢
  have perm := schedule.cover.filter (fun e => e.rail p == routed)
  rw [same] at perm
  constructor
  · rw [← axis_count,← perm.length_eq,List.length_map]
  · have counts := (perm.map fun e => (e.chunk p).2).sum_eq
    unfold traffic
    rw [← counts,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun y hy => schedule.payload y (List.mem_filter.mp hy).1

/-- Both looked-up identities occur at their unique required positions.
The inbound bytes are the join threshold even when its size comes from
a different axis than the new send. -/
theorem Schedule.resolved_waits (schedule : Schedule p stride id rows) (lookup : Resolved id rows)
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

end HierarchyProof
