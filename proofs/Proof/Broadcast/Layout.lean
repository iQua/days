import Proof.Broadcast.Scan

/-!
# Indexed import and the host table

The common group pass supplies the partition summary, the dimensions and
the result of looking up a single inbound flow. The lookup is used only
when it belongs to this group and channel. Its target is the new source.
External entry waits are checked separately. No agreement between any two
host slots, root rows, or relay steps is part of the table contract.

The rank slots and the separate root scalar form disjoint parts of one
binding map. Slot n denotes the scalar. Only slots below n participate in
the final distinct-host check.
-/

namespace BroadcastProof

open Aeneas Aeneas.Std Result Protocols RustBroadcast BroadcastSpec

structure Index where
  id : U64
  n : U32
  total : U64
  channels : U64
  contiguous : Bool
  counts : Bool
  cols : Columns

def Index.All (a : Index) (P : Nat → IndexedRow → Prop) :=
  ∀ k < a.channels.val, ∀ x ∈ a.cols k, P k x

structure Table (a : Index) : Prop where
  summary : a.contiguous = true ∧ a.counts = true ↔
    ∀ k < a.channels.val, (a.cols k).length = a.n.val - 1 ∧
      ∀ x ∈ a.cols k, x.stage.channel.val = k
  group : a.All fun _ x => x.stage.collective_id = a.id ∧ x.stage.algorithm = .Broadcast ∧
    x.stage.group_size = a.n ∧ x.stage.declared_total_bytes = a.total
  bounds : a.All fun _ x => x.stage.rank.val < a.n.val ∧ 0 < x.stage.step.val ∧
    x.stage.step.val < a.n.val
  payload : a.All fun _ x => x.bytes = x.stage.chunk_bytes
  dense : a.All fun _ x => x.source ≠ core.num.U64.MAX ∧ x.target ≠ core.num.U64.MAX
  lookup : a.All fun k x => ∀ s, x.inbound = some s → s.collective_id = a.id →
    s.channel = x.stage.channel → ∃ y ∈ a.cols k, y.stage = s ∧ y.target = x.source

/-- A tag is absent for a local notification. TCP and RoCE have distinct tags. -/
def Consistent (a : Index) : Prop :=
  a.All fun _ x => a.All fun _ y => ∀ l r, x.transport = some l → y.transport = some r → l = r

def Fabric (a : Index) : Prop :=
  ∃ kind, a.All fun _ x => x.transport = none ∨ x.transport = some kind

theorem consistent_iff (a : Index) : Consistent a ↔ Fabric a := by
  constructor
  · intro consistent
    by_cases used : ∃ k < a.channels.val, ∃ x ∈ a.cols k, ∃ v, x.transport = some v
    · obtain ⟨k,hk,x,hx,v,hv⟩ := used
      refine ⟨v,?_⟩
      intro j hj y hy
      cases eq : y.transport with
      | none => exact Or.inl rfl
      | some w => exact Or.inr (congrArg some (consistent j hj y hy k hk x hx _ _ eq hv))
    · refine ⟨false,?_⟩
      intro j hj y hy
      cases eq : y.transport with
      | none => exact Or.inl rfl
      | some w => exact False.elim (used ⟨j,hj,y,hy,w,eq⟩)
  · rintro ⟨kind,all⟩ k hk x hx j hj y hy l r hl hr
    have left := all k hk x hx
    have right := all j hj y hy
    simp [hl,hr] at left right
    exact left.trans right.symm

abbrev Hosts := Nat → U64

def pins (n : Nat) (x : IndexedRow) : List (Nat × U64) :=
  (x.edge.rank,x.source) :: if x.edge.step = 1 then [(n,UScalar.cast .U64 x.stage.rank)] else []

/-- Last write to the terminal field. A successful step scan gives
exactly one row with the final step, irrespective of its source rank. -/
def terminal (n : Nat) (xs : List IndexedRow) : U64 :=
  ((xs.reverse.find? fun x => x.edge.step == n-1).map IndexedRow.target).getD core.num.U64.MAX

theorem terminal_eq {n : Nat} {xs : List IndexedRow} {x : IndexedRow}
    (steps : (xs.map fun y => y.edge.step).Nodup)
    (hx : x ∈ xs) (last : x.edge.step = n-1) : terminal n xs = x.target := by
  unfold terminal
  cases eq : xs.reverse.find? (fun y => y.edge.step == n-1) with
  | none => exact False.elim ((List.find?_eq_none.mp eq) x (List.mem_reverse.mpr hx) (by simp [last]))
  | some y =>
    have sameStep := List.find?_some eq
    have key : y.edge.step = n-1 := beq_iff_eq.mp sameStep
    have same := List.inj_on_of_nodup_map steps
      (List.mem_reverse.mp (List.mem_of_find?_eq_some eq)) hx (key.trans last.symm)
    rw [same]; rfl

def bindings (a : Index) (missing : Nat → Nat) : List (Nat × U64) :=
  (List.range a.channels.val).flatMap fun k =>
    (a.cols k).flatMap (pins a.n.val) ++ [(missing k,terminal a.n.val (a.cols k))]

inductive Scan : Hosts → List (Nat × U64) → Hosts → Prop where
  | nil (slots) : Scan slots [] slots
  | cons {slots tail final r host next}
      (check : validate.broadcast.bind (slots r) host = ok (true,next))
      (rest : Scan (Function.update slots r next) tail final) :
      Scan slots ((r,host)::tail) final

theorem bind_refines (slot host : U64) :
    validate.broadcast.bind slot host =
      ok (decide (slot = core.num.U64.MAX ∨ slot = host),
        if slot = core.num.U64.MAX then host else slot) := by
  by_cases empty : slot = core.num.U64.MAX <;> simp [validate.broadcast.bind,empty]

theorem bind_success {slot next host : U64} :
    validate.broadcast.bind slot host = ok (true,next) ↔
      (slot = core.num.U64.MAX ∨ slot = host) ∧ next = host := by
  rw [bind_refines,Result.ok.injEq,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨same,eq⟩
    refine ⟨same,?_⟩
    rw [← eq]
    rcases same with rfl | rfl <;> simp
  · rintro ⟨same,rfl⟩
    exact ⟨same,by rcases same with rfl | rfl <;> simp⟩

variable {a : Index} {first final : Hosts} {ps : List (Nat × U64)}
  {m : Nat → Nat} {k : Nat} {x : IndexedRow}

theorem Scan.lookup (h : Scan first ps final) (r : Nat) (host : U64)
    (known : host ≠ core.num.U64.MAX) (mem : (r,host) ∈ ps) : final r = host := by
  suffices ∀ (r : Nat) (host : U64), host ≠ core.num.U64.MAX →
      (first r = host ∨ (r,host) ∈ ps) → final r = host from this r host known (.inr mem)
  clear known mem r host
  induction h with
  | nil => simp
  | @cons t tail final i value next check _ ih =>
    obtain ⟨same,rfl⟩ := bind_success.mp check
    intro r host known seen
    apply ih r host known
    rw [List.mem_cons,Prod.mk.injEq] at seen
    rcases seen with old|⟨rfl,rfl⟩|later
    · left
      by_cases eq : r = i
      · subst i
        rw [Function.update_self]
        exact (same.resolve_left (by rw [old]; exact known)).symm.trans old
      · rwa [Function.update_of_ne eq]
    · left; simp
    · exact Or.inr later

theorem scan_exists (values : Hosts) (matched : ∀ pin ∈ ps, pin.2 = values pin.1)
    (old : ∀ r, first r = core.num.U64.MAX ∨ first r = values r) : ∃ final, Scan first ps final := by
  induction ps generalizing first with
  | nil => exact ⟨_,.nil _⟩
  | cons pin tail ih =>
    obtain ⟨r,value⟩ := pin
    have eq : value = values r := matched _ (.head _)
    subst value
    obtain ⟨final,rest⟩ := ih (first := Function.update first r (values r))
      (fun p h => matched p (.tail _ h))
      (by intro i; by_cases hi : i = r <;> simp [hi,old i])
    exact ⟨final,.cons (bind_success.mpr ⟨old r,rfl⟩) rest⟩

theorem Scan.source (run : Scan first (bindings a m) final) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) : final x.edge.rank = x.source :=
  run.lookup _ _ (table.dense k hk x hx).1
    (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,.head _⟩)⟩)

theorem Scan.root (run : Scan first (bindings a m) final)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) (one : x.edge.step = 1) :
    x.edge.rank = (final a.n.val).val := by
  have known : UScalar.cast .U64 x.stage.rank ≠ core.num.U64.MAX := by
    rw [Ne,UScalar.eq_equiv,Admission.widen]
    have mx : core.num.U64.MAX.val = 2^64-1 := by simp [core.num.U64.MAX]; decide
    rw [mx]; scalar_tac
  have eq := run.lookup a.n.val _ known
    (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,by simp [pins,one]⟩)⟩)
  rw [eq,Admission.widen]; rfl

theorem Scan.last (run : Scan first (bindings a m) final) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k)
    (steps : ((a.cols k).map fun y => y.edge.step).Nodup) (last : x.edge.step = a.n.val-1) :
    final (m k) = x.target := by
  apply run.lookup _ _ (table.dense k hk x hx).2
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_append_right _
    (by rw [terminal_eq steps hx last]; exact .head _)⟩

/-- A host vector has no equal adjacent elements after sorting exactly
when it has no repetition. The specification records that final check
without depending on the standard library's choice of sorting algorithm. -/
def distinct (n : Nat) (values : Hosts) := ((List.range n).map values).Nodup

theorem adjacent_iff {n : Nat} {values : Hosts} {sorted : List U64}
    (order : sorted.Pairwise fun x y => x.val ≤ y.val)
    (perm : sorted.Perm ((List.range n).map values)) :
    (∀ i (hi : i+1 < sorted.length), sorted[i]'(by omega) ≠ sorted[i+1]) ↔
      distinct n values := by
  rw [distinct,←perm.nodup_iff,List.Nodup,List.pairwise_iff_getElem]
  constructor
  · intro neighbors i j hi hj lt equal
    have next : i+1 < sorted.length := by omega
    apply neighbors i next
    have lo := order.rel_getElem_of_lt hi next (Nat.lt_succ_self _)
    by_cases hit : i + 1 = j
    · subst j; exact equal
    have up := order.rel_getElem_of_lt next hj (by omega)
    rw [← equal] at up
    exact UScalar.eq_of_val_eq (Nat.le_antisymm lo up)
  · exact fun all i hi => all i (i+1) (by omega) hi (Nat.lt_succ_self _)

structure Checked (a : Index) : Prop where
  judge : validate.broadcast.judge a.n a.total a.channels a.contiguous a.counts = ok true
  visited : ∃ final, Visit (UScalar.cast .U32 a.channels) a.cols
    (fun _ => core.num.U32.MAX) (List.range (UScalar.cast .U32 a.channels).val) final
  hosts : ∃ m final,
    (∀ k < a.channels.val, GapScan ((a.cols k).map fun x => x.edge.rank) (m k)) ∧
    Scan (fun _ => core.num.U64.MAX) (bindings a m) final ∧ distinct a.n.val final
  fabric : Consistent a

structure Trace (a : Index) (m : Nat → Nat) (final : Hosts) : Prop where
  active : 1 < a.n.val
  fits : BroadcastSpec.fits a.n.val a.total.val 0 a.channels.val = true
  length : ∀ k < a.channels.val, (a.cols k).length = a.n.val - 1
  channel : a.All fun k x => x.edge.channel = k
  ready : a.All fun _ x => Ready a.channels.val x
  steps : ∀ k < a.channels.val, ((a.cols k).map fun x => x.edge.step).Nodup
  ranks : ∀ k < a.channels.val, Prefix ((a.cols k).map fun x => x.edge.rank) (m k)
  scan : Scan (fun _ => core.num.U64.MAX) (bindings a m) final
  unique : distinct a.n.val final
  fabric : Fabric a

theorem checked_iff_trace (table : Table a) : Checked a ↔ ∃ m final, Trace a m final := by
  have judge : validate.broadcast.judge a.n a.total a.channels a.contiguous a.counts = ok true ↔
      1 < a.n.val ∧ fits a.n.val a.total.val 0 a.channels.val = true ∧
        ∀ k < a.channels.val, (a.cols k).length = a.n.val - 1 ∧
          ∀ x ∈ a.cols k, x.stage.channel.val = k := by
    simp only [Admission.judge_refines,Result.ok.injEq,Bool.and_eq_true,decide_eq_true_eq,
      and_assoc,table.summary]
    rfl
  have gaps (k : Nat) (len : (a.cols k).length = a.n.val - 1) (t : Nat) :
      GapScan ((a.cols k).map fun x => x.edge.rank) t ↔
        Prefix ((a.cols k).map fun x => x.edge.rank) t := by
    apply gap_scan_iff
    · rw [List.length_map,len]; scalar_tac
    · intro r hr
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
      change x.stage.rank.val < 2^32
      scalar_tac
  constructor
  · intro check
    obtain ⟨active,fit,shape⟩ := judge.mp check.judge
    have bound := ((fits_iff _ _ _ _).mp fit).2.2.2.1
    have visit := (visited_iff _ _).mp check.visited
    have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 a.channels bound
    rw [cast] at visit
    obtain ⟨m,final,gap,scan,unique⟩ := check.hosts
    refine ⟨m,final,active,fit,fun k hk => (shape k hk).1,fun k hk => (shape k hk).2,?_,
      fun k hk => (visit k hk).1,fun k hk => (gaps k (shape k hk).1 _).mp (gap k hk),
      scan,unique,(consistent_iff a).mp check.fabric⟩
    intro k hk x hx
    have row := ((visit k hk).2 x hx).2
    rwa [cast] at row
  · rintro ⟨m,final,t⟩
    refine ⟨judge.mpr ⟨t.active,t.fits,fun k hk => ⟨t.length k hk,t.channel k hk⟩⟩,?_,
      ⟨m,final,fun k hk => (gaps k (t.length k hk) _).mpr (t.ranks k hk),t.scan,t.unique⟩,
      (consistent_iff a).mpr t.fabric⟩
    apply (visited_iff _ _).mpr
    have bound := ((fits_iff _ _ _ _).mp t.fits).2.2.2.1
    have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 a.channels bound
    rw [cast]
    intro k hk
    refine ⟨t.steps k hk,?_⟩
    intro x hx
    rw [cast,UScalar.eq_equiv,word32_val (by omega : k < 2^32)]
    exact ⟨t.channel k hk x hx,t.ready k hk x hx⟩

end BroadcastProof
