import Proof.Broadcast.Layout

/-!
# Recovering the imported schedule

For each column the recorded step permutation reconstructs the ring up
to rotation. Source and terminal bindings recover the host assignment.
For every other target we use the *next* relay's inbound lookup. That
lookup points at this row by step uniqueness, and its actual destination
is the next sender's host. No endpoint or channel order is assumed.
-/

namespace BroadcastProof

open Aeneas Aeneas.Std Result RustBroadcast BroadcastSpec

def Waiting (id : U64) (x : IndexedRow) (e : Edge) : Prop :=
  x.localCount.val = 0 ∧ ∃ s, x.inbound = some s ∧ position id e s

structure Matching (p : Profile) (id : U64) (x : IndexedRow) : Prop where
  row : RowMatches p id x.edge x.stage
  waits : ∀ e, x.edge.wait p = some e → Waiting id x e

def HostMap (p : Profile) (a : Index) (hosts : Hosts) : Prop :=
  distinct p.ranks hosts ∧ a.All fun _ x =>
    x.source = hosts x.edge.rank ∧ x.target = hosts (x.edge.target p)

structure Schedule (a : Index) (p : Profile) : Prop where
  admitted : p.valid = true
  active : 1 < p.ranks
  ranks : p.ranks = a.n.val
  total : p.total = a.total.val
  channels : p.rings.length = a.channels.val
  columns : ∀ k < a.channels.val, (a.cols k).map IndexedRow.edge = channelRows p k
  matchesAt : a.All fun _ x => Matching p a.id x
  payload : a.All fun _ x => x.bytes.val = (x.edge.chunk p).2
  hosts : ∃ hosts, HostMap p a hosts
  fabric : Fabric a

variable {a : Index} {p : Profile} {hosts : Hosts} {m : Nat → Nat}
  {k : Nat} {x y : IndexedRow} {e : Edge}

theorem Schedule.cover (s : Schedule a p) :
    ((List.range a.channels.val).flatMap a.cols).map IndexedRow.edge = edges p := by
  rw [List.map_flatMap,edges,s.channels]
  exact List.flatMap_congr fun k hk => s.columns k (List.mem_range.mp hk)

theorem Matching.ready (h : p.valid = true) (matchAt : Matching p a.id x)
    (len : p.rings.length = a.channels.val) : Ready a.channels.val x := by
  have row := matchAt.row
  refine ⟨row.tag,row.policy,len ▸ (mem_edges.mp row.edge).1,?_,?_⟩
  · rw [row.offset,row.bytes,row.total,←len]
    rfl
  · intro later
    cases wait : x.edge.wait p with
    | none => exact False.elim (later ((wait_none h row.edge).mp wait))
    | some e =>
      obtain ⟨count,prev,lookup,group,_,channel,_,step⟩ := matchAt.waits e wait
      obtain ⟨_,same,_,next⟩ := wait_decreases h row.edge wait
      exact ⟨count,prev,lookup,group.trans row.group.symm,
        UScalar.eq_of_val_eq (channel.trans same),by rw [step]; exact next⟩

theorem Matching.passed (h : p.valid = true) (matchAt : Matching p a.id x)
    (len : p.rings.length = a.channels.val) {channels previous : U32}
    (size : channels.val = a.channels.val) (fresh : previous ≠ x.stage.channel) :
    Passed channels previous x :=
  (passed_iff _ _ _).mpr ⟨fresh,by rw [size]; exact matchAt.ready h len⟩

/-- Recovered order uses the root as slot zero. -/
def recovered (a : Index) (m : Nat → Nat) (hosts : Hosts) : Profile :=
  ⟨a.n.val,a.total.val,(hosts a.n.val).val,(List.range a.channels.val).map fun k =>
    reconstructed a.n.val (m k) ((a.cols k).map IndexedRow.edge)⟩

theorem Trace.path (t : Trace a m hosts) (table : Table a) (hk : k < a.channels.val) :
    Path a.n.val k (hosts a.n.val).val (m k) ((a.cols k).map IndexedRow.edge) := by
  refine ⟨t.active,by rw [List.length_map,t.length k hk],?_,?_,?_⟩
  · rw [List.map_map]; exact t.ranks k hk
  · rw [List.map_map]; exact t.steps k hk
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,lo,hi⟩ := table.bounds k hk x hx
  exact ⟨t.channel k hk x hx,lo,hi,t.scan.root hk hx⟩

theorem recovered_channels (a : Index) (m : Nat → Nat) (hosts : Hosts) :
    (recovered a m hosts).rings.length = a.channels.val := by simp [recovered]

theorem recovered_ring (hk : k < a.channels.val) :
    (recovered a m hosts).ring k =
      reconstructed a.n.val (m k) ((a.cols k).map IndexedRow.edge) := by
  simp [Profile.ring,recovered,List.getD_eq_getElem?_getD,hk]

theorem Trace.admitted (t : Trace a m hosts) (table : Table a) :
    (recovered a m hosts).valid = true := by
  obtain ⟨_,positive⟩ := (fits_iff _ _ _ _).mp t.fits
  apply (valid_iff _).mpr
  constructor
  · rw [recovered_channels]
    exact (fits_iff _ _ _ _).mpr ⟨(t.path table positive.2.1).root_index.2,positive⟩
  intro ring member
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
  exact (t.path table (List.mem_range.mp hk)).order

theorem Trace.edge (t : Trace a m hosts) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) : x.edge ∈ edges (recovered a m hosts) :=
  (t.path table hk).edge (t.admitted table) (by rwa [recovered_channels])
    (recovered_ring hk) (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem Trace.row (t : Trace a m hosts) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) :
    RowMatches (recovered a m hosts) a.id x.edge x.stage := by
  obtain ⟨group,op,size,total⟩ := table.group k hk x hx
  obtain ⟨rank,low,high⟩ := table.bounds k hk x hx
  have ready := t.ready k hk x hx
  have pair : (x.stage.chunk_offset_bytes.val,x.stage.chunk_bytes.val) =
      x.edge.chunk (recovered a m hosts) := by
    rw [ready.stripe,total,Edge.chunk,recovered_channels]; rfl
  exact ⟨⟨group,op,congrArg (·.val) size,congrArg (·.val) total,rank,low,high⟩,
    t.edge table hk hx,ready.policy,ready.tag,rfl,rfl,rfl,
    congrArg Prod.fst pair,congrArg Prod.snd pair⟩

theorem Trace.prior (t : Trace a m hosts) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) (later : x.edge.step ≠ 1) :
    x.localCount.val = 0 ∧ ∃ y ∈ a.cols k, x.inbound = some y.stage ∧
      y.target = x.source ∧ y.edge.step + 1 = x.edge.step := by
  obtain ⟨count,s,lookup,group,ch,step⟩ := (t.ready k hk x hx).relay later
  obtain ⟨y,hy,rfl,target⟩ := table.lookup k hk x hx s lookup
    (group.trans (table.group k hk x hx).1) ch
  exact ⟨count,y,hy,lookup,target,step⟩

theorem Trace.matching (t : Trace a m hosts) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) :
    Matching (recovered a m hosts) a.id x := by
  have h := t.admitted table
  have row := t.row table hk hx
  refine ⟨row,?_⟩
  intro e wait
  have later : x.edge.step ≠ 1 := by
    intro one
    rw [(wait_none h row.edge).mpr one] at wait
    contradiction
  obtain ⟨count,y,hy,inbound,_,step⟩ := t.prior table hk hx later
  obtain ⟨mem,ch,_,next⟩ := wait_decreases h row.edge wait
  have prev := t.row table hk hy
  have same := unique_step h mem prev.edge
    (ch.trans ((t.channel k hk x hx).trans (t.channel k hk y hy).symm))
    (Nat.succ.inj (next.trans step.symm))
  exact ⟨count,y.stage,inbound,by rw [same]; exact prev.position⟩

theorem Trace.endpoint (t : Trace a m hosts) (table : Table a)
    (hk : k < a.channels.val) (hx : x ∈ a.cols k) :
    x.target = hosts (x.edge.target (recovered a m hosts)) := by
  have path := t.path table hk
  have h := t.admitted table
  have here := t.edge table hk hx
  by_cases last : x.edge.step = a.n.val - 1
  · rw [last_target h here last,t.channel k hk x hx,recovered_ring hk]
    change x.target = hosts (predecessor _ a.n.val (hosts a.n.val).val)
    rw [path.final]
    exact (t.scan.last table hk hx (t.steps k hk) last).symm
  have lo : 0 < x.edge.step := (table.bounds k hk x hx).2.1
  have hi : x.edge.step < a.n.val := (table.bounds k hk x hx).2.2
  obtain ⟨next,hn,step⟩ := path.exists_sender (Nat.zero_lt_succ x.edge.step) (by omega)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
  change y.edge.step = x.edge.step + 1 at step
  obtain ⟨_,z,hz,_,delivery,eq⟩ := t.prior table hk hy (by omega)
  have same := List.inj_on_of_nodup_map (t.steps k hk) hz hx (Nat.succ.inj (eq.trans step))
  have rank : x.edge.target (recovered a m hosts) = y.edge.rank := by
    rw [← target_atHop h here,← sender_atHop h (t.edge table hk hy),step,Nat.add_sub_cancel,
      t.channel k hk x hx,t.channel k hk y hy]
  rw [rank,t.scan.source table hk hy,← same]
  exact delivery

theorem Trace.sound (t : Trace a m hosts) (table : Table a) : Schedule a (recovered a m hosts) := by
  refine ⟨t.admitted table,t.active,rfl,rfl,recovered_channels _ _ _,?_,
    fun _ hk _ hx => t.matching table hk hx,?_,⟨hosts,t.unique,?_⟩,t.fabric⟩
  · intro k hk
    exact (t.path table hk).ordered (t.admitted table) (by rwa [recovered_channels])
      (recovered_ring hk)
  · intro k hk x hx
    exact (congrArg (·.val) (table.payload k hk x hx)).trans (t.row table hk hx).bytes
  · intro k hk x hx
    exact ⟨(t.scan.source table hk hx).symm,t.endpoint table hk hx⟩

/-! ## Completeness, including rotated channel declarations -/

def hole (p : Profile) (k : Nat) := predecessor (p.ring k) p.ranks p.root

theorem Schedule.path (s : Schedule a p) (hk : k < a.channels.val) :
    Path a.n.val k p.root (hole p k) ((a.cols k).map IndexedRow.edge) := by
  rw [←s.ranks,s.columns k hk]
  exact channel_path s.admitted s.active (by rwa [s.channels])

theorem Schedule.channel (s : Schedule a p) (hk : k < a.channels.val) (hx : x ∈ a.cols k) :
    x.edge.channel = k :=
  ((s.path hk).fields _ (List.mem_map.mpr ⟨x,hx,rfl⟩)).1

/-- A declaration can start at any point of its cycle. Materializing
the transmission order gives exactly the recovered sequence. -/
def rootFirst (p : Profile) (k : Nat) :=
  (List.range p.ranks).map (atHop (p.ring k) p.ranks p.root)

theorem Schedule.rotation (s : Schedule a p) (hk : k < a.channels.val) :
    reconstructed a.n.val (hole p k) ((a.cols k).map IndexedRow.edge) = rootFirst p k := by
  have path := s.path hk
  have split : List.range p.ranks = List.range (a.n.val-1) ++ [a.n.val-1] := by
    rw [←List.range_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.le_of_lt path.active),s.ranks]
  rw [reconstructed,rootFirst,split,List.map_append]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    obtain ⟨e,he,step⟩ := path.exists_sender (Nat.zero_lt_succ i) (by omega)
    change e.step = i+1 at step
    rw [←step,path.sender he]
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    have eq := sender_atHop s.admitted (s.matchesAt k hk x hx).row.edge
    rw [step,Nat.add_sub_cancel,s.channel hk hx] at eq
    exact eq.symm
  · rw [←s.ranks]; rfl

/-- Import leaves no ambiguity in the root or the channel paths,
including the endpoints that never relay a message. -/
theorem Schedule.unique {q : Profile} (s : Schedule a p) (u : Schedule a q) :
    p.root = q.root ∧ edges p = edges q ∧
      ∀ k < a.channels.val, rootFirst p k = rootFirst q k := by
  have hk : 0 < a.channels.val := by rw [←s.channels]; exact channels_pos s.admitted
  have left := s.path hk
  have right := u.path hk
  obtain ⟨x,hx,first⟩ := left.exists_sender (Nat.zero_lt_succ 0) left.active
  refine ⟨((left.fields x hx).2.2.2 first).symm.trans ((right.fields x hx).2.2.2 first),
    s.cover.symm.trans u.cover,?_⟩
  intro j hj
  have same := (s.path hj).ranks.unique (u.path hj).ranks
  rw [←s.rotation hj,←u.rotation hj,same]

theorem Schedule.steps (s : Schedule a p) (hk : k < a.channels.val) :
    ((a.cols k).map fun x => x.edge.step).Nodup := by
  have nd := (s.path hk).steps
  rw [List.map_map] at nd
  exact nd

theorem Schedule.last (s : Schedule a p) (hk : k < a.channels.val) :
    ∃ x ∈ a.cols k, x.edge.step = a.n.val - 1 ∧ x.edge.target p = hole p k := by
  have active := (s.path hk).active
  obtain ⟨e,he,last⟩ := (s.path hk).exists_sender
    (i := a.n.val - 1) (by omega) (by omega)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  refine ⟨x,hx,last,?_⟩
  rw [last_target s.admitted (s.matchesAt k hk x hx).row.edge (by rwa [s.ranks]),s.channel hk hx]
  rfl

def withRoot (p : Profile) (hosts : Hosts) (i : Nat) : U64 :=
  if i = p.ranks then word64 p.root else hosts i

theorem Schedule.bindings_match (s : Schedule a p) (map : HostMap p a hosts) :
    ∀ pin ∈ bindings a (hole p), pin.2 = withRoot p hosts pin.1 := by
  intro pin member
  obtain ⟨k,mem,entry⟩ := List.mem_flatMap.mp member
  have hk := List.mem_range.mp mem
  rcases List.mem_append.mp entry with send|last
  · obtain ⟨x,hx,slot⟩ := List.mem_flatMap.mp send
    have row := (s.matchesAt k hk x hx).row
    have lt : x.edge.rank < p.ranks := (mem_edges.mp row.edge).2.1
    rcases List.mem_cons.mp slot with rfl|root
    · simpa only [withRoot,ite_eq_right (Nat.ne_of_lt lt)] using (map.2 k hk x hx).1
    split at root
    · next one =>
      rw [List.mem_singleton] at root
      subst pin
      have same : x.edge.rank = p.root :=
        received_none.mp ((wait_none s.admitted row.edge).mpr one)
      have bound := Nat.lt_trans (root_lt s.admitted) (rank_bound s.admitted)
      simp only [withRoot,←s.ranks,↓reduceIte,UScalar.eq_equiv,
        Admission.widen,word64_val (by omega : p.root < 2^64)]
      exact same
    · contradiction
  · rw [List.mem_singleton] at last
    subst pin
    obtain ⟨x,hx,step,rank⟩ := s.last hk
    have lt : hole p k < p.ranks := rank ▸ target_lt s.admitted (s.matchesAt k hk x hx).row.edge
    have target := (map.2 k hk x hx).2
    simp only [withRoot,ite_eq_right (Nat.ne_of_lt lt),terminal_eq (s.steps hk) hx step,target,rank]

theorem Schedule.host_scan (s : Schedule a p) (table : Table a) :
    ∃ final, Scan (fun _ => core.num.U64.MAX) (bindings a (hole p)) final ∧
      distinct a.n.val final := by
  obtain ⟨values,map⟩ := s.hosts
  obtain ⟨final,run⟩ := scan_exists (withRoot p values) (s.bindings_match map)
    (first := fun _ => core.num.U64.MAX) (fun _ => Or.inl rfl)
  refine ⟨final,run,?_⟩
  have hk : 0 < a.channels.val := s.channels ▸ channels_pos s.admitted
  have eq : (List.range a.n.val).map final = (List.range p.ranks).map values := by
    rw [s.ranks]
    apply List.map_congr_left
    intro i hi
    have coverage := (s.path hk).ranks.complete
    rw [List.length_map,(s.path hk).count,Nat.sub_add_cancel (Nat.le_of_lt (s.path hk).active)] at coverage
    rcases List.mem_append.mp (coverage.mem_iff.mpr hi) with sender|last
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp sender
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact (run.source table hk hx).trans (map.2 0 hk x hx).1
    · obtain ⟨x,hx,step,rank⟩ := s.last hk
      rw [List.mem_singleton.mp last,run.last table hk hx (s.steps hk) step,(map.2 0 hk x hx).2,rank]
  rw [distinct,eq]
  exact map.1

theorem Schedule.checked (s : Schedule a p) (table : Table a) : Checked a := by
  obtain ⟨final,run,distinct⟩ := s.host_scan table
  apply (checked_iff_trace table).mpr
  refine ⟨hole p,final,by rw [←s.ranks]; exact s.active,?_,?_,
    fun _ hk _ hx => s.channel hk hx,fun k hk x hx => (s.matchesAt k hk x hx).ready s.admitted s.channels,
    fun _ hk => s.steps hk,?_,run,distinct,s.fabric⟩
  · rw [←s.ranks,←s.total,←s.channels]
    exact (fits_iff _ _ _ _).mpr ⟨ranks_pos s.admitted,(limits s.admitted).2⟩
  · intro k hk
    simpa only [List.length_map] using (s.path hk).count
  · intro k hk
    have ordered := (s.path hk).ranks
    rw [List.map_map] at ordered
    exact ordered

theorem checked_iff (table : Table a) : Checked a ↔ ∃ p, Schedule a p := by
  constructor
  · intro pass
    obtain ⟨m,final,trace⟩ := (checked_iff_trace table).mp pass
    exact ⟨_,trace.sound table⟩
  · rintro ⟨_,valid⟩
    exact valid.checked table

theorem refused_iff (table : Table a) : ¬ Checked a ↔ ∀ p, ¬ Schedule a p := by
  rw [checked_iff table,not_exists]

end BroadcastProof
