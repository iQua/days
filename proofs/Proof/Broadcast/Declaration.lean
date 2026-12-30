import Proof.Broadcast.Geometry
import Proof.Broadcast.Inverse
import Proof.Broadcast.Admission
import Proof.Collective.Sources

/-! Omitted sources, explicit channels and representability. The host
dictionary has the contract of the inverse of the declared source list.
The checked array, reused by expansion and completion, is built by the
extracted inverse loop. Both directions of the correspondence matter. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open BroadcastProof (inverse_iff inverse_ok)
open BroadcastProof.Admission (fits_refines)

variable {p : Profile} {key : Key} {stamp : Stamp} {S : U64}

theorem source_only : (algOf .Broadcast).standard = false := rfl

theorem declaration_iff {T : Type} {TI : scenario.compile.admission.Tools T} {t : T}
    {H : List Nat} (sound : ToolsOk TI t H) (complete : ToolsAnswer TI t H)
    (key : Key) (src snk : Option (Slice U64)) (hasChannels : Bool)
    (positive : 1 ≤ key.flow_count.val) (small : key.flow_count.val ≤ 2^31)
    (sources : ulist key.sources.val = (listOf src).getD [])
    (sinks : ulist key.sinks.val = (listOf snk).getD []) :
    (scenario.compile.admission.endpoints .Broadcast key.flow_count src snk hasChannels = ok (.Ok ()) ∧
      ∃ x, scenario.compile.admission.participants TI key t = ok (.Ok (), x) ∧
        ulist x.sources.val = (listOf src).getD H) ↔
    Sources.Legal H key.flow_count.val (listOf src) (listOf snk) := by
  have eq : scenario.compile.admission.endpoints .Broadcast key.flow_count src snk hasChannels =
      scenario.compile.admission.endpoints .Broadcast key.flow_count src snk false := by
    simp [scenario.compile.admission.endpoints, scenario.compile.admission.is_ring,
      scenario.compile.admission.lists]
  rw [eq]
  exact Sources.participants_iff sound complete key source_only positive small src snk sources sinks

/-- Looking up a host in the declared inventory gives precisely its
position there. A missing host cannot acquire a valid rank. -/
theorem order_iff (hosts ring : List Nat) (unique : hosts.Nodup) :
    (AdmissionSpec.rankOrder hosts ring).Perm (List.range hosts.length) ↔ ring.Perm hosts := by
  constructor
  · intro order
    have em : (AdmissionSpec.rankOrder hosts ring).map (fun i => hosts[i]!) = ring := by
      rw [AdmissionSpec.rankOrder, List.map_map]
      apply List.ext_getElem (by simp)
      intro i _ hi
      let x := ring[i]
      have hx : x ∈ ring := List.getElem_mem hi
      rw [List.getElem_map]
      change hosts[hosts.idxOf x]! = x
      have mem : hosts.idxOf x ∈ AdmissionSpec.rankOrder hosts ring := List.mem_map_of_mem hx
      have lt := List.mem_range.mp (order.mem_iff.mp mem)
      simp [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem lt,
        List.getElem_idxOf lt]
    have all : (List.range hosts.length).map (fun i => hosts[i]!) = hosts := by
      apply List.ext_getElem (by simp)
      intro i _ hi
      simp [List.getElem_range,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    have both := order.map (fun i => hosts[i]!)
    rwa [em,all] at both
  · exact AdmissionSpec.rankOrder_orders hosts ring unique

theorem inverse_accepted (hosts ring : List Nat) (ranks : Slice U32)
    (unique : hosts.Nodup) (small : hosts.length < 2^32)
    (order : ranks.val.map (·.val) = AdmissionSpec.rankOrder hosts ring) :
    (ranks.val.length = hosts.length ∧
      ∃ out, RustBroadcast.broadcast.inverse ranks = ok (some out)) ↔ ring.Perm hosts := by
  rw [inverse_iff,order,← order_iff hosts ring unique]
  have len : (AdmissionSpec.rankOrder hosts ring).length = ranks.val.length := by
    rw [← order, List.length_map]
  constructor
  · rintro ⟨eq,_,perm⟩
    rwa [eq] at perm
  · intro perm
    have eq := len.symm.trans (perm.length_eq.trans List.length_range)
    rw [eq]
    exact ⟨rfl,small,perm⟩

theorem Lane.of_inverse {k : Nat} {lane : Channel} (valid : p.valid = true)
    (hk : k < p.rings.length) (row : lane.order.val.map (·.val) = p.ring k)
    (scan : RustBroadcast.broadcast.inverse (alloc.vec.Vec.deref lane.order) = ok (some lane.positions)) :
    Lane p k lane := by
  have len := ring_length (ring_perm valid hk)
  rw [← row,List.length_map] at len
  obtain ⟨size,pos⟩ := inverse_ok scan
  simp only [deref_val] at size pos
  refine ⟨row,size.trans len,fun r hr => ?_⟩
  rw [← row]
  exact pos r (show r < lane.order.val.length by omega)

/-- The scalar gate and all permutation checks describe the exact
normalized profile. The optional fields have already been decoded. -/
theorem accepted (n total : U64) (root : U32) (count : U64)
    (rings : List (List Nat)) (num : count.val = rings.length) :
    (RustBroadcast.broadcast.fits n total root count = ok true ∧
      ∀ ring ∈ rings, ring.Perm (List.range n.val)) ↔
    profile n.val total.val (some root.val) (some rings) =
      some ⟨n.val,total.val,root.val,rings⟩ := by
  simp [fits_refines,num,profile,valid_iff]

theorem Shape.admitted (h : Shape p key) (hs : key.traffic.termination = .Bytes S)
    (sources : key.sources.length = p.ranks) (small : p.ranks ≤ 2^31)
    (square : p.ranks * p.ranks ≤ Usize.max) : Admitted key S := by
  refine ⟨hs,h.ranks.le.trans small,sources.trans h.ranks.symm,
    ?_,?_,?_,?_,?_,by rw [h.ranks];exact square⟩
  · simp [h.empty]
  · simp [h.empty]
  · simp [h.empty]
  · simp [h.alg, CollectiveSpec.Algorithm.standard]
  · simp [h.op]

def stampOf (key : Key) (o d i : U64) : Stamp :=
  ⟨o, d, i, UScalar.cast .U32 key.flow_count⟩

theorem setup (h : Shape p key) (ad : Admitted key S)
    (total : S.val = p.total) (chunk : key.chunk = .EqualRemainderLast) (o d i : U64) :
    Setup p key (stampOf key o d i) S := by
  refine ⟨h,?_,ad.sources.trans h.ranks,ad.bytes,total,chunk⟩
  have hi := rank_bound h.valid
  have n := h.ranks
  simp only [stampOf]
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), n]

theorem Setup.profile_eq (h : Setup p key stamp S) :
    DependencySpec.broadcastProfile (specOf key S.val (parameters p)) = p :=
  broadcastProfile_eq h.valid h.ranks h.total rfl

/-- Each listed order has the declared length and the actual inverse
loop returned its stored positions. No table represents the implicit ring. -/
def Orders (p : Profile) (lanes : alloc.vec.Vec Channel) : Prop :=
  (lanes.val = [] ∧ p.rings = [List.range p.ranks]) ∨
  (lanes.val ≠ [] ∧ lanes.val.length = p.rings.length ∧
    ∀ k (hk : k < lanes.val.length), let lane := lanes.val[k]
      lane.order.val.map (·.val) = p.ring k ∧ lane.order.val.length = p.ranks ∧
        RustBroadcast.broadcast.inverse (alloc.vec.Vec.deref lane.order) = ok (some lane.positions))

def Calls (key : Key) (p : Profile) (S : U64) : Prop :=
  ∃ (root : U32) (lanes : alloc.vec.Vec Channel) (count : U64),
    key.shape = some (.Broadcast root lanes) ∧ root.val = p.root ∧
    count.val = p.rings.length ∧
    RustBroadcast.broadcast.fits key.flow_count S root count = ok true ∧ Orders p lanes

theorem Shape.of_calls (op : key.algorithm = .Broadcast)
    (n : key.flow_count.val = p.ranks) (total : S.val = p.total)
    (check : Calls key p S) : Shape p key := by
  obtain ⟨root,lanes,c,table,rt,count,fit,rows⟩ := check
  rw [fits_refines,Result.ok.injEq,count,n,total,rt] at fit
  have valid : p.valid = true := by
    refine (valid_iff p).mpr ⟨fit,?_⟩
    intro ring hr
    rcases rows with ⟨_,one⟩ | ⟨_,len,all⟩
    · rw [one] at hr
      rw [List.mem_singleton.mp hr]
    · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
      obtain ⟨ranks,size,inv⟩ := all k (by omega)
      let lane := lanes.val[k]'(by omega)
      have perm := ((inverse_iff (alloc.vec.Vec.deref lane.order)).mp
        ⟨lane.positions,inv⟩).2
      simp only [deref_val,lane] at perm
      simp only [size,ranks,Profile.ring,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk,Option.getD_some] at perm
      exact perm
  refine ⟨valid,op,n,root,lanes,table,rt,?_⟩
  rcases rows with ⟨empty,one⟩ | ⟨ne,len,all⟩
  · exact ⟨fun _ => one,fun h => (h (by rwa [deref_val])).elim⟩
  · refine ⟨fun h => (ne (by rwa [deref_val] at h)).elim,fun _ => ⟨by rwa [deref_val],?_⟩⟩
    simp only [deref_val]
    intro k hk
    obtain ⟨ranks,_,inv⟩ := all k hk
    exact Lane.of_inverse valid (by omega) ranks inv

/-- Admission consults exactly one rank for a broadcast's incoming
groups. Its successors still see the full host inventory. -/
theorem entry_hosts (h : Setup p key stamp S) (plain : key.rendezvous = none)
    (q : DependencySpec.Group)
    (kind : q.kind = .collective (specOf key S.val (parameters p)))
    (hosts : ulist key.sources.val = q.hosts) :
    ∃ xs, scenario.compile.plan.entry_hosts key none = ok xs ∧
      ulist xs.val = q.entryHosts ∧ q.starts = q.entryHosts ∧ xs.length = 1 := by
  obtain ⟨root,lanes,table,rt,_⟩ := h.table
  have low := root_lt h.valid
  have hi := rank_bound h.valid
  have index : (UScalar.cast .Usize root).val = p.root := by rw [U32.cast_Usize_val_eq,rt]
  obtain ⟨last,add,lv⟩ := success (Usize.add_spec (x := UScalar.cast .Usize root) (y := 1#usize)
    (by rw [index]; scalar_tac))
  have bound : last.val = p.root + 1 := by rw [lv,index]; rfl
  obtain ⟨xs,slice,val,len⟩ := success (alloc.vec.Vec.index_Range_spec key.sources
    ⟨UScalar.cast .Usize root,last⟩ (by scalar_tac) (by change last.val ≤ key.sources.length; rw [bound,h.sources]; omega))
  refine ⟨xs,by simp only [scenario.compile.plan.entry_hosts, plain,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, table, lift, bind_ok, add, slice],?_,?_,?_⟩
  · simp [DependencySpec.Group.entryHosts,kind,specOf,h.alg,parameters,← hosts,
      ulist,val,List.slice,index,bound,List.map_take,List.map_drop]
  · simp [DependencySpec.Group.starts,kind,specOf,h.alg]
  · simpa [index,bound] using len

theorem count_refines (h : Setup p key stamp S) (layout : Layout) :
    ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 := by
  have hn := h.ranks
  have ht := h.total
  have pos := ranks_pos h.valid
  have bound := count_bound h.valid
  by_cases small : key.flow_count ≤ 1#u64
  · have single : p.ranks = 1 := by scalar_tac
    exact ⟨0#u64, by simp only [scenario.compile.stages.collective_stage_count,
        total_bytes_eq key S h.bytes, bind_ok, small, ↓reduceIte],
      by rw [(no_sends h.valid).mpr single]; rfl, by decide⟩
  have bytes := Nat.lt_of_lt_of_le (channels_pos h.valid) (limits h.valid).2.2.2.2.1
  have nz : S ≠ 0#u64 := by scalar_tac
  obtain ⟨root,lanes,plan,_,ch⟩ := h.plan
  obtain ⟨c,call,val⟩ := channels_refines h.valid ch
  obtain ⟨prev,sub,v,-⟩ := success (U64.sub_spec (x := key.flow_count) (y := 1#u64)
    (by scalar_tac))
  have eq : (UScalar.cast .U64 c).val * prev.val = p.count := by
    rw [widen,val,v,hn]; rfl
  obtain ⟨y,mul,yv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 c) (y := prev)
    (by rw [eq,U64.max_eq]; omega))
  rw [eq] at yv
  refine ⟨y, ?_, yv.trans (edges_length h.valid).symm, yv ▸ bound⟩
  simp only [scenario.compile.stages.collective_stage_count, total_bytes_eq key S h.bytes,
    small,nz,bind_ok,↓reduceIte,h.op,scenario.compile.broadcast.count,
    plan,call,lift,sub,mul,uncurry_apply_pair]

end BroadcastCompiler
