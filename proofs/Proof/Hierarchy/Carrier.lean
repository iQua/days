import Proof.Hierarchy.Conformance
import Proof.Hierarchy.Fabric
import Proof.Nvlink.Profile

/-! Apply the actual rail locality decision to each emitted flow.
The sum is over the payloads of the selected flows, before packetization. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open DependencySpec (Plan Group)
open NvlinkProof (Positive railOf same_server_refines)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
  {key : Key} {grid : Grid} {stride : U32} {stamp : Stamp} {ent : Entries}
  {p : Profile} {e : Edge} {S : U64} {f : Flow} {config : RustRail.topos.rail.RailProfile}

theorem Setup.profile_ok (h : Setup p key grid stride stamp S) :
    profile p stride.val (ulist key.sources.val) = some p := by
  apply profile_iff.mpr
  exact ⟨h.fits, by rw [ulist,List.length_map]; exact h.sources, placement_iff.mp h.placed⟩

open RailProof RailSpec in
theorem whole_servers {c : RustRail.topos.config.SpectrumXConfig} {token : Bool}
    (acceptedRail : RustRail.topos.rail.RailProfile.admission c token = ok (.Ok config)) :
    config.gpus_per_server.val ∣ config.gpus.val := by
  obtain ⟨r,run,agrees⟩ := admission_refines c token
  rw [acceptedRail,Result.ok.injEq] at run
  subst r
  simp only [RailProof.Agrees] at agrees
  split at agrees
  · rename_i fb accepted same
    have e : config = fb := by simpa using same
    subst e
    obtain ⟨adm,_⟩ := agrees
    rw [adm.perServer,adm.gpus,Nat.dvd_iff_mod_eq_zero]
    simp only [RailSpec.Config.accept] at accepted
    split at accepted
    · cases accepted
    · rename_i pass
      cases accepted
      have srv := List.find?_eq_none.mp pass
        (decide ((RailProof.cfg c token).gpus % (RailProof.cfg c token).perServer = 0), RailSpec.Refusal.servers)
        (by simp [RailSpec.Config.checks])
      simp at srv
      exact of_decide_eq_true srv
  · simp at *
  · exact absurd agrees (by simp)

/-- The cold cross-group width decision follows from the actual Spectrum-X
admission. It also holds for sparse subsets and a previous accepted group. -/
theorem Setup.fabric_accepted (h : Setup p key grid stride stamp S)
    {c : RustRail.topos.config.SpectrumXConfig} {token : Bool} {prev : U32}
    (acceptedRail : RustRail.topos.rail.RailProfile.admission c token = ok (.Ok config))
    (per : config.gpus_per_server.val = stride.val)
    (prior : prev.val = 0 ∨ prev = stride)
    (bounded : ∀ x ∈ ulist key.sources.val, x < config.gpus.val) :
    let hosts := ulist key.sources.val
    let last := HierarchyProof.word64 (hostAt hosts (hosts.length - 1))
    RustHierarchy.validate.hierarchy.same_fabric (UScalar.cast .U64 config.gpus) last prev stride =
      ok true := by
  let hosts := ulist key.sources.val
  obtain ⟨hf,size,rect⟩ := profile_iff.mp h.profile_ok
  have pos : 0 < hosts.length := by rw [show hosts.length = p.ranks from size]; exact ranks_pos hf
  have small (i : Nat) (hi : i < hosts.length) : hostAt hosts i < config.gpus.val := by
    simp only [hostAt,List.getElem?_eq_getElem hi,Option.getD_some]
    exact bounded _ (List.getElem_mem hi)
  apply (HierarchyProof.common_width rect pos ?_).mpr
  · rw [HierarchyProof.widen,← per]
    exact ⟨prior,whole_servers acceptedRail,small⟩
  · symm
    have lt := small (hosts.length - 1) (by omega)
    exact HierarchyProof.word64_val (lt.trans (by scalar_tac))

theorem carrier (h : Setup p key grid stride stamp S)
    (hp : Positive config) (per : config.gpus_per_server.val = stride.val)
    (bounded : ∀ x ∈ ulist key.sources.val, x < config.gpus.val)
    (he : e ∈ edges p) (emit : Emitted p stride.val key S stamp ent e f) :
    RustRail.topos.rail.ServerLocality.same_server ⟨config⟩ f.source f.target = ok (!(e.rail p)) ∧
    ∃ b, f.traffic.termination = .Bytes b ∧ b.val = (e.chunk p).2 := by
  obtain ⟨_,_,_,_,b,_,_,size,rfl⟩ := emit
  refine ⟨?_,b,rfl,size⟩
  let hosts := ulist key.sources.val
  have full := h.profile_ok
  obtain ⟨_,len,rect⟩ := profile_iff.mp full
  have hr : e.rank < hosts.length := by rw [show hosts.length = p.ranks from len]; exact (mem_edges.mp he).1
  have ht : e.target p < hosts.length := by rw [show hosts.length = p.ranks from len]; exact target_lt h.fits he
  have localEq := (target_locality full he).1
  have different : hostAt hosts e.rank ≠ hostAt hosts (e.target p) :=
    fun eq => target_ne h.fits he (rect.injective ht hr eq.symm)
  have host (i : Nat) (hi : i < hosts.length) :
      key.sources.val[i]!.val = hostAt hosts i ∧ hostAt hosts i < config.gpus.val := by
    have hit : i < key.sources.val.length := by simpa [hosts,ulist] using hi
    have a : hostAt hosts i = hosts[i] := by
      simp [hostAt,List.getElem?_eq_getElem hi]
    rw [a]
    exact ⟨by simp [hosts,ulist,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hit],
      bounded _ (List.getElem_mem hi)⟩
  obtain ⟨src,hs⟩ := host _ hr
  obtain ⟨dst,hd⟩ := host _ ht
  change RustRail.topos.rail.ServerLocality.same_server ⟨config⟩
    key.sources.val[e.rank]! key.sources.val[e.target p]! = _
  change (hostAt hosts e.rank / stride.val = hostAt hosts (e.target p) / stride.val ↔
    e.rail p = false) at localEq
  rw [same_server_refines config hp,src,dst]
  cases a : e.rail p <;> simp [a] at localEq <;>
    simp [NvlinkSpec.Rail.together,NvlinkSpec.Rail.server,railOf,different,hs,hd,per,localEq]

def carried (config : RustRail.topos.rail.RailProfile) (f : Flow) : Bool × Nat :=
  (!(railOf config).together f.source.val f.target.val,
    match f.traffic.termination with | .Bytes b => b.val | .DurationNs _ => 0)

theorem shipments (h : Setup p key grid stride stamp S)
    (hp : Positive config) (per : config.gpus_per_server.val = stride.val)
    (bounded : ∀ x ∈ ulist key.sources.val, x < config.gpus.val)
    {es : List Edge} {fs : List Flow}
    (all : List.Forall₂ (Compiled P depth ord q p key S grid stride stamp ent) es fs) :
    fs.map (carried config) = es.map (fun x => (x.rail p,(x.chunk p).2)) := by
  induction all with
  | nil => rfl
  | @cons a f tail fs row _ ih =>
    obtain ⟨on,bytes,key,amount⟩ := carrier h hp per bounded row.1 row.2.1
    rw [same_server_refines config hp,Result.ok.injEq] at on
    rw [List.map_cons,List.map_cons,ih,carried,on,key,Bool.not_not]
    simp only [amount]

theorem payloads (h : Setup p key grid stride stamp S)
    (hp : Positive config) (per : config.gpus_per_server.val = stride.val)
    (bounded : ∀ x ∈ ulist key.sources.val, x < config.gpus.val) {fs : List Flow}
    (all : List.Forall₂ (Compiled P depth ord q p key S grid stride stamp ent) (edges p) fs)
    (routed : Bool) :
    let chosen := (fs.map (carried config)).filter fun x => x.1 == routed
    chosen.length = 2 * p.ranks * (axisSize p routed - 1) ∧
    (chosen.map Prod.snd).sum = if routed then 2 * (p.servers - 1) * p.total
      else 2 * p.servers * (p.localRanks - 1) * p.total := by
  rw [shipments h hp per bounded all]
  simp only [List.filter_map,Function.comp_def,List.length_map,List.map_map]
  refine ⟨axis_count p routed,?_⟩
  change traffic p routed = _
  cases routed
  · exact traffic_local h.fits
  · exact traffic_rail h.fits

end HierarchyCompiler
