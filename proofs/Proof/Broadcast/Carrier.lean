import Proof.Broadcast.Conformance
import Proof.Nvlink.Profile

/-! The schedule drives the existing TCP, RoCE and NVLink paths.
A local stripe still contributes its bytes to the receiver and is
counted exactly once in the group volume. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (Plan Group)
open NvlinkProof (Positive railOf same_server_refines)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
  {key : Key} {stamp : Stamp} {ent : Entries} {p : Profile} {e : Edge} {S : U64} {f : Flow}
  {config : RustRail.topos.rail.RailProfile}

def payloadBytes (f : Flow) : Nat :=
  match f.traffic.termination with | .Bytes b => b.val | .DurationNs _ => 0

theorem exact_transfer (h : Setup p key stamp S) (he : e ∈ edges p)
    (emit : Emitted p key S stamp ent e f) :
    let hosts := ulist key.sources.val
    f.source.val = hosts[e.rank]! ∧ f.target.val = hosts[e.target p]! ∧
    f.traffic.kind = key.traffic.kind ∧ payloadBytes f = (e.chunk p).2 := by
  obtain ⟨_,_,_,_,b,_,_,size,rfl⟩ := emit
  have len : key.sources.val.length = p.ranks := h.sources
  have hr : e.rank < key.sources.val.length := by rw [len];exact (mem_edges.mp he).2.1
  have ht : e.target p < key.sources.val.length := by rw [len];exact target_lt h.valid he
  refine ⟨?_,?_,rfl,size⟩
  · simp [stage,DependencySpec.broadcastPosition,ulist,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hr]
  · simp [stage,ulist,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem ht]

theorem carrier (h : Setup p key stamp S) (hp : Positive config) (he : e ∈ edges p)
    (emit : Emitted p key S stamp ent e f) :
    let hosts := ulist key.sources.val
    RustRail.topos.rail.ServerLocality.same_server ⟨config⟩ f.source f.target =
      ok ((railOf config).together hosts[e.rank]! hosts[e.target p]!) ∧
    payloadBytes f = (e.chunk p).2 := by
  obtain ⟨src,dst,_,amount⟩ := exact_transfer h he emit
  exact ⟨by rw [same_server_refines config hp,src,dst],amount⟩

def carried (config : RustRail.topos.rail.RailProfile) (f : Flow) : Bool × Nat :=
  ((railOf config).together f.source.val f.target.val,payloadBytes f)

theorem shipments (h : Setup p key stamp S) (hp : Positive config)
    {es : List Edge} {fs : List Flow}
    (run : List.Forall₂ (Compiled P depth ord q p key S stamp ent) es fs) :
    let hosts := ulist key.sources.val
    fs.map (carried config) =
      es.map (fun x => ((railOf config).together hosts[x.rank]! hosts[x.target p]!, (x.chunk p).2)) := by
  induction run with
  | nil => rfl
  | @cons a f tail fs row _ ih =>
    obtain ⟨gate,amount⟩ := carrier h hp row.1 row.2.1
    rw [same_server_refines config hp,Result.ok.injEq] at gate
    simp only [List.map_cons,ih,carried,gate,amount]

theorem payloads (h : Setup p key stamp S) {fs : List Flow}
    (all : List.Forall₂ (Compiled P depth ord q p key S stamp ent) (edges p) fs) :
    fs.length = p.count ∧ (fs.map payloadBytes).sum = (p.ranks - 1) * p.total := by
  refine ⟨all.length_eq.symm.trans (edges_length h.valid),?_⟩
  rw [← traffic h.valid]
  generalize edges p = xs at all ⊢
  induction all with
  | nil => rfl
  | cons row _ ih =>
    have amount := (exact_transfer h row.1 row.2.1).2.2.2
    simp only [payload,List.map_cons,List.sum_cons,amount]
    exact congrArg (_ + ·) ih

end BroadcastCompiler
