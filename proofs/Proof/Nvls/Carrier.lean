import Proof.Nvls.Conformance
import Proof.Nvlink.Lower

/-! Derive the message adapter's inputs from the emitted fields. Ordinary
same-server messages get C4's single-transfer delay even if the fabric
uses the AllToAll load model. The head timer has no message. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group)
open NvlinkProof (Positive railOf same_server_refines message_delay_refines RMsg toSpec)

abbrev Config := RustRail.topos.rail.RailProfile

structure Fabric (a : Rail) (key : Key) (c : Config) : Prop where
  gpus : c.gpus.val = a.gpus
  width : c.gpus_per_server.val = a.width
  rate : c.nvlink_rate_bps.val = a.rate
  prop : c.nvlink_delay_ns.val = a.prop
  mtu : key.traffic.packet_size_bytes.val = a.mtu

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {key : Key} {stamp : Stamp} {ent : Entries} {p : Profile} {a : Rail} {e : Action}
    {S : U64} {f : Flow} {c : Config}

def payloadBytes (f : Flow) : Nat :=
  match f.traffic.termination with | .Bytes b => b.val | .DurationNs _ => 0

def message (f : Flow) : Option RMsg :=
  f.collective.map fun s =>
    { source := f.source, target := f.target, all_to_all := s.algorithm matches .AllToAll
      collective := s.collective_id, rank := s.position.rank, bytes := s.chunk_bytes
      mtu := f.traffic.packet_size_bytes }

def Served (p : Profile) (a : Rail) (c : Config) (e : Action) (f : Flow) : Prop :=
  if e.isTimer then message f = none ∧ f.source = f.target ∧ payloadBytes f = 0
  else ∃ m : RMsg, message f = some m ∧ m.all_to_all = false ∧
    m.bytes.val = (p.range e.index).2 ∧ m.mtu.val = a.mtu ∧
    RustRail.topos.rail.ServerLocality.same_server { profile := c } m.source m.target = ok true ∧
    (railOf c).carried (some (toSpec m)) = some (toSpec m) ∧
    RustRail.topos.rail.ServerLocality.nvlink_message_delay_ns { profile := c } m.bytes 1#u64 m.mtu =
      ok (some (NvlsProof.word64 (a.service m.bytes.val))) ∧
    ∀ fs, (railOf c).delayOf fs (toSpec m) = some (a.service m.bytes.val)

theorem exact_transfer (h : Setup p a key stamp S) (he : e ∈ p.actions)
    (emit : Emitted p a key S stamp ent e f) :
    let hosts := ulist key.sources.val
    f.source.val = hosts.getD (e.source p) 0 ∧ f.target.val = hosts.getD (e.target p) 0 ∧
    payloadBytes f = e.bytes p := by
  obtain ⟨src,dst,_,_,_,bytes⟩ := emit.fields
  have len : key.sources.val.length = p.ranks := h.sources
  obtain ⟨hs,ht⟩ := action_bounds h.valid he
  rw [← len] at hs ht
  refine ⟨?_,?_,?_⟩
  · simp [src,ulist,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hs]
  · simp [dst,ulist,List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem ht]
  · have bound : e.bytes p < 2^64 := by
      have ends := range_end h.valid (action_index_lt h.valid he)
      have size := total_bound h.valid
      unfold Action.bytes
      split <;> omega
    simp only [payloadBytes,bytes,NvlsProof.word64_val bound]

theorem wire_delay (fabric : Fabric a key c) (hp : Positive c)
    (m : RMsg) (wire : m.all_to_all = false) (mtu : m.mtu.val = a.mtu)
    (pos : 0 < a.mtu) (size : 0 < m.bytes.val) (bounded : a.service m.bytes.val < 2^64) :
    RustRail.topos.rail.ServerLocality.nvlink_message_delay_ns { profile := c } m.bytes 1#u64 m.mtu =
      ok (some (NvlsProof.word64 (a.service m.bytes.val))) ∧
    ∀ fs, (railOf c).delayOf fs (toSpec m) = some (a.service m.bytes.val) := by
  have service : (railOf c).portDelay m.bytes.val 1 m.mtu.val = some (a.service m.bytes.val) := by
    have time : (railOf c).delay m.bytes.val (min m.bytes.val a.mtu) = a.service m.bytes.val := by
      simp only [NvlinkSpec.Rail.delay,NvlinkSpec.Rail.serialize,railOf,fabric.rate,fabric.prop]
      rfl
    simp [NvlinkSpec.Rail.portDelay,mtu,Nat.ne_of_gt pos,Nat.ne_of_gt size,time,
      NvlinkSpec.fits,NvlinkSpec.word]
    exact bounded
  obtain ⟨o,delay,value⟩ := message_delay_refines c hp m.bytes 1#u64 m.mtu
  change NvlinkProof.vals o = (railOf c).portDelay m.bytes.val 1 m.mtu.val at value
  rw [service] at value
  constructor
  · cases o with
    | none => contradiction
    | some d =>
      have eq := as_word64 (i := d) (n := a.service m.bytes.val) (Option.some.inj value)
      rw [delay,eq]
  · intro fs
    simp only [NvlinkSpec.Rail.delayOf,toSpec,wire,Bool.false_eq_true,↓reduceIte,service]

theorem carrier (h : Setup p a key stamp S) (ad : p.admitted a (ulist key.sources.val) = true)
    (fabric : Fabric a key c) (he : e ∈ p.actions)
    (emit : Emitted p a key S stamp ent e f) : Served p a c e f := by
  obtain ⟨src,dst,_⟩ := exact_transfer h he emit
  obtain ⟨_,_,encoding⟩ := emit
  unfold Served
  split
  · next ht =>
    rw [ite_eq_left ht] at encoding
    obtain ⟨_,_,_,_,_,_,rfl⟩ := encoding
    exact ⟨rfl,rfl,rfl⟩
  · next wire =>
    rw [ite_eq_right wire] at encoding
    obtain ⟨pos,off,b,_,_,bytes,rfl⟩ := encoding
    change b.val = (p.range e.index).2 at bytes
    obtain ⟨_,_,_,_,locality,_,_,_,rate,_,mtu,_,_,fine⟩ := (admitted_iff ..).mp ad
    have positive : Positive c := ⟨fabric.rate ▸ rate,fabric.width ▸ ((placed_iff ..).mp locality).1⟩
    obtain ⟨lo,_,bound,_⟩ := fine _ (action_index_lt h.valid he)
    obtain ⟨hs,ht⟩ := action_bounds h.valid he
    have ne : e.source p ≠ e.target p := fun same => wire (by rw [(local_iff h.valid he).mp same];rfl)
    obtain ⟨sep,left,right,pair⟩ := same_server ad hs ht ne
    let m : RMsg :=
      { source := key.sources.val[(stage p a e).pos.rank]!, target := key.sources.val[e.target p]!
        all_to_all := false, collective := stamp.collective_id, rank := pos.rank, bytes := b
        mtu := key.traffic.packet_size_bytes }
    change m.source.val = _ at src
    change m.target.val = _ at dst
    simp only [List.getD_eq_getElem?_getD] at sep left right pair
    have together : (railOf c).together m.source.val m.target.val = true := by
      simp [NvlinkSpec.Rail.together,NvlinkSpec.Rail.server,railOf,src,dst,fabric.gpus,
        fabric.width,sep,left,right,pair]
    refine ⟨m,?_,rfl,bytes,fabric.mtu,by rw [same_server_refines c positive,together],?_,
      wire_delay fabric positive m rfl fabric.mtu mtu (bytes ▸ lo) (bytes ▸ bound)⟩
    · unfold message
      simp only [h.op]
      rfl
    · simp [NvlinkSpec.Rail.carried,toSpec,together]

theorem shipments (h : Setup p a key stamp S) (ad : p.admitted a (ulist key.sources.val) = true)
    (fabric : Fabric a key c) {es : List Action} {fs : List Flow}
    (run : List.Forall₂ (Compiled P depth ord q p a key S stamp ent) es fs) :
    List.Forall₂ (Served p a c) es fs := by
  induction run with
  | nil => exact .nil
  | cons row _ ih => exact .cons (carrier h ad fabric row.1 row.2.1) ih

theorem payloads (h : Setup p a key stamp S) {fs : List Flow}
    (all : List.Forall₂ (Compiled P depth ord q p a key S stamp ent) p.actions fs) :
    fs.length = p.stripes * (2*p.ranks - 1) ∧
      (fs.map payloadBytes).sum = 2 * ((p.ranks - 1) * p.total) := by
  refine ⟨all.length_eq.symm.trans (actions_length h.valid),?_⟩
  rw [← wire_volume h.valid]
  generalize p.actions = xs at all ⊢
  induction all with
  | nil => rfl
  | cons row _ ih =>
    have amount := (exact_transfer h row.1 row.2.1).2.2
    simp only [payload,List.map_cons,List.sum_cons,amount]
    exact congrArg (_ + ·) ih

end NvlsCompiler
