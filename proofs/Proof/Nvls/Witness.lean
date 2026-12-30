import Proof.Nvls.Carrier
import Proof.Nvls.Service
import Proof.Rail.Admit
import Proof.Nvls.Chain
import Proof.Nvls.ClockWitness

/-! Apply admission and the collective compiler to the live group, build
the dependency table for its private timers and notifications, then use
that same table for the two external compute groups. All IDs refer to
the importer rows, including the three-word joins at each head. -/

namespace NvlsWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec NvlsCompiler CollectiveProof
open NvlsGroups
open CollectiveWitness (w64 vec usize_ge)
open RecursiveCompiler (flowKey)

def sourceRail : RustRail.topos.config.SpectrumXConfig where
  gpus := 8#u64
  gpus_per_server := 4#u64
  nics_per_asw := 2#u64
  psws := 2#u64
  gpu_type := "H100"
  nic_rate_bps := 100000000000#u64
  uplink_rate_bps := 400000000000#u64
  nvlink_rate_bps := 2400000000000#u64
  link_delay_ns := 500#u64
  nvlink_delay_ns := 25#u64
  nvlink_delay_model := .Port

def rail : RustRail.topos.rail.RailProfile where
  gpus := 8#u32
  gpus_per_server := 4#u32
  nics_per_asw := 2#u32
  asws := 4#u32
  psws := 2#u32
  nic_rate_bps := 100000000000#u64
  uplink_rate_bps := 400000000000#u64
  nvlink_rate_bps := 2400000000000#u64
  link_delay_ns := 500#u64
  nvlink_delay_ns := 25#u64
  nvlink_delay_model := .Port

theorem rail_admission :
    RustRail.topos.rail.RailProfile.admission sourceRail true = ok (.Ok rail) := by
  obtain ⟨res,run,agree⟩ := RailProof.admission_refines sourceRail true
  have validRail : (RailProof.cfg sourceRail true).accept = .ok ⟨8,4,2,2⟩ := rfl
  unfold RailProof.Agrees at agree
  rw [validRail] at agree
  rw [run]
  cases res with
  | Err _ => cases agree
  | Ok c =>
    obtain ⟨f,n,u,r,d,v,m⟩ : RailProof.Built sourceRail c ⟨8,4,2,2⟩ := agree
    have eq : c = rail := by
      cases c
      unfold rail
      congr 1
      · exact UScalar.eq_of_val_eq f.gpus
      · exact UScalar.eq_of_val_eq f.perServer
      · exact UScalar.eq_of_val_eq f.nics
      · exact UScalar.eq_of_val_eq f.asws
      · exact UScalar.eq_of_val_eq f.psws
    rw [eq]

theorem fabric : Fabric a key rail := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem no_refusal : ¬ FirstRefusal (demand P depth group p) p.actions := by
  rintro ⟨pre,e,tail,eq,_,large⟩
  have he : e ∈ p.actions := by rw [eq]; simp
  have bound : ∀ e ∈ p.actions, demand P depth group p e < 2^64 := by decide +kernel
  exact Nat.not_lt.mpr large (bound e he)

structure Applied (x : Capture) (words : List Nat) : Prop where
  data : captured = x
  declaration : Declared
  physical : RustRail.topos.rail.RailProfile.admission sourceRail true = ok (.Ok rail) ∧
    Fabric a key rail
  plan : PlanOk P depth
  groups : GroupsOk NvlsGroups.table P P ordOf
  setup : Setup p a key stamp (w64 p.total)
  starts : scenario.compile.plan.entry_hosts key none = ok key.sources.slice ∧
    ulist key.sources.val = hosts ∧ group.starts = hosts
  order : canonical.map idFn = List.range x.rows.length
  unique : canonical.Nodup
  ranks : Ranked
  count : ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
    count.val = 28
  calls : ∃ after ent out,
    scenario.compile.identities.collective NvlsGroups.table P (vec []) key
      (w64 0,w64 0,w64 0) = ok (.Ok after) ∧
    Exact P depth ordOf group p ent ∧ after.val.length = 28 ∧
    List.Forall₂ (Compiled P depth ordOf group p a key (w64 p.total) stamp ent) p.actions after.val ∧
    after.val.map (·.key) = (p.actions.map (stageKey p a stamp)).map flowKey ∧
    List.Forall₂ (Served p a rail) p.actions after.val ∧
    (after.val.map payloadBytes).sum = 906438 ∧
    Chain p.actions after.val (vec []) out ∧ Timed after out words

private theorem records {after : Flows} {ent : Entries} (length : after.val.length = 28)
    (hw : Exact P depth ordOf group p ent)
    (pairs : List.Forall₂ (Compiled P depth ordOf group p a key (w64 p.total) stamp ent)
      p.actions after.val) :
    ∃ out, Chain p.actions after.val (vec []) out ∧ Timed after out expectedJoins := by
  have n : p.actions.length = 28 := (actions_length valid).trans rfl
  obtain ⟨out,chain,added⟩ := chained hw pairs (vec []) (by
    rw [n]; change 0 + 28 * 5 ≤ U32.max; scalar_tac)
  have prefixWords : fvals out.val = privateWords := by
    rw [added,privateWords,stages,List.flatMap_map]
    rfl
  exact ⟨out,chain,timed after length out prefixWords⟩

theorem apply_group : Applied captured expectedJoins := by
  have nd : group.hosts.Nodup := by decide
  have hk : group.kind = .collective (specOf key (w64 p.total).val (parameters p a)) := rfl
  have call : NvlsGroups.table.collective P (w64 0) = ok (key, layout) := lookup
  have n : p.actions.length = 28 := (actions_length valid).trans rfl
  have capacity : (vec ([] : List Flow)).val.length + p.actions.length ≤ Usize.max := by
    rw [n]
    exact le_trans (by decide) usize_ge
  obtain ⟨h,count,R,ent,check,number,_,rank,hw,result⟩ :=
    conformance groups_ok plan_ok follows nd hk shape total_bytes
      small rfl source_count rfl square coll_ok.hosts coll_ok.after
      (layout := layout) rfl rfl (w64 0) (w64 0) (w64 0) (by decide) call room (vec []) capacity
  rcases result with ⟨_,bad⟩ | ⟨_,after,more,run,eq,sz,pairs,keys,_⟩
  · exact False.elim (no_refusal bad)
  change after.val = [] ++ more at eq
  rw [List.nil_append] at eq
  subst more
  rw [n] at number
  have length : after.val.length = 28 := by rw [sz,number]; exact Nat.zero_add _
  obtain ⟨out,chain,retained⟩ := records length hw pairs
  have charged := shipments h admitted fabric pairs
  have volume : (after.val.map payloadBytes).sum = 906438 := (payloads h pairs).2
  exact ⟨rfl,declared,⟨rail_admission,fabric⟩,plan_ok,groups_ok,h,⟨rfl,rfl,rfl⟩,
    ids_order,NvlsGroups.keys_nodup,
    ⟨R,rank⟩,⟨count,check,number⟩,after,ent,out,run,hw,length,pairs,keys,charged,volume,chain,
    retained⟩

def stripeDelays : List (Nat × Nat) :=
  (List.range p.stripes).map fun j =>
    let bytes := (p.range j).2
    (bytes,(observed.delay bytes).val)

def EffectiveMtu : Prop :=
  stripeDelays = [(65536,274),(65536,274),(16384,110),(3617,68)] ∧
  (∀ e ∈ p.actions, e.isTimer = false →
    ((p.range e.index).2,(observed.row e).lane.val + (observed.row e).lead.val) ∈ stripeDelays) ∧
  ∃ packet : U64, packet.val = 1201 ∧
    RustNvls.validate.nvls.mtu 65536#u64 rail.nvlink_rate_bps 50#u64 274#u64 = ok (some packet) ∧
    ∀ b d : U64, (b.val,d.val) ∈ stripeDelays →
      RustNvls.validate.nvls.transfer b rail.nvlink_rate_bps 50#u64 packet d = ok true

/-- At 2.4 Tb/s both the configured 1500-byte MTU and the inferred
1201-byte lower endpoint cost 5 ns in the final forwarding step. -/
theorem effective_mtu : EffectiveMtu := by
  have table : stripeDelays = [(65536,274),(65536,274),(16384,110),(3617,68)] := by
    decide +kernel
  have bound : ∀ x ∈ stripeDelays, x.1 ≤ 65536 := by rw [table]; decide
  have time : ∀ x ∈ stripeDelays, a.service x.1 = x.2 := by rw [table]; decide +kernel
  obtain ⟨packet,read,transfers⟩ := NvlsProof.rail_mtu 65536#u64 rail.nvlink_rate_bps
    50#u64 274#u64 a rfl rfl (by decide) (by decide) (by decide) (by decide)
    (fun b d => (b.val,d.val) ∈ stripeDelays) (by rw [table]; decide)
    (fun b d seen => bound (b.val,d.val) seen) (fun b d seen => time (b.val,d.val) seen)
  obtain ⟨out,run,size⟩ := NvlsProof.mtu_refines 65536#u64 rail.nvlink_rate_bps 50#u64 274#u64
    (by decide)
  rw [read,Result.ok.injEq] at run
  rw [← run,Option.map_some] at size
  refine ⟨table,?_,packet,Option.some.inj size,read,transfers⟩
  intro e he wire
  have active := action_index_lt valid he
  refine List.mem_map.mpr ⟨e.index,List.mem_range.mpr active,?_⟩
  exact congrArg (Prod.mk (p.range e.index).2)
    ((observed_source.delay _ active).trans ((observed_rows _ he).service wire).2.2.symm)

structure Realized (x : Capture) (joins : List Nat) (releases : List (Nat × Nat)) : Prop where
  checked : Checked x
  imported : Rechecked x
  service : EffectiveMtu
  clocks : Clocks x releases
  timers : TimerRoles x releases
  compiled : Applied x joins
  storage : x.rows.flatMap rowWords = joins

theorem applies : Realized captured expectedJoins activations :=
  ⟨checked,rechecked,effective_mtu,check_clocks,timer_roles,apply_group,joins⟩

end NvlsWitness
