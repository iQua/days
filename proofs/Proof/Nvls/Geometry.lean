import Proof.Nvls.Parameters
import Proof.Collective.Layout

/-! A single read of the immutable stripe table supplies both legs, the
head's timer and the keys used to resolve the next group. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof

abbrev Slot := days_executor.nvls.Slot
abbrev Table := scenario.compile.nvls.Plan

structure At (p : Profile) (a : Rail) (j : Nat) (s : Slot) : Prop where
  channel : s.channel.val = a.width + j
  head : s.head.val = p.head j
  part : (s.chunk.1.val, s.chunk.2.val) = p.range j
  duration : s.duration.val = p.duration a j

structure Placed (p : Profile) (a : Rail) (plan : Table) : Prop where
  heads : plan.heads.val.map (·.val) = p.heads
  chunk : plan.chunk.val = p.chunk
  reduce : plan.reduce.val = p.reduceNs
  stripes : plan.stripes.val = p.stripes
  count : plan.slots.val.length = p.stripes
  slots : ∀ j (hj : j < plan.slots.val.length), At p a j plan.slots.val[j]

structure Shape (p : Profile) (a : Rail) (key : Key) : Prop where
  valid : p.valid = true
  op : key.algorithm = .NvlsAllReduce
  ranks : key.flow_count.val = p.ranks
  table : ∃ plan, key.shape = some (.Nvls plan) ∧ Placed p a plan

structure Setup (p : Profile) (a : Rail) (key : Key) (stamp : Stamp) (S : U64) : Prop
    extends Shape p a key where
  size : stamp.group_size.val = p.ranks
  sources : key.sources.length = p.ranks
  bytes : key.traffic.termination = .Bytes S
  total : S.val = p.total
  chunk : key.chunk = .EqualRemainderLast
  gid : stamp.collective_id.val < 2^30

def stampOf (key : Key) (o d i : U64) : Stamp :=
  { collective := o, duplicate_ordinal := d, collective_id := i, group_size := UScalar.cast .U32 key.flow_count }

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {S : U64}

theorem Shape.alg (h : Shape p a key) : algOf key.algorithm = .nvls := by
  rw [h.op]; rfl

theorem Shape.empty (h : Shape p a key) : channelsOf key = [] := by
  obtain ⟨_,table,_⟩ := h.table
  simp [channelsOf,table]

theorem Shape.plan (h : Shape p a key) :
    ∃ table, scenario.compile.nvls.plan key = ok table ∧ Placed p a table := by
  obtain ⟨t,eq,fields⟩ := h.table
  exact ⟨t,by simp [scenario.compile.nvls.plan, eq],fields⟩

theorem Shape.bound (h : Shape p a key) (j : Nat) (hj : j < p.stripes) :
    a.width + j < 2^32 := by
  obtain ⟨t,_,fields⟩ := h.table
  rw [← (fields.slots j (by rw [fields.count]; exact hj)).channel]
  scalar_tac

theorem Setup.profile_eq (h : Setup p a key stamp S) :
    DependencySpec.nvlsProfile (specOf key S.val (parameters p a)) = p ∧
    DependencySpec.nvlsWidth (specOf key S.val (parameters p a)) = a.width :=
  nvlsProfile_eq h.ranks h.total rfl

theorem step_refines (head rank : U32) :
    ∃ s, scenario.compile.nvls.step head rank = ok s ∧ s.val = NvlsSpec.step head.val rank.val := by
  simp only [scenario.compile.nvls.step,NvlsSpec.step,UScalar.lt_equiv]
  split
  · obtain ⟨s,hs,sv⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by scalar_tac))
    exact ⟨s,hs,sv⟩
  · exact ⟨rank,rfl,rfl⟩

end NvlsCompiler
