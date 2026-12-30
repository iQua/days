import Proof.Nvls.Waits
import Proof.Nvls.Index
import Proof.Nvls.TimerStorage

/-! Both representations keep the original endpoints and resolve the
same two predecessor runs. Only a wire has a collective stage identity. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (nvlsPosition)
open NvlsProof (word32 word64 word32_val word64_val stageOf)
open TreeProof (JoinTable)
open RecursiveCompiler (Identity Input Dependencies)

def forImport (s : Identity) : NvlsProof.Stage :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.rank, phase := s.phase, step := s.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := s.rendezvous.map fun tag =>
      { task := tag.task, slots := tag.slots, consumes := tag.consumes
        connection := tag.connection, chunk := tag.chunk } }

def Written {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    (p : Profile) (a : Rail) (stamp : Stamp) (e : Action) (f : Flow) (w : Waits)
    (j out : JoinTable) (d : Dependencies) : Prop :=
  if e.isTimer then ∃ c, f.compute = some c ∧ TimerWritten II ids c j out d ∧
    NvlsProof.Kind.timer c.compute_id c.rank c.group_size c.duration_ns =
      .timer (word64 (timerId stamp.collective_id.val e.index)) 0#u32 1#u32
        (word64 (p.duration a e.index)) ∧
    c.local = w.1 ∧ c.inbound = w.2.1 ∧ c.inbound_predecessor_bytes = w.2.2
  else ∃ s i, f.collective = some s ∧
    scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧
    forImport i = stageOf p stamp.collective_id (word32 a.width) e ∧
    s.local = w.1 ∧ s.inbound = w.2.1 ∧ s.inbound_predecessor_bytes = w.2.2

theorem as_word32 {i : U32} {n : Nat} (h : i.val = n) : i = word32 n :=
  UScalar.eq_of_val_eq (h.trans (word32_val (by scalar_tac)).symm)

theorem as_word64 {i : U64} {n : Nat} (h : i.val = n) : i = word64 n :=
  UScalar.eq_of_val_eq (h.trans (word64_val (by scalar_tac)).symm)

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {S : U64}
    {ent : Entries} {e : Action} {f : Flow}

theorem Emitted.fields (hf : Emitted p a key S stamp ent e f) :
    f.source = key.sources.val[e.source p]! ∧ f.target = key.sources.val[e.target p]! ∧
    f.priority = (if e.isTimer then 0#u8 else key.priority) ∧
    f.traffic.kind = (if e.isTimer then .Constant else key.traffic.kind) ∧
    f.traffic.packet_size_bytes = (if e.isTimer then 0#u64 else key.traffic.packet_size_bytes) ∧
    f.traffic.termination = .Bytes (word64 (e.bytes p)) := by
  obtain ⟨w,_,shape⟩ := hf
  cases e with
  | reduce j =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := shape
    exact ⟨rfl,rfl,rfl,rfl,rfl,congrArg _ (as_word64 (i := 0#u64) (n := 0) rfl)⟩
  | send j r | deliver j r =>
    obtain ⟨_,_,n,_,_,size,rfl⟩ := shape
    exact ⟨rfl,rfl,rfl,rfl,rfl,congrArg _ (as_word64 size)⟩

end NvlsCompiler
