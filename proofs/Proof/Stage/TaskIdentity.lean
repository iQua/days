import Proof.Stage.Position
import Proof.Collective.TaskIdentity
import Proof.Collective.Joins

/-! The compiler attaches the task to the record at the same key that selected
the route. The compiler and executor extractions have separate record types. -/

namespace StageProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open RustEndpoints.scenario.compile
open RustEndpoints.scenario.compile.rendezvous (StagePlace Config)

def readRecord (i : days_executor.image.CollectiveStageIdentity) :
    RustTime.image.CollectiveStageIdentity :=
  { collective_id := i.collective_id, declared_total_bytes := i.declared_total_bytes,
    chunk_offset_bytes := i.chunk_offset_bytes, chunk_bytes := i.chunk_bytes,
    channel := i.channel, group_size := i.group_size, rank := i.rank, step := i.step,
    algorithm := i.algorithm, phase := i.phase, chunk_policy := i.chunk_policy,
    channel_policy := i.channel_policy,
    rendezvous := i.rendezvous.map fun p =>
      { task := p.task, slots := p.slots, consumes := p.consumes,
        connection := p.connection, chunk := p.chunk } }

/-- A timer has its own compute record. A transfer is either a message at
its original position or a grant or data chunk in an enabled collective. -/
def TransferAt (position : CollectiveStagePosition) (cfg : Option Config) : StagePlace → Prop
  | .Message p => p = position
  | .Chunk p => cfg.isSome = true ∧ p.task ≠ .Copy

private theorem stored_position (s : CollectiveStageInput) (cfg : Option Config)
    (p : StagePlace) (atKey : TransferAt s.position cfg p)
    (i : days_executor.image.CollectiveStageIdentity)
    (recorded : i.rendezvous = cfg.map (fun c => taskTag c p))
    (ch : i.channel = s.position.channel) (rank : i.rank = s.position.rank)
    (phase : i.phase = s.position.phase) (step : i.step = s.position.step) :
    stagePlace (readRecord i) = p := by
  cases p with
  | Message q =>
    change q = s.position at atKey
    subst q
    cases cfg <;> simp only [stagePlace, readRecord, recorded, Option.map_none,
      Option.map_some, taskTag, ch, rank, phase, step]
  | Chunk q =>
    obtain ⟨on, wire⟩ := atKey
    cases cfg with
    | none => cases on
    | some c =>
      cases q with
      | mk task chunk connection =>
        cases task <;> simp only [stagePlace, readRecord, recorded, Option.map_some, taskTag] at *
        exact (wire rfl).elim

/-- From the selected table row through the compiler's record construction
to the routing words used by the executor. The two resolutions of the
predecessors have the same hypotheses as `record_spec`. -/
theorem recorded_position {T : Type} (II : identities.Ids T) (ids : T)
    {known : StageKey → Prop} {idf : StageKey → Nat}
    (hI : IdsOk II ids known idf) (s : CollectiveStageInput)
    (table : Slice CollectiveKey) (key dup : U64) (p : StagePlace)
    (bound : key.val < table.val.length)
    (atKey : TransferAt s.position table.val[key.val].rendezvous p)
    (hk : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k)
    (hmany : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ [])
    (joins : alloc.vec.Vec days_executor.event.FlowId)
    (room : joins.val.length + (predKeys s.local).length + (predKeys s.inbound).length ≤
      Usize.max) :
    ∃ task r joins', rendezvous_join.identity (.CollectiveStage key dup p) table = ok task ∧
      identities.record II ids s task joins = ok (r, joins') ∧
      ∀ ident deps, r = .Ok (ident, deps) →
        ident.rendezvous = table.val[key.val].rendezvous.map (fun c => taskTag c p) ∧
        (readRecord ident).flow_position = p.seed_fields := by
  obtain ⟨r, joins', stored, fields⟩ := record_spec II ids hI s
    (table.val[key.val].rendezvous.map fun c => taskTag c p) hk hmany joins room
  refine ⟨_, r, joins', identity_spec table key dup p bound, stored, ?_⟩
  intro i deps okRecord
  obtain ⟨task, _, _, ch, _, _, rank, ph, step, _⟩ := fields i deps okRecord
  exact ⟨task, by rw [position_agrees, stored_position s _ p atKey i task ch rank ph step]⟩

end StageProof
