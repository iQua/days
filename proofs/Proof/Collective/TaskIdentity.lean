import Proof.Collective.Identities

/-! Select a transfer's optional task by the collective ordinal in its flow key. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints
open RustEndpoints.scenario.compile
open RustEndpoints.scenario.compile.rendezvous (StagePlace Config)

def taskTag (cfg : Config) (place : StagePlace) : days_executor.image.RendezvousStage :=
  { task := match place with
      | .Message _ => .Local
      | .Chunk p => match p.task with
        | .Cts => .Cts
        | _ => .Data
    slots := UScalar.cast .U8 cfg.slots
    consumes := cfg.consume_ns != 0#u64
    connection := match place with | .Message _ => 0#u32 | .Chunk p => p.connection
    chunk := match place with | .Message _ => 0#u32 | .Chunk p => p.chunk }

theorem tag_slots (cfg : Config) (place : StagePlace) (bound : cfg.slots.val ≤ 32) :
    (taskTag cfg place).slots.val = cfg.slots.val ∧
    ((taskTag cfg place).consumes = true ↔ 0 < cfg.consume_ns.val) := by
  constructor
  · change (UScalar.cast .U8 cfg.slots).val = cfg.slots.val
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [taskTag, bne_iff_ne, Ne, UScalar.eq_equiv]
    change ¬ cfg.consume_ns.val = 0 ↔ 0 < cfg.consume_ns.val
    omega

/-- The duplicate ordinal does not participate in the table lookup. An
untagged collective contributes no new field to the identity. -/
theorem identity_spec (table : Slice CollectiveKey) (key dup : U64) (place : StagePlace)
    (bound : key.val < table.val.length) :
    rendezvous_join.identity (.CollectiveStage key dup place) table =
      ok (table.val[key.val].rendezvous.map fun c => taskTag c place) := by
  have cast := u64_cast_usize key (Nat.le_trans (Nat.le_of_lt bound) table.property)
  obtain ⟨row, lookup, value⟩ := success (Slice.index_usize_spec table (UScalar.cast .Usize key)
    (by rw [cast]; exact bound))
  have hit : row = table.val[key.val] := by simpa only [cast] using value
  simp only [rendezvous_join.identity, lift, bind_ok, lookup, hit]
  cases table.val[key.val].rendezvous with
  | none => simp only [core.option.Option.as_ref, bind_ok, Option.map_none]
  | some c =>
    simp only [core.option.Option.as_ref, bind_ok, Option.map_some]
    cases place with
    | Message => simp only [bind_ok, uncurry_apply_pair, taskTag]
    | Chunk p =>
      have isCts (t : rendezvous.Task) :
          rendezvous.Task.Insts.CoreCmpPartialEqTask.eq t .Cts =
            ok (match t with | .Cts => true | _ => false) := by
        cases t <;> simp +decide [rendezvous.Task.Insts.CoreCmpPartialEqTask.eq,
          rendezvous.Task.read_discriminant]
      cases p with
      | mk task chunk connection =>
        cases task <;> simp only [isCts, bind_ok, Bool.false_eq_true, ite_false,
          ite_true, uncurry_apply_pair, taskTag]

end CollectiveProof
