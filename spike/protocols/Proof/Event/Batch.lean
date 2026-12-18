import Proof.Event.Emit

namespace EventProof

open Aeneas Aeneas.Std Result RustEvent.event

/-- The hop is carried by the certificate and the CE bit by the wire
    copy. Neither participates in building the persistent event key. -/
structure Recorded where
  event : Event
  hop : Option Nat
  marked : Bool

def wire (e : Event) (marked : Bool) : DaysExecutor.Event :=
  ⟨key e.key, e.target.val, kind e.kind, e.payload.val, marked⟩

def Recorded.wire (r : Recorded) : DaysExecutor.Event := EventProof.wire r.event r.marked

def witness (e : Event) (hop : Option Nat) : LeanGuard.Shared.Witness.Event :=
  ⟨witnessKey e.key, witnessKind e.kind, e.target.val, e.payload.val, hop⟩

def Recorded.witness (r : Recorded) : LeanGuard.Shared.Witness.Event := EventProof.witness r.event r.hop

/-- A successful batch, in call order, starting at the supplied vector
    and sequence. Each step uses both generated functions. -/
inductive Batch (parent : Event) : U64 → Children → List Recorded → U64 → Children → Prop
  | nil (seq : U64) (before : Children) : Batch parent seq before [] seq before
  | cons {seq next last : U64} {before mid out : Children} {r : Recorded} {rs : List Recorded}
    (one : Wrote parent r.event seq before next mid)
    (rest : Batch parent next mid rs last out) :
    Batch parent seq before (r :: rs) last out

def Keys (parent : Event) : Nat → List Recorded → Prop
  | _, [] => True
  | start, r :: rs => KeyAt parent r.event start ∧ Keys parent (start + 1) rs

variable {parent : Event} {seq last : U64} {before out : Children} {children : List Recorded}

theorem batch_result (run : Batch parent seq before children last out) :
    Keys parent seq.val children ∧ last.val = seq.val + children.length ∧
    out.val = before.val ++ children.map Recorded.event := by
  induction run with
  | nil => simp [Keys]
  | @cons seq next last before mid out r rs one _ ih =>
    obtain ⟨head, succ, add⟩ := wrote_spec one
    obtain ⟨tail, count, append⟩ := ih
    rw [succ] at tail
    simp only [Keys, head, tail, true_and, List.length_cons, List.map_cons, append, add,
      List.append_assoc, List.singleton_append, and_true]
    omega

theorem batch_iff (parent : Event) (seq : U64) (before : Children) (children : List Recorded) :
    (∃ last out, Batch parent seq before children last out) ↔
      seq.val + children.length ≤ U64.max ∧ before.val.length + children.length ≤ Usize.max ∧
      Keys parent seq.val children := by
  constructor
  · rintro ⟨last, out, run⟩
    obtain ⟨keys, count, append⟩ := batch_result run
    have room := out.property
    rw [append, List.length_append, List.length_map] at room
    rw [← count, U64.max_eq]
    exact ⟨U64.le_max _, room, keys⟩
  · induction children generalizing seq before with
    | nil => exact fun _ => ⟨_, _, .nil _ _⟩
    | cons r rs ih =>
      simp only [List.length_cons, Keys]
      rintro ⟨room, space, head, tail⟩
      obtain ⟨next, mid, one⟩ := (can_write parent r.event seq before).mpr ⟨by omega, by omega, head⟩
      obtain ⟨_, succ, add⟩ := wrote_spec one
      have len : mid.val.length = before.val.length + 1 := by simp [add]
      obtain ⟨last, out, rest⟩ := ih next mid ⟨by omega, by omega, by rwa [succ]⟩
      exact ⟨last, out, .cons one rest⟩

theorem keys_member {start : Nat} (ks : Keys parent start children) (r : Recorded)
    (mem : r ∈ children) :
    start ≤ r.event.key.origin_seq.val ∧ r.event.key.origin_seq.val < start + children.length ∧
      r.event.key.origin_node.val = parent.target.val ∧
      r.event.key.phase.val = DaysExecutor.eventPhase (kind r.event.kind) ∧
      key parent.key < key r.event.key := by
  induction children generalizing start with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨⟨owner, id, phase, lt⟩, rest⟩ := ks
    rw [List.length_cons]
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨by omega, by omega, owner, phase, lt⟩
    · obtain ⟨lo, hi, h⟩ := ih rest m
      exact ⟨by omega, by omega, h⟩

theorem keys_unique {start : Nat} (ks : Keys parent start children) :
    DaysExecutor.UniqueEventKeys (children.map Recorded.wire) := by
  unfold DaysExecutor.UniqueEventKeys
  induction children generalizing start with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨⟨_, id, _, _⟩, rest⟩ := ks
    rw [List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih rest⟩
    intro found
    obtain ⟨k, mem, eq⟩ := List.mem_map.mp found
    obtain ⟨other, m, rfl⟩ := List.mem_map.mp mem
    have lo := (keys_member rest other m).1
    have same : other.event.key.origin_seq.val = r.event.key.origin_seq.val :=
      congrArg DaysExecutor.EventKey.originSeq eq
    omega

end EventProof
