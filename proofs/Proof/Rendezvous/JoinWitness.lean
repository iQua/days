import Proof.Rendezvous.Witness
import Proof.Rendezvous.Successors

/-! Use the synthetic four-message unit fixture on both sides of the compiler join.
An external compute gates the first message. The third message ends at
chunk 3 and its predecessor window crosses the message boundary. -/

namespace RendezvousWitness

open Aeneas Aeneas.Std Result RustEndpoints RendezvousSpec RendezvousProof
open RustEndpoints.scenario.compile
open CollectiveProof (Stamp SKey PKeys keysOf)

def stamp : Stamp where
  collective := 0#u64
  duplicate_ordinal := 0#u64
  collective_id := 0#u64
  group_size := 3#u32

def pos (i : Nat) : CollectiveStagePosition where
  phase := .SendRecv
  channel := 0#u32
  rank := if i = 1 ∨ i = 3 then 1#u32 else 0#u32
  step := if i < 2 then 0#u32 else 1#u32

def stage (i : Nat) (bytes : U64) (l r : PKeys) : CollectiveStageInput where
  collective_id := stamp.collective_id
  algorithm := .SendRecv
  group_size := stamp.group_size
  declared_total_bytes := bytes
  position := pos i
  chunk_policy := .EqualRemainderLast
  channel_policy := .Pair
  chunk_offset_bytes := 0#u64
  chunk_bytes := bytes
  «local» := l
  inbound := r
  inbound_predecessor_bytes := if i = 2 then 3#u64 else if i = 0 then 0#u64 else 5#u64
  notify_delay_ns := none

def lookup : SKey → Option U32
  | .Collective _ _ (.Message p) =>
    some (if p.step = 0#u32 then p.rank else if p.rank = 0#u32 then 2#u32 else 3#u32)
  | _ => none

def rows : List Row :=
  let sent := address stamp pos (.message 0)
  let reply := address stamp pos (.message 1)
  [{stage := stage 0 5#u64 (.One (.Compute 9#u64 0#u32)) .None, target := 1#u32,
    routed := true, own := vec [], incoming := vec []},
   {stage := stage 1 3#u64 .None (.One sent), target := 0#u32,
    routed := true, own := vec [], incoming := vec [0#u32]},
   {stage := stage 2 2#u64 (.One sent) (.One reply), target := 1#u32,
    routed := true, own := vec [0#u32], incoming := vec [1#u32]},
   {stage := stage 3 9#u64 .None (.One sent), target := 2#u32,
    routed := false, own := vec [], incoming := vec [0#u32]}]

theorem row_table : StageTable ring lookup rows where
  length := rfl
  lookups := by
    intro r h
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  atRow := by
    intro i h _
    have lt : i < 4 := h
    match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem joined_messages :
    (∀ r ∈ rows, r.call = ok (r.output lookup)) ∧ rows.map (Row.output lookup) = messages.val :=
  ⟨(messages_describe ring lookup rows row_table).1, by simp only [messages, Slice.from_val]; rfl⟩

/-- Completion reaches across the boundary. The local copy replaces the
two-byte delivery with a timer and a zero-byte incoming window. -/
theorem joined_exit :
    ∃ (p : RPlan) (x : rendezvous_join.Exit), Planned (configOf config) ring p ∧
      rendezvous_join.Stamp.exit stamp config p messages 2#u32 2#u64 = ok (.Ok x) ∧
      ExitIs (configOf config) ring 2 x ∧
      atomsOf x.completion = [.chunk 0 (.data 2), .chunk 0 (.data 3)] ∧
      ownPart x.delivery = [.chunk 0 (.copy 3)] ∧
      ∃ total l r, rendezvous_join.receive .None .None 9#u128 (address stamp pos (.message 2))
        (some x) = ok (total, l, r) ∧
        keysOf l = [address x.stamp pos (.chunk 0 (.copy 3))] ∧
        keysOf r = [] ∧ total.val = 7 := by
  obtain ⟨p, _, _, _, plan, _, _⟩ := lowers
  obtain ⟨result, call, rule⟩ := exit_spec config valid ring p plan
    messages described 2#u32 (by decide) 0 1 (by decide) (by decide) stamp 2#u64 rfl
  cases result with
  | Err e =>
    cases e <;> contradiction
  | Ok x =>
    obtain ⟨_, consumes, ex⟩ := rule
    change x.consumes = true at consumes
    have bytes : x.new_bytes.val = 0 := ex.after
    have before : x.old_bytes.val = 2 := ex.before
    have count : (atomsOf x.delivery).length = 1 := by
      have side : aside x.delivery = true := ex.consumes.symm.trans consumes
      have waits := ex.own
      rw [ownPart, ite_eq_left side] at waits
      rw [waits]; rfl
    obtain ⟨_, step⟩ := rewrite_spec _ _ _ x ex pos (address stamp pos (.message 2))
      .None .None 9#u128
      (by change 0 + 2 < Usize.max; scalar_tac)
      (by rw [count, consumes]; change 0 + 1 < Usize.max; scalar_tac)
      (by rw [before]; decide) (by rw [bytes, before]; scalar_tac)
    exact ⟨p, x, plan, call, ex, ex.completion, ex.own, step⟩

/- Two copies of the third message, made by different collectives. Only
the second collective consumes the data. A third key stays untouched. -/
open RendezvousProof.Successor

private def finish (group : U64) (consume : Bool) : rendezvous_join.Exit where
  stamp := { stamp with collective := group, collective_id := group }
  completion := .Chunks .Data 0#u32 2#u32 4#u32
  delivery := if consume then .Chunks .Copy 0#u32 3#u32 4#u32
    else .Chunks .Data 0#u32 2#u32 4#u32
  consumes := consume
  old_bytes := 2#u64
  new_bytes := if consume then 0#u64 else 3#u64

private def exits : Lookup
  | .Collective group _ (.Message _) =>
    match group.val with
    | 0 => some (finish 0#u64 false)
    | 1 => some (finish 1#u64 true)
    | _ => none
  | _ => none

private theorem paired : Valid exits := by
  intro k x hit
  unfold exits at hit
  split at hit
  · split at hit
    · cases hit
      exact ⟨configOf { config with consume_ns := 0#u64 }, ring, 2,
        by simp [finish, Routed, atomsOf], by simp [finish, Routed, atomsOf],
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hit
      exact ⟨configOf config, ring, 2,
        by simp [finish, Routed, atomsOf], by simp [finish, Routed, atomsOf],
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases hit
  · cases hit

private def messageKey (g : U64) : SKey := .Collective g 0#u64 (.Message (pos 2))

private def external : PKeys := .Many (alloc.vec.Vec.from
  [messageKey 0#u64, messageKey 2#u64, messageKey 1#u64] (by scalar_tac))

private def full := 18446744073709551615#u64

/-- The first replacement adds one byte and the second removes two.
Only the final value needs to fit in the record. -/
theorem mixed_receipts :
    (∃ t l r, rendezvous_join.receive .None .None (UScalar.cast .U128 full)
        (messageKey 0#u64) (exits (messageKey 0#u64)) =
        ok (t, l, r) ∧ t.val = 2 ^ 64) ∧
    ∃ t l r, (keysOf external).foldlM
        (fun (t, a, b) k => rendezvous_join.receive a b t k (exits k))
        (UScalar.cast .U128 full, .None, .None) =
        ok (t, l, r) ∧
      keysOf l = [address (finish 1#u64 true).stamp pos (.chunk 0 (.copy 3))] ∧
      keysOf r = [address stamp pos (.chunk 0 (.data 2)), address stamp pos (.chunk 0 (.data 3)),
        messageKey 2#u64] ∧
      t.val = 2 ^ 64 - 2 ∧
      ∃ v, rendezvous_join.narrow t =
        ok (.Ok v) ∧ v.val = 2 ^ 64 - 2 := by
  constructor
  · obtain ⟨t, l, r, call, _, _, balance⟩ := receipt paired pos (messageKey 0#u64)
      (UScalar.cast .U128 full) .None .None (by change 0 + 0 < Usize.max; scalar_tac)
      (by change 0 + 2 < Usize.max; scalar_tac) (by rw [widen]; decide)
      (by rw [widen, U128.max_eq]; decide)
    rw [widen] at balance
    exact ⟨t, l, r, call, balance⟩
  · obtain ⟨mid, t, l, r, ack, call, own, wire, total, fits⟩ := replace_all paired pos .None
      external full (by change 0 + 1 < Usize.max; scalar_tac)
      (by change 3 < Usize.max; scalar_tac) (by decide)
    change ok .None = ok mid at ack
    rw [Result.ok.injEq] at ack
    subst mid
    refine ⟨t, l, r, call, own, wire, total, ?_⟩
    change FitsTotal t (2 ^ 64 - 2) at fits
    rcases fits with ⟨v, hv, value, _⟩ | ⟨_, bad⟩
    · exact ⟨v, hv, value⟩
    · omega

end RendezvousWitness
