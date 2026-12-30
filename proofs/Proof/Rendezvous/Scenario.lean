import Proof.Rendezvous.JoinWitness
import Proof.Rendezvous.Flow
import Proof.Rendezvous.Options
import Proof.Collective.DependencyTable
import Proof.Collective.Rendezvous

/-! The ring in `configs/collective_rendezvous.toml`. Its twelve messages
come from the all-reduce specification, in phase, rank and step order. -/

namespace RendezvousScenario

open Aeneas Aeneas.Std Result RustEndpoints RendezvousSpec RendezvousProof
open RustEndpoints.scenario.compile
open CollectiveProof (SKey PKeys keysOf)
open CollectiveWitness (w64 w32 vec)
open RendezvousWitness (stamp table)

def ringGroup : DependencyWitness.GroupRow :=
  { label := "ring", hosts := [0, 1, 2], after := [], compute := false,
    algorithm := 2, total := 9000, chunk := 0, channels := [], pairs := [] }

def finishGroup : DependencyWitness.GroupRow :=
  { label := "finish", hosts := [0, 1, 2], after := ["ring"], compute := true,
    algorithm := 0, total := 0, chunk := 0, channels := [], pairs := [] }

def groups := [ringGroup, finishGroup]

def config : RConfig :=
  { slots := 4#u32, chunk_bytes := 1000#u64, cts_bytes := 64#u64,
    cts_priority := some 6#u8, consume_ns := 50#u64 }
def cfg := configOf config

def ringKey : CollectiveKey :=
  { DependencyWitness.collectiveKey ringGroup with
    priority := 3#u8, rendezvous := some config,
    traffic := { CollectiveWitness.plainTraffic 9000 with interval_ns := 0#u64 } }

def requested : rendezvous.SourceRendezvous :=
  { slots := some 4#u64, chunk_bytes := some 1000#u64, cts_bytes := some 64#u64,
    cts_priority := some 6#u64, consume_ns := some 50#u64 }

def collective := DependencyWitness.collectiveOf ringGroup

theorem valid : cfg.valid = true := by decide

theorem admitted : CollectiveProof.Admitted ringKey 9000#u64 ∧
    rendezvous.options (some requested) ringKey.algorithm ringKey.flow_count =
      ok (.Ok (some config)) ∧
    plan.entry_hosts ringKey none = ok (alloc.vec.Vec.deref ringKey.sources) := by
  have good : CollectiveSpec.admits collective := by
    unfold CollectiveSpec.admits CollectiveSpec.orders
    decide
  refine ⟨CollectiveProof.admitted_of_admits _ _ [] rfl good (by decide) rfl (by decide)
    (by change 3 * 3 ≤ Usize.max; scalar_tac), ?_,
    CollectiveProof.rendezvous_hosts ringKey config rfl none⟩
  obtain ⟨r, call, rule⟩ := options_refines (some requested) ringKey.algorithm ringKey.flow_count
  rw [call]
  match r, rule with
  | .Ok (some c), ⟨_, eq, _, _⟩ =>
    have : c = config := by
      have h : configOf c = configOf config := eq
      cases c with
      | mk s b g p t =>
        simp only [configOf, config, Config.mk.injEq] at h
        obtain ⟨hs, hb, hg, hp, ht⟩ := h
        cases p <;> simp only [Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at hp
        rw [UScalar.eq_of_val_eq hs, UScalar.eq_of_val_eq hb, UScalar.eq_of_val_eq hg,
          UScalar.eq_of_val_eq hp, UScalar.eq_of_val_eq ht]
        rfl
    rw [this]
  | .Ok none, h => contradiction
  | .Err e, h =>
    cases e
    case Nvls =>
      have bad : ringKey.algorithm = .NvlsAllReduce := h.2
      cases bad
    case Ranks =>
      obtain ⟨_, _, small⟩ := h
      exact absurd (show ringKey.flow_count.val ≤ 1 from small) (by decide)
    all_goals
      change BadSetting cfg _ at h
      simp only [BadSetting] at h
    all_goals exact absurd h (by decide)

/-- The index of a stage in the one-channel, three-rank ring. -/
def index (p : CollectiveSpec.Position) : Nat :=
  (if p.phase = .allGather then 6 else 0) + 2 * p.rank + (p.step - 1)

def original (i : Nat) : CollectiveSpec.Stage :=
  (CollectiveSpec.stages collective).getD i (CollectiveSpec.ringStage collective 0 0 0 1)

def ring : Exchange where
  stages := CollectiveSpec.stages collective
  crosses _ _ := true
  entry i := decide ((original i).waits = .entry)
  acked i := match (original i).waits with
    | .previous p _ _ => [index p]
    | _ => []
  delivered i := match (original i).waits with
    | .previous _ p _ | .receipt p _ => [index p]
    | .entry => []

def pos (i : Nat) : CollectiveStagePosition :=
  let p := (original i).pos
  { phase := CollectiveProof.phaseOf p.phase, channel := w32 p.channel,
    rank := w32 p.rank, step := w32 p.step }

def lookup : SKey → Option U32
  | .Collective _ _ (.Message p) =>
    let base := match p.phase with | .AllGather => 6 | _ => 0
    some (w32 (base + 2 * p.rank.val + (p.step.val - 1)))
  | _ => none

def predecessor : List Nat → PKeys
  | [j] => .One (address stamp pos (.message j))
  | _ => .None

def row (i : Nat) : Row where
  stage := {
    collective_id := stamp.collective_id, algorithm := ringKey.algorithm,
    group_size := stamp.group_size, declared_total_bytes := 9000#u64, position := pos i,
    chunk_policy := .EqualRemainderLast, channel_policy := .RingNext,
    chunk_offset_bytes := w64 (original i).offset, chunk_bytes := w64 (original i).bytes,
    «local» := predecessor (ring.acked i), inbound := predecessor (ring.delivered i),
    inbound_predecessor_bytes := if ring.entry i then 0#u64 else 3000#u64, notify_delay_ns := none }
  target := w32 (original i).target
  routed := true
  own := vec ((ring.acked i).map w32)
  incoming := vec ((ring.delivered i).map w32)

def rows := (List.range 12).map row

theorem row_table : StageTable ring lookup rows where
  length := rfl
  lookups := by
    intro r h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have lt := List.mem_range.1 hi
    match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      exact ⟨rfl, rfl⟩
  atRow := by
    intro i h _
    have lt : i < 12 := h
    match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem linked : Linked ring where
  known := by decide
  few := by
    intro i h
    have small : (ring.acked i).length + (ring.delivered i).length ≤ 2 := by
      revert i; decide
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _) (by
      change 32 * 2 + 2 ≤ Usize.max; scalar_tac)

theorem forward : Forward ring := by
  intro k hk n hn p hp m
  have all : ∀ k < ring.lines.length, ∀ n < (ring.sizes k).length, ∀ p ∈ ring.acked (ring.global k n),
      ∀ q ∈ ring.place p, q.1 = k → q.2 < n := by decide
  exact fun e => all k hk n hn p hp (k, m) e rfl

/-- The inputs to the join come from the extracted row builder and lowering.
There are 108 physical stages before the three successor timers. -/
def Lowered (ms : Slice RMessage) (p : RPlan) (v : alloc.vec.Vec RStage) : Prop :=
  List.Forall₂ (fun (r : Row) m => r.call = ok m) rows ms.val ∧ Describes ring ms.val ∧
  (∃ n, rendezvous.lower RendezvousWitness.entries config ms [] = ok (.Ok (p, v), n)) ∧
  Planned cfg ring p ∧ List.Forall₂ (Same cfg ring) v.val (ring.outs cfg) ∧
  (∀ r : Run, r.Keeps (lowered v.val) ↔ r.Keeps (specified (ring.outs cfg))) ∧
  ∃ flags, v.val.mapM rendezvous_join.is_copy = ok flags ∧ flags.length = 108 ∧
    flags.count true = 36

set_option maxRecDepth 10000 in
theorem lowers : ∃ ms p v, Lowered ms p v := by
  obtain ⟨ms, calls, desc, result, n, run, rule⟩ :=
    lower_stages RendezvousWitness.entries _ table config valid ring linked lookup rows row_table
      (by decide) [] (fun _ => rfl)
  match result, run, rule with
  | .Ok (p, v), run, ⟨_, _, planned, same⟩ =>
    exact ⟨ms, p, v, calls, desc, ⟨n, run⟩, planned,
      same, lower_keeps valid linked forward same, _, copy_flags same, by decide, by decide⟩
  | .Err .Local, _, h =>
    have : (ring.stages.any fun s => ring.crosses s.pos.rank s.target) = true := by decide
    exact absurd (this.symm.trans h) (by decide)
  | .Err .Count, _, h =>
    exact absurd (show 2 ^ 32 ≤ flowCount cfg ring.crosses ring.stages from h) (by decide)
  | .Err .Bytes, _, h =>
    have small : ∀ o ∈ ring.outs cfg, ¬ 2 ^ 64 ≤ demand cfg ring o := by decide
    obtain ⟨o, ho, more⟩ := h
    exact absurd more (small o ho)

end RendezvousScenario
