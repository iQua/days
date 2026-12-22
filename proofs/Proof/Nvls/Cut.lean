import Proof.Nvls.Recheck
import Proof.Recursive.Bounds
import Batteries.Tactic.OpenPrivate

/-! At an arbitrary consistent restart, compute and notification
activation reads the very same IDs and byte counts. The ordinal of the
last prerequisite determines release even for events at equal times. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols StageRelease NvlsSpec CollectiveProof
open DependencySpec (Group Plan)
open RecursiveCompiler (Dependencies Activated)
open TreeProof (progress)
open private StageRelease.reached_latest from Proof.Trees.Release

variable {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group}
    {p : Profile} {a : Rail} {stamp : Stamp} {e : Action} {idf : SKey → Nat}
    {t : List Nat} {finished : Nat → Bool} {frontier total : Nat → Nat}
    {d : Dependencies} {done : U32} {bytes : U64} {j r : Nat}

noncomputable def entryEvents (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (idf : SKey → Nat) (ack rx : Nat → Option Nat) (r : Nat) :=
  let waits := entryModel P depth q q.hosts[r]!
  (waits.1.map fun k => ack (idf (toR ord k))) ++
    waits.2.map fun x => rx (idf (toR ord x.1))

noncomputable def events (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (a : Rail) (stamp : Stamp) (idf : SKey → Nat)
    (ack rx : Nat → Option Nat) : Action → List (Option Nat)
  | .send _ r => entryEvents P depth ord q idf ack rx r
  | .reduce j => entryEvents P depth ord q idf ack rx (p.head j) ++
      (p.inputs j).map (fun x => rx (idf (stageKey p a stamp x)))
  | .deliver j _ => [ack (idf (stageKey p a stamp (.reduce j)))]

theorem release_at (read : Activated idf total (required P depth ord q p a stamp e).1
      (required P depth ord q p a stamp e).2 (demand P depth q p e) t d)
    (cut : Counted t (progress d done bytes) finished frontier total)
    (atCut : Nat) (doneAt deliveredAt : Nat → Option Nat)
    (ack : ∀ i, finished i = true ↔ reached atCut (doneAt i))
    (rx : ∀ i, frontier i = total i ↔ reached atCut (deliveredAt i)) :
    (progress d done bytes).prerequisites_complete = ok true ↔
      reached atCut (latest (events P depth ord q p a stamp idf doneAt deliveredAt e)) := by
  rw [read.2.2 _ _ _ _ cut,StageRelease.reached_latest]
  cases e <;> simp only [required,Action.entry,Action.source,Action.localWaits,Action.inbound,
    events,entryEvents,↓reduceIte,List.forall_mem_append,List.forall_mem_map,ack,rx,and_assoc]
  all_goals simp

theorem reduction_gate (read : Activated idf total (required P depth ord q p a stamp (.reduce j)).1
      (required P depth ord q p a stamp (.reduce j)).2 (demand P depth q p (.reduce j)) t d)
    (cut : Counted t (progress d done bytes) finished frontier total) :
    let entry := entryModel P depth q q.hosts[p.head j]!
    (progress d done bytes).prerequisites_complete = ok true ↔
      (∀ k ∈ entry.1, finished (idf (toR ord k)) = true) ∧
      (∀ x ∈ entry.2, frontier (idf (toR ord x.1)) = total (idf (toR ord x.1))) ∧
      ∀ i < p.ranks, i ≠ p.head j →
        let f := idf (stageKey p a stamp (.send j i))
        frontier f = total f := by
  rw [read.2.2 _ _ _ _ cut]
  simp only [required,Action.entry,Action.source,Action.localWaits,Action.inbound,↓reduceIte,
    List.forall_mem_append,List.forall_mem_map,Profile.inputs,peers]
  simp

theorem multicast_gate (read : Activated idf total (required P depth ord q p a stamp (.deliver j r)).1
      (required P depth ord q p a stamp (.deliver j r)).2 (demand P depth q p (.deliver j r)) t d)
    (cut : Counted t (progress d done bytes) finished frontier total) :
    (progress d done bytes).prerequisites_complete = ok true ↔
      finished (idf (stageKey p a stamp (.reduce j))) = true := by
  rw [read.2.2 _ _ _ _ cut]
  simp [required,Action.entry,Action.localWaits,Action.inbound]

/-- For a listed successor, the head must finish every delivery on the
stripe, and a nonhead receives exactly its own delivery. This remains
true in a larger join with other predecessors. -/
theorem completion_waits {G : Type} {GI : RustEndpoints.scenario.compile.entries.Groups G}
    {groups : G} {g : Group} {C : CollectiveSpec.Collective} {host : Nat}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth) (nd : g.after.Nodup)
    (direct : DependencySpec.ListedAt P g q host)
    (kind : q.kind = .collective C) (algorithm : C.algorithm = .nvls)
    (prof : DependencySpec.nvlsProfile C = p) (valid : p.valid = true)
    (hj : j < p.stripes) (hr : DependencySpec.rankOf q host < p.ranks) :
    let r := DependencySpec.rankOf q host
    let entry := entryModel P depth g host
    let key := fun i => DependencySpec.Key.stage q.name
      (DependencySpec.nvlsPosition p (DependencySpec.nvlsWidth C) (.deliver j i))
    (r = p.head j → ∀ i < p.ranks, i ≠ r → entry.1.count (key i) = 1) ∧
    (r ≠ p.head j → (key r,(p.range j).2) ∈ entry.2 ∧
      (entry.2.map Prod.fst).count (key r) = 1) := by
  have waits := (model_waits hG hP g nd host).waits g rfl
  intro r entry key
  constructor
  · intro head i hi ne
    have he : Action.deliver j i ∈ p.actions :=
      (mem_actions valid).mpr ⟨hj,hi,head ▸ ne⟩
    have mem : Action.deliver j i ∈ p.sends r :=
      (send_exit valid he).mpr ⟨head.symm,i,rfl⟩
    apply List.count_eq_one_of_mem waits.local_nodup
    apply (waits.local_mem _).mpr
    apply DependencySpec.Local.sent direct kind
    simp only [DependencySpec.sentAt,algorithm,prof,DependencySpec.nvlsSentAt]
    exact List.mem_map_of_mem mem
  · intro ne
    have mem : Action.deliver j r ∈ p.receipts r :=
      (receipt_iff valid hr).mpr ⟨(mem_actions valid).mpr ⟨hj,hr,ne⟩,rfl⟩
    have found : (key r,(p.range j).2) ∈ entry.2 := by
      apply (waits.inbound_mem _).mpr
      apply DependencySpec.Inbound.received direct kind
      simp only [DependencySpec.receivedAt,algorithm,prof,DependencySpec.nvlsReceivedAt]
      exact List.mem_map_of_mem mem
    exact ⟨found,List.count_eq_one_of_mem waits.inbound_nodup (List.mem_map_of_mem found)⟩

end NvlsCompiler
