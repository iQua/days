import Proof.Broadcast.Recheck
import Proof.Recursive.Bounds
import Batteries.Tactic.OpenPrivate

/-! At an arbitrary restart a relay has no local prerequisites and just
one inbound flow. Its progress counter is that flow's receive frontier.
All first hops release at the last external completion. A final receipt
is still required when a later group starts at the terminal host. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols StageRelease BroadcastSpec CollectiveProof
open DependencySpec (Group Plan)
open RecursiveCompiler (Dependencies Reads Activated)
open TreeProof (progress toRun)
open private StageBounds.singleton from Proof.Recursive.Bounds
open private StageRelease.reached_latest from Proof.Trees.Release

variable {t : List Nat} {finished : Nat → Bool} {frontier total : Nat → Nat}

private theorem empty {dep : RustTrees.image.StagePredecessors} (run : Run t dep)
    (read : FlowSpec.Ascending [] (members t dep)) : dep = .None := by
  have eq := RecursiveCompiler.ascending_unique read ⟨by simp,fun _ => Iff.rfl⟩
  cases dep with
  | None => rfl
  | One id => contradiction
  | Join first count =>
    obtain ⟨n,num,len⟩ := run.count
    rw [RustTrees.image.StagePredecessors.count,Result.ok.injEq] at num
    subst n
    rw [eq,List.length_nil] at len
    have lower : 2 ≤ count.val := run.2.1
    omega

theorem internal_cut {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group}
    {p : Profile} {stamp : Stamp} {a e : Edge} {idf : SKey → Nat}
    {record : Dependencies} {done : U32} {bytes : U64}
    (internal : e.wait p = some a)
    (read : Reads idf (required P depth ord q p stamp e).1
      (required P depth ord q p stamp e).2 (demand P depth q p e) t record)
    (cut : Counted t (progress record done bytes) finished frontier total) :
    ∃ y : U64, toRun record.local = .None ∧
      toRun record.inbound = .One y ∧ y.val = idf (stageKey stamp a) ∧
      done.val = 0 ∧ bytes.val = frontier y.val ∧ total y.val = (a.chunk p).2 ∧
      (progress record done bytes).prerequisites_complete =
        ok (decide (frontier y.val = (a.chunk p).2)) := by
  simp only [Reads,required,demand,internal,List.map_cons,List.map_nil] at read
  have hx := empty cut.localRun read.1
  obtain ⟨y,hy,ey⟩ := StageBounds.singleton cut.inboundRun read.2.1
  have size := cut.required
  have lo := cut.completed
  have inc := cut.received
  have gate := cut.release_refines
  simp only [progress] at hx hy lo inc size gate
  simp only [hx,hy,members,pred,FlowSpec.Pred.members,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,List.all_cons,List.all_nil,Bool.and_true,
    Bool.true_and] at lo inc size gate
  have chunk := size.symm.trans read.2.2
  exact ⟨y,hx,hy,ey,lo,inc,chunk,by simp only [progress,hx,hy,gate,chunk]⟩


/-- Event ordinals distinguish simultaneous predecessors. Each first hop
uses precisely the same set of prerequisites at the root. -/
theorem root_at {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group}
    {p : Profile} {stamp : Stamp} {e : Edge} {idf : SKey → Nat}
    {record : Dependencies} {done : U32} {bytes : U64}
    (valid : p.valid = true) (he : e ∈ edges p) (first : e.step = 1)
    (read : Activated idf total (required P depth ord q p stamp e).1
      (required P depth ord q p stamp e).2 (demand P depth q p e) t record)
    (cut : Counted t (progress record done bytes) finished frontier total)
    (atCut : Nat) (doneAt deliveredAt : Nat → Option Nat)
    (ack : ∀ i, finished i = true ↔ reached atCut (doneAt i))
    (rx : ∀ i, frontier i = total i ↔ reached atCut (deliveredAt i)) :
    let waits := entryModel P depth q q.hosts[p.root]!
    (progress record done bytes).prerequisites_complete = ok true ↔
      reached atCut (latest ((waits.1.map fun k => doneAt (idf (toR ord k))) ++
        waits.2.map fun x => deliveredAt (idf (toR ord x.1)))) := by
  have none := (wait_none valid he).mpr first
  have root : e.rank = p.root := received_none.mp none
  rw [read.2.2 _ _ _ _ cut]
  simp only [required,none,root,StageRelease.reached_latest,List.forall_mem_append,List.forall_mem_map,ack,rx]

/-- The terminal's last inbound stage occurs exactly once in a direct
successor's join even if the successor lists other groups. It contributes
no send on this channel. -/
theorem terminal_wait {G : Type} {GI : RustEndpoints.scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q g : Group}
    {p : Profile} {C : CollectiveSpec.Collective} {host k : Nat}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth) (nd : g.after.Nodup)
    (direct : DependencySpec.ListedAt P g q host)
    (kind : q.kind = .collective C) (algorithm : C.algorithm = .broadcast)
    (prof : DependencySpec.broadcastProfile C = p) (valid : p.valid = true)
    (active : 1 < p.ranks) (hk : k < p.rings.length)
    (hr : DependencySpec.rankOf q host < p.ranks)
    (stop : sent p k (DependencySpec.rankOf q host) = none) :
    let r := DependencySpec.rankOf q host
    let inbound := (entryModel P depth g host).2
    (∀ e ∈ sends p r, e.channel ≠ k) ∧
      ∃ a ∈ receipts p r, a.channel = k ∧ a.step = p.ranks - 1 ∧
        let key := DependencySpec.Key.stage q.name (DependencySpec.broadcastPosition a)
        (key,(a.chunk p).2) ∈ inbound ∧ (inbound.map Prod.fst).count key = 1 := by
  obtain ⟨silent,a,member,channel,step⟩ := terminal_exit valid hk hr active stop
  have waits := (model_waits hG hP g nd host).waits g rfl
  let key := DependencySpec.Key.stage q.name (DependencySpec.broadcastPosition a)
  have hit : (key,(a.chunk p).2) ∈ (entryModel P depth g host).2 := by
    apply (waits.inbound_mem _).mpr
    apply DependencySpec.Inbound.received direct kind
    simp only [DependencySpec.receivedAt,algorithm,prof,DependencySpec.broadcastReceivedAt]
    exact List.mem_map_of_mem member
  exact ⟨silent,a,member,channel,step,hit,
    List.count_eq_one_of_mem waits.inbound_nodup (List.mem_map_of_mem hit)⟩

end BroadcastCompiler
