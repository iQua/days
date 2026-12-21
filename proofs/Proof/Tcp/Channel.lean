import Proof.Tcp.Credits

/-! The Q1 service interface for the final reverse link. Each newly
started service has positive duration, and the next service cannot start
before completion. A preloaded arrival with a later sibling completion
is still in service and blocks the link until then. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std RustTime Admit

set_option maxHeartbeats 850000

structure Service where
  start : ℕ
  finish : ℕ

def returned (propagation : ℕ) (services : List Service) :=
  services.map (fun s => s.finish + propagation)

/-- `imp` is the per-flow subsequence of pending ACKs. `linked` is
the sibling condition checked by service validation on the same egress.
All new services are in link order. `classified` uses the result of
`Admit.serialized`; uncredited arrivals need no classification premise. -/
structure Channel (first prop : ℕ) (imp : List Arrival) (services : List Service)
    (lookup : event.EventKey → Option event.Event) : Prop where
  positive : ∀ s ∈ services, s.start < s.finish
  start : ∀ s ∈ services, first ≤ s.start
  order : services.Pairwise (fun a b => a.finish ≤ b.start)
  classified : ∀ a ∈ imp, a.serial → a.atNs - prop ≤ first ∨
    sibling a.event lookup (a.atNs - prop) a.event.key.origin_seq.val
  linked : ∀ a ∈ imp, first < a.atNs - prop →
    sibling a.event lookup (a.atNs - prop) a.event.key.origin_seq.val →
    ∀ s ∈ services, a.atNs - prop ≤ s.start

variable {first stop prop : ℕ} {imp : List Arrival} {services : List Service}
  {lookup : event.EventKey → Option event.Event}

theorem Channel.distinct (ch : Channel first prop imp services lookup) :
    (returned prop services).Nodup := by
  have increasing : (returned prop services).Pairwise (· < ·) := by
    rw [returned, List.pairwise_map]
    exact ch.order.imp_of_mem (fun _ hb le =>
      Nat.add_lt_add_right (lt_of_le_of_lt le (ch.positive _ hb)) _)
  exact increasing.imp (fun h => h.ne)

theorem Channel.after (ch : Channel first prop imp services lookup)
    (t : ℕ) (mem : t ∈ returned prop services) : first < t - prop := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  rw [Nat.add_sub_cancel]
  exact lt_of_le_of_lt (ch.start _ hs) (ch.positive _ hs)

theorem Channel.excludes (ch : Channel first prop imp services lookup)
    {t : ℕ} (f : flagged imp t) : t ∉ returned prop services := by
  obtain ⟨a, ha, rfl, ser⟩ := f
  intro mem
  have gt := ch.after _ mem
  have sibling := (ch.classified _ ha ser).resolve_left gt.not_ge
  obtain ⟨s,hs,e⟩ := List.mem_map.mp mem
  have block := ch.linked _ ha gt sibling s hs
  have := ch.positive _ hs
  omega

def traffic (stop prop : ℕ) (imp : List Arrival) (services : List Service) (t : ℕ) :=
  (times stop imp).count t + (returned prop services).count t

theorem count_one {xs : List ℕ} (h : xs.Nodup) (t : ℕ) : xs.count t ≤ 1 := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨ne, d⟩ := List.nodup_cons.mp h
    by_cases eq : n = t
    · subst n
      simp [List.count_eq_zero_of_not_mem ne]
    simpa [List.count_cons,eq] using ih d

theorem Channel.allowance (ch : Channel first prop imp services lookup)
    {paid free : List ℕ} {c : Counts} (p : Partition stop imp c paid free) (t : ℕ) :
    traffic stop prop imp services t ≤ paid.count t + 1 := by
  rw [traffic, p.split]
  by_cases included : t ∈ free
  · have absent := ch.excludes (p.service t included)
    rw [List.count_eq_zero_of_not_mem absent, Nat.add_zero]
    exact Nat.add_le_add_left (count_one p.distinct t) _
  rw [List.count_eq_zero_of_not_mem included, Nat.add_zero]
  exact Nat.add_le_add_left (count_one ch.distinct t) _

theorem Channel.at_first (ch : Channel first prop imp services lookup) :
    traffic stop prop imp services first = (times stop imp).count first := by
  have absent : first ∉ returned prop services := fun mem =>
    (Nat.sub_le first prop).not_gt (ch.after _ mem)
  rw [traffic, List.count_eq_zero_of_not_mem absent, Nat.add_zero]

/-- A scheduled flow pays every imported arrival. An unreleased flow
has no imported ACK by decision 1111. Either way, when the source is
held we can reserve the very first instant for release. -/
theorem tickets (ch : Channel first prop imp services lookup) (sort : ordered imp)
    (scheduled held : Bool) (unreleased : held → scheduled = false → (index stop imp).total = 0) :
    ∃ xs : List ℕ, xs.length = TcpHost.extra scheduled (index stop imp).inside (index stop imp).serial ∧
      (∀ t, traffic stop prop imp services t ≤ xs.count t + 1) ∧
      (held → traffic stop prop imp services first ≤ xs.count first) := by
  obtain ⟨paid,free,p⟩ := partition stop imp sort
  cases scheduled with
  | true =>
    have len : (index stop imp).inside = (times stop imp).length := by
      clear p unreleased sort ch
      induction imp using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a ih =>
        cases w : a.inside stop <;> simp [index,times,List.foldl_append,observe] at ih ⊢ <;>
          simp [w,ih]
    exact ⟨times stop imp, by simp [TcpHost.extra,len],
      fun t => Nat.add_le_add_left (count_one ch.distinct t) _, fun _ => le_of_eq ch.at_first⟩
  | false =>
    refine ⟨paid,by simp [TcpHost.extra,p.inside,p.serial],ch.allowance p,fun h => ?_⟩
    have z := unreleased h rfl
    rw [p.total, List.length_eq_zero_iff] at z
    rw [ch.at_first,z]
    simp [times]

end TcpProof.Runtime
