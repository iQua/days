import Proof.Tcp.Index
import Proof.Tcp.Span

/-! Validation scans preloaded ACKs in nondecreasing event time. Split
the in-horizon arrivals into a list charged individually and a list with
distinct timestamps. Only the latter can share the return-link budget. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std RustTime Admit

set_option maxHeartbeats 900000

structure Arrival where
  event : event.Event
  serial : Bool

def Arrival.atNs (e : Arrival) : ℕ := e.event.key.time_ns.val

def Arrival.inside (e : Arrival) (stop : ℕ) := decide (e.atNs ≤ stop)

def ordered (input : List Arrival) : Prop :=
  input.Pairwise (fun a b => a.atNs ≤ b.atNs)

def index (stop : ℕ) (input : List Arrival) : Counts :=
  input.foldl (fun c e => observe c e.atNs (e.inside stop) e.serial) ⟨0,0,0,0⟩

def times (stop : ℕ) (input : List Arrival) :=
  (input.filter (fun e => e.inside stop)).map Arrival.atNs

def flagged (input : List Arrival) (t : ℕ) : Prop :=
  ∃ e ∈ input, e.atNs = t ∧ e.serial = true

structure Partition (stop : ℕ) (input : List Arrival) (c : Counts) (paid free : List ℕ) : Prop where
  total : c.total = input.length
  inside : c.inside = paid.length + free.length
  serial : c.serial = free.length
  last : c.serial ≠ 0 → c.last ∈ free
  latest : ∀ t ∈ free, t ≤ c.last
  distinct : free.Nodup
  service : ∀ t ∈ free, flagged input t
  split : ∀ t, (times stop input).count t = paid.count t + free.count t

theorem flagged_more {input : List Arrival} {t : ℕ} (e : Arrival) (h : flagged input t) :
    flagged (input ++ [e]) t := by
  obtain ⟨x, mem, ok⟩ := h
  exact ⟨x,List.mem_append_left _ mem,ok⟩

theorem partition (stop : ℕ) (input : List Arrival) (sort : ordered input) :
    ∃ paid free, Partition stop input (index stop input) paid free := by
  induction input using List.reverseRecOn with
  | nil =>
    exact ⟨[],[],rfl,rfl,rfl,fun h => False.elim (h rfl),by simp,by simp,by simp,by simp [times]⟩
  | append_singleton input e ih =>
    unfold ordered at sort
    rw [List.pairwise_append] at sort
    obtain ⟨paid,free,p⟩ := ih sort.1
    let c := index stop input
    have next : index stop (input ++ [e]) = observe c e.atNs (e.inside stop) e.serial := by
      simp [index,c]
    have along t (mem : t ∈ free) := flagged_more e (p.service t mem)
    have stamps : times stop (input ++ [e]) =
        times stop input ++ (if e.inside stop then [e.atNs] else []) := by
      cases h : e.inside stop <;> simp [times,h]
    rw [next]
    by_cases use : eligible c e.atNs (e.inside stop) e.serial = true
    · have check := use
      simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at check
      obtain ⟨⟨w,ser⟩,fresh⟩ := check
      have lt (t : ℕ) (mem : t ∈ free) : t < e.atNs := by
        have ne : c.serial ≠ 0 := by
          rw [show c.serial = free.length from p.serial]
          exact Nat.ne_of_gt (List.length_pos_of_mem mem)
        have latest : t ≤ c.last := p.latest t mem
        obtain ⟨x, hx, eq, _⟩ := p.service c.last (p.last ne)
        have le := sort.2.2 x hx e (by simp)
        have diff := fresh.resolve_left ne
        omega
      have no : e.atNs ∉ free := fun h => Nat.lt_irrefl _ (lt _ h)
      refine ⟨paid,e.atNs :: free, ?_⟩
      rw [w] at use
      simp only [observe,use,↓reduceIte,w,Bool.toNat_true]
      refine ⟨by simp [c,p.total], by simp [c,p.inside,Nat.add_assoc], by simp [c,p.serial],
        fun _ => List.mem_cons_self .., ?_, List.nodup_cons.mpr ⟨no,p.distinct⟩, ?_, ?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl | h
        · exact le_refl _
        exact (lt t h).le
      · intro t h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨e,by simp,rfl,ser⟩
        exact along t h
      · intro t
        simp [stamps,w,List.count_cons,p.split,Nat.add_assoc]
    · have skip : eligible c e.atNs (e.inside stop) e.serial = false := Bool.eq_false_iff.mpr use
      simp only [observe, skip, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      cases w : e.inside stop with
      | false =>
        exact ⟨paid, free, by simp [c,p.total], by simpa using p.inside, p.serial, p.last,
          p.latest, p.distinct, along, by simp [stamps,w,p.split]⟩
      | true =>
        refine ⟨e.atNs :: paid, free, by simp [c,p.total], ?_, p.serial, p.last,
          p.latest, p.distinct, along, fun t => ?_⟩
        · simp only [Bool.toNat_true, List.length_cons, c, p.inside]; omega
        · simp [stamps,w,List.count_cons,p.split, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end TcpProof.Runtime
