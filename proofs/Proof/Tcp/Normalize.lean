import Proof.Tcp.Host
import Proof.Tcp.Ledger

/-! Normalization occurs *before* the image has been checked for coverage.
There need not be any tiling. In particular a crossing predecessor may meet
an existing entry at the ACK and cause a size conflict. -/

namespace TcpProof.Ledger

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 900000

abbrev Queue := List (ℕ × D)
abbrev Conflict := tcp_ledger.TcpSegmentConflict
abbrev Outcome := core.result.Result Unit Conflict

def Keys (q : Queue) := ∀ e ∈ q, ∃ h, e.2.kind = .TcpData h ∧ h.sequence.val = e.1

def outcome {α : Type} (r : Outcome) (v : α) : Option α :=
  match r with
  | .Ok _ => some v
  | .Err _ => none

theorem normalize_refines {S : Type} {ops : tcp_ledger.Segments S} {view : S → Queue}
    (c : MapContract ops view) (m : S) (flow : event.FlowId) (ack : U64) (keys : Keys (view m)) :
    ∃ r m', tcp_ledger.acknowledge ops m flow ack = ok (r, m') ∧
      TcpHost.normalize size cut ack.val (view m) = outcome r (view m') := by
  obtain ⟨hi, lo, divide, high, low⟩ := c.split_off m ack
  have bounds : ∀ e ∈ view hi, ack.val ≤ e.1 := fun e he => by
    rw [high] at he
    simpa using (List.mem_filter.mp he).2
  unfold tcp_ledger.acknowledge TcpHost.normalize
  simp only [divide, bind_ok, uncurry, ← high, ← low]
  cases hl : view lo using List.reverseRecOn with
  | nil =>
    obtain ⟨m2, pop, _⟩ := c.pop_none lo hl
    simp only [pop, bind_ok, uncurry]
    exact ⟨_, _, rfl, rfl⟩
  | append_singleton init e =>
    obtain ⟨m2, pop, _⟩ := c.pop_some lo init e hl
    have mem : e ∈ view lo := by rw [hl]; simp
    rw [low] at mem
    have lt : e.1 < ack.val := by simpa using (List.mem_filter.mp mem).2
    have present := List.mem_of_mem_filter mem
    have ev : (word64 e.1).val = e.1 := word64_val (c.fits m _ present)
    obtain ⟨used, sub, av⟩ := Protocols.success (U64.sub_spec (x := ack) (y := word64 e.1)
      (by rw [ev]; omega))
    rw [ev] at av
    simp only [pop, bind_ok, uncurry, sub, show (init ++ [e]).getLast? = some e by simp]
    by_cases ends : e.1 + size e.2 ≤ ack.val
    · have no : ¬used < e.2.size_bytes := by
        change ¬ used.val < e.2.size_bytes.val
        have := av.1
        unfold size at ends
        omega
      simp only [ends, no, ↓reduceIte]
      exact ⟨_, _, rfl, rfl⟩
    have yes : used < e.2.size_bytes := by
      change used.val < e.2.size_bytes.val
      have := av.1
      unfold size at ends
      omega
    obtain ⟨rest, sub2, rv⟩ := Protocols.success (U64.sub_spec (x := e.2.size_bytes) (y := used)
      (by have : used.val < e.2.size_bytes.val := yes; omega))
    obtain ⟨h, kind, seq⟩ := keys e present
    simp only [ends, yes, ↓reduceIte, sub2, bind_ok, kind, c.get hi ack]
    have rv' : rest.val = e.1 + size e.2 - ack.val := by
      have := rv.1
      have := av.1
      unfold size
      omega
    cases found : (view hi).find? (fun p => decide (p.1 = ack.val)) with
    | none =>
      have later : ∀ x ∈ view hi, ack.val < x.1 := by
        intro x hx
        have hne := List.find?_eq_none.mp found x hx
        have := bounds x hx
        simp at hne
        omega
      let d : D := {e.2 with size_bytes := rest, kind := .TcpData {h with sequence := ack}}
      obtain ⟨m3, ins, iv⟩ := c.insert hi ack d
      have copied : cut e.2 (ack.val - e.1) = d := by
        simp only [cut, kind, d]
        congr 1
        · apply UScalar.eq_of_val_eq
          rw [word64_val (by have := e.2.size_bytes.hBounds; unfold size; simp at this ⊢; omega),
            rv.1, av.1]
          rfl
        · congr 2
          apply UScalar.eq_of_val_eq
          have fit : ack.val < 2 ^ 64 := by have := ack.hBounds; simpa using this
          rw [word64_val (by rw [seq]; omega), seq]
          omega
      unfold d at ins
      simp only [Option.map_none, ins, bind_ok, uncurry]
      exact ⟨_, _, rfl, by simp only [outcome, iv, record_front _ _ _ later, copied, d]⟩
    | some x =>
      have same : (x.2.size_bytes != rest) = true ↔ size x.2 ≠ e.1 + size e.2 - ack.val := by
        rw [bne_iff_ne, ← rv']
        exact not_congr ⟨fun eq => congrArg UScalar.val eq, UScalar.eq_of_val_eq⟩
      simp only [Option.map_some, same]
      split_ifs <;> first | exact ⟨_, _, rfl, rfl⟩ | contradiction

theorem normalize_keys {q q' : Queue} {k : ℕ} (hk : k < 2 ^ 64)
    (keys : Keys q) (run : TcpHost.normalize size cut k q = some q') :
    Keys q' ∧ ∀ e ∈ q', k ≤ e.1 := by
  let live := q.filter (fun p => decide (k ≤ p.1))
  have keep : Keys live ∧ ∀ e ∈ live, k ≤ e.1 := by
    exact ⟨fun e h => keys e (List.mem_of_mem_filter h),
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  unfold TcpHost.normalize at run
  cases he : (q.filter (fun p => decide (p.1 < k))).getLast? with
  | none =>
    simp only [he, Option.some.injEq] at run
    exact run ▸ keep
  | some e =>
    have last {l : Queue} (h : l.getLast? = some e) : e ∈ l := by
      cases l using List.reverseRecOn
      · cases h
      simp at h
      simp [h]
    have mem := last he
    have lt : e.1 < k := of_decide_eq_true (List.mem_filter.mp mem).2
    obtain ⟨h, kind, seq⟩ := keys e (List.mem_of_mem_filter mem)
    have cap : h.sequence.val + (k - e.1) < 2 ^ 64 := by omega
    obtain ⟨_, kind', val⟩ := cut_spec kind cap
    simp only [he] at run
    split at run
    · cases run; exact keep
    split at run
    · cases run
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, kind', by simp only [val]; omega⟩
        · exact keep.1 x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_refl _
        · exact keep.2 x hx
    · split at run
      · cases run; exact keep
      · cases run

theorem record_keys {q : Queue} {d : D} {h : image.TcpDataHeader}
    (keys : Keys q) (kind : d.kind = .TcpData h) :
    Keys (TcpStream.record h.sequence.val (unmarked d) q) := by
  induction q with
  | nil =>
    simp only [TcpStream.record]
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨h, kind, rfl⟩
  | cons a q ih =>
    have rest : Keys q := fun e he => keys e (List.mem_cons_of_mem _ he)
    simp only [TcpStream.record]
    split_ifs
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h, kind, rfl⟩
      · exact keys e he
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h, kind, rfl⟩
      · exact rest e he
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact keys _ (by simp)
      · exact ih rest e he

end TcpProof.Ledger
