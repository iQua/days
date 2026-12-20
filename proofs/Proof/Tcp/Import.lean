import Proof.Tcp.Origin

/-! From the packet and generator tables to the strengthened ledger
domain. At SND.UNA = SND.NXT a trimmed predecessor cannot create a new
unsent segment. Either there are no bytes on its left, its end is within
the completed stream, or an existing reservation occupies that key. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 900000

structure Cells (nxt : ℕ) (slot : Option ℕ) (q : Queue) : Prop where
  keys : Keys q
  pos : ∀ e ∈ q, 0 < size e.2
  edge : Edge nxt slot q

theorem normalized_cells {una nxt : ℕ} {slot : Option ℕ} {q q' : Queue}
    (input : Cells nxt slot q) (le : una ≤ nxt) (fit : una < 2 ^ 64)
    (cross : ∀ e ∈ q, e.1 < una → una < e.1 + size e.2 → una = nxt → Has q una)
    (step : normalize size cut una q = some q') :
    Cells nxt slot q' ∧ ∀ e ∈ q', una ≤ e.1 := by
  obtain ⟨keys, low⟩ := normalize_keys fit input.keys step
  let good := fun e : ℕ × D => 0 < size e.2 ∧
    (nxt ≤ e.1 → e.1 = nxt ∧ slot = some (size e.2))
  have live (e : ℕ × D) (h : e ∈ q.filter (fun p => decide (una ≤ p.1))) : good e :=
    ⟨input.pos e (List.mem_of_mem_filter h), input.edge e (List.mem_of_mem_filter h)⟩
  have remain : ∀ e ∈ q', good e := by
    unfold TcpHost.normalize at step
    cases h : (q.filter (fun p => decide (p.1 < una))).getLast? with
    | none => simp only [h, Option.some.injEq] at step; exact step ▸ live
    | some e =>
      have last {l : Queue} (h : l.getLast? = some e) : e ∈ l := by
        cases l using List.reverseRecOn
        · cases h
        simp at h
        simp [h]
      have mem := last h
      have lt : e.1 < una := of_decide_eq_true (List.mem_filter.mp mem).2
      have inq := List.mem_of_mem_filter mem
      simp only [h] at step
      split at step
      · cases step; exact live
      rename_i over
      split at step
      · rename_i missing
        cases step
        have before : una < nxt := by
          by_contra bad
          obtain ⟨d, old⟩ := cross e inq lt (by omega) (by omega)
          have kept : (una,d) ∈ q.filter (fun p => decide (una ≤ p.1)) :=
            List.mem_filter.mpr ⟨old, by simp⟩
          have no := List.find?_eq_none.mp missing (una,d) kept
          simp at no
        obtain ⟨hd, k, seq⟩ := input.keys e inq
        have sz := (cut_spec k (j := una - e.1) (by omega)).1
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨?_, fun m => False.elim (before.not_ge m)⟩
          dsimp only
          rw [sz]
          omega
        exact live _ hp
      · split at step
        · cases step; exact live
        · cases step
  exact ⟨⟨keys, fun e h => (remain e h).1, fun e h => (remain e h).2⟩, low⟩

def reservedSize (s : Sender) (e : Emit) : Option ℕ :=
  if Admit.scheduled e.status then some (min s.mss_bytes.val (left s)) else none

/-- Facts from packet validation, status validation and the ID index.
The last two are also needed by the initial send, before a window fill. -/
structure SourceImage (g : Gen) (s : Sender) (ps : List Packet) : Prop where
  positive : ∀ p ∈ ps, 0 < size p
  sequences : ∀ p ∈ ps, p.flow = g.flow → Admit.Allowed s g.next_emission p
  noFlight : s.highest_ack.val = s.next_sequence.val →
    s.next_sequence.val = 0 ∨ s.next_sequence = s.total_bytes ∨
    Admit.scheduled g.next_emission.status = true
  reserved : Admit.scheduled g.next_emission.status = true →
    ∃ p ∈ ps, FromData p g.flow s.next_sequence.val ∧ p.id = g.next_emission.payload ∧
      size p = min s.mss_bytes.val (left s)
  unique : ∀ p ∈ ps, ∀ q ∈ ps, p.id = q.id → p = q

theorem from_table {g : Gen} {s : Sender} {ps : List Packet} {b : Book}
    (image : SourceImage g s ps) (seed : Bank.pass raw empty ps = some b) :
    Cells s.next_sequence.val (reservedSize s g.next_emission) (b g.flow) ∧
    ∀ e ∈ b g.flow, e.1 < s.highest_ack.val → s.highest_ack.val < e.1 + size e.2 →
      s.highest_ack.val = s.next_sequence.val → Has (b g.flow) s.highest_ack.val := by
  obtain ⟨origin, keys⟩ := pass_origin g.flow seed
  have facts (e : ℕ × D) (h : e ∈ b g.flow) :
      (∃ hd, e.2.kind = .TcpData hd ∧ hd.sequence.val = e.1) ∧ 0 < size e.2 ∧
      e.1 + size e.2 ≤ s.total_bytes.val ∧ (s.next_sequence.val ≤ e.1 →
        e.1 = s.next_sequence.val ∧ reservedSize s g.next_emission = some (size e.2)) := by
    rcases origin e h with ⟨p, hp, ⟨flow,hd,kind,seq⟩, eq⟩ | h
    · have check := image.sequences p hp flow
      simp only [Admit.Allowed, kind, PacketAllowed, seq] at check
      rw [eq]
      refine ⟨⟨hd,kind,seq⟩, image.positive p hp, check.1, fun ge => ?_⟩
      obtain ⟨sched, id, atEnd⟩ := check.2.resolve_left ge.not_gt
      obtain ⟨y, hy, _, ident, len⟩ := image.reserved sched
      have same := image.unique p hp y hy (UScalar.eq_of_val_eq (by rw [ident]; exact id))
      rw [reservedSize, ite_eq_left sched]
      rw [← same] at len
      exact ⟨atEnd, congrArg some len.symm⟩
    · cases h
  refine ⟨⟨fun e h => (facts e h).1, fun e h => (facts e h).2.1, fun e h => (facts e h).2.2.2⟩,
    fun e h lt over eq => ?_⟩
  have bound := (facts e h).2.2.1
  rcases image.noFlight eq with zero | done | sched
  · omega
  · rw [done] at eq; omega
  · obtain ⟨p, hp, mem, _⟩ := image.reserved sched
    rw [eq, keys]
    exact Or.inl ⟨p,hp,mem⟩

end TcpProof.Host
