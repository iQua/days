import Proof.Tcp.Front

/-! Recovering the wire origin of a seeded entry. Equal-size replacement
preserves the set of keys. Normalization touches the selected generator's
queue exactly once by flow-index uniqueness. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 800000

def Has (q : Queue) (k : ℕ) := ∃ d, (k,d) ∈ q

theorem record_origin (k : ℕ) (d : D) (q : Queue) :
    (∀ e ∈ TcpStream.record k d q, e = (k,d) ∨ e ∈ q) ∧
    ∀ s, Has (TcpStream.record k d q) s ↔ s = k ∨ Has q s := by
  have has_cons (e : ℕ × D) (l : Queue) (s : ℕ) :
      Has (e :: l) s ↔ s = e.1 ∨ Has l s := by
    obtain ⟨a, b⟩ := e
    simp [Has, List.mem_cons, exists_or]
  induction q with
  | nil => simp [Has, TcpStream.record]
  | cons a q ih =>
    simp only [TcpStream.record]
    split_ifs with lt eq
    · exact ⟨fun _ h => List.mem_cons.mp h, has_cons _ _⟩
    · refine ⟨fun e h => ?_, ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro s
        simp [has_cons, eq]
    · refine ⟨fun e h => ?_, fun s => ?_⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        exact (ih.1 _ h).imp_right (List.mem_cons_of_mem _)
      · simp only [has_cons, ih.2]
        tauto

def FromData (p : Packet) (f : Flow) (k : ℕ) : Prop :=
  p.flow = f ∧ ∃ hd, p.kind = .TcpData hd ∧ hd.sequence.val = k

theorem raw_origin {b b' : Book} {p : Packet} (f : Flow) (step : raw b p = some b') :
    (∀ e ∈ b' f, (FromData p f e.1 ∧ e.2 = unmarked p) ∨ e ∈ b f) ∧
    ∀ k, Has (b' f) k ↔ FromData p f k ∨ Has (b f) k := by
  by_cases same : p.flow = f
  · subst f
    unfold raw at step
    split at step
    · rename_i hd kind
      simp only [TcpHost.seed] at step
      split at step
      · cases step
      cases step
      simp only [put, ↓reduceIte]
      refine ⟨fun e he => ?_, fun k => ?_⟩
      · rcases (record_origin _ _ _).1 e he with rfl | h
        · exact Or.inl ⟨⟨rfl, hd, kind, rfl⟩, rfl⟩
        exact Or.inr h
      · simp only [(record_origin _ _ _).2, FromData, kind, image.PacketKind.TcpData.injEq,
          true_and, exists_eq_left', eq_comm]
    · cases step
      have absent (k : ℕ) : ¬ FromData p p.flow k := by
        rintro ⟨_, h, kind, _⟩
        exact (by assumption : ∀ x, p.kind = .TcpData x → False) h kind
      simp [absent]
  · have frame : b' f = b f := by
      unfold raw at step
      split at step
      · obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.mp step
        rw [← h, put, ite_eq_right (Ne.symm same)]
      · cases step; rfl
    simp [frame, FromData, same]

theorem pass_origin (f : Flow) {ps : List Packet} {b b' : Book}
    (run : Bank.pass raw b ps = some b') :
    (∀ e ∈ b' f, (∃ p ∈ ps, FromData p f e.1 ∧ e.2 = unmarked p) ∨ e ∈ b f) ∧
    ∀ k, Has (b' f) k ↔ (∃ p ∈ ps, FromData p f k) ∨ Has (b f) k := by
  induction ps generalizing b with
  | nil =>
    cases run
    simp
  | cons p ps ih =>
    rw [Bank.pass] at run
    obtain ⟨m, step, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨cells, keys⟩ := raw_origin f step
    obtain ⟨rest, keep⟩ := ih tail
    refine ⟨fun e he => ?_, fun k => ?_⟩
    · rcases rest e he with ⟨y, mem, h⟩ | h
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ mem, h⟩
      exact (cells _ h).imp_left (fun h => ⟨p, List.mem_cons_self .., h⟩)
    · simp only [keep, keys, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      rw [or_assoc, or_left_comm]

theorem other_generators {f : Flow} {gs : List Gen} {b b' : Book}
    (off : f ∉ gs.map image.FlowGeneratorState.flow) (run : Bank.pass retire b gs = some b') :
    b' f = b f := by
  induction gs generalizing b with
  | nil => cases run; rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at off
    rw [Bank.pass] at run
    obtain ⟨m, step, tail⟩ := Option.bind_eq_some_iff.mp run
    rw [ih off.2 tail]
    unfold retire at step
    split at step
    · obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.mp step
      rw [← h, put, ite_eq_right off.1]
    · cases step; rfl

theorem own_queue {g : Gen} {s : Sender} {gs : List Gen} {b b' : Book}
    (kind : g.kind = .Tcp s) (mem : g ∈ gs) (uniq : (gs.map image.FlowGeneratorState.flow).Nodup)
    (run : Bank.pass retire b gs = some b') :
    normalize size cut s.highest_ack.val (b g.flow) = some (b' g.flow) := by
  induction gs generalizing b with
  | nil => cases mem
  | cons a gs ih =>
    rw [List.map_cons, List.nodup_cons] at uniq
    rw [Bank.pass] at run
    obtain ⟨m, step, tail⟩ := Option.bind_eq_some_iff.mp run
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [other_generators uniq.1 tail]
      simp only [retire, kind] at step
      obtain ⟨q, res, eq⟩ := Option.map_eq_some_iff.mp step
      rw [res, ← eq, put, ite_eq_left rfl]
    · have ne : g.flow ≠ a.flow := fun eq => uniq.1 (eq ▸ List.mem_map_of_mem mem)
      have f : m g.flow = b g.flow :=
        other_generators (gs := [a]) (by simp [ne]) (by rw [Bank.pass, step]; rfl)
      rw [← f]
      exact ih mem uniq.2 tail

end TcpProof.Host
