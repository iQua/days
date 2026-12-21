import Proof.Tcp.Prepare
import Proof.Tcp.Publish

/-! The import check allows exactly one possible reservation at SND.NXT.
The property survives arbitrary cumulative ACKs and retransmissions. A
new packet consumes the reservation or extends an unreserved queue. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 750000

def Edge (nxt : ℕ) (reservation : Option ℕ) (q : Queue) : Prop :=
  ∀ e ∈ q, nxt ≤ e.1 → e.1 = nxt ∧ reservation = some (size e.2)

structure Tiled (una nxt : ℕ) (reservation : Option ℕ) (q : Queue) : Prop where
  adm : Ledger.Admitted una nxt q
  edge : Edge nxt reservation q

theorem within_flight {una nxt : ℕ} {q : Queue} (adm : Ledger.Admitted una nxt q)
    (e : ℕ × D) (mem : e ∈ q) (lt : e.1 < nxt) : e.1 + size e.2 ≤ nxt :=
  ((tiles_keys adm.queue.2).2 e (List.mem_filter.mpr ⟨mem, decide_eq_true lt⟩)).2

theorem ack_edge {nxt k : ℕ} {q : Queue} {slot : Option ℕ} (edge : Edge nxt slot q)
    (hi : k ≤ nxt) (bound : ∀ e ∈ q, e.1 < nxt → e.1 + size e.2 ≤ nxt) :
    Edge nxt slot (TcpStream.acknowledge size cut k q) := by
  induction q with
  | nil => exact edge
  | cons e q ih =>
    have rest : Edge nxt slot q := fun p h => edge p (List.mem_cons_of_mem _ h)
    have first := bound e (List.mem_cons_self ..)
    obtain ⟨s,d⟩ := e
    simp only [TcpStream.acknowledge]
    split
    · exact ih rest (fun x h => bound x (List.mem_cons_of_mem _ h))
    split
    · have lt : k < nxt := by dsimp only at first; omega
      intro p h
      rcases List.mem_cons.mp h with rfl | h
      · exact fun n => False.elim (lt.not_ge n)
      exact rest p h
    · exact edge

theorem Tiled.ack {una nxt k : ℕ} {q : Queue} {slot : Option ℕ} (h : Tiled una nxt slot q)
    (sorted : q.Pairwise (fun a b => a.1 < b.1)) (lo : una ≤ k) (hi : k ≤ nxt)
    (cap : k < 2 ^ 64) :
    Tiled k nxt slot (TcpStream.acknowledge size cut k q) :=
  ⟨acknowledge_admitted h.adm sorted lo hi cap, ack_edge h.edge hi (within_flight h.adm)⟩

theorem Tiled.retry {una nxt : ℕ} {q : Queue} {slot : Option ℕ} {p d : D}
    (h : Tiled una nxt slot q) (sorted : q.Pairwise (fun a b => a.1 < b.1))
    (live : una < nxt) (mem : (una,d) ∈ q) (same : size p = size d)
    (data : ∃ hd, p.kind = .TcpData hd ∧ hd.sequence.val = una) :
    Tiled una nxt slot (TcpStream.record una p q) := by
  refine ⟨record_retransmit h.adm sorted mem same data, fun e he le => ?_⟩
  rcases record_mem he with eq | old
  · omega
  exact h.edge e old le

def Consumes (slot : Option ℕ) (n : ℕ) : Prop := ∀ k ∈ slot, k = n

theorem Tiled.fresh {una nxt : ℕ} {q : Queue} {slot : Option ℕ} {p : D}
    (h : Tiled una nxt slot q) (sorted : q.Pairwise (fun a b => a.1 < b.1))
    (ready : Consumes slot (size p)) (data : ∃ hd, p.kind = .TcpData hd ∧ hd.sequence.val = nxt)
    (pos : 0 < size p) :
    Tiled una (nxt + size p) none (TcpStream.record nxt p q) := by
  have beyond (e : ℕ × D) (he : e ∈ q) (le : nxt ≤ e.1) :
      e.1 = nxt ∧ size e.2 = size p := by
    obtain ⟨eq, hold⟩ := h.edge e he le
    exact ⟨eq, ready _ hold⟩
  refine ⟨record_fresh h.adm sorted beyond data pos, fun e he le => ?_⟩
  rcases record_mem he with eq | old
  · omega
  obtain ⟨eq, _⟩ := beyond e old (by omega)
  omega

theorem no_conflict (b : Book) (p : D) (f : Flow) (k : ℕ) (hd : Header)
    (flow : p.flow = f) (kind : p.kind = .TcpData hd) (seq : hd.sequence.val = k)
    (matchSize : ∀ d, (k,d) ∈ b f → size d = size p) :
    raw b p = some (put b f (TcpStream.record k (unmarked p) (b f))) := by
  have ok : ¬ TcpStream.Conflicts size k (unmarked p) (b f) := by
    rintro ⟨d, mem, ne⟩
    exact ne (matchSize d mem)
  simp only [raw, kind, flow, seq, TcpHost.seed, conflict, ok, ↓reduceIte, Option.map_some]

end TcpProof.Host
