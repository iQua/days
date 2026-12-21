import Proof.Tcp.Front

/-! Discharge the ledger's size agreement test for both paths. In
particular, a retry is legal after a partial ACK at a non-MSS offset. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 800000

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
  {read : L → Flow → Option S}

theorem done_one (c : Contract ops view read) (l : L) (p : Packet) {b : Book}
    (step : raw (content view read l) p = some b) :
    ∃ l', tcp_ledger.seed_segment ops l p = ok (.Ok (), l') ∧ content view read l' = b := by
  obtain ⟨r, l', run, result⟩ := seed_segment c l p
  rw [step] at result
  cases r with
  | Ok u => exact ⟨l', run, (Option.some.inj result).symm⟩
  | Err _ => cases result

theorem wire_fields {p : Packet} {x : Source} {id k n : ℕ} {retry : Bool}
    (w : wire p (packetOf x id k n retry)) :
    p.flow = x.flow ∧ size p = n ∧ ∃ hd, p.kind = .TcpData hd ∧ hd.sequence.val = k := by
  obtain ⟨e, _⟩ := w
  unfold carries at e
  split at e
  · rename_i hd h
    simp only [data, packetOf, Option.some.injEq, Data.mk.injEq] at e
    exact ⟨UScalar.eq_of_val_eq e.2.1, e.2.2.1, hd, h, e.2.2.2.1⟩
  · cases e

theorem record_new (c : Contract ops view read) (l : L) (f : Flow) (p : Packet)
    {una nxt : ℕ} {slot : Option ℕ} (tiled : Tiled una nxt slot (content view read l f))
    (ready : Consumes slot (size p)) (flow : p.flow = f) (pos : 0 < size p)
    (data : ∃ hd, p.kind = .TcpData hd ∧ hd.sequence.val = nxt) :
    ∃ l', tcp_ledger.seed_segment ops l p = ok (.Ok (), l') ∧
      raw (content view read l) p = some (content view read l') ∧
      Tiled una (nxt + size p) none (content view read l' f) := by
  obtain ⟨hd, kind, seq⟩ := data
  have agree (d : D) (mem : (nxt,d) ∈ content view read l f) : size d = size p :=
    ready _ (tiled.edge _ mem (le_refl nxt)).2
  have one := no_conflict _ p f nxt hd flow kind seq agree
  obtain ⟨l', run, eq⟩ := done_one c l p one
  refine ⟨l', run, eq.symm ▸ one, ?_⟩
  rw [eq, put, ite_eq_left rfl]
  exact tiled.fresh (p := unmarked p) (ordered c l f) ready ⟨hd, kind, seq⟩ pos

theorem record_old (c : Contract ops view read) (l : L) (x : Source) (p : Packet)
    {s : Sender} {k n : U64} {id : ℕ} {slot : Option ℕ}
    (tiled : Tiled s.highest_ack.val s.next_sequence.val slot (content view read l x.flow))
    (selected : Selected s (content view read l x.flow) (some (k,n)))
    (w : wire p (packetOf x id k.val n.val true)) :
    ∃ l', raw (content view read l) p = some (content view read l') ∧
      Tiled s.highest_ack.val s.next_sequence.val slot (content view read l' x.flow) := by
  obtain ⟨⟨rfl, live⟩, d, mem, rfl⟩ := selected
  obtain ⟨flow, same, hd, kind, seq⟩ := wire_fields w
  have sorted := ordered c l x.flow
  have agree (e : D) (he : (s.highest_ack.val,e) ∈ content view read l x.flow) : size e = size p := by
    have eq := find_key sorted he
    rw [find_key sorted mem, Option.some.injEq, Prod.mk.injEq] at eq
    rw [← eq.2]
    exact same.symm
  have one := no_conflict _ p _ _ hd flow kind seq agree
  obtain ⟨l', _, eq⟩ := done_one c l p one
  refine ⟨l', eq.symm ▸ one, ?_⟩
  rw [eq, put, ite_eq_left rfl]
  exact tiled.retry sorted live mem same ⟨hd,kind,seq⟩

theorem record_fresh_list (c : Contract ops view read) (x : Source) (ns : List ℕ)
    (una nxt cursor : ℕ) (ps : List Packet) (l : L)
    (pos : ∀ n ∈ ns, 0 < n)
    (tiled : Tiled una nxt none (content view read l x.flow))
    (generated : List.Forall₂ wire ps (fresh x.node.val x.nodes.val x.flow.val x.now.val nxt cursor ns)) :
    ∃ l', Bank.pass raw (content view read l) ps = some (content view read l') ∧
      Tiled una (nxt + ns.sum) none (content view read l' x.flow) := by
  induction ns generalizing nxt cursor ps l with
  | nil => cases generated; exact ⟨l, rfl, tiled⟩
  | cons n ns ih =>
    rw [fresh] at generated
    cases generated with
    | @cons p _ ps _ w rest =>
      obtain ⟨flow, sz, data⟩ := wire_fields (x := x) w
      obtain ⟨l1, _, step, more⟩ := record_new c l x.flow p tiled
        (by simp [Consumes]) flow (by rw [sz]; exact pos n (by simp)) data
      rw [sz] at more
      obtain ⟨l', run, effect⟩ := ih _ (cursor+1) ps l1
        (fun k hk => pos k (List.mem_cons_of_mem _ hk)) more rest
      exact ⟨l', by rw [Bank.pass, step, Option.bind_some]; exact run, by
        rw [List.sum_cons, ← Nat.add_assoc]; exact effect⟩

end TcpProof.Host
