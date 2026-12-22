import Proof.Tcp.Import
import Proof.Tcp.Install
import Proof.Tcp.Arrival

/-! Discharging the sender ledger premises from actual admission, then
threading them through the reserved send and advancing ACK. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 900000

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
  {read : L → Flow → Option S}

theorem seeded_valid (c : Contract ops view read) (l : L) (g : Gen) (s : Sender)
    {gs : List Gen} {ps : List Packet} (kind : g.kind = .Tcp s)
    (mem : g ∈ gs) (unique : (gs.map image.FlowGeneratorState.flow).Nodup)
    (v : Valid s) (facts : SourceImage g s ps)
    (seed : seeded ps gs = some (content view read l))
    (cover : validate.tcp.cover ops l g.flow s = ok (.Ok ())) :
    Tiled s.highest_ack.val s.next_sequence.val (reservedSize s g.next_emission)
      (content view read l g.flow) := by
  obtain ⟨b, raw, norm⟩ := Option.bind_eq_some_iff.mp seed
  have own := own_queue kind mem unique norm
  obtain ⟨cells, cross⟩ := from_table facts raw
  have fit : s.highest_ack.val < 2 ^ 64 := by have := s.highest_ack.hBounds; simpa using this
  obtain ⟨good, low⟩ := normalized_cells cells v.ack fit cross own
  obtain ⟨r, run, iff⟩ := Admit.cover c l g.flow s v.ack low
  rw [cover, ok.injEq] at run
  exact ⟨⟨iff.mp run.symm,good.keys,good.pos⟩,good.edge⟩

/-- Checked admission implies the queue condition used by every caller.
This version consumes the shipped import and its successful result. -/
theorem import_valid (c : Contract ops view read) (l : L) (g : Gen) (s : Sender)
    {hosts : Slice image.HostState} {ps : Slice Packet} (kind : g.kind = .Tcp s)
    (mem : g ∈ owned hosts.val)
    (unique : ((owned hosts.val).map image.FlowGeneratorState.flow).Nodup)
    (v : Valid s) (facts : SourceImage g s ps.val)
    (seed : tcp_ledger.seed ops ps hosts = ok (.Ok l))
    (cover : validate.tcp.cover ops l g.flow s = ok (.Ok ())) :
    Tiled s.highest_ack.val s.next_sequence.val (reservedSize s g.next_emission)
      (content view read l g.flow) := by
  obtain ⟨r, run, eq⟩ := seed_image c ps hosts
  rw [seed, ok.injEq] at run
  subst r
  exact seeded_valid c l g s kind mem unique v facts eq cover

theorem scheduled_size {g : Gen} {s : Sender} {ps : List Packet} (facts : SourceImage g s ps)
    (p : Packet) (h : Header) (now : U64) (mem : p ∈ ps) (request : reservation g s p h now) :
    reservedSize s g.next_emission = some (size p) ∧ size p = min s.mss_bytes.val (left s) := by
  obtain ⟨scheduled, id, _⟩ := request
  obtain ⟨q, hq, _, qid, len⟩ := facts.reserved scheduled
  have same := facts.unique p mem q hq (UScalar.eq_of_val_eq (by rw [qid]; exact id))
  rw [same, len, reservedSize, ite_eq_left scheduled]
  exact ⟨rfl,rfl⟩

theorem initial_record (c : Contract ops view read) (l : L) (node : Node) (g : Gen)
    (s : Sender) (p : Packet) (hd : Header) (now sourced : U64) (kind : g.kind = .Tcp s)
    (v : Valid s) (bytes : g.bytes_emitted = s.next_sequence)
    (count : g.packets_emitted.val < word) (source : sourced.val < word)
    (slot : reservedSize s g.next_emission = some (size p))
    (tiled : Tiled s.highest_ack.val s.next_sequence.val (reservedSize s g.next_emission)
      (content view read l g.flow))
    (flow : p.flow = g.flow) (positive : 0 < size p) (data : p.kind = .TcpData hd)
    (allowed : Admit.Allowed s g.next_emission p) (start : reservation g s p hd now) :
    ∃ a b n f l', scalar.tcp.initial node now p hd g sourced =
      ok (.Ok (), stored (blocked g a n) (advance s n f p.id), b) ∧
      tcp_ledger.seed_segment ops l p = ok (.Ok (), l') ∧
      raw (content view read l) p = some (content view read l') ∧
      Valid (advance s n f p.id) ∧ Tiled s.highest_ack.val n.val none (content view read l' g.flow) ∧
      a.val = g.packets_emitted.val + 1 ∧ b.val = sourced.val + 1 ∧
      n.val = s.next_sequence.val + size p ∧ f.val = s.bytes_in_flight.val + size p := by
  have seq := start.2.2.2.1
  have whole : size p = min s.mss_bytes.val (left s) := by
    rw [reservedSize, ite_eq_left start.1] at slot
    exact (Option.some.inj slot).symm
  obtain ⟨a,b,n,f,run,av,bv,nv,fv,valid⟩ :=
    initial_send node now p hd g s sourced kind v start bytes whole count source
  obtain ⟨l', call, eq, state⟩ := record_new c l g.flow p tiled (by simp [Consumes,slot]) flow
    positive ⟨hd,data,seq⟩
  exact ⟨a,b,n,f,l',run,call,eq,valid,by rw [nv]; exact state,av,bv,nv,fv⟩

theorem ack_record {s t : Sender} {f : Flow} {slot : Option ℕ} {b b' : Book}
    (k : Option U64) (ack : Retires s t k) (next : t.next_sequence = s.next_sequence)
    (v : Valid t) (sorted : (b f).Pairwise (fun a b => a.1 < b.1))
    (q : Tiled s.highest_ack.val s.next_sequence.val slot (b f))
    (eq : b' = trimmed b f k) : Tiled t.highest_ack.val t.next_sequence.val slot (b' f) := by
  subst b'
  cases k with
  | none => rw [next, show t.highest_ack = s.highest_ack from ack]; exact q
  | some k =>
    obtain ⟨high,lo⟩ := ack
    have hi := v.ack
    rw [next,high] at hi ⊢
    simp only [trimmed, put, ↓reduceIte]
    exact q.ack sorted lo.le hi (by have := k.hBounds; simpa using this)

end TcpProof.Host
