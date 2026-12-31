import Proof.Source.Constant

/-! Host injection order: where `scalar::source::position` places a sourced
packet in its host queue, given in logical order as two slices. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

/-- RoCE, Swift, HPCC and Falcon ACKs and NACKs (including selective and resource NACKs, and the ACK of NSCC) rank first. -/
def control : PacketKind → Bool
  | .RoceAck _ | .RoceNack _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .RoceNsccAck _
  | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _
  | .HpccAck _ | .HpccNack _
  | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ => true
  | _ => false

theorem is_roce_control_eq (k : PacketKind) : PacketKind.is_roce_control k = ok (control k) := by
  cases k <;> rfl

/-- The order key of a resident packet. A restored packet has no source time. -/
def keyOf (r : ResidentPacket) : SourceSpec.Key :=
  ⟨control r.descriptor.kind, r.source_time_ns.isSome, (r.source_time_ns.map (·.val)).getD 0,
    r.descriptor.flow.val, r.descriptor.id.val⟩

/-- The key of a packet sourced at `time`. -/
def sourced (packet : PacketDescriptor) (time : U64) : SourceSpec.Key :=
  ⟨control packet.kind, true, time.val, packet.flow.val, packet.id.val⟩

/-- A queued payload goes before the sourced packet when it is resident with a key at most the
sourced key. -/
def before (look : PayloadId → Option ResidentPacket) (k : SourceSpec.Key) (id : PayloadId) :
    Bool :=
  match look id with
  | some r => decide ((keyOf r).le k)
  | none => false

theorem lex5 (a b c d i e f g h j : ℕ) :
    @LE.le (List ℕ) List.instLE [a, b, c, d, i] [e, f, g, h, j] ↔
      a < e ∨ a = e ∧ (b < f ∨ b = f ∧ (c < g ∨ c = g ∧ (d < h ∨ d = h ∧ i ≤ j))) := by
  simp only [List.cons_le_cons_iff, List.le_refl, and_true]
  constructor <;> intro x <;> omega

/-- The comparison of `(has source time, source time, flow, id)` against a key with a source
time. -/
def notAfter (r : ResidentPacket) (time flow id : ℕ) : Prop :=
  match r.source_time_ns with
  | none => True
  | some t => t.val < time ∨ t.val = time ∧
      (r.descriptor.flow.val < flow ∨ r.descriptor.flow.val = flow ∧ r.descriptor.id.val ≤ id)

instance (r : ResidentPacket) (time flow id : ℕ) : Decidable (notAfter r time flow id) := by
  unfold notAfter; split <;> infer_instance

theorem u64_eq (a b : U64) : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem not_after_eq (r : ResidentPacket) (time : U64) (flow : FlowId) (id : PayloadId) :
    source.not_after r time flow id = ok (decide (notAfter r time.val flow.val id.val)) := by
  obtain ⟨d, src, tx, term⟩ := r
  cases src with
  | none => simp [source.not_after, notAfter]
  | some t =>
    simp only [source.not_after, notAfter]
    have e1 : (t < time) = (t.val < time.val) := rfl
    have e3 : (d.flow < flow) = (d.flow.val < flow.val) := rfl
    have e5 : (d.id ≤ id) = (d.id.val ≤ id.val) := rfl
    by_cases h1 : t.val < time.val
    · simp [e1, h1]
    · by_cases h2 : t.val = time.val
      · have h2' : t = time := (u64_eq _ _).mpr h2
        by_cases h3 : d.flow.val < flow.val
        · simp [e1, h1, h2', h3, e3]
        · by_cases h4 : d.flow.val = flow.val
          · have h4' : d.flow = flow := (u64_eq _ _).mpr h4
            simp [e1, h1, h2', h3, e3, h4', e5]
          · have h4' : d.flow ≠ flow := fun e => h4 ((u64_eq _ _).mp e)
            simp [e1, h1, h2', h3, e3, h4', h4]
      · have h2' : t ≠ time := fun e => h2 ((u64_eq _ _).mp e)
        simp [e1, h1, h2', h2]

/-- A queued packet compared with a sourced one: a sourced control packet goes behind queued
control packets whose key is not greater; a sourced data packet behind every queued control
packet and every packet whose key is not greater. -/
theorem keyOf_le (r : ResidentPacket) (packet : PacketDescriptor) (time : U64) :
    (keyOf r).le (sourced packet time) ↔
      if control packet.kind then
        control r.descriptor.kind ∧ notAfter r time.val packet.flow.val packet.id.val
      else control r.descriptor.kind ∨ notAfter r time.val packet.flow.val packet.id.val := by
  obtain ⟨d, src, tx, term⟩ := r
  simp only [SourceSpec.Key.le, SourceSpec.Key.tuple, keyOf, sourced, lex5, notAfter]
  by_cases h1 : control d.kind = true <;> by_cases h2 : control packet.kind = true <;>
    cases src <;> simp [h1, h2] <;> omega

/-- The store read of every payload in the queue. -/
def Reads (packets : packet_store.PacketStore ResidentPacket)
    (look : PayloadId → Option ResidentPacket) : Prop :=
  ∀ q, packet_store.PacketStore.get ResidentPacket.Insts.Days_executorPacket_storeResident
    ResidentPacket.Insts.CoreMarkerCopy packets q = ok (look q)

theorem control_before_eq {packets : packet_store.PacketStore ResidentPacket}
    {look : PayloadId → Option ResidentPacket} (hget : Reads packets look)
    (packet : PacketDescriptor) (time : U64) (hc : control packet.kind = true) (q : PayloadId) :
    source.control_before packets q time packet.flow packet.id =
      ok (before look (sourced packet time) q) := by
  unfold source.control_before before
  rw [hget]; simp only [bind_ok]
  cases h : look q with
  | none => rfl
  | some r =>
    simp only [is_roce_control_eq, bind_ok]
    have hk := keyOf_le r packet time
    simp only [hc, ↓reduceIte] at hk
    by_cases hr : control r.descriptor.kind = true
    · simp [hr, not_after_eq, hk]
    · simp [hr, hk]

theorem data_before_eq {packets : packet_store.PacketStore ResidentPacket}
    {look : PayloadId → Option ResidentPacket} (hget : Reads packets look)
    (packet : PacketDescriptor) (time : U64) (hc : control packet.kind = false) (q : PayloadId) :
    source.data_before packets q time packet.flow packet.id =
      ok (before look (sourced packet time) q) := by
  unfold source.data_before before
  rw [hget]; simp only [bind_ok]
  cases h : look q with
  | none => rfl
  | some r =>
    simp only [is_roce_control_eq, bind_ok]
    have hk := keyOf_le r packet time
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hk
    by_cases hr : control r.descriptor.kind = true
    · simp [hr, hk]
    · simp [hr, not_after_eq, hk]

theorem at_eq (front back : Slice PayloadId) (i : Usize)
    (hi : i.val < front.length + back.length) :
    source.at front back i = ok ((front.val ++ back.val)[i.val]'(by simp; omega)) := by
  unfold source.at
  by_cases h : i < Slice.len front
  · have h' : i.val < front.length := by
      have : i.val < (Slice.len front).val := h
      rwa [Slice.len_val] at this
    simp only [h, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := Protocols.success (Slice.index_usize_spec front i h')
    rw [hx, hxv, List.getElem_append_left h']
  · have h' : front.length ≤ i.val := by
      have : ¬ i.val < (Slice.len front).val := h
      rw [Slice.len_val] at this; omega
    simp only [h, ↓reduceIte]
    obtain ⟨j, hj, hjv, -⟩ := Protocols.success
      (Usize.sub_spec (x := i) (y := Slice.len front) (by rw [Slice.len_val]; exact h'))
    rw [Slice.len_val] at hjv
    simp only [hj, bind_ok]
    obtain ⟨x, hx, hxv⟩ := Protocols.success
      (Slice.index_usize_spec back j (by rw [hjv]; simp only [Slice.length] at hi h' ⊢; omega))
    rw [hx, hxv]
    simp only [List.getElem_append_right h', hjv]

/-- The control scan from position `p`: past the run of queued packets that go before. -/
theorem loop0_eq {packets : packet_store.PacketStore ResidentPacket}
    {look : PayloadId → Option ResidentPacket} (hget : Reads packets look)
    (packet : PacketDescriptor) (time : U64) (hc : control packet.kind = true)
    (front back : Slice PayloadId) (len : Usize) (hlen : len.val = front.length + back.length) :
    ∀ n (p : Usize), len.val - p.val = n → p.val ≤ len.val →
      ∃ r : Usize, source.position_loop0 packets time front back len packet.flow packet.id p =
          ok r ∧
        r.val = p.val + (((front.val ++ back.val).drop p.val).takeWhile
          (before look (sourced packet time))).length := by
  intro n
  induction n with
  | zero =>
    intro p hn hp
    have hpl : p.val = len.val := by omega
    refine ⟨p, ?_, ?_⟩
    · rw [source.position_loop0]
      have : ¬ p < len := by
        have : ¬ p.val < len.val := by omega
        exact this
      simp [this]
    · have : (front.val ++ back.val).length ≤ p.val := by simp; simp only [Slice.length] at hlen; omega
      simp [List.drop_eq_nil_of_le this]
  | succ n ih =>
    intro p hn hp
    have hlt : p.val < len.val := by omega
    have hlt' : p < len := hlt
    have hi : p.val < front.length + back.length := by omega
    rw [source.position_loop0]
    simp only [hlt', ↓reduceIte, at_eq front back p hi, bind_ok,
      control_before_eq hget packet time hc]
    have hdrop : (front.val ++ back.val).drop p.val =
        (front.val ++ back.val)[p.val]'(by simp; simp only [Slice.length] at hi; omega) ::
          (front.val ++ back.val).drop (p.val + 1) := by
      rw [List.drop_eq_getElem_cons]
    by_cases hb : before look (sourced packet time)
        ((front.val ++ back.val)[p.val]'(by simp; simp only [Slice.length] at hi; omega)) = true
    · simp only [hb, ↓reduceIte]
      obtain ⟨p1, hp1, hp1v⟩ := Protocols.success
        (Usize.add_spec (x := p) (y := 1#usize) (by
          have := len.hBounds; scalar_tac))
      rw [show (1#usize).val = 1 from rfl] at hp1v
      simp only [hp1, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih p1 (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hdrop, List.takeWhile_cons_of_pos hb, hp1v]
      simp; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨p, rfl, ?_⟩
      rw [hdrop, List.takeWhile_cons_of_neg hb]
      simp

theorem take_succ_reverse (l : List PayloadId) (n : ℕ) (h : n < l.length) :
    (l.take (n + 1)).reverse = l[n] :: (l.take n).reverse := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; simp

/-- The data scan from position `p` toward the head: back past the packets that do not go
before, stopping behind the last one that does. -/
theorem loop1_eq {packets : packet_store.PacketStore ResidentPacket}
    {look : PayloadId → Option ResidentPacket} (hget : Reads packets look)
    (packet : PacketDescriptor) (time : U64) (hc : control packet.kind = false)
    (front back : Slice PayloadId) :
    ∀ n (p : Usize), p.val = n → p.val ≤ front.length + back.length →
      ∃ r : Usize, source.position_loop1 packets time front back packet.flow packet.id p =
          ok r ∧
        r.val = p.val - (((front.val ++ back.val).take p.val).reverse.takeWhile
          (fun x => !before look (sourced packet time) x)).length := by
  intro n
  induction n with
  | zero =>
    intro p hn hp
    refine ⟨p, ?_, by simp [hn]⟩
    rw [source.position_loop1]
    have : ¬ p > 0#usize := by
      have : ¬ (0#usize).val < p.val := by simp; omega
      exact this
    simp [this]
  | succ n ih =>
    intro p hn hp
    have hgt : p > 0#usize := by
      have : (0#usize).val < p.val := by simp; omega
      exact this
    rw [source.position_loop1]
    obtain ⟨i, hi, hiv, -⟩ := Protocols.success
      (Usize.sub_spec (x := p) (y := 1#usize) (by simp; omega))
    rw [show (1#usize).val = 1 from rfl] at hiv
    have hil : i.val < front.length + back.length := by omega
    simp only [hgt, ↓reduceIte, hi, bind_ok, at_eq front back i hil,
      data_before_eq hget packet time hc]
    have hlen : i.val < (front.val ++ back.val).length := by
      simp; simp only [Slice.length] at hil; omega
    have hrev := take_succ_reverse (front.val ++ back.val) i.val hlen
    have hp1 : p.val = i.val + 1 := by omega
    by_cases hb : before look (sourced packet time) ((front.val ++ back.val)[i.val]'hlen) = true
    · simp only [hb, ↓reduceIte]
      refine ⟨p, rfl, ?_⟩
      rw [hp1, hrev, List.takeWhile_cons_of_neg (by simp [hb])]
      simp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih i (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hp1, hrev, List.takeWhile_cons_of_pos (by simp [hb])]
      simp only [List.length_cons]
      have : ((List.take (↑i) (↑front ++ ↑back)).reverse.takeWhile
          (fun x => !before look (sourced packet time) x)).length ≤ i.val := by
        have := (List.takeWhile_prefix (fun x => !before look (sourced packet time) x)
          (l := (List.take (↑i) (↑front ++ ↑back)).reverse)).length_le
        simp at this; omega
      omega

/-- Where a sourced packet joins a queue: a control packet after the leading run of queued packets
that go before it, a data packet after the last queued packet that goes before it. -/
def place (look : PayloadId → Option ResidentPacket) (packet : PacketDescriptor) (time : U64)
    (q : List PayloadId) : ℕ :=
  if control packet.kind then (q.takeWhile (before look (sourced packet time))).length
  else q.length - (q.reverse.takeWhile (fun x => !before look (sourced packet time) x)).length

/-- The shipped position is `place` on the queue in logical order. -/
theorem position_eq {packets : packet_store.PacketStore ResidentPacket}
    {look : PayloadId → Option ResidentPacket} (hget : Reads packets look)
    (front back : Slice PayloadId) (packet : PacketDescriptor) (time : U64)
    (room : front.length + back.length ≤ Usize.max) :
    ∃ r : Usize, source.position (front, back) packets packet time = ok r ∧
      r.val = place look packet time (front.val ++ back.val) := by
  unfold source.position
  dsimp only
  obtain ⟨len, hl, hlv⟩ := Protocols.success
    (Usize.add_spec (x := Slice.len front) (y := Slice.len back) (by
      simp only [Slice.len_val]; exact room))
  rw [Slice.len_val, Slice.len_val] at hlv
  simp only [uncurry, hl, bind_ok, is_roce_control_eq]
  by_cases hc : control packet.kind = true
  · simp only [hc, ↓reduceIte]
    obtain ⟨r, hr, hrv⟩ := loop0_eq hget packet time hc front back len hlv len.val 0#usize
      (by simp) (by simp)
    exact ⟨r, hr, by simp [hrv, place, hc]⟩
  · have hc' : control packet.kind = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : len = 0#usize
    · have : (front.val ++ back.val).length = 0 := by
        have : len.val = 0 := by rw [h0]; rfl
        rw [List.length_append]; simp only [Slice.length] at hlv; omega
      simp only [h0, ↓reduceIte]
      refine ⟨0#usize, rfl, ?_⟩
      simp [place, hc', List.length_eq_zero_iff.mp this]
    · have hpos : 0 < len.val := by
        rcases Nat.eq_zero_or_pos len.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h0
        · exact h
      simp only [h0, ↓reduceIte]
      obtain ⟨i, hi, hiv, -⟩ := Protocols.success
        (Usize.sub_spec (x := len) (y := 1#usize) (by simp; omega))
      rw [show (1#usize).val = 1 from rfl] at hiv
      have hil : i.val < front.length + back.length := by omega
      simp only [hi, bind_ok, at_eq front back i hil, data_before_eq hget packet time hc']
      have hlen : i.val < (front.val ++ back.val).length := by
        simp; simp only [Slice.length] at hil; omega
      have hfull : (front.val ++ back.val).take len.val = front.val ++ back.val := by
        apply List.take_of_length_le; simp; simp only [Slice.length] at hlv; omega
      have hrev := take_succ_reverse (front.val ++ back.val) i.val hlen
      rw [show i.val + 1 = len.val by omega, hfull] at hrev
      have hll : (front.val ++ back.val).length = len.val := by
        simp; simp only [Slice.length] at hlv; omega
      by_cases hb : before look (sourced packet time) ((front.val ++ back.val)[i.val]'hlen) = true
      · simp only [hb, ↓reduceIte]
        refine ⟨len, rfl, ?_⟩
        simp only [place, hc', Bool.false_eq_true, ↓reduceIte, hrev, hll]
        rw [List.takeWhile_cons_of_neg (by simp [hb])]
        simp
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r, hr, hrv⟩ := loop1_eq hget packet time hc' front back len.val len rfl (by omega)
        refine ⟨r, hr, ?_⟩
        rw [hrv, hfull]
        simp only [place, hc', Bool.false_eq_true, ↓reduceIte, hll]

end SourceProof
