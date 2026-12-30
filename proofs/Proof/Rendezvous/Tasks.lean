import Proof.Rendezvous.Gates

/-! The waits of the three tasks of a chunk. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open scenario.compile.rendezvous (Wait)

theorem slots_range {c : RConfig} (hv : (configOf c).valid = true) :
    1 ≤ c.slots.val ∧ c.slots.val ≤ 32 := by
  simp only [Config.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [configOf] at hv
  have : maxSlots = 32 := rfl
  omega

theorem chunk_positive {c : RConfig} (hv : (configOf c).valid = true) :
    0 < c.chunk_bytes.val := by
  simp only [Config.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [configOf] at hv
  omega

theorem freed_refines (c : RConfig) (i : U32) (hs : 1 ≤ c.slots.val) :
    ∃ r, scenario.compile.rendezvous.freed c i = ok r ∧ r.val = i.val + 1 - c.slots.val := by
  by_cases h : i < c.slots
  · exact ⟨0#u32, by simp only [scenario.compile.rendezvous.freed, h, ↓reduceIte], by
      have : i.val < c.slots.val := by scalar_tac
      simp; omega⟩
  · obtain ⟨a, ha, av⟩ := success (U32.sub_spec (x := i) (y := c.slots) (by scalar_tac))
    have av' : a.val = i.val - c.slots.val := av.1
    obtain ⟨b, hb, bv⟩ := success (U32.add_spec (x := a) (y := 1#u32) (by scalar_tac))
    simp at bv
    exact ⟨b, by simp only [scenario.compile.rendezvous.freed, h, ↓reduceIte, ha, bind_ok, hb], by
      have : ¬ i.val < c.slots.val := by scalar_tac
      omega⟩

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- A wait names at least one stage. -/
def Proper : Wait → Prop
  | .Message _ => True
  | .Chunks _ _ f e => f.val < e.val

theorem Whole.proper {c : Config} (hs : 1 ≤ c.slots) {w : Wait} (h : Whole c w) : Proper w := by
  cases w with
  | Message => trivial
  | Chunks t k f e =>
    have : 1 ≤ width c t := by cases t <;> simp [width, hs]
    simp only [Whole] at h
    simp only [Proper]
    omega

/-- The waits of a stage of the lowered collective are those of the specification. -/
structure Meets (c : Config) (w : RWaits) (o : Out) : Prop where
  entry : w.entry = o.entry
  own : Merged c w.local.val o.own
  incoming : Stands c w.inbound.val o.incoming
  proper : ∀ x ∈ w.inbound.val, Proper x

theorem Holds.meets {c : Config} (hs : 1 ≤ c.slots) {w : RWaits} {e : Bool} {a b : List Atom} {n : Nat} {o : Out}
    (h : Holds c w e a b n) (he : e = o.entry) (ha : ∀ x, x ∈ a ↔ x ∈ o.own)
    (hb : ∀ x, x ∈ b ↔ x ∈ o.incoming) : Meets c w o :=
  ⟨h.entry.trans he, h.own.congr ha, (h.incoming.congr hb).stands,
    fun x hx => (h.incoming.whole x hx).proper hs⟩

theorem none_holds (c : Config) :
    ∃ w, scenario.compile.rendezvous.Waits.none = ok w ∧ Holds c w false [] [] 0 ∧
      w.local.val = [] ∧ w.inbound.val = [] :=
  ⟨_, rfl, ⟨rfl, Merged.nil c, Merged.nil c, by simp⟩, by simp, by simp⟩

theorem cts_waits_refines (c : RConfig) (D : Exchange) (k i : U32) (hs : 1 ≤ c.slots.val) :
    ∃ w, scenario.compile.rendezvous.cts_waits c k i = ok w ∧
      Meets (configOf c) w (D.task (configOf c) k.val (.cts i.val)) := by
  obtain ⟨w0, h0, hold, -, -⟩ := none_holds (configOf c)
  obtain ⟨f, hf, fv⟩ := freed_refines c i hs
  obtain ⟨w, hw, fit, ow, inc⟩ := consumed_refines c k f
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨r, hr, rh⟩ := deliver_refines (configOf c) { w0 with entry := decide (i < c.slots) } w
    (decide (i.val < c.slots.val)) [] [] 0
    ⟨decide_eq_decide.2 (UScalar.lt_equiv _ _), hold.own, hold.incoming, hold.few⟩ fit (by omega)
  refine ⟨r, by simp only [scenario.compile.rendezvous.cts_waits, h0, hf, hw, bind_ok, hr],
    rh.meets hs ?_ ?_ ?_⟩
  · by_cases z : c.consume_ns.val = 0 <;>
      simp [Exchange.task, Exchange.followed, needs, configOf, consumedNeeds, z]
    exact decide_eq_decide.2 Iff.rfl
  · intro a
    rw [ow, fv]
    by_cases z : c.consume_ns.val = 0 <;>
      simp [Exchange.task, Exchange.followed, needs, configOf, consumedNeeds, Needs.own, z]
  · intro a
    rw [inc, fv]
    by_cases z : c.consume_ns.val = 0 <;>
      simp [Exchange.task, Exchange.followed, needs, configOf, consumedNeeds, Needs.incoming, z]

/-- A single wait for chunk `i`. -/
theorem copy_waits_refines (c : RConfig) (D : Exchange) (k i : U32) (hi : i.val < U32.max) :
    ∃ w, scenario.compile.rendezvous.copy_waits k i = ok w ∧
      Meets (configOf c) w (D.task (configOf c) k.val (.copy i.val)) := by
  obtain ⟨w0, h0, hold, -, none⟩ := none_holds (configOf c)
  obtain ⟨a, ha, aa, -, fit⟩ := through_refines (configOf c) .Copy k 1#u32 i
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  have few := hold.few
  obtain ⟨v, hv, vm, -⟩ := add_refines (configOf c) w0.local a [] hold.own (fit rfl) (by omega)
  obtain ⟨j, hj, jv⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
  simp at jv
  obtain ⟨b, hb, ab, ⟨f, bf, fj⟩, -⟩ := through_refines (configOf c) .Data k 1#u32 j
  have one : atomsOf b = [Atom.chunk k.val (.data i.val)] := by
    rw [ab, jv]
    simp [through, taskOf]
  have nz : j ≠ 0#u32 := by intro z; rw [z] at jv; simp at jv
  obtain ⟨u, hu, uv⟩ := add_loop_refines w0.inbound b 0#usize (by simp) (by omega)
  simp only [none, List.take_nil, List.drop_nil, List.nil_append, merge] at uv
  have hadd : scenario.compile.rendezvous.add w0.inbound b = ok u := by
    rw [← hu, bf]
    simp only [scenario.compile.rendezvous.add, scenario.compile.rendezvous.empty, bind_ok, nz,
      decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨{ w0 with «local» := v, inbound := u }, by
    simp only [scenario.compile.rendezvous.copy_waits, h0, ha, hv, hj, hb, bind_ok, hadd],
    ?_, ?_, ?_, by simp only [uv, List.mem_singleton]; rintro x rfl; rw [bf]; exact fj (by omega) (by simp)⟩
  · simp [Exchange.task, Exchange.followed, needs, hold.entry]
  · refine vm.congr ?_
    intro x
    rw [aa]
    simp [Exchange.task, Exchange.followed, needs, Needs.own, taskOf]
  · have goal : (D.task (configOf c) k.val (.copy i.val)).incoming =
        [Atom.chunk k.val (.data i.val)] := by
      simp [Exchange.task, Exchange.followed, needs, Needs.incoming]
    rw [goal]
    simp only [uv]
    exact ⟨by simp [one], by simp [one], by
      intro x hx
      exact ⟨b, by simp, .inl (one ▸ hx)⟩⟩

/-! ## A data chunk -/

/-- The message of chunk `j` of connection `k`. -/
def holder (c : Config) (D : Exchange) (k j : Nat) : Nat :=
  D.global k (messageOf c (D.sizes k) j)

theorem chunk_get {c : Config} {D : Exchange} {k : Nat} {chunks : List RChunk}
    (hc : chunks.map pairOf = cuts c (D.pieces (D.line k))) (j : Nat) (h : j < chunks.length) :
    chunks[j].message.val = holder c D k j ∧ chunks[j].bytes.val = sizeOf c (D.sizes k) j ∧
      j < total c (D.sizes k) := by
  have len := congrArg List.length hc
  rw [List.length_map, cuts_length, ← sizes_pieces] at len
  have get := cuts_get c (D.pieces (D.line k)) j (by rw [← sizes_pieces]; omega)
  rw [← hc, List.getElem?_map, List.getElem?_eq_getElem h, ← sizes_pieces, ← global_pieces] at get
  simp only [Option.map_some, Option.some.injEq, pairOf, Prod.mk.injEq] at get
  exact ⟨get.1, get.2, by omega⟩

theorem global_known {D : Exchange} {k m : Nat} (hm : m < (D.sizes k).length) :
    D.global k m < D.stages.length := by
  rw [sizes_pieces, List.length_map] at hm
  rw [global_pieces, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hm)]
  simp only [Option.getD_some, List.getElem_map]
  have mem := List.getElem_mem hm
  generalize (D.pieces (D.line k))[m] = x at mem
  simp only [Exchange.pieces, Exchange.members, List.mem_map, List.mem_filter] at mem
  obtain ⟨s, ⟨hs, -⟩, e⟩ := mem
  rw [← e]
  have := List.mem_zipIdx hs
  omega

theorem messageOf_known {c : Config} {l : List Nat} {j : Nat} (h : j < total c l) :
    messageOf c l j < l.length := by
  have ne : l.length ≠ 0 := by
    intro z
    rw [List.length_eq_zero_iff.1 z] at h
    simp [total, first] at h
  simp only [messageOf]
  cases e : (List.range l.length).find? fun m => decide (j < first c l (m + 1)) with
  | none => simp; omega
  | some m => simpa using List.mem_range.1 (List.mem_of_find?_eq_some e)

theorem holder_known {c : Config} {D : Exchange} {k j : Nat} (h : j < total c (D.sizes k)) :
    holder c D k j < D.stages.length := global_known (messageOf_known h)

theorem gates_loop_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (k : Nat) (chunks : Slice RChunk)
    (hc : chunks.val.map pairOf = cuts (configOf c) (D.pieces (D.line k)))
    (first last : U32) (hlast : last.val < chunks.val.length) (small : last.val < U32.max)
    (e : Bool) (o inc : List Atom) (n B : Nat)
    (hB : ∀ i < D.stages.length, burden D i ≤ B)
    (room : n + (last.val + 1 - first.val) * B ≤ Usize.max) (ws : RWaits) (i : U32)
    (low : first.val ≤ i.val) (high : i.val ≤ last.val + 1)
    (h : Holds (configOf c) ws
      (e || (List.range' first.val (i.val - first.val)).any
        fun j => D.entry (holder (configOf c) D k j))
      (o ++ (List.range' first.val (i.val - first.val)).flatMap
        fun j => D.gateOwn (configOf c) (holder (configOf c) D k j))
      (inc ++ (List.range' first.val (i.val - first.val)).flatMap
        fun j => D.gateIncoming (configOf c) (holder (configOf c) D k j))
      (n + (i.val - first.val) * B)) :
    ∃ r, scenario.compile.rendezvous.gates_loop c p ms chunks ws first last i = ok r ∧
      Holds (configOf c) r
        (e || (List.range' first.val (last.val + 1 - first.val)).any
          fun j => D.entry (holder (configOf c) D k j))
        (o ++ (List.range' first.val (last.val + 1 - first.val)).flatMap
          fun j => D.gateOwn (configOf c) (holder (configOf c) D k j))
        (inc ++ (List.range' first.val (last.val + 1 - first.val)).flatMap
          fun j => D.gateIncoming (configOf c) (holder (configOf c) D k j))
        (n + (last.val + 1 - first.val) * B) := by
  rw [scenario.compile.rendezvous.gates_loop.eq_def]
  by_cases le : i.val ≤ last.val
  · have le' : i ≤ last := by scalar_tac
    have cv := cast_number i
    have lt : i.val < chunks.val.length := by omega
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec chunks (UScalar.cast .Usize i)
      (by rw [cv]; exact lt))
    have xv' : x = chunks.val[i.val] := by rw [xv]; simp only [cv]
    obtain ⟨who, -, ti⟩ := chunk_get hc i.val lt
    rw [← xv'] at who
    have known := holder_known ti
    obtain ⟨i1, hi1, iv⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
    simp at iv
    have dec : last.val + 1 - i1.val < last.val + 1 - i.val := by omega
    have span : List.range' first.val (i1.val - first.val) =
        List.range' first.val (i.val - first.val) ++ [i.val] := by
      rw [show i1.val - first.val = (i.val - first.val) + 1 by omega, List.range'_concat]
      congr 2
      omega
    have more : (i1.val - first.val) * B = (i.val - first.val) * B + B := by
      rw [show i1.val - first.val = (i.val - first.val) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have within : (i1.val - first.val) * B ≤ (last.val + 1 - first.val) * B :=
      Nat.mul_le_mul_right _ (by omega)
    have weight := hB _ known
    -- the step: the message of chunk `i` is added
    have added : ∃ w1, scenario.compile.rendezvous.gate c p
          (ms.val[holder (configOf c) D k i.val]'(by rw [hm.length]; exact known)) ws = ok w1 ∧
        Holds (configOf c) w1
          (e || (List.range' first.val (i1.val - first.val)).any
            fun j => D.entry (holder (configOf c) D k j))
          (o ++ (List.range' first.val (i1.val - first.val)).flatMap
            fun j => D.gateOwn (configOf c) (holder (configOf c) D k j))
          (inc ++ (List.range' first.val (i1.val - first.val)).flatMap
            fun j => D.gateIncoming (configOf c) (holder (configOf c) D k j))
          (n + (i1.val - first.val) * B) := by
      obtain ⟨w1, h1, r1⟩ := gate_refines c D p hp hd ms.val hm _ (holder (configOf c) D k i.val)
        (by rw [hm.length]; exact known) rfl ws _ _ _ _ h (by omega)
      refine ⟨w1, h1, r1.congr ?_ ?_ ?_ (by omega)⟩
      · rw [span]; simp [Bool.or_assoc]
      · intro a; rw [span]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
      · intro a; rw [span]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
    obtain ⟨w1, h1, r1⟩ := added
    have mv := cast_number x.message
    have getm : Slice.index_usize ms (UScalar.cast .Usize x.message) =
        ok (ms.val[holder (configOf c) D k i.val]'(by rw [hm.length]; exact known)) := by
      obtain ⟨m, hmm, mmv⟩ := success (Slice.index_usize_spec ms (UScalar.cast .Usize x.message)
        (by rw [mv, who, Slice.length, hm.length]; exact known))
      rw [hmm, mmv]
      simp only [mv, who]
    by_cases isFirst : i = first
    · obtain ⟨r, hr, rh⟩ := gates_loop_refines c D p hp hd ms hm k chunks hc first last hlast small
        e o inc n B hB room w1 i1 (by omega) (by omega) r1
      refine ⟨r, ?_, rh⟩
      rw [← isFirst] at hr ⊢
      simp only [le', ↓reduceIte, lift, bind_ok, hx, getm, h1, hi1, hr]
    · have ne : first.val < i.val := by
        have : i.val ≠ first.val := fun z => isFirst (UScalar.eq_of_val_eq z)
        omega
      obtain ⟨j, hj, jv⟩ := success (U32.sub_spec (x := i) (y := 1#u32) (by scalar_tac))
      have jv' : j.val = i.val - 1 := by simpa using jv.1
      have jc := cast_number j
      obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec chunks (UScalar.cast .Usize j)
        (by rw [jc, Slice.length]; omega))
      have yv' : y = chunks.val[j.val] := by rw [yv]; simp only [jc]
      obtain ⟨whoj, -, -⟩ := chunk_get hc j.val (by omega)
      rw [← yv'] at whoj
      by_cases new : (x.message != y.message) = true
      · obtain ⟨r, hr, rh⟩ := gates_loop_refines c D p hp hd ms hm k chunks hc first last hlast
          small e o inc n B hB room w1 i1 (by omega) (by omega) r1
        refine ⟨r, ?_, rh⟩
        simp only [le', ↓reduceIte, lift, bind_ok, hx, isFirst, hj, hy, new, getm, h1, hi1, hr]
      · have same : holder (configOf c) D k i.val = holder (configOf c) D k j.val := by
          have : x.message = y.message := u32_val (by simpa using new)
          rw [← who, ← whoj, this]
        have mem : j.val ∈ List.range' first.val (i.val - first.val) := by
          rw [List.mem_range'_1]; omega
        have kept : Holds (configOf c) ws
            (e || (List.range' first.val (i1.val - first.val)).any
              fun j => D.entry (holder (configOf c) D k j))
            (o ++ (List.range' first.val (i1.val - first.val)).flatMap
              fun j => D.gateOwn (configOf c) (holder (configOf c) D k j))
            (inc ++ (List.range' first.val (i1.val - first.val)).flatMap
              fun j => D.gateIncoming (configOf c) (holder (configOf c) D k j))
            (n + (i1.val - first.val) * B) := by
          refine h.congr ?_ ?_ ?_ (by omega)
          · rw [span, List.any_append, List.any_cons, List.any_nil, Bool.or_false, same]
            cases en : D.entry (holder (configOf c) D k j.val)
            · simp
            · have : (List.range' first.val (i.val - first.val)).any
                  (fun j => D.entry (holder (configOf c) D k j)) = true :=
                List.any_eq_true.2 ⟨_, mem, en⟩
              rw [this]; simp
          · intro a
            rw [span, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              same, ← List.append_assoc, List.mem_append (s := o ++ _)]
            refine ⟨.inl, fun z => z.elim id fun z => ?_⟩
            exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem, z⟩)
          · intro a
            rw [span, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              same, ← List.append_assoc, List.mem_append (s := inc ++ _)]
            refine ⟨.inl, fun z => z.elim id fun z => ?_⟩
            exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem, z⟩)
        obtain ⟨r, hr, rh⟩ := gates_loop_refines c D p hp hd ms hm k chunks hc first last hlast
          small e o inc n B hB room ws i1 (by omega) (by omega) kept
        refine ⟨r, ?_, rh⟩
        simp only [le', ↓reduceIte, lift, bind_ok, hx, isFirst, hj, hy, new, Bool.false_eq_true,
          hi1, hr]
  · have gt : ¬ i ≤ last := by scalar_tac
    have done : i.val = last.val + 1 := by omega
    rw [done] at h
    exact ⟨ws, by simp only [gt, ↓reduceIte], h⟩
termination_by last.val + 1 - i.val
decreasing_by all_goals exact dec

/-- The waits of chunk `i`: its CTS and those before it, the acknowledgement that frees its slot,
and what the messages of the last `slots` chunks wait for. -/
theorem data_waits_refines (c : RConfig) (D : Exchange) (hs : 1 ≤ c.slots.val)
    (most : c.slots.val ≤ 32) (p : RPlan) (hp : Planned (configOf c) D p) (hd : Linked D)
    (ms : Slice RMessage) (hm : Describes D ms.val) (k i : U32)
    (hk : k.val < D.lines.length) (hi : i.val < total (configOf c) (D.sizes k.val))
    (small : i.val < U32.max) :
    ∃ w, scenario.compile.rendezvous.data_waits c p ms k i = ok w ∧
      Meets (configOf c) w (D.task (configOf c) k.val (.data i.val)) := by
  obtain ⟨w0, h0, hold, -, -⟩ := none_holds (configOf c)
  obtain ⟨f, hf, fv⟩ := freed_refines c i hs
  obtain ⟨a, ha, aa, -, afit⟩ := through_refines (configOf c) .Data k c.slots f
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  have few := hold.few
  obtain ⟨v, hv, vm, vl⟩ := add_refines (configOf c) w0.local a [] hold.own (afit rfl) (by omega)
  obtain ⟨j, hj, jv⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
  simp at jv
  obtain ⟨b, hb, ab, -, bfit⟩ := through_refines (configOf c) .Cts k c.slots j
  obtain ⟨u, hu, um, ul⟩ := add_refines (configOf c) w0.inbound b [] hold.incoming (bfit rfl)
    (by omega)
  have kv := cast_number k
  have lk : k.val < p.connections.val.length := by rw [hp.lined.count]; exact hk
  obtain ⟨line, hline, lv⟩ := success (alloc.vec.Vec.index_usize_spec p.connections
    (UScalar.cast .Usize k) (by rw [kv]; exact lk))
  have lv' : line = p.connections.val[k.val] := by rw [lv]; simp only [kv]
  have hc : (alloc.vec.Vec.deref line.chunks).val.map pairOf =
      cuts (configOf c) (D.pieces (D.line k.val)) := by
    rw [deref_val, lv']; exact (hp.lined.line k.val lk).2.2
  have len : (alloc.vec.Vec.deref line.chunks).val.length = total (configOf c) (D.sizes k.val) := by
    have := congrArg List.length hc
    rwa [List.length_map, cuts_length, ← sizes_pieces] at this
  let B := (Usize.max - 2) / 32
  have hB : ∀ i < D.stages.length, burden D i ≤ B := by
    intro i hi
    have := hd.few i hi
    rw [show maxSlots = 32 from rfl] at this
    simp only [burden, B]
    omega
  have fits : 32 * B ≤ Usize.max - 2 := Nat.mul_div_le _ _
  have width : i.val + 1 - f.val ≤ 32 := by omega
  have room : 1 + (i.val + 1 - f.val) * B ≤ Usize.max := by
    have := Nat.mul_le_mul_right B width
    omega
  obtain ⟨r, hr, rh⟩ := gates_loop_refines c D p hp hd ms hm k.val (alloc.vec.Vec.deref line.chunks)
    hc f i (by rw [len]; exact hi) small false ([] ++ atomsOf a) ([] ++ atomsOf b) 1 B hB room
    { w0 with «local» := v, inbound := u } f (Nat.le_refl _) (by omega)
    ⟨by simp [hold.entry], by simpa using vm, by simpa using um, by simp only; omega⟩
  have window : List.range' f.val (i.val + 1 - f.val) = through c.slots.val (i.val + 1) := by
    simp only [through, fv]
  have who : ∀ x, x ∈ D.followed (configOf c) k.val (.data i.val) ↔
      ∃ j ∈ through c.slots.val (i.val + 1), holder (configOf c) D k.val j = x := by
    intro x
    simp only [Exchange.followed, needs, List.mem_map, List.mem_eraseDups, holder]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  rw [window] at rh
  refine ⟨r, ?_, rh.meets hs ?_ ?_ ?_⟩
  · simp only [scenario.compile.rendezvous.data_waits, h0, hf, ha, hv, hj, hb, hu, lift, bind_ok,
      alloc.vec.Vec.index_slice_index, hline, scenario.compile.rendezvous.gates, uncurry_apply_pair,
      hr]
  · simp only [Exchange.task, needs, Bool.false_or]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨j, hj, t⟩; exact ⟨_, (who _).2 ⟨j, hj, rfl⟩, t⟩
    · rintro ⟨x, hx, t⟩
      obtain ⟨j, hj, rfl⟩ := (who x).1 hx
      exact ⟨j, hj, t⟩
  · intro x
    simp only [Exchange.task, List.mem_append, List.mem_flatMap, List.nil_append, aa, fv]
    constructor
    · rintro (h | ⟨j, hj, t⟩)
      · exact .inl (by simpa [needs, Needs.own, taskOf, configOf] using h)
      · exact .inr ⟨_, (who _).2 ⟨j, hj, rfl⟩, t⟩
    · rintro (h | ⟨y, hy, t⟩)
      · exact .inl (by simpa [needs, Needs.own, taskOf, configOf] using h)
      · obtain ⟨j, hj, rfl⟩ := (who y).1 hy
        exact .inr ⟨j, hj, t⟩
  · intro x
    simp only [Exchange.task, List.mem_append, List.mem_flatMap, List.nil_append, ab, jv]
    constructor
    · rintro (h | ⟨j, hj, t⟩)
      · exact .inl (by simpa [needs, Needs.incoming, taskOf, configOf] using h)
      · exact .inr ⟨_, (who _).2 ⟨j, hj, rfl⟩, t⟩
    · rintro (h | ⟨y, hy, t⟩)
      · exact .inl (by simpa [needs, Needs.incoming, taskOf, configOf] using h)
      · obtain ⟨j, hj, rfl⟩ := (who y).1 hy
        exact .inr ⟨j, hj, t⟩

end RendezvousProof
