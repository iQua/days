import Proof.Rendezvous.Planned

/-! What each stage waits for. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open scenario.compile.rendezvous (Wait)

abbrev RWaits := scenario.compile.rendezvous.Waits

/-- The waits collected so far: for the entry, for stages of the host and for stages to it. -/
structure Holds (c : Config) (w : RWaits) (entry : Bool) (own incoming : List Atom) (n : Nat) :
    Prop where
  entry : w.entry = entry
  own : Merged c w.local.val own
  incoming : Merged c w.inbound.val incoming
  few : w.local.val.length ≤ n ∧ w.inbound.val.length ≤ n

theorem Holds.congr {c : Config} {w : RWaits} {e e' : Bool} {o o' i i' : List Atom} {n n' : Nat}
    (h : Holds c w e o i n) (he : e = e') (ho : ∀ a, a ∈ o ↔ a ∈ o') (hi : ∀ a, a ∈ i ↔ a ∈ i')
    (hn : n ≤ n') : Holds c w e' o' i' n' :=
  ⟨h.entry.trans he, h.own.congr ho, h.incoming.congr hi, by have := h.few; omega⟩

/-- A delay is a stage of the host itself. -/
def aside : Wait → Bool
  | .Chunks .Copy _ _ _ => true
  | _ => false

def ownPart (w : Wait) : List Atom := if aside w then atomsOf w else []
def incomingPart (w : Wait) : List Atom := if aside w then [] else atomsOf w

theorem through_refines (c : Config) (t : RTask) (k slots e : U32) :
    ∃ w, scenario.compile.rendezvous.through t k slots e = ok w ∧
      atomsOf w = (through slots.val e.val).map (fun i => Atom.chunk k.val (taskOf t i)) ∧
      (∃ f, w = .Chunks t k f e ∧ (0 < e.val → 0 < slots.val → f.val < e.val)) ∧
      (width c t = slots.val → Fitting c w) := by
  have fv : (core.num.U32.saturating_sub e slots).val = e.val - slots.val := by
    have hx := e.hBounds
    simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq] at *
    omega
  refine ⟨.Chunks t k (core.num.U32.saturating_sub e slots) e,
    by simp only [scenario.compile.rendezvous.through, lift, bind_ok], ?_,
    ⟨_, rfl, by rw [fv]; omega⟩, fun hw => by simp only [Fitting, hw]; exact fv⟩
  simp only [atomsOf, through, fv]

theorem consumed_refines (c : RConfig) (k e : U32) :
    ∃ w, scenario.compile.rendezvous.consumed c k e = ok w ∧ Fitting (configOf c) w ∧
      ownPart w = (consumedNeeds (configOf c) e.val).own k.val ∧
      incomingPart w = (consumedNeeds (configOf c) e.val).incoming k.val := by
  by_cases z : c.consume_ns = 0#u64
  · have z' : (configOf c).consumeNs = 0 := by simp [configOf, z]
    obtain ⟨w, hw, aw, ⟨f, wf, -⟩, fit⟩ := through_refines (configOf c) .Data k c.slots e
    refine ⟨w, by simp only [scenario.compile.rendezvous.consumed, z, ↓reduceIte, hw], fit rfl,
      ?_, ?_⟩
    · simp [ownPart, aside, wf, consumedNeeds, z', Needs.own]
    · have side : aside w = false := by rw [wf]; rfl
      simp only [incomingPart, side, Bool.false_eq_true, ↓reduceIte, aw, consumedNeeds, z',
        Needs.incoming, taskOf]
      rfl
  · have z' : (configOf c).consumeNs ≠ 0 := fun h =>
      z (UScalar.eq_of_val_eq (by simpa [configOf] using h))
    obtain ⟨w, hw, aw, ⟨f, wf, -⟩, fit⟩ := through_refines (configOf c) .Copy k 1#u32 e
    refine ⟨w, by simp only [scenario.compile.rendezvous.consumed, z, ↓reduceIte, hw], fit rfl,
      ?_, ?_⟩
    · have side : aside w = true := by rw [wf]; rfl
      simp only [ownPart, side, ↓reduceIte, aw, consumedNeeds, z', Needs.own, taskOf]
      rfl
    · simp [incomingPart, aside, wf, consumedNeeds, z', Needs.incoming]

theorem place_get {c : Config} {D : Exchange} {p : RPlan} (hp : Planned c D p) (i : U32)
    (h : i.val < D.stages.length) :
    ∃ o, alloc.vec.Vec.index_usize p.places (UScalar.cast .Usize i) = ok o ∧
      o.map (fun q => (q.connection.val, q.end.val)) =
        (D.place i.val).map fun q => (q.1, first c (D.sizes q.1) (q.2 + 1)) := by
  have lt : i.val < p.places.val.length := by rw [hp.length]; exact h
  have cv := cast_number i
  obtain ⟨o, ho, ov⟩ := success (alloc.vec.Vec.index_usize_spec p.places (UScalar.cast .Usize i)
    (by rw [cv]; exact lt))
  refine ⟨o, ho, ?_⟩
  have : o = p.places.val[i.val] := by rw [ov]; simp only [cv]
  rw [this]
  exact hp.placed i.val lt

/-- What a stage waits for instead of the acknowledgement of message `i`. -/
theorem completion_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (i : U32) (h : i.val < D.stages.length) :
    ∃ w, scenario.compile.rendezvous.completion c p i = ok w ∧ Fitting (configOf c) w ∧
      atomsOf w = D.ackedOwn (configOf c) i.val := by
  obtain ⟨o, ho, ov⟩ := place_get hp i h
  cases e : D.place i.val with
  | none =>
    rw [e, Option.map_none, Option.map_eq_none_iff] at ov
    subst ov
    refine ⟨.Message i, by simp only [scenario.compile.rendezvous.completion, lift, bind_ok,
      alloc.vec.Vec.index_slice_index, ho], trivial, ?_⟩
    simp [Exchange.ackedOwn, Exchange.completion, e, atomsOf]
  | some km =>
    obtain ⟨k, m⟩ := km
    rw [e, Option.map_some, Option.map_eq_some_iff] at ov
    obtain ⟨q, rfl, qv⟩ := ov
    simp only [Prod.mk.injEq] at qv
    obtain ⟨w, hw, aw, -, fit⟩ := through_refines (configOf c) .Data q.connection c.slots q.end
    refine ⟨w, by simp only [scenario.compile.rendezvous.completion, lift, bind_ok,
      alloc.vec.Vec.index_slice_index, ho, hw], fit rfl, ?_⟩
    rw [aw, qv.1, qv.2]
    simp [Exchange.ackedOwn, Exchange.completion, e, completionNeeds, Needs.own, taskOf, configOf]

/-- What a stage waits for instead of the delivery of message `i`. -/
theorem delivery_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (i : U32) (h : i.val < D.stages.length) :
    ∃ w, scenario.compile.rendezvous.delivery c p i = ok w ∧ Fitting (configOf c) w ∧
      ownPart w = D.deliveredOwn (configOf c) i.val ∧
      incomingPart w = D.deliveredIncoming (configOf c) i.val := by
  obtain ⟨o, ho, ov⟩ := place_get hp i h
  cases e : D.place i.val with
  | none =>
    rw [e, Option.map_none, Option.map_eq_none_iff] at ov
    subst ov
    refine ⟨.Message i, by simp only [scenario.compile.rendezvous.delivery, lift, bind_ok,
      alloc.vec.Vec.index_slice_index, ho], trivial, ?_, ?_⟩
    · simp [Exchange.deliveredOwn, Exchange.delivery, e, ownPart, aside]
    · simp [Exchange.deliveredIncoming, Exchange.delivery, e, incomingPart, aside, atomsOf]
  | some km =>
    obtain ⟨k, m⟩ := km
    rw [e, Option.map_some, Option.map_eq_some_iff] at ov
    obtain ⟨q, rfl, qv⟩ := ov
    simp only [Prod.mk.injEq] at qv
    obtain ⟨w, hw, fit, ow, inc⟩ := consumed_refines c q.connection q.end
    refine ⟨w, by simp only [scenario.compile.rendezvous.delivery, lift, bind_ok,
      alloc.vec.Vec.index_slice_index, ho, hw], fit, ?_, ?_⟩
    · rw [ow, qv.1, qv.2]
      simp only [Exchange.deliveredOwn, Exchange.delivery, e, deliveryNeeds]
    · rw [inc, qv.1, qv.2]
      simp only [Exchange.deliveredIncoming, Exchange.delivery, e, deliveryNeeds]

theorem deliver_refines (c : Config) (ws : RWaits) (w : Wait) (e : Bool) (o i : List Atom)
    (n : Nat) (h : Holds c ws e o i n) (fit : Fitting c w) (room : n < Usize.max) :
    ∃ r, scenario.compile.rendezvous.deliver ws w = ok r ∧
      Holds c r e (o ++ ownPart w) (i ++ incomingPart w) (n + 1) := by
  have few := h.few
  have toOwn : aside w = true → ∃ v, scenario.compile.rendezvous.add ws.local w = ok v ∧
      Holds c { ws with «local» := v } e (o ++ ownPart w) (i ++ incomingPart w) (n + 1) := by
    intro side
    obtain ⟨v, hv, m, len⟩ := add_refines c ws.local w o h.own fit (by omega)
    refine ⟨v, hv, h.entry, ?_, ?_, by simp only; omega⟩
    · simpa [ownPart, side] using m
    · simpa [incomingPart, side] using h.incoming
  have toIncoming : aside w = false → ∃ v, scenario.compile.rendezvous.add ws.inbound w = ok v ∧
      Holds c { ws with inbound := v } e (o ++ ownPart w) (i ++ incomingPart w) (n + 1) := by
    intro side
    obtain ⟨v, hv, m, len⟩ := add_refines c ws.inbound w i h.incoming fit (by omega)
    refine ⟨v, hv, h.entry, ?_, ?_, by simp only; omega⟩
    · simpa [ownPart, side] using h.own
    · simpa [incomingPart, side] using m
  cases w with
  | Message m =>
    obtain ⟨v, hv, hh⟩ := toIncoming rfl
    exact ⟨_, by simp only [scenario.compile.rendezvous.deliver, hv, bind_ok], hh⟩
  | Chunks t k f l =>
    cases t with
    | Copy =>
      obtain ⟨v, hv, hh⟩ := toOwn rfl
      exact ⟨_, by simp only [scenario.compile.rendezvous.deliver, hv, bind_ok], hh⟩
    | Cts =>
      obtain ⟨v, hv, hh⟩ := toIncoming rfl
      exact ⟨_, by simp only [scenario.compile.rendezvous.deliver, hv, bind_ok], hh⟩
    | Data =>
      obtain ⟨v, hv, hh⟩ := toIncoming rfl
      exact ⟨_, by simp only [scenario.compile.rendezvous.deliver, hv, bind_ok], hh⟩

/-- Every message waits only for messages of the collective, and for few enough of them that the
waits of `slots` messages fit in one list. -/
structure Linked (D : Exchange) : Prop where
  known : ∀ i < D.stages.length, ∀ p ∈ D.acked i ++ D.delivered i, p < D.stages.length
  few : ∀ i < D.stages.length,
    maxSlots * ((D.acked i).length + (D.delivered i).length) + 2 ≤ Usize.max

theorem gate_loop0_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (v : alloc.vec.Vec U32)
    (known : ∀ x ∈ v.val.map (·.val), x < D.stages.length) (ws : RWaits) (j : Usize)
    (hj : j.val ≤ v.val.length) (e : Bool) (o i : List Atom) (n : Nat)
    (h : Holds (configOf c) ws e o i n) (room : n + (v.val.length - j.val) ≤ Usize.max) :
    ∃ r, scenario.compile.rendezvous.gate_loop0 c p v ws j = ok r ∧
      Holds (configOf c) r e
        (o ++ ((v.val.drop j.val).map (·.val)).flatMap (D.ackedOwn (configOf c))) i
        (n + (v.val.length - j.val)) := by
  rw [scenario.compile.rendezvous.gate_loop0.eq_def]
  by_cases lt : j.val < v.val.length
  · have lt' : j < alloc.vec.Vec.len v := by scalar_tac
    obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v j lt)
    have cut : v.val.drop j.val = x :: v.val.drop (j.val + 1) := by
      rw [xv]; exact List.drop_eq_getElem_cons lt
    obtain ⟨w, hw, fit, aw⟩ := completion_refines c D p hp x
      (known _ (List.mem_map_of_mem (by rw [xv]; exact List.getElem_mem lt)))
    have few := h.few
    obtain ⟨u, hu, m, len⟩ := add_refines (configOf c) ws.local w o h.own fit (by omega)
    obtain ⟨j1, hj1, jv⟩ := success (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    simp at jv
    have dec : v.val.length - j1.val < v.val.length - j.val := by omega
    obtain ⟨r, hr, rh⟩ := gate_loop0_refines c D p hp v known { ws with «local» := u } j1
      (by omega) e (o ++ atomsOf w) i (n + 1) ⟨h.entry, m, h.incoming, by simp only; omega⟩
      (by omega)
    refine ⟨r, by simp only [lt', ↓reduceIte, alloc.vec.Vec.index_slice_index, hx, bind_ok, hw, hu,
      hj1, hr], rh.congr rfl ?_ (fun _ => Iff.rfl) (by omega)⟩
    intro a
    rw [cut, jv, List.map_cons, List.flatMap_cons, ← aw, List.append_assoc]
  · have ge : ¬ j < alloc.vec.Vec.len v := by scalar_tac
    refine ⟨ws, by simp only [ge, ↓reduceIte], h.congr rfl ?_ (fun _ => Iff.rfl) (by omega)⟩
    rw [List.drop_of_length_le (by omega)]
    simp
termination_by v.val.length - j.val
decreasing_by exact dec

theorem gate_loop1_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (v : alloc.vec.Vec U32)
    (known : ∀ x ∈ v.val.map (·.val), x < D.stages.length) (ws : RWaits) (j : Usize)
    (hj : j.val ≤ v.val.length) (e : Bool) (o i : List Atom) (n : Nat)
    (h : Holds (configOf c) ws e o i n) (room : n + (v.val.length - j.val) ≤ Usize.max) :
    ∃ r, scenario.compile.rendezvous.gate_loop1 c p v ws j = ok r ∧
      Holds (configOf c) r e
        (o ++ ((v.val.drop j.val).map (·.val)).flatMap (D.deliveredOwn (configOf c)))
        (i ++ ((v.val.drop j.val).map (·.val)).flatMap (D.deliveredIncoming (configOf c)))
        (n + (v.val.length - j.val)) := by
  rw [scenario.compile.rendezvous.gate_loop1.eq_def]
  by_cases lt : j.val < v.val.length
  · have lt' : j < alloc.vec.Vec.len v := by scalar_tac
    obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v j lt)
    have cut : v.val.drop j.val = x :: v.val.drop (j.val + 1) := by
      rw [xv]; exact List.drop_eq_getElem_cons lt
    obtain ⟨w, hw, fit, ow, inc⟩ := delivery_refines c D p hp x
      (known _ (List.mem_map_of_mem (by rw [xv]; exact List.getElem_mem lt)))
    obtain ⟨u, hu, hh⟩ := deliver_refines (configOf c) ws w e o i n h fit (by omega)
    obtain ⟨j1, hj1, jv⟩ := success (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    simp at jv
    have dec : v.val.length - j1.val < v.val.length - j.val := by omega
    obtain ⟨r, hr, rh⟩ := gate_loop1_refines c D p hp v known u j1 (by omega) e _ _ (n + 1) hh
      (by omega)
    refine ⟨r, by simp only [lt', ↓reduceIte, alloc.vec.Vec.index_slice_index, hx, bind_ok, hw, hu,
      hj1, hr], rh.congr rfl ?_ ?_ (by omega)⟩ <;> intro a
    · rw [cut, jv, List.map_cons, List.flatMap_cons, ← ow, List.append_assoc]
    · rw [cut, jv, List.map_cons, List.flatMap_cons, ← inc, List.append_assoc]
  · have ge : ¬ j < alloc.vec.Vec.len v := by scalar_tac
    refine ⟨ws, by simp only [ge, ↓reduceIte], h.congr rfl ?_ ?_ (by omega)⟩ <;>
      · rw [List.drop_of_length_le (by omega)]
        simp
termination_by v.val.length - j.val
decreasing_by exact dec

/-- How many waits message `i` adds at most. -/
def burden (D : Exchange) (i : Nat) : Nat := (D.acked i).length + (D.delivered i).length

/-- `gate` adds what message `i` waits for. -/
theorem gate_refines (c : RConfig) (D : Exchange) (p : RPlan) (hp : Planned (configOf c) D p)
    (hd : Linked D) (ms : List RMessage) (hm : Describes D ms) (m : RMessage) (i : Nat)
    (hi : i < ms.length) (at_i : m = ms[i]) (ws : RWaits) (e : Bool) (o inc : List Atom) (n : Nat)
    (h : Holds (configOf c) ws e o inc n) (room : n + burden D i ≤ Usize.max) :
    ∃ r, scenario.compile.rendezvous.gate c p m ws = ok r ∧
      Holds (configOf c) r (e || D.entry i) (o ++ D.gateOwn (configOf c) i)
        (inc ++ D.gateIncoming (configOf c) i) (n + burden D i) := by
  have ld : i < D.stages.length := hm.length ▸ hi
  obtain ⟨-, -, -, -, -, entry, acked, delivered⟩ := hm.message i hi ld
  rw [← at_i] at entry acked delivered
  have la : m.local.val.length = (D.acked i).length := by rw [← acked]; simp
  have lb : m.inbound.val.length = (D.delivered i).length := by rw [← delivered]; simp
  simp only [burden] at room ⊢
  let start : RWaits := if m.entry then { ws with entry := true } else ws
  have begun : Holds (configOf c) start (e || D.entry i) o inc n := by
    rw [← entry]
    simp only [start]
    cases m.entry
    · simpa using h
    · exact ⟨by simp, h.own, h.incoming, h.few⟩
  obtain ⟨w1, h1, r1⟩ := gate_loop0_refines c D p hp m.local
    (fun x hx => hd.known i ld x (List.mem_append_left _ (acked ▸ hx))) start 0#usize (by simp) _ _
    _ _ begun (by simp; omega)
  obtain ⟨w2, h2, r2⟩ := gate_loop1_refines c D p hp m.inbound
    (fun x hx => hd.known i ld x (List.mem_append_right _ (delivered ▸ hx))) w1 0#usize (by simp) _
    _ _ _ r1 (by simp; omega)
  refine ⟨w2, ?_, r2.congr rfl ?_ ?_ (by simp; omega)⟩
  · simp only [start] at h1
    simp only [scenario.compile.rendezvous.gate]
    cases hentry : m.entry <;> simp only [hentry, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
      simp only [bind_ok, h1, h2]
  · intro a
    simp [Exchange.gateOwn, acked, delivered]
  · intro a
    simp [Exchange.gateIncoming, delivered]

end RendezvousProof
