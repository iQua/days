import Proof.Pfc.ValidatedTable

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.control

/-- The descriptor, its flow and the ordinary routed hop. The caller
does not classify the packet, discard controls or filter by lane. -/
structure Routes where
  packet : PayloadId → PacketDescriptor
  flow : FlowId → FlowDescriptor
  hop : Event → PacketDescriptor → Option LinkId

def Routes.reads {A : Type} (r : Routes) (lookup : Arrival A) (ctx : A) (e : Event) : Prop :=
  e.kind = .RemoteArrival →
    let d := r.packet e.payload
    lookup.call ctx e = ok (r.flow d.flow, d, r.hop e d)

private def control : PacketKind → Bool
  | .Pfc _ | .CreditReturn _ => true
  | _ => false

def Routes.row (r : Routes) (e : Event) : Pending :=
  let d := r.packet e.payload
  ⟨EventProof.wire e false,
   if control d.kind then none else (r.hop e d).map UScalar.val,
   Admission.packetClass (r.flow d.flow) d.kind, d.size_bytes.val⟩

def matchesLane (k : Key) (row : Pending) : Bool :=
  row.event.kind == .remoteArrival && row.event.target == k.1.val &&
    row.incoming == some k.2.1.val && row.priority == k.2.2.val

def samples (r : Routes) (k : Key) (events : List Event) : List (U64 × U64) :=
  (events.filter fun e => matchesLane k (r.row e)).map fun e =>
    (e.key.time_ns, (r.packet e.payload).size_bytes)

theorem samples_wire (r : Routes) (k : Key) (events : List Event) :
    InFlight.wireView (samples r k events) =
      wire k.1.val k.2.1.val k.2.2.val (events.map r.row) := by
  simp only [InFlight.wireView, samples, wire, List.filter_map, List.map_map]
  rfl

private theorem test (e f : EventKind) :
    EventKind.Insts.CoreCmpPartialEqEventKind.eq e f =
      ok (EventProof.kind e == EventProof.kind f) := by
  cases e <;> cases f <;> rfl

private theorem control_test (p : PacketKind) : p.is_control_frame = ok (control p) := by
  cases p <;> rfl

variable {T A : Type} {ops : Timeline T} (db : Tables ops)
  {lookup : Arrival A} {ctx : A} {src dst : T}

private theorem hit_iff (r : Routes) (k : Key) (e : Event) (eKind : e.kind = .RemoteArrival)
    (traffic : control (r.packet e.payload).kind = false) (link : LinkId) (p : U8)
    (route : r.hop e (r.packet e.payload) = some link)
    (classEq : p.val = Admission.packetClass (r.flow (r.packet e.payload).flow)
      (r.packet e.payload).kind) :
    matchesLane k (r.row e) = true ↔ k = (e.target, link, p) := by
  obtain ⟨n, l, q⟩ := k
  simp [matchesLane, Routes.row, EventProof.wire, EventProof.kind, eKind,
    traffic, route, ← classEq, UScalar.eq_equiv, and_assoc]
  tauto

/-- The actual event classifier performs one update for every matching
occurrence. Only a TxComplete can change transmitter availability. -/
theorem observed (r : Routes) (k : Key) (e : Event) (w : Window)
    (reads : r.reads lookup ctx e) (cell : db.slot src k = some w)
    (run : observe lookup ops e ctx src = ok dst) :
    (∀ n, db.busy dst n =
      if EventProof.kind e.kind = .txComplete ∧ n = e.target
      then some e.key.time_ns else db.busy src n) ∧
    ∃ v, db.slot dst k = some v ∧
      (if matchesLane k (r.row e) then w.arrival e.key.time_ns (r.packet e.payload).size_bytes
       else ok w) = ok v := by
  simp only [observe, test, bind_ok, beq_iff_eq,
    show EventProof.kind .TxComplete = .txComplete by rfl,
    show EventProof.kind .RemoteArrival = .remoteArrival by rfl] at run
  split at run
  · rename_i done
    obtain ⟨preserve, finish⟩ := db.complete _ _ _ _ run
    refine ⟨?_, w, by rw [preserve, cell], ?_⟩
    · simpa only [done, true_and] using finish
    · simp [matchesLane, Routes.row, EventProof.wire, done]
  rename_i live
  simp only [live, false_and, ↓reduceIte]
  split at run
  · rename_i remote
    have kind : e.kind = .RemoteArrival := by
      cases he : e.kind <;> simp [he, EventProof.kind] at remote ⊢
    have descriptor := reads kind
    dsimp only at descriptor
    simp only [descriptor, bind_ok, uncurry, control_test] at run
    cases isControl : control (r.packet e.payload).kind with
    | true =>
      simp only [isControl, ↓reduceIte, ok.injEq] at run
      subst dst
      exact ⟨fun _ => rfl, w, cell, by simp [matchesLane, Routes.row, isControl]⟩
    | false =>
      simp only [isControl, Bool.false_eq_true, ↓reduceIte] at run
      cases route : r.hop e (r.packet e.payload) with
      | none =>
        simp only [route, ok.injEq] at run
        subst dst
        exact ⟨fun _ => rfl, w, cell, by simp [matchesLane, Routes.row, route]⟩
      | some link =>
        obtain ⟨p, classified, classEq, _⟩ := Admission.packet_priority_refines
          (r.flow (r.packet e.payload).flow) (r.packet e.payload).kind
        have same := hit_iff r k e kind isControl link p route classEq
        simp only [route, classified, bind_ok] at run
        obtain ⟨⟨old, back⟩, found, run⟩ := bound run
        obtain ⟨oldEq, effect⟩ := db.get _ _ _ _ found
        cases old with
        | none =>
          have different : k ≠ (e.target, link, p) := by
            rintro rfl
            simp [cell] at oldEq
          simp only [uncurry, ok.injEq] at run
          subst dst
          have unchanged := effect none rfl
          exact ⟨congrFun unchanged.1, w, by rw [unchanged.2, ite_eq_right different, cell],
            by rw [ite_eq_right (same.not.mpr different)]⟩
        | some before =>
          obtain ⟨after, arrival, run⟩ := bound run
          have updated := effect (some after) rfl
          rw [← ok.injEq.mp run]
          refine ⟨congrFun updated.1, ?_⟩
          by_cases equal : k = (e.target, link, p)
          · have : before = w := Option.some.inj (oldEq.trans (equal ▸ cell))
            subst before
            exact ⟨after, by rw [updated.2, ite_eq_left equal],
              by rw [ite_eq_left (same.mpr equal), arrival]⟩
          · exact ⟨w, by rw [updated.2, ite_eq_right equal, cell],
              by rw [ite_eq_right (same.not.mpr equal)]⟩
  · rename_i notRemote
    rw [← ok.injEq.mp run]
    exact ⟨fun _ => rfl, w, cell, by simp [matchesLane, Routes.row, EventProof.wire, notRemote]⟩

end PfcControl.Validated
