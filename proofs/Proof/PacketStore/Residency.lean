import Proof.PacketStore.Assoc

/-! # The residency steps

`scalar::residency::{enter, start, finish, terminal}` read and write the resident packets
through a four-method `Store`. `StoreOps` says the store is a finite map from payload to
packet (`StoreSpec.Map`), each packet stored under its own payload. Every theorem below holds
for every store meeting it: the association list and the shipped packet store both do
(`assoc_ops`, `Store.packet_store_ops`). Against the specification each step's result is
`StoreSpec.enter`, `start`, `finish` or `drop` of the store's view, with the matching error. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The store is a finite map by payload. `inv` is the representation invariant, and
`room` says one more payload fits. Errors write the read packet back unchanged. -/
structure StoreOps {T : Type} (ops : scalar.residency.Store T)
    (view : T → StoreSpec.Map scalar.ResidentPacket) (inv : T → Prop) (room : T → Prop) :
    Prop where
  keys : ∀ t, inv t → ∀ k r, view t k = some r → r.descriptor.id.val = k
  contains : ∀ t id, inv t → ops.contains t id = ok (view t id.val).isSome
  get_mut : ∀ t id, inv t → ∃ back, ops.get_mut t id = ok (view t id.val, back) ∧
    (view t id.val = none → back none = t) ∧
    ∀ r, r.descriptor.id = id → view t id.val ≠ none →
      inv (back (some r)) ∧ view (back (some r)) = (view t).put id.val r
  remove : ∀ t id, inv t → ∃ t', ops.remove t id = ok (view t id.val, t') ∧ inv t' ∧
    view t' = (view t).erase id.val
  insert : ∀ t r, inv t → (view t r.descriptor.id.val = none → room t) →
    ∃ t', ops.insert t r = ok (view t r.descriptor.id.val, t') ∧ inv t' ∧
      view t' = (view t).put r.descriptor.id.val r

/-- A resident packet as the specification sees it. -/
def entryOf (r : scalar.ResidentPacket) : StoreSpec.Entry image.PacketDescriptor :=
  ⟨r.descriptor, r.source_time_ns.map (·.val), ⟨r.transmitters.val, r.terminal⟩⟩

/-- The store as the specification sees it. -/
def specOf {T : Type} (view : T → StoreSpec.Map scalar.ResidentPacket) (t : T) :
    StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor) :=
  fun k => (view t k).map entryOf

/-- The executor's error for a specification error at `node` and `payload`. -/
def errorOf (node : event.NodeId) (payload : event.PayloadId) :
    StoreSpec.Error → scalar.ExecutionError
  | .unknown => .UnknownPacket payload
  | .duplicate => .DuplicatePayload payload
  | .overflow => .CounterOverflow node
  | .unexpected => .UnexpectedTxComplete node none payload

/-- A step refines a specification step: the same error with the store's view unchanged,
or success with a store whose view is the specification's. -/
def Refines {T : Type} (view : T → StoreSpec.Map scalar.ResidentPacket) (inv : T → Prop)
    (node : event.NodeId) (payload : event.PayloadId) (t : T) {α β : Type}
    (out : α → β) (spec : Except StoreSpec.Error (α × StoreSpec.Map
      (StoreSpec.Entry image.PacketDescriptor)))
    (run : Result (core.result.Result β scalar.ExecutionError × T)) : Prop :=
  match spec with
  | .error e => ∃ t', run = ok (.Err (errorOf node payload e), t') ∧ inv t' ∧
      specOf view t' = specOf view t
  | .ok (a, m) => ∃ t', run = ok (.Ok (out a), t') ∧ inv t' ∧ specOf view t' = m

section

variable {T : Type} {ops : scalar.residency.Store T}
  {view : T → StoreSpec.Map scalar.ResidentPacket} {inv : T → Prop} {room : T → Prop}

theorem spec_put (t : T) (k : Nat) (r : scalar.ResidentPacket) (t' : T)
    (h : view t' = (view t).put k r) :
    specOf view t' = (specOf view t).put k (entryOf r) := by
  funext q; simp only [specOf, h, StoreSpec.Map.put]; split <;> rfl

theorem spec_erase (t : T) (k : Nat) (t' : T) (h : view t' = (view t).erase k) :
    specOf view t' = (specOf view t).erase k := by
  funext q; simp only [specOf, h, StoreSpec.Map.erase]; split <;> rfl

/-- Writing back the packet that was read changes nothing. -/
theorem write_same (S : StoreOps ops view inv room) (t : T) (it : inv t)
    (id : event.PayloadId) (r : scalar.ResidentPacket) (hr : view t id.val = some r)
    {back : Option scalar.ResidentPacket → T}
    (hb : ∀ r', r'.descriptor.id = id → view t id.val ≠ none →
      inv (back (some r')) ∧ view (back (some r')) = (view t).put id.val r') :
    inv (back (some r)) ∧ specOf view (back (some r)) = specOf view t := by
  have key : r.descriptor.id = id := UScalar.eq_of_val_eq (S.keys t it id.val r hr)
  obtain ⟨i, v⟩ := hb r key (by simp [hr])
  refine ⟨i, ?_⟩
  rw [spec_put t id.val r _ v]
  funext q; simp only [StoreSpec.Map.put, specOf]; split <;> simp_all

theorem u64_max : U64.max = QueueSpec.maxWord := by
  simp [U64.max, U64.numBits, QueueSpec.maxWord, QueueSpec.word]

/-- `start`: one more transmission and the descriptor, or the unknown-packet or overflow
error. -/
theorem start_refines (S : StoreOps ops view inv room) (t : T) (it : inv t)
    (node : event.NodeId) (payload : event.PayloadId) :
    Refines view inv node payload t id (StoreSpec.start (specOf view t) payload.val)
      (scalar.residency.start ops t node payload) := by
  obtain ⟨back, gm, none_back, some_back⟩ := S.get_mut t payload it
  unfold scalar.residency.start StoreSpec.start
  cases hv : view t payload.val with
  | none =>
    simp only [specOf, hv, Option.map_none, Refines, gm, bind_ok]
    refine ⟨t, ?_, it, rfl⟩
    simp [none_back hv, errorOf]
  | some r =>
    simp only [specOf, hv, Option.map_some, entryOf, QueueSpec.Resident.start]
    have key : r.descriptor.id = payload := UScalar.eq_of_val_eq (S.keys t it payload.val r hv)
    have spec := U64.checked_add_bv_spec r.transmitters 1#u64
    cases hc : U64.checked_add r.transmitters 1#u64 with
    | none =>
      rw [hc] at spec
      have ov : QueueSpec.maxWord < r.transmitters.val + 1 := by
        rw [← u64_max]; simpa using spec
      simp only [ov, ite_true, Refines]
      obtain ⟨i, v⟩ := write_same S t it payload r hv some_back
      refine ⟨_, ?_, i, v⟩
      simp [gm, hv, hc, lift, errorOf, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some z =>
      rw [hc] at spec
      obtain ⟨fit, zv, -⟩ := spec
      have nov : ¬ QueueSpec.maxWord < r.transmitters.val + 1 := by
        rw [← u64_max]; simpa using fit
      simp only [nov, ite_false, Refines]
      obtain ⟨i, v⟩ := some_back { r with transmitters := z } (by simpa using key) (by simp [hv])
      refine ⟨_, ?_, i, ?_⟩
      · simp [gm, hv, hc, lift, core.result.Result.Insts.CoreOpsTry.branch]
      · rw [spec_put t payload.val _ _ v]
        simp only [entryOf, zv]
        rfl

theorem erase_put {α : Type} (m : StoreSpec.Map α) (k : Nat) (x : α) :
    (m.put k x).erase k = m.erase k := by
  funext q; simp only [StoreSpec.Map.erase, StoreSpec.Map.put]; split <;> simp_all

/-- Only a completion that was pending when the packet was cut carries
its saved size. Later completions carry the shortened descriptor. -/
def sent (record : Option scalar.ResidentPacket) (x : image.PacketDescriptor) : image.PacketDescriptor :=
  match record, x.kind with
  | some r, .RoceTrimmed h =>
    if r.before_trim = 0#u32 then x else
      { x with
        size_bytes := UScalar.cast .U64 r.before_trim
        kind := .RoceData { psn := h.psn, sent_time_ns := h.sent_time_ns, retransmission := h.retransmission } }
  | _, _ => x

/-- Only the outstanding count and the pending original length change.
The descriptor in the store is still the one on the downstream link. -/
def finished (r : scalar.ResidentPacket) (z : U64) : scalar.ResidentPacket :=
  { r with
    transmitters := z
    before_trim := match r.descriptor.kind with
      | .RoceTrimmed _ => 0#u32
      | _ => r.before_trim }

theorem sent_plain (r : scalar.ResidentPacket) (zero : r.before_trim = 0#u32)
    (p : image.PacketDescriptor) : sent (some r) p = p := by
  unfold sent
  cases p.kind <;> simp [zero]

theorem finish_descriptor (r : scalar.ResidentPacket) (z : U64) :
    (if r.before_trim != 0#u32 then do
        let (d, r') ← scalar.residency.full_descriptor { r with transmitters := z }
        ok (r', d)
      else ok ({ r with transmitters := z }, r.descriptor)) =
      ok (finished r z, sent (some r) r.descriptor) := by
  by_cases h : r.before_trim = 0#u32
  · rw [sent_plain r h]
    unfold finished
    cases r.descriptor.kind <;> simp [h]
  · simp only [bne_iff_ne, scalar.residency.full_descriptor, sent, finished]
    cases r.descriptor.kind <;> simp [h, lift]

/-- `finish`: one fewer transmission and the descriptor it sent, released when none remains and the packet is terminal
or the owner partitioned; or the unknown-packet or unexpected-completion error. -/
theorem finish_refines (S : StoreOps ops view inv room) (t : T) (it : inv t)
    (node : event.NodeId) (payload : event.PayloadId) (partitioned : Bool) :
    Refines view inv node payload t (sent (view t payload.val))
      (StoreSpec.finish (specOf view t) payload.val partitioned)
      (scalar.residency.finish ops t node payload partitioned) := by
  obtain ⟨back, gm, none_back, some_back⟩ := S.get_mut t payload it
  unfold scalar.residency.finish StoreSpec.finish
  cases hv : view t payload.val with
  | none =>
    simp only [specOf, hv, Option.map_none, Refines]
    refine ⟨t, ?_, it, rfl⟩
    simp [gm, hv, none_back hv, errorOf]
  | some r =>
    simp only [specOf, hv, Option.map_some, entryOf, QueueSpec.Resident.finish]
    have key : r.descriptor.id = payload := UScalar.eq_of_val_eq (S.keys t it payload.val r hv)
    have spec := U64.checked_sub_bv_spec r.transmitters 1#u64
    cases hc : U64.checked_sub r.transmitters 1#u64 with
    | none =>
      rw [hc] at spec
      have zero : r.transmitters.val = 0 := by simp at spec; omega
      simp only [zero, ite_true, Refines]
      obtain ⟨i, v⟩ := write_same S t it payload r hv some_back
      refine ⟨_, ?_, i, v⟩
      simp [gm, hv, hc, lift, errorOf, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some z =>
      rw [hc] at spec
      obtain ⟨fit, zv, -⟩ := spec
      have nz : r.transmitters.val ≠ 0 := by simp at fit; omega
      simp only [nz, ite_false, Refines, StoreSpec.settle,
        QueueSpec.Resident.released]
      obtain ⟨i, v⟩ := some_back (finished r z) (by simpa [finished] using key) (by simp [hv])
      have put' := spec_put t payload.val _ _ v
      have zval : z.val = r.transmitters.val - 1 := by simpa using zv
      simp only [gm, hv, hc, lift, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, finish_descriptor]
      by_cases rel : z.val = 0 ∧ (r.terminal = true ∨ partitioned = true)
      · obtain ⟨t', rm, i', v'⟩ := S.remove (back (some (finished r z))) payload i
        have released : (decide (r.transmitters.val - 1 = 0) && (r.terminal || partitioned))
            = true := by
          simp only [← zval, rel.1, decide_true, Bool.true_and]
          rcases rel.2 with h | h <;> simp [h]
        simp only [released, ite_true]
        refine ⟨t', ?_, i', ?_⟩
        · have z0 : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using rel.1)
          subst z0
          rcases rel.2 with h | h
          · simp only [finished, h] at rm
            simp [finished, h, rm]
          · by_cases ht : r.terminal = true
            · simp only [finished, ht] at rm
              simp [finished, ht, rm]
            · simp only [Bool.not_eq_true] at ht
              simp only [finished, ht] at rm
              simp [finished, ht, h, rm]
        · rw [spec_erase _ payload.val t' v', put']
          exact erase_put _ _ _
      · have kept : (decide (r.transmitters.val - 1 = 0) && (r.terminal || partitioned))
            = false := by
          rw [← zval]
          by_cases h0 : z.val = 0
          · have : ¬ (r.terminal = true ∨ partitioned = true) := fun h => rel ⟨h0, h⟩
            simp only [h0, decide_true, Bool.true_and]
            simp only [not_or] at this
            simp [this.1, this.2]
          · simp [h0]
        simp only [kept, Bool.false_eq_true, ite_false]
        refine ⟨_, ?_, i, ?_⟩
        · by_cases h0 : z.val = 0
          · have z0 : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using h0)
            have : ¬ (r.terminal = true ∨ partitioned = true) := fun h => rel ⟨h0, h⟩
            simp only [not_or, Bool.not_eq_true] at this
            simp [finished, z0, this.1,
              this.2]
          · have : z ≠ 0#u64 := fun e => h0 (by simp [e])
            simp [finished, this]
        · rw [put']; simp only [entryOf, finished, zval]

/-- `terminal`: the packet becomes terminal and is released when no transmission of it
remains; or the unknown-packet error. It holds for either kind of owner. -/
theorem terminal_refines (S : StoreOps ops view inv room) (t : T) (it : inv t)
    (payload : event.PayloadId) (node : event.NodeId) (partitioned : Bool) :
    Refines view inv node payload t id
      ((StoreSpec.drop (specOf view t) payload.val partitioned).map fun m => ((), m))
      (scalar.residency.terminal ops t payload) := by
  obtain ⟨back, gm, none_back, some_back⟩ := S.get_mut t payload it
  unfold scalar.residency.terminal StoreSpec.drop
  cases hv : view t payload.val with
  | none =>
    simp only [specOf, hv, Option.map_none, Except.map, Refines]
    refine ⟨t, ?_, it, rfl⟩
    simp [gm, hv, none_back hv, errorOf]
  | some r =>
    simp only [specOf, hv, Option.map_some, entryOf, QueueSpec.Resident.drop, Except.map,
      Refines, StoreSpec.settle, QueueSpec.Resident.released, Bool.true_or, Bool.and_true]
    have key : r.descriptor.id = payload := UScalar.eq_of_val_eq (S.keys t it payload.val r hv)
    obtain ⟨i, v⟩ := some_back { r with terminal := true } (by simpa using key) (by simp [hv])
    have put' := spec_put t payload.val _ _ v
    by_cases h0 : r.transmitters.val = 0
    · obtain ⟨t', rm, i', v'⟩ := S.remove (back (some { r with terminal := true })) payload i
      have z0 : r.transmitters = 0#u64 := UScalar.eq_of_val_eq (by simpa using h0)
      simp only [h0, decide_true, ite_true]
      refine ⟨t', ?_, i', ?_⟩
      · simp only [z0] at rm
        simp [gm, hv, z0, rm]
      · rw [spec_erase _ payload.val t' v', put']
        exact erase_put _ _ _
    · have z0 : r.transmitters ≠ 0#u64 := fun e => h0 (by simp [e])
      simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨_, ?_, i, ?_⟩
      · simp [gm, hv, z0]
      · rw [put']; simp only [entryOf]

/-- `hand_over`: the descriptor of the packet, which is released if no transmission of it
remains and it is not pinned; or the unknown-packet error. -/
theorem hand_over_refines (S : StoreOps ops view inv room) (t : T) (it : inv t)
    (payload : event.PayloadId) (node : event.NodeId) (pinned : Bool) :
    Refines view inv node payload t id (StoreSpec.handOver (specOf view t) payload.val pinned)
      (scalar.residency.hand_over ops t payload pinned) := by
  obtain ⟨back, gm, none_back, some_back⟩ := S.get_mut t payload it
  unfold scalar.residency.hand_over StoreSpec.handOver
  cases hv : view t payload.val with
  | none =>
    simp only [specOf, hv, Option.map_none, Refines]
    exact ⟨t, by simp [gm, hv, none_back hv, errorOf], it, rfl⟩
  | some r =>
    simp only [specOf, hv, Option.map_some, entryOf, Refines]
    obtain ⟨i, same⟩ := write_same S t it payload r hv some_back
    by_cases h0 : r.transmitters.val = 0
    · have z0 : r.transmitters = 0#u64 := UScalar.eq_of_val_eq (by simpa using h0)
      cases pinned with
      | true => exact ⟨_, by simp [gm, hv], i, by simpa [h0] using same⟩
      | false =>
        obtain ⟨t', rm, i', v'⟩ := S.remove (back (some r)) payload i
        refine ⟨t', by simp [gm, hv, z0, rm], i', ?_⟩
        rw [spec_erase _ payload.val t' v', same]; simp [h0]
    · have z0 : r.transmitters ≠ 0#u64 := fun e => h0 (by simp [e])
      exact ⟨_, by simp [gm, hv, z0], i, by simpa [h0] using same⟩

/-- `enter`: a new resident packet, or the duplicate-payload error. A new payload needs the
store's room. -/
theorem enter_refines (S : StoreOps ops view inv room) (t : T) (it : inv t)
    (packet : image.PacketDescriptor) (time : Option U64) (node : event.NodeId)
    (fits : view t packet.id.val = none → room t) :
    Refines view inv node packet.id t id
      ((StoreSpec.enter (specOf view t) packet.id.val packet (time.map (·.val))).map
        fun m => ((), m))
      (scalar.residency.enter ops t packet time) := by
  have hc := S.contains t packet.id it
  unfold scalar.residency.enter StoreSpec.enter
  cases hv : view t packet.id.val with
  | some r =>
    simp only [specOf, hv, Option.map_some, Except.map, Refines]
    exact ⟨t, by simp [hc, hv, errorOf], it, rfl⟩
  | none =>
    simp only [specOf, hv, Option.map_none, Except.map, Refines]
    obtain ⟨t', ins, i', v'⟩ := S.insert t
      { descriptor := packet, source_time_ns := time, transmitters := 0#u64, before_trim := 0#u32, terminal := false }
      it (fun h => fits h)
    refine ⟨t', ?_, i', ?_⟩
    · simp [hc, hv, ins]
    · rw [spec_put t _ _ t' v']
      simp only [entryOf]
      rfl

end

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The shipped `Resident` and `Copy` instances of a resident packet. -/
abbrev residentInst := scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
abbrev copyInst := scalar.ResidentPacket.Insts.CoreMarkerCopy

/-- A resident packet's payload. -/
def payloadOf (r : scalar.ResidentPacket) : U64 := r.descriptor.id

theorem reads : Reads residentInst payloadOf := fun _ => rfl

/-- The reference store: the association list alone, with no size limit. -/
def assocStore : scalar.residency.Store (packet_store.Assoc scalar.ResidentPacket) where
  contains l id := do
    let o ← packet_store.Assoc.get residentInst copyInst l id
    ok o.isSome
  get_mut l id := packet_store.Assoc.get_mut residentInst copyInst l id
  insert l r := packet_store.Assoc.insert residentInst copyInst l r
  remove l id := packet_store.Assoc.remove residentInst copyInst l id

/-- The association list is a finite map by payload, while it has room for an entry. -/
theorem assoc_ops :
    StoreOps assocStore (fun l => lookup payloadOf l.val) (fun l => Distinct payloadOf l.val)
      (fun l => l.val.length < Usize.max) where
  keys _ _ k r h := (lookup_some h).2
  contains l id _ := by
    simp [assocStore, assoc_get residentInst copyInst payloadOf reads l id]
  get_mut l id d := by
    obtain ⟨back, run, none_back, some_back⟩ :=
      assoc_get_mut residentInst copyInst payloadOf reads l id d
    refine ⟨back, run, fun _ => none_back, fun r hr present => ?_⟩
    obtain ⟨d', -, look⟩ := some_back r hr present
    exact ⟨d', look⟩
  remove l id d := by
    obtain ⟨l', run, d', look, -⟩ := assoc_remove residentInst copyInst payloadOf reads l id d
    exact ⟨l', run, d', look⟩
  insert l r d room := by
    obtain ⟨l', run, d', look, -⟩ :=
      assoc_insert residentInst copyInst payloadOf reads l r d room
    exact ⟨l', run, d', look⟩

end StoreProof
