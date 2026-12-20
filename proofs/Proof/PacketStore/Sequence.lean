import Proof.PacketStore.Store

/-! # Every operation sequence

A store meeting `StoreOps` answers every operation as the finite map does, so a sequence of
operations from a state answers as the map's run from that state's view (`run_spec`). The
shipped packet store (from `new`) and the association list (the reference, from an empty
list) therefore give equal answers to every sequence of lookups, payload-keeping updates,
insertions and removals (`shipped_eq_reference`), for fewer than `2^30` insertions. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- An operation on the resident packets. `update` reads a payload's packet and writes `f` of
it back through `get_mut`. -/
inductive Op
  | contains (id : event.PayloadId)
  | update (id : event.PayloadId) (f : scalar.ResidentPacket → scalar.ResidentPacket)
  | insert (r : scalar.ResidentPacket)
  | remove (id : event.PayloadId)

inductive Out
  | flag (b : Bool)
  | packet (o : Option scalar.ResidentPacket)

/-- One operation on a store, through the shipped `Store` interface. -/
def step {T : Type} (ops : scalar.residency.Store T) : Op → T → Result (Out × T)
  | .contains id, t => do
    let b ← ops.contains t id
    ok (.flag b, t)
  | .update id f, t => do
    let (o, back) ← ops.get_mut t id
    ok (.packet o, back (o.map f))
  | .insert r, t => do
    let (o, t') ← ops.insert t r
    ok (.packet o, t')
  | .remove id, t => do
    let (o, t') ← ops.remove t id
    ok (.packet o, t')

def run {T : Type} (ops : scalar.residency.Store T) : List Op → T → Result (List Out × T)
  | [], t => ok ([], t)
  | op :: rest, t => do
    let (o, t1) ← step ops op t
    let (os, t2) ← run ops rest t1
    ok (o :: os, t2)

/-- The map's answer to one operation. -/
def specStep : Op → StoreSpec.Map scalar.ResidentPacket →
    Out × StoreSpec.Map scalar.ResidentPacket
  | .contains id, m => (.flag (m id.val).isSome, m)
  | .update id f, m => (.packet (m id.val),
      match m id.val with
      | some r => m.put id.val (f r)
      | none => m)
  | .insert r, m => (.packet (m r.descriptor.id.val), m.put r.descriptor.id.val r)
  | .remove id, m => (.packet (m id.val), m.erase id.val)

def specRun : List Op → StoreSpec.Map scalar.ResidentPacket →
    List Out × StoreSpec.Map scalar.ResidentPacket
  | [], m => ([], m)
  | op :: rest, m =>
    let (o, m1) := specStep op m
    let (os, m2) := specRun rest m1
    (o :: os, m2)

/-- Updates keep the packet's payload. -/
def Keeps : Op → Prop
  | .update _ f => ∀ r, (f r).descriptor.id = r.descriptor.id
  | _ => True

def inserts : List Op → Nat
  | [] => 0
  | .insert _ :: rest => inserts rest + 1
  | _ :: rest => inserts rest

/-- How the number of stored packets moves. -/
structure Sized {T : Type} (ops : scalar.residency.Store T)
    (view : T → StoreSpec.Map scalar.ResidentPacket) (inv room : T → Prop) (size : T → Nat) :
    Prop where
  get_mut : ∀ t id, inv t → ∀ o back, ops.get_mut t id = ok (o, back) →
    ∀ r, r.descriptor.id = id → view t id.val ≠ none → size (back (some r)) = size t
  insert : ∀ t r, inv t → (view t r.descriptor.id.val = none → room t) →
    ∀ o t', ops.insert t r = ok (o, t') → size t' ≤ size t + 1
  remove : ∀ t id, inv t → ∀ o t', ops.remove t id = ok (o, t') → size t' ≤ size t

theorem run_spec {T : Type} {ops : scalar.residency.Store T}
    {view : T → StoreSpec.Map scalar.ResidentPacket} {inv room : T → Prop} {size : T → Nat}
    (S : StoreOps ops view inv room) (Z : Sized ops view inv room size) (N : Nat)
    (rooms : ∀ t, inv t → size t < N → room t) :
    ∀ (l : List Op) (t : T), inv t → (∀ op ∈ l, Keeps op) → size t + inserts l ≤ N →
      ∃ t', run ops l t = ok ((specRun l (view t)).1, t') ∧ inv t' ∧
        view t' = (specRun l (view t)).2
  | [], t, it, _, _ => ⟨t, rfl, it, rfl⟩
  | op :: rest, t, it, keeps, fit => by
    have krest : ∀ op ∈ rest, Keeps op := fun o h => keeps o (List.mem_cons_of_mem _ h)
    -- One step, then the rest.
    have one : ∃ t1, step ops op t = ok ((specStep op (view t)).1, t1) ∧ inv t1 ∧
        view t1 = (specStep op (view t)).2 ∧ size t1 + inserts rest ≤ N := by
      cases op with
      | contains id =>
        refine ⟨t, by simp [step, S.contains t id it, specStep], it, rfl, ?_⟩
        simpa [inserts] using fit
      | update id f =>
        obtain ⟨back, gm, nb, sb⟩ := S.get_mut t id it
        have sz := Z.get_mut t id it _ _ gm
        cases hv : view t id.val with
        | none =>
          refine ⟨t, by simp [step, gm, hv, nb hv, specStep], it, by simp [specStep, hv], ?_⟩
          simpa [inserts] using fit
        | some r =>
          have key : r.descriptor.id = id := UScalar.eq_of_val_eq (S.keys t it id.val r hv)
          have kf : (f r).descriptor.id = id := by
            rw [show (f r).descriptor.id = r.descriptor.id from keeps _ List.mem_cons_self r, key]
          obtain ⟨i1, v1⟩ := sb (f r) kf (by simp [hv])
          refine ⟨back (some (f r)), by simp [step, gm, hv, specStep], i1,
            by simp [specStep, hv, v1], ?_⟩
          rw [sz (f r) kf (by simp [hv])]; simpa [inserts] using fit
      | insert r =>
        have rm : view t r.descriptor.id.val = none → room t := fun _ =>
          rooms t it (by simp [inserts] at fit; omega)
        obtain ⟨t1, ins, i1, v1⟩ := S.insert t r it rm
        have sz := Z.insert t r it rm _ _ ins
        refine ⟨t1, by simp [step, ins, specStep], i1, by simp [specStep, v1], ?_⟩
        simp [inserts] at fit; omega
      | remove id =>
        obtain ⟨t1, rm, i1, v1⟩ := S.remove t id it
        have sz := Z.remove t id it _ _ rm
        refine ⟨t1, by simp [step, rm, specStep], i1, by simp [specStep, v1], ?_⟩
        have : inserts (Op.remove id :: rest) = inserts rest := rfl
        omega
    obtain ⟨t1, st, i1, v1, fit1⟩ := one
    obtain ⟨t2, rn, i2, v2⟩ := run_spec S Z N rooms rest t1 i1 krest fit1
    rw [v1] at rn v2
    refine ⟨t2, ?_, i2, ?_⟩
    · simp only [run, st, bind_ok]
      show (do let (os, t2) ← run ops rest t1; ok ((specStep op (view t)).1 :: os, t2)) = _
      simp [rn, specRun]
    · simp only [specRun, v2]

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem shipped_sized :
    Sized shippedStore storeView (StoreInv payloadOf) storeRoom storeSize where
  get_mut t id it o back gm r hr present := by
    obtain ⟨back', run, -, sb⟩ := store_get_mut residentInst copyInst payloadOf reads t it id
    have : back = back' := by
      have := gm.symm.trans run
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst this
    rw [storeView_eq] at present
    exact (sb r hr present).2.2
  insert t r it room o t' ins := by
    obtain ⟨t'', run, -, -, sz⟩ := store_insert residentInst copyInst payloadOf reads t it r
      (fun h => (storeRoom_eq t).mp (room (by rw [storeView_eq]; exact h)))
    have : t' = t'' := by
      have := ins.symm.trans run
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst this; exact sz
  remove t id it o t' rm := by
    obtain ⟨t'', run, -, -, sz⟩ := store_remove residentInst copyInst payloadOf reads t it id
    have : t' = t'' := by
      have := rm.symm.trans run
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst this; exact sz

end StoreProof

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem assoc_sized :
    Sized assocStore (fun l => lookup payloadOf l.val) (fun l => Distinct payloadOf l.val)
      (fun l => l.val.length < Usize.max) (fun l => l.val.length) where
  get_mut l id d o back gm r hr present := by
    obtain ⟨back', run, -, sb⟩ := assoc_get_mut residentInst copyInst payloadOf reads l id d
    have : back = back' := by
      have := gm.symm.trans run
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst this
    exact (sb r hr present).2.1
  insert l r d room o l' ins := by
    obtain ⟨l'', run, -, -, len⟩ := assoc_insert residentInst copyInst payloadOf reads l r d room
    have : l' = l'' := by
      have := ins.symm.trans run
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst this; rw [len]; split <;> omega
  remove l id d o l' rm := by
    obtain ⟨l'', run, -, -, len⟩ := assoc_remove residentInst copyInst payloadOf reads l id d
    have : l' = l'' := by
      have := rm.symm.trans run
      simp only [ok.injEq, Prod.mk.injEq] at this
      exact this.2
    subst this; rw [len]; omega

/-- **The shipped store equals the reference.** From `new` and from an empty association list,
every sequence of lookups, payload-keeping updates, insertions and removals with fewer than
`2^30` insertions gives the same answers, which are the finite map's, and leaves stores with
the same map. -/
theorem shipped_eq_reference (l : List Op) (keeps : ∀ op ∈ l, Keeps op)
    (few : inserts l < 2 ^ 30) :
    ∃ t a, run shippedStore l (.Small (alloc.vec.Vec.new _)) =
        ok ((specRun l StoreSpec.Map.empty).1, t) ∧
      run assocStore l (alloc.vec.Vec.new _) = ok ((specRun l StoreSpec.Map.empty).1, a) ∧
      storeView t = lookup payloadOf a.val ∧
      storeView t = (specRun l StoreSpec.Map.empty).2 := by
  obtain ⟨t, rt, -, vt⟩ := run_spec packet_store_ops shipped_sized (2 ^ 30)
    (fun t _ small => by cases t <;> simp_all [storeRoom, storeSize]) l
    (.Small (alloc.vec.Vec.new _)) ⟨by simp [Distinct], by simp⟩ keeps (by simp [storeSize]; omega)
  obtain ⟨a, ra, -, va⟩ := run_spec assoc_ops assoc_sized (2 ^ 30)
    (fun l _ small => by scalar_tac) l (alloc.vec.Vec.new _) (by simp [Distinct]) keeps
    (by simp; omega)
  have e1 : storeView (.Small (alloc.vec.Vec.new scalar.ResidentPacket)) = StoreSpec.Map.empty :=
    new_store.2
  have e2 : lookup payloadOf (alloc.vec.Vec.new scalar.ResidentPacket).val = StoreSpec.Map.empty := by
    funext k; simp [lookup, StoreSpec.Map.empty]
  rw [e1] at rt vt; rw [e2] at ra va
  exact ⟨t, a, rt, ra, by rw [vt, va], vt⟩

end StoreProof
