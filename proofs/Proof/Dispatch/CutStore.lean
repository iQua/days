import Proof.Dispatch.HostJoin
import Proof.Dispatch.AttemptSize
import Proof.Trim.Adapter

/-! # The store when a switch cuts a packet

The packet that a switch cuts can still be on its last link: the arrival runs before the
completion of the sender at the same instant. The store then holds the shortened packet
and saves its old size for this one completion. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm

variable {sentBits : SentBits} {x y : Rust} {image : SimulationImage (family (Role HostArm.Kept))}
  {s : MachineState (family (Role HostArm.Kept))}

private theorem one_counts {α : Type} {P : α → Bool} : ∀ {l : List α},
    (∀ (i j : Nat) (a b : α), l[i]? = some a → l[j]? = some b → P a = true → P b = true → i = j) → l.countP P ≤ 1
  | [], _ => Nat.zero_le _
  | a :: l, one => by
    rw [List.countP_cons]
    cases yes : P a with
    | false =>
      simpa using one_counts (l := l) fun i j u v left right pu pv =>
        Nat.succ_inj.mp (one (i + 1) (j + 1) u v left right pu pv)
    | true =>
      have none' : l.countP P = 0 := List.countP_eq_zero.mpr fun u inside pu => by
        obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
        exact absurd (one 0 (i + 1) a u rfl at' yes pu) (by simp)
      simp [none']

private theorem count_ports {T : Type} {rs : List (Row T)} (p : Nat)
    (once : ∀ r ∈ rs, r.committed.Nodup) :
    transmissions rs p = rs.countP (fun r => decide (p ∈ r.committed)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [transmissions_cons, ih (fun a ha => once a (List.mem_cons_of_mem _ ha)), List.countP_cons]
    by_cases mem : p ∈ r.committed
    · rw [List.count_eq_one_of_mem (once r List.mem_cons_self) mem]; simp [mem, Nat.add_comm]
    · rw [List.count_eq_zero_of_not_mem mem]; simp [mem]

/-- **A packet that arrives while an LP still transmits it** has this one transmission, and its completion runs at the
    same instant, before any later event. -/
theorem sole_sender {course : Course} {cut : Option Nat} {e : Event} (owned : ExactStateOwnership image)
    (ids : UniqueNodeIds image) (filled : Filled sentBits image x)
    (read : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role HostArm.Kept) ((hostStorage sentBits).table x)) = some (s.localState m))
    (sound : Sound image s) (on : OnCourse image course s) (flight : InFlight image s)
    (serves : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).committedService,
      ∃ b ∈ s.pending, b.kind = .txComplete ∧ b.target = m.id ∧ b.payload = p)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (arrives : e.kind = .remoteArrival) (data : (image.packetIdentity e.payload).kind = .data)
    (busy : serving (hostStorage sentBits) x e.payload ≠ 0) :
    serving (hostStorage sentBits) x e.payload = 1 ∧ Outstanding s e.payload := by
  have alone : ∀ b ∈ s.pending, ∀ c ∈ s.pending, b.kind = .txComplete → c.kind = .txComplete →
      b.payload = e.payload → c.payload = e.payload → c = b := by
    intro b memB c memC doneB doneC isB isC
    have one := (flight.sibling on least arrives data memB doneB isB).2
    have two := (flight.sibling on least arrives data memC doneC isC).2
    refine sound.alone c memC b memB (.inl ⟨doneC, doneB⟩) ?_ (isC.trans isB.symm)
    rw [← flight.localOrigin c memC doneC, ← flight.localOrigin b memB doneB, one, two]
  -- Each row that transmits the packet belongs to an LP with a pending completion.
  have ends : ∀ (k : NodeKind) (i : Nat) (r : Row (Role HostArm.Kept k)), ((hostStorage sentBits).rows x k)[i]? = some r →
      e.payload ∈ r.committed → ∃ m ∈ image.nodes, m.kind = k ∧ m.stateSlot = i ∧
        ∃ b ∈ s.pending, b.kind = .txComplete ∧ b.target = m.id ∧ b.payload = e.payload := by
    intro k i r there is
    obtain ⟨m, mem, rfl, rfl, _⟩ := filled.at_node owned read there
    refine ⟨m, mem, rfl, rfl, serves m mem _ ?_⟩
    have at' := read m mem
    rw [there] at at'
    rw [← Option.some.inj at']
    exact is
  have copies (k : NodeKind) (r : Row (Role HostArm.Kept k)) (mem : r ∈ (hostStorage sentBits).rows x k) :
      r.committed.Nodup := by
    obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨m, declared, rfl, rfl, _⟩ := filled.at_node owned read there
    have at' := read m declared
    rw [there] at at'
    have once := sound.copies _ declared
    rw [← Option.some.inj at'] at once
    exact (List.nodup_append.mp once).2.1
  have counted : serving (hostStorage sentBits) x e.payload =
      ((hostStorage sentBits).rows x .host).countP (fun r => decide (e.payload ∈ r.committed)) +
      ((hostStorage sentBits).rows x .switch).countP (fun r => decide (e.payload ∈ r.committed)) := by
    rw [serving, count_ports _ (copies .host), count_ports _ (copies .switch)]
  rw [counted] at busy ⊢
  have same : ∀ (k k' : NodeKind) (i i' : Nat) (r : Row (Role HostArm.Kept k)) (r' : Row (Role HostArm.Kept k')),
      ((hostStorage sentBits).rows x k)[i]? = some r → ((hostStorage sentBits).rows x k')[i']? = some r' →
      e.payload ∈ r.committed → e.payload ∈ r'.committed → k = k' ∧ i = i' := by
    intro k k' i i' r r' there there' is is'
    obtain ⟨m, mem, rfl, rfl, b, memB, doneB, homeB, isB⟩ := ends k i r there is
    obtain ⟨m', mem', rfl, rfl, c, memC, doneC, homeC, isC⟩ := ends k' i' r' there' is'
    obtain rfl := alone b memB c memC doneB doneC isB isC
    obtain rfl := List.inj_on_of_nodup_map ids mem mem' (homeB.symm.trans homeC)
    exact ⟨rfl, rfl⟩
  have count : ∀ k, ((hostStorage sentBits).rows x k).countP (fun r => decide (e.payload ∈ r.committed)) ≤ 1 :=
    fun k => one_counts fun i j a b left right pa pb =>
      (same k k i j a b left right (of_decide_eq_true pa) (of_decide_eq_true pb)).2
  have apart : ((hostStorage sentBits).rows x .host).countP (fun r => decide (e.payload ∈ r.committed)) = 0 ∨
      ((hostStorage sentBits).rows x .switch).countP (fun r => decide (e.payload ∈ r.committed)) = 0 := by
    by_contra both
    obtain ⟨one, two⟩ := not_or.mp both
    obtain ⟨r, inside, is⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero one)
    obtain ⟨r', inside', is'⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero two)
    obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨i', there'⟩ := List.mem_iff_getElem?.mp inside'
    exact absurd (same .host .switch i i' r r' there there' (of_decide_eq_true is) (of_decide_eq_true is')).1 nofun
  have host := count .host
  have switch := count .switch
  refine ⟨by omega, ?_⟩
  obtain ⟨k, r, inside, is⟩ : ∃ k, ∃ r ∈ (hostStorage sentBits).rows x k, e.payload ∈ r.committed := by
    by_contra none'
    refine busy (Nat.add_eq_zero_iff.mpr ⟨?_, ?_⟩) <;>
      exact List.countP_eq_zero.mpr fun r inside is => none' ⟨_, r, inside, of_decide_eq_true is⟩
  obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨_, _, _, _, b, mem, done, _, id⟩ := ends k i r there is
  refine ⟨b, mem, done, id, fun c memC doneC isC => alone b mem c memC done doneC id isC, fun t memT => ?_⟩
  have now := (flight.sibling on least arrives data mem done id).1
  rw [now]
  by_cases early : t.key.timeNs ≤ e.key.timeNs
  · exact FelProof.time_le (least.2.2 t memT (due_before least.2.1 early))
  · exact Nat.le_of_not_le early

/-- The packet `d` after a switch with the header size `size` cut it. -/
structure Shortened (net : RustTime.image.SimulationImage) (d d' : RustTime.image.PacketDescriptor) (size : U64) : Prop where
  data : ∃ h last, d.kind = .RoceData h ∧
    d' = { d with size_bytes := size, kind := .RoceTrimmed (QueueRecord.cutHeader h last) }
  /-- Only a pair with selective retransmission has its packets cut. -/
  selective : ¬Edges.Cumulative net d.flow

/-- **The run's name for a cut packet stays.** -/
theorem Shortened.original {net : RustTime.image.SimulationImage} {fits : Facts → Prop} {d d' : RustTime.image.PacketDescriptor}
    {size : U64} (cut : Shortened net d d' size) (attempts : Edges.Attempts net fits)
    (told : Given net (factsOf d) ∨ fits (factsOf d)) : (factsOf d').original net = factsOf d := by
  obtain ⟨⟨h, last, kind, rfl⟩, selective⟩ := cut
  exact original_cut kind (attempts d h kind selective told).1 size last

theorem Shortened.header {net : RustTime.image.SimulationImage} {d d' : RustTime.image.PacketDescriptor}
    {size : U64} (cut : Shortened net d d' size) : kindOf d'.kind = .roceTrimmed := by
  obtain ⟨⟨_, _, _, rfl⟩, _⟩ := cut; rfl

/-- **The sender still transmits the whole packet**, if the store saved its size. -/
theorem Shortened.sends {net : RustTime.image.SimulationImage} {fits : Facts → Prop} {p : Nat}
    {d d' : RustTime.image.PacketDescriptor} {size : U64} (cut : Shortened net d d' size) (attempts : Edges.Attempts net fits)
    (told : Given net (factsOf d) ∨ fits (factsOf d)) (stored : packets y p ≠ none)
    (saves : saved y.packets p = UScalar.cast .U32 d.size_bytes) : transmitted y p d' = d ∧ saved y.packets p ≠ 0#u32 := by
  obtain ⟨⟨h, last, kind, rfl⟩, selective⟩ := cut
  obtain ⟨_, positive, small⟩ := attempts d h kind selective told
  have full : (saved y.packets p).val = d.size_bytes.val := by
    rw [saves, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt small]
  have nz : saved y.packets p ≠ 0#u32 := by
    intro zero
    rw [zero] at full
    simp only [show (0#u32).val = 0 by rfl] at full
    omega
  refine ⟨?_, nz⟩
  unfold transmitted
  cases view : StoreProof.storeView y.packets p with
  | none => exact absurd (by simp [packets, StoreProof.specOf, view]) stored
  | some v =>
    have is : saved y.packets p = v.before_trim := by simp [saved, view]
    rw [is] at full nz
    have wide : UScalar.cast .U64 v.before_trim = d.size_bytes := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, full, Nat.mod_eq_of_lt (by omega)]
    unfold StoreProof.sent
    simp only [ite_eq_right nz, wide, QueueRecord.cutHeader]
    obtain ⟨_, _, _, _, _⟩ := d
    cases kind
    rfl

/-- **`SavedCopies` for an arrival that cuts its packet.** Every other packet is as in `SavedCopies.kept`. -/
theorem SavedCopies.cut {n : NodeDescriptor} {a : Event} {r : TransitionResult (family (Role HostArm.Kept)) n.kind}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop} {size : U64} {t : Trimming}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {d' : RustTime.image.PacketDescriptor}
    (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending)
    (live : a ∈ s.pending) (idle : a.kind ≠ .txComplete)
    (late : ∀ c ∈ r.children, a.key.timeNs ≤ c.key.timeNs)
    (quiet : ∀ c ∈ r.children, c.kind ≠ .txComplete)
    (attempts : Edges.Attempts net fits) (told : Given net (factsOf e.descriptor) ∨ fits (factsOf e.descriptor))
    (was : packets x a.payload = some e) (now : packets y a.payload = some { e with descriptor := d' })
    (shape : Shortened net e.descriptor d' size) (setting : image.trimming = some t)
    (least : size.val = min t.sizeBytes e.descriptor.size_bytes.val)
    (identity : image.packetIdentity a.payload = copyOf a.payload e.descriptor)
    (saves : saved y.packets a.payload = if e.resident.transmitters = 0 then saved x.packets a.payload
      else UScalar.cast .U32 e.descriptor.size_bytes)
    (sole : e.resident.transmitters ≠ 0 → e.resident.transmitters = 1 ∧ Outstanding s a.payload)
    (sends : ∀ b ∈ s.pending, b.kind = .txComplete → b.payload = a.payload → e.resident.transmitters ≠ 0)
    (others : ∀ p, p ≠ a.payload → packets y p ≠ none → saved y.packets p = saved x.packets p)
    (stored : ∀ p e, p ≠ a.payload → packets y p = some e →
      (∃ v, packets x p = some v ∧ Alike e.descriptor v.descriptor ∧
        e.resident.transmitters = v.resident.transmitters) ∨
      (packets x p = none ∧ kindOf e.descriptor.kind ≠ .roceTrimmed ∧
        ∀ b ∈ s.pending, b.kind = .txComplete → b.payload ≠ p)) :
    SavedCopies image y (materializeScalarResult image n a r s) := by
  have old : ∀ b ∈ (materializeScalarResult image n a r s).pending, b.kind = .txComplete → b ∈ s.pending := by
    intro b mem kind
    rcases pending_after canonical b mem with child | prev
    · exact absurd kind (quiet b child)
    · exact prev.1
  have step : ∀ {p}, Outstanding s p → Outstanding (materializeScalarResult image n a r s) p := fun held =>
    held.step canonical live (fun h => idle h.1) late (fun c mem done => absurd done (quiet c mem))
  -- The packet was whole, so no size was saved for it.
  have whole : ¬∃ h, e.descriptor.kind = .RoceTrimmed h := by
    rintro ⟨h, trimmed⟩
    obtain ⟨⟨_, _, kind, _⟩, _⟩ := shape
    rw [trimmed] at kind; cases kind
  have zero : saved x.packets a.payload = 0#u32 := by
    by_contra nz
    exact whole (copies.single _ _ was nz).2.1
  refine ⟨?_, ?_, fun b mem kind => copies.origin b (old b mem kind) kind, ?_⟩
  · intro p v at' nz
    by_cases eq : p = a.payload
    · subst eq
      obtain rfl := Option.some.inj (now.symm.trans at')
      have busy : e.resident.transmitters ≠ 0 := fun none' => nz (by rw [saves, ite_eq_left none', zero])
      exact ⟨(sole busy).1, header_iff.mp shape.header, step (sole busy).2⟩
    · rw [others p eq (by rw [at']; simp)] at nz
      rcases stored p v eq at' with ⟨u, before, alike, count⟩ | ⟨none, _⟩
      · obtain ⟨one, header, due⟩ := copies.single _ _ before nz
        exact ⟨count.trans one, header_iff.mp (alike.kind.trans (header_iff.mpr header)), step due⟩
      · exact absurd (saved_absent none) nz
  · intro b mem kind v at'
    have pending := old b mem kind
    by_cases eq : b.payload = a.payload
    · have busy := sends b pending kind eq
      rw [ite_eq_right busy] at saves
      rw [eq] at at' ⊢
      obtain rfl := Option.some.inj (now.symm.trans at')
      rw [(shape.sends attempts told (by rw [now]; simp) saves).1]
      have before := copies.serving b pending kind e (by rw [eq]; exact was)
      rw [eq, transmitted_zero zero] at before
      exact before
    · rcases stored _ _ eq at' with ⟨u, before, alike, _⟩ | ⟨_, _, free⟩
      · exact (copies.serving b pending kind u before).trans (alike.transmitted_copy (others _ eq (by rw [at']; simp))).symm
      · exact absurd rfl (free b pending kind)
  · intro p v at' marked t' setting'
    by_cases eq : p = a.payload
    · subst eq
      obtain rfl := Option.some.inj (now.symm.trans at')
      obtain rfl := Option.some.inj (setting.symm.trans setting')
      obtain ⟨⟨h, last, kind, rfl⟩, _⟩ := shape
      rw [identity]
      simp only [PacketIdentity.header, copyOf, factsOf, kindOf, least]
    · rcases stored _ _ eq at' with ⟨u, before, alike, _⟩ | ⟨_, plain, _⟩
      · rw [alike.facts] at marked
        rw [copyOf, alike.facts]
        exact copies.header p u before marked t' setting'
      · exact absurd marked plain

/-- The packets in service, as their senders transmit them. -/
def onWire (x : Rust) (busy : List Nat) : List Seen := busy.map fun p => (packets x p).map (active x p)

/-- A new CE bit does not change what the sender transmits. -/
theorem active_marked {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (bit : Bool)
    (lengths : saved y.packets p = saved x.packets p) :
    active y p { e with descriptor := { e.descriptor with ecn_marked := bit } } = active x p e := by
  rw [active_saved, active_saved, transmitted_saved lengths]; rfl

/-- **Nor does a cut**, if the store saved the size. -/
theorem active_cut {net : RustTime.image.SimulationImage} {fits : Facts → Prop} {p : Nat} {size : U64}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {d' : RustTime.image.PacketDescriptor}
    (cut : Shortened net e.descriptor d' size) (attempts : Edges.Attempts net fits)
    (told : Given net (factsOf e.descriptor) ∨ fits (factsOf e.descriptor)) (stored : packets y p ≠ none)
    (saves : saved y.packets p = UScalar.cast .U32 e.descriptor.size_bytes) :
    active y p { e with descriptor := d' } = active x p e := by
  have whole : transmitted x p e.descriptor = e.descriptor := by
    obtain ⟨⟨h, _, kind, _⟩, _⟩ := cut
    unfold transmitted StoreProof.sent
    split
    · rename_i _ _ trimmed; rw [kind] at trimmed; cases trimmed
    · rfl
  simp only [active, (cut.sends attempts told stored saves).1, whole]

/-- A packet of a queue has its own number in the store, and so has a packet in service. -/
theorem onWire_named {busy : List Nat} (named : (onWire x busy).map (fun v => v.map fun y => y.2.id.val) = busy.map some) :
    (busy.map fun p => ((packets x p).map resident).map Resident.seen).map (fun v => v.map fun y => y.2.id.val) = busy.map some := by
  rw [← named]
  simp only [onWire, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp]
  cases packets x p with
  | none => rfl
  | some e =>
    simp only [Option.map_some, active, resident, Resident.seen, transmitted_id]

end DispatchProof.SwitchArm
