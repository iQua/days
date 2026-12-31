import Proof.Dispatch.Facts
import Proof.Dispatch.SavedWrites
import Proof.Dispatch.SwitchArm

/-! # The departure of an NSCC acknowledgment

The clock is written after taking the packet out of the host queue and before the
first hop. In Full mode the retained packet sees this write as well. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- A start adds one transmission to the packet's entry and changes nothing else. -/
theorem begun {x y : Rust} {node : event.NodeId} {payload : event.PayloadId}
    {packet : image.PacketDescriptor} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.start_transmission x node payload = ok (.Ok packet, y)) :
    ∃ e, packets x payload.val = some e ∧ packet = e.descriptor ∧ packet.id = payload ∧
      (∃ ps, y = { x with packets := ps }) ∧ StoreProof.StoreInv StoreProof.payloadOf y.packets ∧
      packets y = fun p => if p = payload.val then
        some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
        else packets x p := by
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  obtain ⟨inv, spec, named⟩ := DispatchProof.Host.start store step
  unfold StoreSpec.start at spec
  cases entry : packets x payload.val with
  | none => simp only [packets] at entry; rw [entry] at spec; simp at spec
  | some e =>
    have entry' := entry
    simp only [packets] at entry'
    rw [entry'] at spec
    dsimp only at spec
    split at spec
    · cases spec
    · obtain ⟨rfl, view⟩ := Prod.mk.inj (Except.ok.inj spec)
      refine ⟨e, rfl, rfl, named, ⟨_, rfl⟩, inv, ?_⟩
      funext p
      simp only [packets, ← view, StoreSpec.Map.put, QueueSpec.Resident.start]

/-- The host tests for a selective table anywhere in the image before inspecting a header. -/
def selectiveOn (net : image.SimulationImage) : Bool := net.host_states.val.any (·.roce_selective.isSome)

def nsccKind (on : Bool) (now : U64) : image.PacketKind → image.PacketKind
  | .RoceNsccAck h =>
    if on then
      match (h.depart now).match with
      | .ok (some h') => .RoceNsccAck h'
      | _ => .RoceNsccAck h
    else .RoceNsccAck h
  | k => k

def nsccWrite (on : Bool) (now : U64) (d : image.PacketDescriptor) : image.PacketDescriptor :=
  { d with kind := nsccKind on now d.kind }

theorem nscc_alike (on : Bool) (now : U64) (d : image.PacketDescriptor) : Alike (nsccWrite on now d) d := by
  obtain ⟨id, flow, size, bit, kind⟩ := d
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases kind <;> try rfl
  all_goals simp only [nsccWrite, nsccKind]; split <;> first | rfl | (split <;> rfl)

theorem nscc_untouched {on : Bool} {now : U64} {d : image.PacketDescriptor}
    (off : nsccAck on d.kind = false) : nsccWrite on now d = d := by
  obtain ⟨id, flow, size, bit, kind⟩ := d
  cases kind <;> first | rfl | (cases on <;> first | rfl | cases off)

def nsccNotes (on : Bool) (now : U64) (d : image.PacketDescriptor) : List Ledger.Entry :=
  if nsccAck on d.kind then [.noted (nsccWrite on now d)] else []

/-- The header and the observation of the one packet in service. -/
structure AfterStamp (on : Bool) (now : U64) (left : Option Nat) (x y : Rust) : Prop where
  alone : ∃ ps observed, y = { x with packets := ps, observed_packets := observed }
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  table : packets y = fun q => (packets x q).map fun e =>
    if left = some q then { e with descriptor := nsccWrite on now e.descriptor } else e
  lengths : saved y.packets = saved x.packets
  idle : left = none → y = x
  action : ∀ {p e}, left = some p → packets x p = some e →
    (nsccAck on e.descriptor.kind = false → y = x) ∧
    (∀ h, e.descriptor.kind = .RoceNsccAck h → on = true → ∃ h', h.depart now = ok (some h')) ∧
    Completion.Wrote (nsccNotes on now e.descriptor) x y

variable {x y : Rust} {on : Bool} {now : U64} {left : Option Nat}

/-- Moving the stamp past the service's host and side-table writes. -/
theorem AfterStamp.frame {z w : Rust} (h : AfterStamp on now left x y)
    (ps : z.packets = x.packets) (obs : z.observed_packets = x.observed_packets)
    (done : w = { z with packets := y.packets, observed_packets := y.observed_packets })
    (before : ledger x = ledger z) (after : ledger w = ledger y) : AfterStamp on now left z w := by
  have same' : y = x → w = z := fun eq => by rw [done, eq, ← ps, ← obs]
  refine ⟨⟨_, _, done⟩, by rw [done]; exact h.store, ?_, ?_, fun off => same' (h.idle off), ?_⟩
  · rw [done]; simpa only [packets, ps] using h.table
  · rw [done, ps]; exact h.lengths
  · intro p e is stored
    obtain ⟨off, stamped, noted⟩ := h.action is (by simpa only [packets, ps] using stored : packets x p = some e)
    exact ⟨fun no => same' (off no), stamped, noted.frame before after⟩

theorem AfterStamp.empty (on : Bool) (now : U64) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) :
    AfterStamp on now none x x :=
  ⟨⟨_, _, rfl⟩, store, by funext q; simp, rfl, fun _ => rfl, fun h => by cases h⟩

private theorem unchanged_start {p : Nat} {e : StoreSpec.Entry image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (here : packets x p = some e)
    (off : nsccAck on e.descriptor.kind = false) : AfterStamp on now (some p) x x := by
  refine ⟨⟨_, _, rfl⟩, store, ?_, rfl, fun _ => rfl, ?_⟩
  · funext q
    by_cases eq : p = q
    · subst q; simp only [here, Option.map_some, ite_true, nscc_untouched off]
    · simp [eq]
  · rintro p' e' eq stored
    cases eq
    obtain rfl := Option.some.inj (here.symm.trans stored)
    refine ⟨fun _ => rfl, fun h k enabled => ?_, ?_⟩
    · rw [k, enabled] at off; cases off
    · rw [nsccNotes, ite_eq_right (by rw [off]; decide)]
      exact .refl _

private theorem stamp_store {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {r : scalar.ResidentPacket} {back} {h h' : nscc.RoceNsccAckHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (here : packets x payload.val = some e)
    (kind : e.descriptor.kind = .RoceNsccAck h) (stamp : h.depart now = ok (some h'))
    (read : packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets payload = ok (some r, back))
    (obs : ∃ m, y = { x with
        packets := back (some { r with descriptor := { e.descriptor with kind := .RoceNsccAck h' } }),
        observed_packets := m })
    (note : Completion.Wrote [.noted { e.descriptor with kind := .RoceNsccAck h' }] x y) :
    AfterStamp true now (some payload.val) x y := by
  obtain ⟨back', read', _, write⟩ := StoreProof.packet_store_ops.get_mut x.packets payload store
  change packet_store.PacketStore.get_mut _ _ x.packets payload = _ at read'
  rw [read] at read'
  obtain ⟨found, rfl⟩ := Prod.mk.inj (same read')
  have entry : StoreProof.storeView x.packets payload.val = some r := found.symm
  have key := StoreProof.packet_store_ops.keys _ store _ _ entry
  obtain rfl : e = StoreProof.entryOf r := by simpa only [packets, StoreProof.specOf, entry, Option.map_some, Option.some.injEq] using here.symm
  obtain ⟨m, rfl⟩ := obs
  have is : nsccWrite true now (StoreProof.entryOf r).descriptor =
      { (StoreProof.entryOf r).descriptor with kind := .RoceNsccAck h' } := by
    simp only [nsccWrite, kind, nsccKind, ite_true, stamp]; rfl
  obtain ⟨kept, view⟩ := write { r with descriptor := { (StoreProof.entryOf r).descriptor with kind := .RoceNsccAck h' } }
    (UScalar.eq_of_val_eq key) (by rw [entry]; simp)
  refine ⟨⟨_, _, rfl⟩, kept, ?_, saved_put view (by simp [saved, entry]), nofun, ?_⟩
  · funext q
    by_cases eq : q = payload.val
    · subst q
      simp only [packets, StoreProof.specOf, view, StoreSpec.Map.put, ite_true, Option.map_some, entry, is]
      rfl
    · simp [packets, StoreProof.specOf, view, StoreSpec.Map.put, eq, Ne.symm eq, Function.comp_def]
  · rintro p e eq stored
    cases eq
    cases Option.some.inj (stored.symm.trans here)
    refine ⟨fun off => (by rw [kind] at off; cases off), fun k nameEq _ => ?_, ?_⟩
    · cases kind.symm.trans nameEq; exact ⟨_, stamp⟩
    · rw [nsccNotes, ite_eq_left (by rw [kind]; rfl), is]; exact note

/-- On success, start the transmission in the store, then stamp the one header. -/
theorem host_start {payload : event.PayloadId} {node : event.NodeId} {packet : image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.start_host_transmission x node payload now = ok (.Ok packet, y)) :
    ∃ z d, scalar.TransitionState.start_transmission x node payload = ok (.Ok d, z) ∧
      packet = nsccWrite x.has_selective_roce now d ∧ AfterStamp x.has_selective_roce now (some payload.val) z y := by
  unfold scalar.host.TransitionState.start_host_transmission at run
  obtain ⟨⟨r, z⟩, start, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  obtain ⟨e, _, rfl, _, ⟨ps, rfl⟩, kept, table⟩ := begun store start
  let z : Rust := { x with packets := ps }
  let current := { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
  have here : packets z payload.val = some current := by simp only [show packets z = _ from table, ite_true]; rfl
  refine ⟨z, e.descriptor, start, ?_⟩
  have plain (same : (.Ok e.descriptor, z) = ((.Ok packet : core.result.Result _ scalar.ExecutionError), y))
      (off : nsccAck x.has_selective_roce e.descriptor.kind = false) :
      packet = nsccWrite x.has_selective_roce now e.descriptor ∧
      AfterStamp x.has_selective_roce now (some payload.val) z y := by
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    rw [← same.1, ← same.2]
    exact ⟨(nscc_untouched off).symm, unchanged_start kept here off⟩
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  case isFalse off =>
    apply plain (same run)
    change ¬x.has_selective_roce = true at off
    cases e.descriptor.kind <;> first | rfl | exact Bool.eq_false_iff.mpr off
  case isTrue enabled =>
    change x.has_selective_roce = true at enabled
    cases kind : e.descriptor.kind <;> simp only [kind] at run <;>
      try exact plain (same run) (by rw [kind]; rfl)
    rename_i h
    obtain ⟨o, stamp, run⟩ := bound run
    cases o with
    | none => cases same run
    | some header =>
    obtain ⟨⟨o, back⟩, read, run⟩ := bound run
    cases o with
    | none => cases same run
    | some v =>
    obtain ⟨full, mode, run⟩ := bound run
    have full_eq : full = (ledger z).full := by
      change scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq x.observation_mode .Full = ok full at mode
      cases mode' : x.observation_mode <;>
        simp [mode', z, ledger, scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq,
          scalar.ObservationMode.read_discriminant] at mode ⊢ <;> subst full <;> rfl
    have is : { e.descriptor with kind := image.PacketKind.RoceNsccAck header } =
        nsccWrite x.has_selective_roce now e.descriptor := by
      simp only [nsccWrite, enabled, kind, nsccKind, ite_true, stamp]; rfl
    cases full with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      cases same run
      refine ⟨is, ?_⟩
      nth_rw 1 [enabled]
      refine stamp_store kept here kind stamp read ⟨x.observed_packets, rfl⟩ (noted_wrote ?_ ?_)
      · rw [ite_eq_right (by rw [← full_eq]; decide)]; rfl
      · rw [← full_eq]; nofun
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨r, z'⟩, observe, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
      cases u
      simp only [uncurry, bind_ok] at run
      cases same run
      obtain ⟨valid, noted⟩ := observed_ledger observe
      obtain ⟨m, eq⟩ := observed_packets observe
      refine ⟨is, ?_⟩
      rw [enabled]
      exact stamp_store kept here kind stamp read ⟨m, eq⟩
        (noted_wrote (by rw [ite_eq_left full_eq.symm]; exact noted) (fun _ => valid))

end DispatchProof.HostArm
