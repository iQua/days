import Proof.Dispatch.SavedWrites
import Proof.Dispatch.SwiftRoutes

/-! # The time stamp of a Swift packet that leaves a host

When the transmitter of a host starts to send a Swift packet, `stamp_swift_tx_ready` writes the
time into the header: `t1_ns` of data, and the departure time of an answer. `stamp_left` says
that this is all that it changes in the run, apart from the copy among the recorded packets. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The header with the departure time that `swift::stamp_data_departure` or
    `swift::stamp_feedback_departure` writes. Other packets have no such field. -/
def departedAt (now : U64) : image.PacketKind → image.PacketKind
  | .SwiftData h => match (swift.stamp_data_departure h now).match with | .ok (.Ok h') => .SwiftData h' | _ => .SwiftData h
  | .SwiftAck h => match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => .SwiftAck h' | _ => .SwiftAck h
  | .SwiftNack h => match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => .SwiftNack h' | _ => .SwiftNack h
  | .SwiftResourceNack h =>
    match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => .SwiftResourceNack h' | _ => .SwiftResourceNack h
  | .FalconAck h =>
    match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => .FalconAck h' | _ => .FalconAck h
  | .FalconExtendedAck h =>
    match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => .FalconExtendedAck h' | _ => .FalconExtendedAck h
  | .FalconNack h =>
    match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => .FalconNack h' | _ => .FalconNack h
  | k => k

/-- **The packet with its departure time.** -/
def stamped (now : U64) (d : image.PacketDescriptor) : image.PacketDescriptor := { d with kind := departedAt now d.kind }

theorem stamped_alike (now : U64) (d : image.PacketDescriptor) : Alike (stamped now d) d := by
  obtain ⟨id, flow, size, ecn, kind⟩ := d
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases kind <;> simp only [stamped, departedAt] <;> split <;> rfl

theorem stamp_header {d d' : image.PacketDescriptor} {node : event.NodeId} {now : U64}
    (run : scalar.swift.stamp_tx_ready d node now = ok (.Ok (), d')) : d' = stamped now d := by
  obtain ⟨id, flow, size, ecn, kind⟩ := d
  unfold scalar.swift.stamp_tx_ready at run
  cases kind <;> dsimp only at run
  case SwiftData h | SwiftAck h | SwiftNack h | SwiftResourceNack h | FalconAck h | FalconExtendedAck h | FalconNack h =>
    obtain ⟨r, ran, run⟩ := bound run
    cases r with
    | Ok h' =>
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
      cases same run
      simp only [stamped, departedAt, ran]; rfl
    | Err e =>
      obtain ⟨r1, mapped, run⟩ := bound run
      simp only [core.result.Result.map_err] at mapped
      obtain ⟨_, _, mapped⟩ := bound mapped
      cases same mapped
      simp at run
  all_goals cases same run; rfl

/-- **What the stamp does to the run.** -/
structure StampLeft (x y : Rust) (p : Nat) (now : U64) : Prop where
  alone : ∃ ps observed, y = { x with packets := ps, observed_packets := observed }
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  lengths : SwitchArm.saved y.packets = SwitchArm.saved x.packets
  entry : ∃ e, packets x p = some e ∧
    packets y = (fun q => if q = p then some { e with descriptor := stamped now e.descriptor } else packets x q) ∧
    Restamped x.observed_packets y.observed_packets p (stamped now e.descriptor)

theorem stamp_left {x y : Rust} {node : event.NodeId} {payload : event.PayloadId} {now : U64}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.stamp_swift_tx_ready x node payload now = ok (.Ok (), y)) :
    StampLeft x y payload.val now := by
  unfold scalar.host.TransitionState.stamp_swift_tx_ready at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  obtain ⟨back', read', _, write⟩ := StoreProof.packet_store_ops.get_mut x.packets payload inv
  change packet_store.PacketStore.get_mut _ _ x.packets payload = _ at read'
  rw [read] at read'
  obtain ⟨found, rfl⟩ := Prod.mk.inj (same read')
  cases o with
  | none => cases same run
  | some r =>
  have here : StoreProof.storeView x.packets payload.val = some r := found.symm
  have key := StoreProof.packet_store_ops.keys _ inv _ _ here
  -- The write of a descriptor with the id of the old one.
  have wrote : ∀ observed, Restamped x.observed_packets observed payload.val (stamped now r.descriptor) → StampLeft x { x with
      packets := back (some { r with descriptor := stamped now r.descriptor }), observed_packets := observed } payload.val now := by
    intro observed kept'
    obtain ⟨kept, view⟩ := write { r with descriptor := stamped now r.descriptor }
      (UScalar.eq_of_val_eq key) (by rw [here]; simp)
    refine ⟨⟨_, _, rfl⟩, kept, SwitchArm.saved_put view (by simp [SwitchArm.saved, here]), StoreProof.entryOf r, by simp [packets, StoreProof.specOf, here], ?_, kept'⟩
    funext k
    simp only [packets, StoreProof.specOf, view, StoreSpec.Map.put]
    split <;> rfl
  obtain ⟨⟨kind, b⟩, test, run⟩ := bound run
  have eq : kind = r.descriptor.kind ∧ (b = false → departedAt now r.descriptor.kind = r.descriptor.kind) := by
    cases k : r.descriptor.kind <;> rw [k] at test <;> cases same test <;> exact ⟨rfl, fun off => by first | rfl | cases off⟩
  obtain ⟨rfl, plain⟩ := eq
  dsimp only at run
  cases b with
  | false =>
    cases same run
    have := wrote x.observed_packets fun _ => .inl rfl
    rwa [show stamped now r.descriptor = r.descriptor by simp only [stamped, plain rfl]] at this
  | true =>
    obtain ⟨⟨res, d⟩, stamp, run⟩ := bound run
    cases res with
    | Err e => simp at run
    | Ok _ =>
    obtain rfl := stamp_header stamp
    obtain ⟨_, again, run⟩ := bound run
    cases same again
    obtain ⟨full, _, run⟩ := bound run
    cases full with
    | false => cases same run; exact wrote _ fun _ => .inl rfl
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨o, back1⟩, read1, run⟩ := bound run
      obtain ⟨found', absent, put⟩ := retained_mut read1
      cases o with
      | none => cases same run; exact wrote _ fun i => .inl (congrFun (absent rfl) i)
      | some observed =>
        cases same run
        refine wrote _ fun i => ?_
        rw [put _ (by simp) i]
        split
        · next here =>
          obtain rfl : i = payload := UScalar.eq_of_val_eq here
          exact .inr ⟨rfl, observed, found'.symm, rfl⟩
        · exact .inl rfl

end DispatchProof.HostArm
