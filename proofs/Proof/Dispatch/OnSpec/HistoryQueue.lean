import Proof.Dispatch.OnSpec.PortControl
import Proof.Dispatch.OnSpec.HistoryPacket

/-! # The packets of a history at a switch

These transfer rules do not inspect a sender. A switch can erase the
mark stored separately by the network and replace data by its cut header.
This suffices for every port, including PFC and credit ports. -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly SwitchArrive SwitchReady

variable {W : image.PacketDescriptor → Prop} {kept : SwitchArm.Kept} {wake idle : Bool} {waiting : List Seen}
    {where_ : Option Content} {a : Raw} {seq : U64} {l : Landing SwitchArm.Kept} {via : Paths}

structure AtQueue (W : image.PacketDescriptor → Prop) : Prop where
  plain : ∀ {d}, W d → W {d with ecn_marked := false}
  cut : ∀ {d} net link size, W d → W {reshaped net link d size with ecn_marked := false}

def Shows (W : image.PacketDescriptor → Prop) (seen : Seen) : Prop :=
  ∀ time d, seen = some (time, d) → W d

theorem Shows.plain {j : Nat} (good : AtQueue W) (old : Shows W where_)
    (call : arrivalAt j kept wake idle waiting where_ a seq = some l) : Shows W l.seen := by
  unfold arrivalAt at call
  split at call
  · rename_i time packet _ _
    have ok := old time packet rfl
    split at call
    · dsimp only at call
      split at call
      · cases call
      · cases call
        rintro _ _ eq
        cases eq
        exact good.cut _ _ _ ok
      · split at call
        · split at call
          · cases call; rintro _ _ eq; cases eq; exact good.plain ok
          · cases call
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
          intro _ _ eq; cases eq
    · cases call
  · cases call

theorem Shows.credit (good : AtQueue W) (old : Shows W where_)
    (call : creditedArrival via kept wake idle waiting where_ a seq = some l) : Shows W l.seen := by
  unfold creditedArrival at call
  split at call
  · rename_i time packet _ _
    have ok := old time packet rfl
    split at call
    · split at call
      · cases call
      · split at call
        · split at call
          · cases call; rintro _ _ eq; cases eq; exact good.plain ok
          · cases call
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
          intro _ _ eq; cases eq
    · cases call
  · cases call

theorem Shows.pfc {j : Nat} {qs : List image.SwitchQueueState} (good : AtQueue W) (old : Shows W where_)
    (call : meteredArrivalAt j qs via kept wake idle waiting where_ a seq = some l) : Shows W l.seen := by
  unfold meteredArrivalAt at call
  split at call
  · rename_i time packet _ _
    have ok := old time packet rfl
    split at call
    · split at call
      · cases call
      · split at call
        · cases call
        · split at call
          · dsimp only at call
            split at call
            · cases call; rintro _ _ eq; cases eq; exact good.plain ok
            · cases call
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
            intro _ _ eq; cases eq
    · cases call
  · cases call

theorem Shows.lands {content : Sent} {carried : Carried} {input : RoleState Rows .switch} (good : AtQueue W)
    (old : Shows W (content a.payload.val a.target.val))
    (call : landings via content carried .switch input a seq = some l) : Shows W l.seen := by
  simp only [landings] at call
  split at call
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := pause_effect call
    intro _ _ eq; cases eq
  · simp only [repays] at call
    split at call
    · split at call
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
        intro _ _ eq; cases eq
      · cases call
    · cases call
  · obtain ⟨b, joined, rfl⟩ := Option.map_eq_some_iff.mp call
    have eq : (b.bring a.payload.val (carried a.payload.val a.target.val)).seen = b.seen := by unfold Landing.bring; split <;> rfl
    rw [eq]
    unfold queueing at joined
    split at joined
    · exact old.credit good joined
    · split at joined
      · exact old.pfc good joined
      · exact old.plain good joined

theorem Shows.landsAt {content : Sent} {carried : Carried} {input : RoleState Rows .switch}
    {slot : Raw → Nat} (good : AtQueue W) (old : Shows W (content a.payload.val a.target.val))
    (call : landingsAt via content carried slot .switch input a seq = some l) : Shows W l.seen := by
  simp only [landingsAt] at call
  split at call
  · exact old.lands good call
  · obtain ⟨p, _, call⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨b, joined, rfl⟩ := Option.map_eq_some_iff.mp call
    have seen : Shows W b.seen := by
      simp only [gateAt] at joined
      split at joined
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := pause_effect joined
        intro _ _ eq; cases eq
      · unfold queueingAt at joined
        split at joined
        · exact old.pfc good joined
        · exact old.plain good joined
    unfold Landing.bring
    split <;> exact seen

end DispatchProof.OnSpec.History
