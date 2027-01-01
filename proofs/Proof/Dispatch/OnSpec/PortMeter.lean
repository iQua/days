import Proof.Dispatch.OnSpec.PortArrival
import Proof.Dispatch.OnSpec.PortControl
import Proof.Dispatch.OnSpec.SwitchPfc
import Proof.Dispatch.ThresholdTag

/-! # The selected monitor satisfies the threshold rule

The queue number distinguishes trace rows. Retag the local observation
to use the one-port refinement, keeping the choice, proposed frame and
entire resulting monitor table. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly PfcControl

variable {p p' : image.PfcQueueState} {a : Raw} {packet : image.PacketDescriptor}
    {lane : Usize} {incoming : Option event.LinkId} {tag : U64} {d : Option QueueSpec.Action}
    {choice : Option scalar.QueueAdmissionAction} {signals : Threshold.Signals}

theorem gauge_tag (run : gauge p a packet lane incoming d tag = some (choice, signals, p')) :
    gauge p a packet lane incoming d = some (choice, tagged 0#u64 signals, p') := by
  unfold gauge at run ⊢
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run ⊢
  obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
  obtain ⟨t, trig, run⟩ := bound run
  cases same trig
  obtain ⟨⟨r, watch'⟩, granted, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok u =>
  obtain ⟨c, u⟩ := u
  cases same run
  have local' := arrival_tag granted 0#u64
  simp only [scalar.pfc.egress.trigger] at local' ⊢
  simp only [look, bind_ok, uncurry, local', ControlFrame.result_ok, Option.join_some]

theorem gauge_at (good : PauseSound p) (small : lane.val < 8)
    (run : gauge p a packet lane incoming d tag = some (choice, signals, p')) :
    ∃ policy u, choice = policy.map Threshold.raw ∧
      Threshold.arrive (counts a packet incoming lane) (meter p incoming lane small)
        (Threshold.decision (QueueRole.verdict a.target d)) = .ok ⟨policy, u⟩ ∧
      Gauged p p' incoming lane small (tagged 0#u64 signals) u :=
  gauge_spec good small (gauge_tag run)

/-- The controller sets and each class of each ingress at one port. -/
def SoundAt (k : Kept) : Prop :=
  ∀ q p, k.queues = [q] → pfcOf q.pfc = some p → PauseSound p

variable {k next : Kept} {l : Landing Kept} {q : image.SwitchQueueState} {line : List Seen}
    {j : Nat} {seq : U64}

theorem SoundAt.metered {qs : List image.SwitchQueueState} {via : HostArm.Paths}
    {wake idle : Bool} {c : Option Content} (old : SoundAt k) (classes : Classed k.net)
    (run : meteredArrivalAt j qs via k wake idle line c a seq = some l) : SoundAt l.rest := by
  unfold meteredArrivalAt at run
  split at run
  rotate_left
  · cases run
  rename_i q v time packet one bytes
  split at run
  rotate_left
  · cases run
  rename_i ps held arrived f which first count known
  split at run
  · cases run
  rename_i lane classed
  split at run
  · cases run
  rename_i choice signals ps' gauged
  have small : lane.val < 8 := lane_value classed ▸ class_small classes known
  obtain ⟨_, _, _, _, moved⟩ := gauge_at (old _ _ one which) small gauged
  have good := moved.sound (old _ _ one which)
  intro after p' next control
  have done (eq : after.pfc = withPfc q.pfc ps') : PauseSound p' := by
    rw [eq, pfcOf_with] at control
    cases control
    exact good
  split at run
  · dsimp only at run
    split at run
    · cases run
      cases List.singleton_inj.mp next
      exact done rfl
    · cases run
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp run
    cases List.singleton_inj.mp next
    exact done rfl

theorem SoundAt.control {content : Nat → Nat → Option Content} {wake : Bool} {busy queue : List Nat}
    (old : SoundAt k) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (run : pauseOn content k wake busy queue line a seq = some l) : SoundAt l.rest := by
  obtain ⟨_, _, q, h, p, change, sets, _, one, _, which, _, cmd, rfl⟩ := pause_effect run
  have good := old _ _ one which
  intro q' p' next control
  cases List.singleton_inj.mp next
  rw [pfcOf_with] at control
  cases control
  exact sound_after (f := frameAt a h) good fun mask holds _ =>
    (commanded_sound remote phase good.sets cmd mask holds).2.2

end DispatchProof.OnSpec
