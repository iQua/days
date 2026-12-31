import Proof.Dispatch.Open
import Proof.Dispatch.StartSwift
import Proof.Dispatch.SwiftArrivals
import Proof.Dispatch.SwiftPacingArm
import Proof.Dispatch.SwiftReady
import Proof.Dispatch.SwiftTimeoutArm

import Proof.Dispatch.FalconAckArm
import Proof.Dispatch.FalconData
import Proof.Dispatch.FalconRingArm

/-! # Event choices for a dispatcher with Swift or Falcon

The sender and receiver tokens disambiguate the arms even on a host
whose queue also serves TCP or RoCE. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

noncomputable abbrev falconRepliesOf (r : Setting HeapT M A Y) : Replies (Role HostArm.Kept) :=
  falconAnswers r.values.content r.values.carried r.values.label r.image.nodes r.SPRAY

noncomputable abbrev arrivalsOf (r : Setting HeapT M A Y) : Replies (Role HostArm.Kept) :=
  swiftReplies r.values.content r.values.carried (falconRepliesOf r)

noncomputable abbrev expiryOf (r : Setting HeapT M A Y) : Body Rows :=
  Split (fun _ a _ => TimedBy r.image r.values.loaded .FalconPacingTimer a)
    (FalconRings r.image) (SwiftTimeout r.image r.values.loaded)

noncomputable abbrev pacingOf (r : Setting HeapT M A Y) : Body Rows :=
  Split (fun _ a _ => TimedBy r.image r.values.loaded .TcpPacingTimer a) (Retimes r.image (SenderTicks r.image))
    (Split (fun _ a _ => FalconTimed r.image r.values.loaded a)
      (Split (fun _ a _ => TimedBy r.image r.values.loaded .FalconPacingTimer a)
        (FalconRings r.image) (FalconAcks r.image))
      (SwiftPacing r.image r.values.loaded r.values.timed))

/-- The bodies of the nine arms in a run with Swift. Five are those of a run without it. -/
noncomputable def swiftBodies (r : Setting HeapT M A Y) : model.TransitionHandler → Body Rows
  | .HostTxReady => Wakes r.image stamped (pathsOf r.values.chosen) (writing stamped r.port)
  | .HostRemoteArrival => Answers r.image (arrivalsOf r)
  | .HostRetransmissionTimeout => expiryOf r
  | .HostPacingTimer => pacingOf r
  | h => bodies r h

end DispatchProof.Assembly
