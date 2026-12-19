import Proof.Pfc.Threshold
import Proof.Time.Types

namespace PfcControl.Threshold

open Aeneas.Std
open LeanGuard.Days.LinkReplay (Monitor)

/-- The same single-class view is used at image admission and at both
switch occupancy updates. -/
def monitor (i : RustTime.image.PfcIngressState) (p : Usize) (bound : p.val < 8) :
    Monitor :=
  ⟨i.control_channel_index.val,
    (i.buffer_capacity_bytes.val[p.val]'(by simpa using bound)).val,
    (i.max_frame_bytes.val[p.val]'(by simpa using bound)).val,
    (i.xoff_threshold_bytes.val[p.val]'(by simpa using bound)).val,
    (i.xon_threshold_bytes.val[p.val]'(by simpa using bound)).val,
    (i.occupancy_bytes.val[p.val]'(by simpa using bound)).val,
    i.pause_asserted.val[p.val]'(by simpa using bound)⟩

end PfcControl.Threshold
