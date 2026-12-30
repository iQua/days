import Proof.Local.RowsDrop

/-! # Insertion and trimming at a port with replies in flight -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (optionsOf)

variable {q : image.SwitchQueueState} {ctrl : Option image.SwitchLinkControl}
    {p : Packet} {now rate : U64} {at' : event.NodeId}

/-- Ranking and insertion can change the scheduler and the queue. Each run keeps its control. -/
@[reducible] def Ranked (q : image.SwitchQueueState) (ctrl : Option image.SwitchLinkControl)
    (x y : image.SwitchQueueState) : Prop :=
  ∃ s w, x = { q with scheduler := s, queue := w } ∧ y = { q with scheduler := s, queue := w, pfc := ctrl }

@[agree] theorem rank :
    Follow (Steps fun a b x y => a = b ∧ Ranked q ctrl x y)
      (scalar.switch.rank q p now rate at') (scalar.switch.rank { q with pfc := ctrl } p now rate at') := by
  unfold scalar.switch.rank
  walk

@[agree] theorem queue_join {place} :
    Follow (Steps fun a b x y => a = b ∧ Ranked q ctrl x y)
      (scalar.switch.join q place p now rate at') (scalar.switch.join { q with pfc := ctrl } place p now rate at') := by
  unfold scalar.switch.join
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem trim {F : Rows} {j : Nat} {img parent bytes id ps} :
    Follow (Steps fun a b x y => a = b ∧ ∃ q' ps', x = (q', ps') ∧
      y = ({ q' with pfc := filterLink F j q'.pfc }, ps') ∧ optionsOf q'.pfc = optionsOf q.pfc)
      (scalar.queue.trim img q parent p bytes id ps)
      (scalar.queue.trim img { q with pfc := filterLink F j q.pfc } parent p bytes id ps) := by
  unfold scalar.queue.trim
  walk

end LocalProof.Rows
