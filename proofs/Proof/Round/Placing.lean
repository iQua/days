import Proof.Round.Start

/-! # The event lists of the workers at the start

A worker gets the events of the image for each of its LPs, one after the other, and its list has them in the order of their keys. `seated_events` says that this list is the
one of `seated`: the events that the serial engine has pending for this LP. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof

variable {m : Mark} {n : Node} {pending es : List Event}

/-- **An ordered list with the events of LP `n` is the list of `seated`.** `pending` are the events of the serial engine. Their keys are different, so the order fixes the list. -/
theorem seated_events (valid : CanonicalPending pending) {events : List Raw} (same : pending.Perm (events.map (project m))) (ordered : Ordered es)
    (mine : es.Perm ((events.map (project m)).filter fun e => e.target = n.id.val)) (y : Node → DispatchProof.Start.State) : es = (seated m pending y n).events := by
  have all : es.Perm (here m pending [] n) := by
    refine mine.trans ((same.symm.filter _).trans (.of_eq (List.filter_congr fun e _ => ?_)))
    simp
  have here' : CanonicalPending (here m pending [] n) := List.Pairwise.sublist List.filter_sublist valid
  refine canonicalPending_eq_of_perm ?_ here' all
  have distinct : (es.map Event.key).Nodup := (all.map Event.key).nodup_iff.mpr (keys_nodup here')
  exact (ordered.and (List.pairwise_map.mp distinct)).imp fun ⟨le, ne⟩ => EventKey.lt_of_le_of_ne le ne

end RoundProof.Opening
