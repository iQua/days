import Proof.Accept.FalconChecks
import Proof.Accept.FalconDelays

/-! # An accepted Falcon image with a single loss -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [local simp] core.ops.deref.DerefBoxInst alloc.boxed.Box.deref

list_premises
extra_premises
links_premise

/-- The SACK pass also checks Falcon bitmap tables. None have a live row initially. -/
theorem sacked : Sacked compiled where
  options := ⟨Unit, Unit, answers _ _ (.Ok ()), answers _ _ (.Ok ()), (), (),
    ⟨by look [Options.AckSize], Unit, answers _ _ (.Ok ()), (),
      ⟨[5#u64, 8#u64, 10#u64]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩,
      by compute [alloc.collections.btree.set.BTreeSet.remove, Entries.remove, Entries.others, alloc.collections.btree.set.BTreeSet.units],
      by compute [answers, alloc.collections.btree.map.BTreeMap.is_empty]⟩⟩
  scan no := by
    have yes : compiled.has_falcon = ok true := by compute
    cases Completion.same (yes.symm.trans no)
  senders := by look []
  receivers := by look []
  ordered := by look []
  keys := by look []
  uncredited _ := by compute

unlabelled_premise
answered_premise
table_premises 12#u64
path_premises
transport_premises false
sender_premises
durations_premise

/-- All validator calls and the flags of the running driver. -/
theorem image_accepted : Accepted false false true true compiled written :=
  accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.Falcon
