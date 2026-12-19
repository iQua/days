import Proof.Endpoints.GridSpec
import Proof.Endpoints.Sample

namespace EndpointProof

open Aeneas Aeneas.Std Result RustEndpoints.topos.build RustEndpoints.topos.build.grid

def attachments (entries : List HostAttachment) : List GridSpec.Entry :=
  entries.map fun a => (a.switch_id.val, a.host_id.val)

def gridPolicy : PairingPolicy → GridSpec.Policy
  | .Random => .random
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext

def gridError : GridError → GridSpec.Rejection
  | .Empty => .empty
  | .Ragged => .ragged
  | .TooManySources k n => .tooManySources k.val n.val
  | .Random => .random
  | .OddSwitches s => .oddSwitches s.val
  | .TooFewOrdinals => .tooFewOrdinals

/-- Sorting key of a position in the layout. The sorted positions permute its full range. -/
def hostAt (layout : List GridSpec.Entry) (i : Nat) : Nat :=
  ((layout.map Prod.snd)[i]?).getD 0

/-- The two standard sorts preserve the input and order their keys. The keys are
distinct on configured populations, so there is no tie-breaking assumption. -/
structure GridOrder {α : Type} (sort : GridSort α) (order : α) : Prop where
  switches : ∀ entries : Slice HostAttachment, ((attachments entries.val).map Prod.snd).Nodup →
    ∃ grid, sort.by_switch order entries = ok grid ∧
      GridSpec.Ranked (attachments entries.val) (attachments grid.val)
  hosts : ∀ grid : Slice HostAttachment, ((attachments grid.val).map Prod.snd).Nodup →
    ∃ positions, sort.by_host order grid = ok positions ∧
      (names positions.val).Perm (List.range grid.length) ∧
      ((names positions.val).map (hostAt (attachments grid.val))).Pairwise (· < ·)

end EndpointProof
