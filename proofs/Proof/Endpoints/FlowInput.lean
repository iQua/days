import Proof.Endpoints.FlowTables
import Proof.Endpoints.Policy

namespace FlowProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  EndpointProof KeyProof FlowSpec

/-- Inputs to the compiler come from the configured topology. The cached ID
column is the host projection of its attachments. Duplicate IDs are rejected
before constructing any declarations. -/
structure Admitted (a : HostAttachments) : Prop where
  column : names a.host_ids.val = (attachments a.entries.val).map Prod.snd
  unique : (names a.host_ids.val).Nodup

theorem configured {a : HostAttachments} (valid : Admitted a)
    (ids : Slice Usize) (perm : (names ids.val).Perm (names a.host_ids.val))
    (order : (names ids.val).Pairwise (· ≤ ·)) : Configured (population a ids) := by
  have nd := perm.nodup_iff.mpr valid.unique
  exact ⟨valid.column ▸ perm, (order.and nd).imp fun h => Nat.lt_of_le_of_ne h.1 h.2⟩

end FlowProof
