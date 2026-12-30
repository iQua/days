import Proof.Stage.Slots

/-! Hand-built unit inputs for `window`, with four chunks and two slots.
The validator rejects this table. It includes the reversed run [3, 2],
and the send omits a local predecessor and counts no inbound bytes.
Here the fourth send needs grants 2 and 3 and the completion of data 1.
Grant 3 needs deliveries 0 and 1 or consumption 1. -/

namespace StageProof.Window.Example

open Aeneas Aeneas.Std Result RustTime RustTime.image
open RustTime.validate.rendezvous

def deps (l i : StagePredecessors) : StageDependencies where
  «local» := l
  inbound := i
  local_completed := 0#u32
  inbound_predecessor_bytes := 0#u64
  inbound_bytes_received := 0#u64

def joins : Table := Slice.from [2#u64, 3#u64, 4#u64, 5#u64, 3#u64, 2#u64] (by scalar_tac)
def grants : Table := Slice.from [0#u64, 1#u64, 2#u64, 3#u64] (by scalar_tac)
def data : Table := Slice.from [4#u64, 5#u64, 6#u64, 7#u64] (by scalar_tac)
def copies : Table := Slice.from [8#u64, 9#u64, 10#u64, 11#u64] (by scalar_tac)
def noCopies : Table := Slice.from [] (Nat.zero_le _)

def send := deps (.One 5#u64) (.Join 0#u32 2#u32)
def receive := deps .None (.Join 2#u32 2#u32)
def consume := deps (.One 9#u64) .None

private theorem run (d c : StageDependencies) (xs : Table) (b : Bool)
    (hd : Fits joins d.inbound) (hl : Fits joins d.local) (hc : Fits joins c.inbound)
    (hx : xs.val = [] ∨ xs.val.length = data.val.length)
    (expected : b = true ↔ permitted d c joins grants.val data.val xs.val 2) :
    window d c joins grants data xs 2#usize = ok b := by
  obtain ⟨v, call, iff⟩ := window_spec d c joins grants data xs 2#usize hd hl hc
    (by simp) (by simp [grants]) (by simp [grants, data]) hx
  have eq : v = b := by apply Bool.eq_iff_iff.mpr; apply iff.trans; simpa using expected.symm
  rw [call, eq]

theorem reuse :
    window send receive joins grants data noCopies 2#usize = ok true ∧
    window send consume joins grants data copies 2#usize = ok true := by
  constructor <;> apply run <;>
    simp [send, receive, consume, deps, Fits, permitted, keys, released, lastWindow,
      joins, grants, data, copies, noCopies, List.slice]

theorem missing_or_reversed :
    window (deps (.One 5#u64) (.One 2#u64)) receive joins grants data noCopies 2#usize = ok false ∧
    window (deps (.One 5#u64) (.Join 4#u32 2#u32)) receive joins grants data noCopies 2#usize = ok false ∧
    window (deps .None (.Join 0#u32 2#u32)) consume joins grants data copies 2#usize = ok false ∧
    window send (deps (.One 8#u64) .None) joins grants data copies 2#usize = ok false ∧
    window send (deps .None (.One 5#u64)) joins grants data noCopies 2#usize = ok false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply run <;>
      simp [send, receive, consume, deps, Fits, permitted, keys, released, lastWindow,
        joins, grants, data, copies, noCopies, List.slice, List.cons_sublist_cons']

end StageProof.Window.Example
