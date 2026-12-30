import Proof.Rendezvous.ScenarioFlows
import Proof.Stage.Slots

/-! The last grant and data flow on connection two. Rebase the two
sorted join slices captured for the data flow into one small table. -/

namespace RendezvousScenario.Slots

open Aeneas Aeneas.Std Result RustTime.image RustTime.validate.rendezvous
open StageProof.Window
open CollectiveWitness (w64 w32)

def joins : Table :=
  Slice.from ((lastData[2]! ++ lastData[3]!).map w64) (by change 9 ≤ Usize.max; scalar_tac)

def data : StageDependencies :=
  { «local» := .Join 0#u32 5#u32, inbound := .Join 5#u32 4#u32,
    inbound_predecessor_bytes := w64 (lastData[0]!)[4]!,
    inbound_bytes_received := 0#u64, local_completed := 0#u32 }

def grant : StageDependencies :=
  { «local» := .One (w64 (lastGrant[2]!)[0]!), inbound := .None,
    inbound_predecessor_bytes := w64 (lastGrant[0]!)[4]!,
    inbound_bytes_received := 0#u64, local_completed := 0#u32 }

def idOf (t : RendezvousProof.RTask) (i : Nat) : Id :=
  w64 (number (.Chunk { task := t, chunk := w32 i, connection := 2#u32 }))

def line (t : RendezvousProof.RTask) : Table :=
  Slice.from ((List.range 12).map (idOf t)) (by simp; scalar_tac)

/-- Data 11 needs CTS 8 to 11 and acknowledgement of data 7.
Its CTS can reuse the slot after the timer for chunk 7. -/
theorem last_window :
    window data grant joins (line .Cts) (line .Data) (line .Copy) 4#usize = ok true ∧
    [26#u64, 29#u64, 32#u64, 35#u64].Sublist (keys joins data.inbound) ∧
    59#u64 ∈ keys joins data.local ∧ keys joins grant.local = [95#u64] := by
  have di : Fits joins data.inbound := by simp only [Fits, data]; decide
  have dl : Fits joins data.local := by simp only [Fits, data]; decide
  have ci : Fits joins grant.inbound := trivial
  obtain ⟨b, call, rule⟩ := window_spec data grant joins (line .Cts) (line .Data) (line .Copy)
    4#usize di dl ci (by decide) (by decide) (by decide) (.inr rfl)
  have yes := rule.mpr (by
    refine ⟨List.Sublist.refl _, fun _ => ⟨?_, ?_⟩⟩
    · rw [released, ite_eq_right (by decide)]
      exact ⟨rfl, 95#u64, rfl, rfl⟩
    · change [59#u64].Sublist [53#u64, 56#u64, 59#u64, 62#u64, 97#u64]
      decide)
  subst b
  obtain ⟨cover, _, reuse⟩ := validated_slots cfg (ring.sizes 2) (idOf .Cts) (idOf .Data)
    (idOf .Copy) 11 12 (by decide) data grant joins (line .Cts) (line .Data) (line .Copy)
    4#usize rfl (by decide) rfl rfl rfl di dl ci call
  obtain ⟨previous, _, copied⟩ := reuse (by decide)
  exact ⟨call, cover, previous, copied⟩

end RendezvousScenario.Slots
