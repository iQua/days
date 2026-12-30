import Proof.Round.Telemetry
import Proof.Local.Hpcc

/-! # No call of a round reads a record that is on its way

`Settled.unsent` is what `LocalProof.call_hpcc` asks for. A record on its way belongs to an arrival that is pending at the horizon or later (`Ferried`), and a
packet has one place. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets)

variable {left : Nat → Prop} {horizon : Nat} {W : Way} {g : State} {pending : List Event} {n : Node} {a : Event} {p : event.PayloadId} {h : model.TransitionHandler}

/-- The kind of LP and of event that the handler is for. -/
def Serves (n : Node) (a : Event) : model.TransitionHandler → Prop
  | .HostTxReady => n.kind = .Host
  | .SwitchTxReady => n.kind = .Switch
  | .HostRemoteArrival => n.kind = .Host ∧ a.kind = .remoteArrival
  | .SwitchRemoteArrival => n.kind = .Switch ∧ a.kind = .remoteArrival
  | _ => True

/-- **No record that a call of this round reads is on its way.** A packet has one place. So a packet that waits at `n` has no pending arrival
    anywhere, and the event of the call is the only arrival of its packet. The target of a later arrival is immaterial. -/
theorem Settled.unsent (S : Settled left g pending) (F : Ferried horizon g.image W pending) (member : n ∈ g.image.nodes.val)
    (due : a ∈ pending) (early : a.key.timeNs < horizon) (serves : Serves n a h) (same : a.payload = p.val) : Unsent W n g p h := by
  have waits {q} (inside : q ∈ lines g n) (t : Node) (later : Later horizon pending t q) : False := by
    obtain ⟨e, mem, kind, _, payload, _⟩ := later
    cases S.one q (.line n.id.val) (.way e) ⟨n, member, rfl, inside⟩ ⟨mem, .inl kind, payload⟩
  have comes (kind : a.kind = .remoteArrival) (t : Node) (later : Later horizon pending t p.val) : False := by
    obtain ⟨e, mem, kind', _, payload, late⟩ := later
    cases S.one p.val (.way a) (.way e) ⟨due, .inl kind, same⟩ ⟨mem, .inl kind', payload⟩
    exact Nat.not_le_of_lt early late
  have atHost {q : Nat} (no : ∀ t, ¬Later horizon pending t q) : W.host (home n).val q = none := by
    by_contra some'
    obtain ⟨r, there⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨t, _, _, _, later⟩ := F.host _ _ _ there
    exact no t later
  have atPort {c q : Nat} (no : ∀ t, ¬Later horizon pending t q) : W.port (home n).val c q = none := by
    by_contra some'
    obtain ⟨r, there⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨t, _, _, _, later⟩ := F.port _ _ _ _ there
    exact no t later
  cases h with
  | HostTxReady =>
    have host : n.kind = .Host := serves
    refine ⟨fun s here q inside => atHost (waits ?_), fun q absent => atHost fun _ later => ?_⟩
    · simp only [lines, host, here, Option.elim_some]; exact List.mem_map_of_mem inside
    · -- Each packet that is on its way is in the table.
      obtain ⟨e, mem, kind, _, payload, _⟩ := later
      obtain ⟨_, there, _⟩ := S.stored q (.way e) ⟨mem, .inl kind, payload⟩
      cases absent.symm.trans there
  | SwitchTxReady =>
    intro c s u here row q inside
    have switch : n.kind = .Switch := serves
    refine atPort (waits ?_)
    simp only [lines, switch, LocalProof.vec, here, Option.elim_some]
    exact List.mem_flatMap.mpr ⟨u, List.mem_of_getElem? row, List.mem_map_of_mem inside⟩
  | HostRemoteArrival => exact atHost (comes serves.2)
  | SwitchRemoteArrival => exact fun c => atPort (comes serves.2)
  | _ => trivial

end RoundProof
