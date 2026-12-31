import Proof.Round.Round
import Proof.Round.Unsent

namespace RoundProof
open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof

/-- A row in flight belongs to an arrival at or after the horizon. The packet cannot
be waiting for service or arriving before that horizon. -/
theorem Settled.undue {left : Nat → Prop} {g : State} {pending : List Event} {n : Node}
    {a : Event} {p : event.PayloadId} {h : model.TransitionHandler} {m : Mark}
    {R : Owed} {flight : List Mail} {horizon : Nat}
    (S : Settled left g pending) (C : Carried g.image R (flight.filterMap Mail.row))
    (F : Flying m horizon pending flight) (member : n ∈ g.image.nodes.val)
    (due : a ∈ pending) (early : a.key.timeNs < horizon) (serves : Serves n a h)
    (same : a.payload = p.val) : Undue R n g p h := by
  let Late (q : Nat) := ∃ e ∈ pending, e.kind = .remoteArrival ∧ e.payload = q ∧ horizon ≤ e.key.timeNs
  have late {id q row} (inside : (id, q, row) ∈ flight.filterMap Mail.row) : Late q.val := by
    obtain ⟨f, mem, eq⟩ := List.mem_filterMap.mp inside
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    obtain ⟨is, kind', time⟩ := F f mem
    exact ⟨_, is, by rw [show (f.shown m).kind = kind f.event.kind from rfl, kind']; rfl, rfl, time⟩
  have host {i q} (no : ¬Late q) (bit : Bool) : R.host i bit q = none := by
    by_contra some'
    obtain ⟨row, here⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨_, _, _, _, _, _, rfl, inside⟩ := C.host _ _ _ _ here
    exact no (late inside)
  have clear {i q} (no : ¬Late q) : (R.host i false q).or (R.host i true q) = none := by
    rw [host no, host no]; rfl
  have port {i q} (no : ¬Late q) : R.port i q = none := by
    by_contra some'
    obtain ⟨row, here⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨_, _, _, _, _, rfl, inside⟩ := C.port _ _ _ here
    exact no (late inside)
  have waits {q} (inside : q ∈ lines g n) : ¬Late q := by
    rintro ⟨e, mem, k, payload, _⟩
    cases S.one q (.line n.id.val) (.way e) ⟨n, member, rfl, inside⟩ ⟨mem, .inl k, payload⟩
  have comes (k : a.kind = .remoteArrival) : ¬Late p.val := by
    rintro ⟨e, mem, k', payload, time⟩
    cases S.one p.val (.way a) (.way e) ⟨due, .inl k, same⟩ ⟨mem, .inl k', payload⟩
    exact Nat.not_le_of_lt early time
  cases h with
  | HostTxReady =>
    have k : n.kind = .Host := serves
    simp only [Undue, Owed.at, k]
    refine ⟨fun s here q inside => clear (waits ?_), fun q absent => clear ?_⟩
    · simp only [lines, k, here, Option.elim_some]
      exact List.mem_map_of_mem inside
    · rintro ⟨e, mem, kind', payload, _⟩
      obtain ⟨_, stored, _⟩ := S.stored q (.way e) ⟨mem, .inl kind', payload⟩
      cases absent.symm.trans stored
  | SwitchTxReady =>
    have k : n.kind = .Switch := serves
    simp only [Undue, Owed.at, k]
    intro s here q inside
    apply port
    apply waits
    simpa only [lines, k, here, Option.elim_some, lined] using inside
  | HostRemoteArrival => exact host (comes serves.2)
  | SwitchRemoteArrival => exact port (comes serves.2)
  | _ => trivial

end RoundProof
