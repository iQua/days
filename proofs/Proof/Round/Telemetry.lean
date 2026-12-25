import Proof.Round.Whole
import Proof.Local.Hpcc
import Proof.Local.Manifest

/-! # The telemetry records of one round

In a run with HPCC the serial engine has the record of a packet at the next LP as soon as the packet leaves. `Ferried` says that each
record on its way was sent in this round: the arrival of its packet is pending at this LP, and not before the horizon. So no call of this round
reads such a record (`Settled.unsent`), which is what `LocalProof.call_hpcc` asks for. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets)

variable {left : Nat → Prop} {horizon : Nat} {W W' : Way} {g : State} {pending pending' : List Event} {n t : Node} {a : Event} {p : event.PayloadId} {h : model.TransitionHandler}
  {net : image.SimulationImage} {ms : List Message}

/-- Event `e` brings packet `q` to the LP `t`, in a later round. -/
def Later (horizon : Nat) (pending : List Event) (t : Node) (q : Nat) : Prop :=
  ∃ e ∈ pending, e.kind = .remoteArrival ∧ e.target = t.id.val ∧ e.payload = q ∧ horizon ≤ e.key.timeNs

/-- **Each record on its way was sent in this round.** -/
structure Ferried (horizon : Nat) (net : image.SimulationImage) (W : Way) (pending : List Event) : Prop where
  host : ∀ i q r, W.host i q = some r → ∃ t ∈ net.nodes.val, t.kind = .Host ∧ (home t).val = i ∧ Later horizon pending t q
  port : ∀ i c q r, W.port i c q = some r → ∃ t ∈ net.nodes.val, t.kind = .Switch ∧ (home t).val = i ∧ Later horizon pending t q

/-- At a barrier no record is on its way. -/
theorem Ferried.still : Ferried horizon net W.still pending := ⟨nofun, nofun⟩

/-- **A call keeps this.** The pending arrivals after the horizon stay, and the arrival of the packet whose record it sends is one of them. -/
theorem Ferried.mails (F : Ferried horizon net W pending) (sent : Mails net W W' ms) (stay : ∀ e ∈ pending, e.kind = .remoteArrival → horizon ≤ e.key.timeNs → e ∈ pending')
    (told : ∀ m ∈ ms, ∃ e ∈ pending', e.kind = .remoteArrival ∧ e.target = m.target.val ∧ e.payload = m.packet.id.val ∧ horizon ≤ e.key.timeNs) : Ferried horizon net W' pending' := by
  have old : ∀ {t q}, Later horizon pending t q → Later horizon pending' t q := fun ⟨e, mem, kind, rest⟩ => ⟨e, stay e mem kind rest.2.2, kind, rest⟩
  have F' : Ferried horizon net W pending' :=
    ⟨fun i q r due => have ⟨t, mem, kind, at', l⟩ := F.host i q r due; ⟨t, mem, kind, at', old l⟩, fun i c q r due => have ⟨t, mem, kind, at', l⟩ := F.port i c q r due; ⟨t, mem, kind, at', old l⟩⟩
  cases sent with
  | none => exact F'
  | @one t m _ mem named own posts =>
    have new : Later horizon pending' t m.record.payload.val := by
      obtain ⟨e, there, kind, target, payload, late⟩ := told m (.head _)
      exact ⟨e, there, kind, by rw [target, named], by rw [payload, own], late⟩
    cases posts with
    | host kind =>
      refine ⟨fun i q r due => ?_, F'.port⟩
      dsimp only at due
      split at due
      · unfold more at due
        split at due
        · rename_i at' same; exact ⟨t, mem, kind, at'.symm, same ▸ new⟩
        · exact F'.host i q r due
      · exact F'.host i q r due
    | @switch c kind =>
      refine ⟨F'.host, fun i d q r due => ?_⟩
      change (if i = (home t).val ∧ d = c then more (W.port i d) m.record else W.port i d) q = some r at due
      split at due
      · unfold more at due
        split at due
        · rename_i at' same; exact ⟨t, mem, kind, at'.1.symm, same ▸ new⟩
        · exact F'.port i d q r due
      · exact F'.port i d q r due

/-- The kind of LP and of event that the handler is for. -/
def Serves (n : Node) (a : Event) : model.TransitionHandler → Prop
  | .HostTxReady => n.kind = .Host
  | .SwitchTxReady => n.kind = .Switch
  | .HostRemoteArrival => n.kind = .Host ∧ a.kind = .remoteArrival
  | .SwitchRemoteArrival => n.kind = .Switch ∧ a.kind = .remoteArrival
  | _ => True

/-- **No record that a call of this round reads is on its way.** A packet has one place. So a packet that waits at `n` has no pending arrival
    there, and the event of the call is the only arrival of its packet. -/
theorem Settled.unsent (S : Settled left g pending) (F : Ferried horizon g.image W pending) (member : n ∈ g.image.nodes.val)
    (alone : ∀ t ∈ g.image.nodes.val, t.kind = n.kind → (home t).val = (home n).val → t = n)
    (due : a ∈ pending) (early : a.key.timeNs < horizon) (serves : Serves n a h) (same : a.payload = p.val) : Unsent W n g p h := by
  have waits {q} (inside : q ∈ lines g n) (later : Later horizon pending n q) : False := by
    obtain ⟨e, mem, kind, _, payload, _⟩ := later
    cases S.one q (.line n.id.val) (.way e) ⟨n, member, rfl, inside⟩ ⟨mem, .inl kind, payload⟩
  have comes (kind : a.kind = .remoteArrival) (later : Later horizon pending n p.val) : False := by
    obtain ⟨e, mem, kind', _, payload, late⟩ := later
    cases S.one p.val (.way a) (.way e) ⟨due, .inl kind, same⟩ ⟨mem, .inl kind', payload⟩
    omega
  have atHost (host : n.kind = .Host) {q : Nat} (no : Later horizon pending n q → False) : W.host (home n).val q = none := by
    by_contra some'
    obtain ⟨r, there⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨t, mem, kind, at', later⟩ := F.host _ _ _ there
    exact no (alone t mem (kind.trans host.symm) at' ▸ later)
  have atPort (switch : n.kind = .Switch) {c q : Nat} (no : Later horizon pending n q → False) : W.port (home n).val c q = none := by
    by_contra some'
    obtain ⟨r, there⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨t, mem, kind, at', later⟩ := F.port _ _ _ _ there
    exact no (alone t mem (kind.trans switch.symm) at' ▸ later)
  cases h with
  | HostTxReady =>
    have host : n.kind = .Host := serves
    refine ⟨fun s here q inside => atHost host (waits ?_), fun q absent => atHost host fun later => ?_⟩
    · simp only [lines, host, here, Option.elim_some]; exact List.mem_map_of_mem inside
    · -- Each packet that is on its way is in the table.
      obtain ⟨e, mem, kind, _, payload, _⟩ := later
      obtain ⟨_, there, _⟩ := S.stored q (.way e) ⟨mem, .inl kind, payload⟩
      cases absent.symm.trans there
  | SwitchTxReady =>
    intro c s u here row q inside
    have switch : n.kind = .Switch := serves
    refine atPort switch (waits ?_)
    simp only [lines, switch, LocalProof.vec, here, Option.elim_some]
    exact List.mem_flatMap.mpr ⟨u, List.mem_of_getElem? row, List.mem_map_of_mem inside⟩
  | HostRemoteArrival => exact atHost serves.1 (comes serves.2)
  | SwitchRemoteArrival => exact fun c => atPort serves.1 (comes serves.2)
  | _ => trivial

end RoundProof
