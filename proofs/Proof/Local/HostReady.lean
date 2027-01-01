import Proof.Local.HostLeaves

/-! # A start at a host, including an NSCC departure -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (AfterStamp nsccAck nsccWrite nsccKind)
open DispatchProof.Completion (bound same)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l x y g' l' : State} {S C : Bool}
  {parent : event.Event} {children c c' : alloc.vec.Vec event.Event}

/-- The packet in service in the final table is an NSCC acknowledgment. -/
def AckLeaves (n : Node) (z : State) : Prop :=
  ∃ s p e, (HostArm.states z.hosts)[(home n).val]? = some s ∧ s.in_service = some p ∧
    packets z p.val = some e ∧ nsccAck true e.descriptor.kind = true

/-- The serial dispatcher uses an image flag. A worker uses its own host's flag.
    These need agree only for a departing NSCC acknowledgment. -/
def SameFlag (n : Node) (g l z : State) : Prop :=
  AckLeaves n z → g.has_selective_roce = l.has_selective_roce

theorem ack_written {on : Bool} {now : U64} {d : Packet} :
    nsccAck true (nsccWrite on now d).kind = nsccAck true d.kind := by
  cases on
  · rw [HostArm.nscc_untouched (by cases d.kind <;> rfl)]
  · exact nscc_written

private theorem leaves {z : State} {now : U64} {p : event.PayloadId} {e : Entry}
    (T : Twin n nothing (g, l) x y) (there : Serves y.hosts (some p))
    (entry : packets x p.val = some e) (one : AfterStamp g.has_selective_roce now (some p.val) x z)
    (over : HostHanding C n parent children c z g') (ack : nsccAck true e.descriptor.kind = true) : AckLeaves n g' := by
  have R := (over.handed (by obtain ⟨_, _, rfl⟩ := one.alone; exact T.whole)).rowed
  obtain ⟨s, at', is⟩ := T.serving there
  have here : (HostArm.states z.hosts)[(home n).val]? = some s := by
    obtain ⟨_, _, rfl⟩ := one.alone; exact at'
  obtain ⟨_, post⟩ := R.host here
  refine ⟨_, p, { e with descriptor := nsccWrite g.has_selective_roce now e.descriptor }, post, is, ?_, ack_written.trans ack⟩
  rw [R.rest]
  exact (congrFun (nscc_header entry one).table _).trans (ite_eq_left rfl)

theorem ready_writes {o₁ o₂ : Option Outgoing} (marks : Nat → Prop)
    (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (dry : Dry (g, l))
    (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (steered : S = true → DispatchProof.Completion.Steered g)
    (flags : g'.local_node = none → StoreInv payloadOf g'.packets → SameFlag n g l g')
    (permit : AckLeaves n g' → g.has_selective_roce = true → ∀ q, Serving l' q → marks q)
    (serial : scalar.host.TransitionState.host_tx_ready false S C g n parent children none = ok (.Ok (), g', c, o₁))
    (local' : scalar.host.TransitionState.host_tx_ready false S C l n parent children none = ok (.Ok (), l', c', o₂)) :
    c = c' ∧ ∃ z, HostHanding C n parent children c z g' ∧ Twin n { nothing with stamped := marks } (g, l) z l' ∧
      ∃ r, Serves l'.hosts r ∧ Sending g l z l' r := by
  obtain ⟨eq, -, z, over, -, rest⟩ := host_starts P host once dry roots ready steered .off nofun serial local'
  obtain ⟨x, y, r, T, serves, way, one, two⟩ := rest rfl
  refine ⟨eq, z, over, ?_⟩
  have stays : Serves l'.hosts r := by obtain ⟨_, _, rfl⟩ := two.alone; exact serves
  have unchanged (same : z = x) (same' : l' = y) :
      Twin n { nothing with stamped := marks } (g, l) z l' ∧ ∃ r, Serves l'.hosts r ∧ Sending g l z l' r := by
    subst z l'
    exact ⟨T.may_stamp marks fun _ h => h.elim, r, serves, way⟩
  cases r with
  | none => exact unchanged (one.idle rfl) (two.idle rfl)
  | some p =>
    obtain ⟨from', e, f, here, there, alike⟩ := way p rfl
    have off (a : nsccAck g.has_selective_roce e.descriptor.kind = false)
        (b : nsccAck l.has_selective_roce e.descriptor.kind = false) :=
      unchanged ((one.action rfl here).1 a) ((two.action rfl there).1 (alike ▸ b))
    cases ack : nsccAck true e.descriptor.kind with
    | false =>
      have bare (on : Bool) : nsccAck on e.descriptor.kind = false := by
        cases on
        · cases e.descriptor.kind <;> rfl
        · exact ack
      exact off (bare _) (bare _)
    | true =>
      have sent := leaves T serves here one over ack
      have rows := (over.handed (by obtain ⟨_, _, rfl⟩ := one.alone; exact T.whole)).rowed
      have both := flags (by rw [rows.rest]; obtain ⟨_, _, rfl⟩ := one.alone; exact T.whole)
        (by rw [rows.rest]; exact one.store) sent
      cases on : g.has_selective_roce with
      | false => exact off (by rw [on]; cases e.descriptor.kind <;> rfl) (by rw [← both, on]; cases e.descriptor.kind <;> rfl)
      | true =>
        rw [on] at one
        rw [← both, on] at two
        obtain ⟨T', u, v, at', is, same⟩ := (T.may_stamp marks fun _ h => h.elim).nscc
          (p := p) (permit sent on _ ⟨p, stays, rfl⟩) id here there alike ack one two
        refine ⟨T', _, stays, fun p' eq => ?_⟩
        cases eq
        exact ⟨from', u, v, at', is, same⟩

/-- A host and its worker start the same packet. The only possible change
    to a header is at the one packet put in service by this call. -/
theorem host_tx_ready_stamped
    (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (dry : Dry (g, l))
    (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (steered : S = true → DispatchProof.Completion.Steered g) (flags : SameFlag n g l g')
    (serial : scalar.host.TransitionState.host_tx_ready false S C g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S C l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ ∃ z, HostHanding C n parent children c z g' ∧ Twin n (.sends l') (g, l) z l' ∧
      ∃ r, Serves l'.hosts r ∧ Sending g l z l' r :=
  ready_writes (Serving l') P host once dry roots ready steered (fun _ _ => flags) (fun _ _ _ => id) serial local'

/-- In the absence of an active NSCC write, no header changes at all. -/
def NoWrite (n : Node) (g l z : State) : Prop :=
  AckLeaves n z → g.has_selective_roce = false ∧ l.has_selective_roce = false

/-- **A start at host `n` does the same on the state of its worker**: the same events, the same records, and the
    worker's state is still the part of the serial state, up to the SACK blocks that the serial engine hands to the next LP.
    `HostHanding` says which when the flag is on: those of the one packet with blocks that the call sent, if it sent one, and no others. `once`: no packet waits twice at the host. `roots`: each flow of
    the host starts there. `ready`: each waiting packet of a sprayed flow has its path choice. `steered`: the sprayer
    knows the flows of the image. `dry`: no packet was cut here while the LP before still transmits it. -/
theorem host_tx_ready_same {S : Bool} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup)
    (dry : ∀ p, DispatchProof.SwitchArm.saved g.packets p = 0#u32)
    (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l)) (steered : S = true → DispatchProof.Completion.Steered g)
    (plain : NoWrite n g l g')
    (serial : scalar.host.TransitionState.host_tx_ready false S C g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S C l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ ∃ z, HostHanding C n parent children c z g' ∧ Twin n nothing (g, l) z l' := by
  obtain ⟨e, z, over, T, _⟩ := ready_writes (fun _ => False) P host once dry roots ready steered
    (fun _ _ a => (plain a).1.trans (plain a).2.symm) (fun a on => absurd ((plain a).1.symm.trans on) Bool.false_ne_true) serial local'
  exact ⟨e, z, over, T⟩

/-- **A start at another host keeps the part of `n`**, up to the SACK blocks that go to the next LP. -/
theorem host_tx_ready_elsewhere {S : Bool} {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (apart : Apart m n) (host : m.kind = .Host) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p)) (once : (waiting k).Nodup)
    (dry : ∀ p, DispatchProof.SwitchArm.saved g.packets p = 0#u32)
    (roots : Roots g.image m k.hosts) (ready : Ready m nothing (g, k)) (steered : S = true → DispatchProof.Completion.Steered g)
    (plain : NoWrite m g k g')
    (serial : scalar.host.TransitionState.host_tx_ready false S C g m parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S C k m parent children none = ok (.Ok (), k', c', none)) :
    ∃ z, HostHanding C m parent children c z g' ∧ Part n z l := by
  obtain ⟨-, z, over, T⟩ := host_tx_ready_same Q host once dry roots ready steered plain serial local'
  exact ⟨z, over, T.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) (fun p cut => absurd (dry p) cut)⟩

end LocalProof
