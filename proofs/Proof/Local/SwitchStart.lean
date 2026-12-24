import Proof.Local.SwitchComplete

/-! # The parts of the start of a transmission at a switch

Lemmas for [SwitchReady.lean](SwitchReady.lean): the service of a FIFO, static priority or WFQ port, with and
without PFC, the event of the sent packet, and the credits that go back. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof StoreProof
open Completion (bound same)
open DispatchProof.SwitchArm (packets)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-- The LP that a packet goes to next, by the image alone. -/
@[agree] theorem behind_agree {flow kind route p e} (T : Twin n A o g l) :
    Agree Eq (scalar.TransitionState.lp_behind g flow kind route p e) (scalar.TransitionState.lp_behind l flow kind route p e) := by
  unfold scalar.TransitionState.lp_behind scalar.TransitionState.route_target scalar.TransitionState.link
  walk

@[agree] theorem target_agree {S : Bool} {p p' : Packet} {e} (T : Twin n A o g l) (h : Near p p')
    (ready : Ready n A o) (read : Read n A o p'.id.val) (asked : Asked n A o l.spray p') : Agree Eq
    (scalar.TransitionState.packet_remote_target_for_mode S g p e) (scalar.TransitionState.packet_remote_target_for_mode S l p' e) := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.TransitionState.packet_remote_target_for_mode scalar.TransitionState.packet_remote_target_for scalar.TransitionState.next_lp
    scalar.TransitionState.flow
  cases S <;> walk

@[agree] theorem step_agree {S : Bool} {p p' : Packet} {e} (T : Twin n A o g l) (h : Near p p')
    (ready : Ready n A o) (read : Read n A o p'.id.val) (asked : Asked n A o l.spray p') :
    Agree (Both Eq) (scalar.TransitionState.packet_step S g p e) (scalar.TransitionState.packet_step S l p' e) := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.TransitionState.packet_step
  cases S <;> walk

@[agree] theorem has_agree (T : Twin n A o g l) : Agree Eq (scalar.TransitionState.has_spray g) (scalar.TransitionState.has_spray l) :=
  Agree.ret T.sprays.both.symm

@[agree] theorem incoming_agree {p p' : Packet} {at'} (T : Twin n A o g l) (h : Near p p')
    (ready : Ready n A o) (read : Read n A o p'.id.val) (asked : Asked n A o l.spray p') :
    Agree (Both Eq) (scalar.TransitionState.packet_incoming_link g p at') (scalar.TransitionState.packet_incoming_link l p' at') := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.TransitionState.packet_incoming_link
  walk

/-- Two writes to one entry of a table are the last one. -/
@[write] theorem Kept.again {σ α : Type} {look : σ → Nat → Option α} {gt lt : σ} {a v c : α} {b b' d d' : α → σ} (K : Kept n look (b v) (b' v) c d d')
    (F : Kept n look gt lt a b b') : Kept n look gt lt a d d' :=
  ⟨F.was, fun w j => by rw [K.put w j, F.put v j]; split <;> rfl, K.put', K.mine⟩

theorem started {m m' : StoreSpec.Map Entry} {k d} (h : StoreSpec.start m k = .ok (d, m')) :
    ∃ e, m k = some e ∧ d = e.descriptor ∧ ∀ p, m' p = if p = k then some { e with resident := e.resident.start } else m p := by
  unfold StoreSpec.start at h
  split at h
  · cases h
  · split at h <;> cases h
    exact ⟨_, ‹_›, rfl, fun p => by simp [StoreSpec.Map.put]⟩

/-- Both engines start one more transmission of a packet that does not wait at a host. -/
theorem begins_agree {at' : event.NodeId} {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (out : p.val ∉ waiting l) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => (Near a b ∧ b.id = p ∧ Asked n A o l.spray b) ∧ Twin n A o { g with packets := x } { l with packets := y })
      (scalar.residency.start shippedStore ps at' p) (scalar.residency.start shippedStore ps' at' p) := by
  subst h h'
  rintro ⟨_, ps⟩ ⟨_, ps'⟩ one two _ _ rfl rfl
  obtain ⟨inv, _, rfl, one⟩ := stepped (shipped_start _ T.store at' p) one
  obtain ⟨inv', _, rfl, two⟩ := stepped (shipped_start _ T.lstore at' p) two
  obtain ⟨a, hereG, rfl, x⟩ := started one
  obtain ⟨b, hereL, rfl, y⟩ := started two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b hereL
  cases hereG.symm.trans h
  refine ⟨⟨C.near, UScalar.eq_of_val_eq (T.asked hereL).1, (T.asked hereL).2⟩, T.restore' inv inv' (fun q H M => ?_) (fun q z h => ?_) (fun q h => ?_) fun q h => ?_⟩
  rotate_left
  · rw [y] at h; split at h
    · subst q; cases h; exact .inl ⟨b, _, hereL, rfl⟩
    · exact .inl ⟨z, _, h, rfl⟩
  · rw [x] at h; split at h <;> first | exact h | cases h
  · rw [y] at h; split at h <;> first | exact h | cases h
  rw [x, y]
  by_cases h : q = p.val
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [show packets g p.val = _ from hereG, show packets l p.val = _ from hereL] at H M
    have count := M.count
    refine ⟨⟨fun _ h => by cases h; exact ⟨_, rfl, C.near, Nat.succ_le_succ C.fewer, nofun⟩, fun h => absurd h out⟩,
      by simp only [sent, Option.elim_some, QueueSpec.Resident.start] at *; omega, fun _ x₀ e => ?_, fun h => absurd h (own _), fun h => absurd h (own _), fun _ _ _ _ => nofun⟩
    rcases M.other (own _) x₀ e with no | ⟨_, eq, d, t, r⟩
    · exact .inl no
    · cases eq; exact .inr ⟨_, rfl, d, t, r⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩

/-- At a switch no packet waits at a host. -/
@[agree] theorem begin_agree {at' : event.NodeId} {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (kind : n.kind = .Switch) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => (Near a b ∧ b.id = p ∧ Asked n A o l.spray b) ∧ Twin n A o { g with packets := x } { l with packets := y })
      (scalar.residency.start shippedStore ps at' p) (scalar.residency.start shippedStore ps' at' p) :=
  begins_agree T h h' (T.quiet kind _) own

variable {port : scalar.switch.SwitchPort} {q : Usize} {e : event.LinkId} {parent : event.Event}

inductive Served : Option scalar.switch.ServedPacket → Option scalar.switch.ServedPacket → Prop
  | none : Served none none
  | some {a b t u r s} : Near a b → Served (some ⟨a, t, u, r⟩) (some ⟨b, t, u, s⟩)

/-- The list of the waiting packets goes into the mechanism rows alone, which are outside the relation. -/
@[agree] theorem listing_agree {α β γ δ ε : Type} {X : scalar.wfq.Arithmetic α δ ε} {Y : scalar.wfq.Tags β δ} {F tags at' s s' w r r'} :
    Agree (Both fun _ _ => True) (scalar.wfq.listing (T2 := γ) X Y F tags at' s w r) (scalar.wfq.listing X Y F tags at' s' w r') :=
  fun _ _ _ _ _ _ _ _ => trivial

@[agree] theorem observe_start_agree {q k} {p p' : Packet} (T : Twin n A o g l) (h : Near p p') :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.observe_service_start g n q k p)
      (scalar.TransitionState.observe_service_start l n q k p') := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.TransitionState.observe_service_start
  walk

@[agree] theorem serve_head_agree {S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (ready : Ready n A o) :
    Agree (Step fun a b x y => Served a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_head S g parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve_head S l parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve_head
  walk

@[agree] theorem serve_first_agree {S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (ready : Ready n A o) :
    Agree (Step fun a b x y => Served a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_first false S g n parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve_first false S l n parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve_first
  walk

@[agree] theorem launch_agree {p p' : Packet} {target out} (T : Twin n A o g l) (h : Near p p') :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.launch false g n parent ⟨home n, q, e⟩ p target out)
      (scalar.switch.TransitionState.launch false l n parent ⟨0#usize, q, e⟩ p' target out) := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.switch.TransitionState.launch
  walk

@[agree] theorem credit_publish_agree {plan suffix channels count cursor children} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree (Step fun _ _ x y => x.1 = y.1 ∧ Twin n A o { g with packets := x.2.1 } { l with packets := y.2.1 } ∧ x.2.2 = y.2.2)
      (scalar.credit.publish shippedStore parent plan suffix channels count cursor ps children)
      (scalar.credit.publish shippedStore parent plan suffix channels count cursor ps' children) := by
  unfold scalar.credit.publish
  walk

@[agree] theorem credit_return_agree {plan suffix children} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.emit_credit_return g (home n) parent plan suffix children)
      (scalar.switch.TransitionState.emit_credit_return l 0#usize parent plan suffix children) := by
  unfold scalar.switch.TransitionState.emit_credit_return
  walk

end LocalProof
