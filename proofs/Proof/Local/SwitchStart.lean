import Proof.Local.SwitchComplete

/-! # The start of a transmission at a switch, in parts

Lemmas for `switch_tx_ready_with`, not yet for the whole handler. They cover the service of a FIFO, static
priority or WFQ port, with and without PFC, the event of the sent packet, the credits that go back, and the
choice of DRR and WRR. Open is `serve_round_robin`: after a service, DRR looks through the queue for another
packet of the class, and skips a packet that the table does not have. Its lemma needs that both tables have
each waiting packet. That should follow when both calls return, because the choice reads every waiting packet
first, and fails on a missing one. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof StoreProof
open Completion (bound same)
open DispatchProof.SwitchArm (packets)

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State}

/-- The LP that a packet goes to next, by the image alone. -/
@[agree] theorem behind_agree {flow kind route p e} (T : Twin n A o g l) :
    Agree Eq (scalar.TransitionState.lp_behind g flow kind route p e) (scalar.TransitionState.lp_behind l flow kind route p e) := by
  unfold scalar.TransitionState.lp_behind scalar.TransitionState.route_target scalar.TransitionState.link
  walk

@[agree] theorem target_agree {p p' : Packet} {e} (T : Twin n A o g l) (h : Near p p') : Agree Eq
    (scalar.TransitionState.packet_remote_target_for_mode false g p e) (scalar.TransitionState.packet_remote_target_for_mode false l p' e) := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.TransitionState.packet_remote_target_for_mode scalar.TransitionState.packet_remote_target_for scalar.TransitionState.next_lp
    scalar.TransitionState.flow
  walk

@[agree] theorem step_agree {p p' : Packet} {e} (T : Twin n A o g l) (h : Near p p') :
    Agree (Both Eq) (scalar.TransitionState.packet_step false g p e) (scalar.TransitionState.packet_step false l p' e) := by
  obtain ⟨_, rfl, _⟩ := h
  unfold scalar.TransitionState.packet_step
  walk

@[agree] theorem incoming_agree {p p' : Packet} {at'} (T : Twin n A o g l) (h : Near p p') :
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

/-- No packet waits at the host of a switch. -/
theorem Twin.quiet (T : Twin n A o g l) (kind : n.kind = .Switch) (p : Nat) : p ∉ waiting l := by
  have := T.role
  simp only [Role, kind] at this
  simp [waiting, T.hosts.same.mpr this]

/-- Both switches start one more transmission of a packet. -/
@[agree] theorem begin_agree {at' : event.NodeId} {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (kind : n.kind = .Switch) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => Near a b ∧ Twin n A o { g with packets := x } { l with packets := y })
      (scalar.residency.start shippedStore ps at' p) (scalar.residency.start shippedStore ps' at' p) := by
  subst h h'
  rintro ⟨_, ps⟩ ⟨_, ps'⟩ one two _ _ rfl rfl
  obtain ⟨inv, _, rfl, one⟩ := stepped (shipped_start _ T.store at' p) one
  obtain ⟨inv', _, rfl, two⟩ := stepped (shipped_start _ T.lstore at' p) two
  obtain ⟨a, hereG, rfl, x⟩ := started one
  obtain ⟨b, hereL, rfl, y⟩ := started two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b hereL
  cases hereG.symm.trans h
  refine ⟨C.near, T.restore inv inv' fun q H M => ?_⟩
  rw [x, y]
  by_cases h : q = p.val
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [show packets g p.val = _ from hereG, show packets l p.val = _ from hereL] at H M
    have count := M.count
    refine ⟨⟨fun _ h => by cases h; exact ⟨_, rfl, C.near, Nat.succ_le_succ C.fewer, nofun⟩, fun h => absurd h (T.quiet kind _)⟩,
      by simp only [sent, Option.elim_some, QueueSpec.Resident.start] at *; omega, fun _ x₀ e => ?_, fun h => absurd h (own _), fun h => absurd h (own _)⟩
    rcases M.other (own _) x₀ e with no | ⟨_, eq, d, t, r⟩
    · exact .inl no
    · cases eq; exact .inr ⟨_, rfl, d, t, r⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩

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

@[agree] theorem serve_head_agree (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => Served a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_head false g parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve_head false l parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve_head
  walk

@[agree] theorem serve_first_agree (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => Served a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_first false false g n parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve_first false false l n parent ⟨0#usize, q, e⟩) := by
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

/-! ## The round-robin schedulers -/

/-- The packets that may leave, up to the congestion bit. -/
abbrev Alikes (a b : scalar.pfc.order.Eligible) : Prop := a.slots = b.slots ∧ Nears a.packets.val b.packets.val

theorem Agree.loop₃' {α β ι κ υ τ : Type} {q : ι → κ → υ → τ → Prop} {R : α → β → Prop} {m' : ι → κ → υ → τ → Result β} :
    Lean.Order.admissible fun f : ι → κ → υ → Result α => ∀ i j k t, q i j k t → Agree R (f i j k) (m' i j k t) :=
  Lean.Order.admissible_pi _ fun i =>
    Lean.Order.admissible_apply (fun _ (g : κ → υ → Result α) => ∀ j k t, q i j k t → Agree R (g j k) (m' i j k t)) i Agree.loop₂'

@[agree] theorem candidates_agree {S S' U W : Type} {C F K} {sets left right slots ps ps' i} {c : S} {c' : S'} {k k' : W}
    {F' : core.ops.function.Fn S' event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    (same : ∀ p, Agree (Both Near) (F.call c p) (F'.call c' p)) (class' : ∀ p, Agree (Both Eq) (K.call k p) (K.call k' p)) (h : Nears ps.val ps'.val) :
    Agree (Both Alikes) (scalar.pfc.order.candidates_loop (T1 := U) C F K sets c k left right slots ps i)
      (scalar.pfc.order.candidates_loop C F' K sets c' k' left right slots ps' i) := by
  have := scalar.pfc.order.candidates_loop.fixpoint_induct C F K sets c k left right (fun f => ∀ slots ps i ps', Nears ps.val ps'.val → Agree (Both Alikes) (f slots ps i)
    (scalar.pfc.order.candidates_loop C F' K sets c' k' left right slots ps' i)) Agree.loop₃' (fun f ih slots ps i ps' h => ?_) slots ps i ps' h
  · exact this
  rw [scalar.pfc.order.candidates_loop]
  walk

theorem nears_new : Nears (alloc.vec.Vec.new Packet).val (alloc.vec.Vec.new Packet).val := .nil

inductive Selects : scalar.PfcSelection → scalar.PfcSelection → Prop
  | mk {i a b c l} : Near a b → Selects ⟨i, a, c, l⟩ ⟨i, b, c, l⟩

@[agree] theorem winner_agree {a b rank l} (h : Alikes a b) : Agree Selects (scalar.pfc.order.Eligible.winner a rank l) (scalar.pfc.order.Eligible.winner b rank l) := by
  obtain ⟨h, near⟩ := h
  unfold scalar.pfc.order.Eligible.winner
  rw [h]
  walk

/-- The rows of the schedulers are outside the relation. -/
@[agree] theorem record_agree {α : Type} {parent q before p k} {x : model.SchedulerKind α} {s s' : Slice Packet} :
    Agree (fun _ _ => True) (scalar.round_robin.record parent q before x s p k) (scalar.round_robin.record parent q before x s' p k) :=
  fun _ _ _ _ => trivial

@[agree] theorem eligible_agree (T : Twin n A o g l) :
    Agree (Step fun a b x y => Alikes a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.eligible_packets false g ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.eligible_packets false l ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.eligible_packets scalar.switch.unpaused_packets
  walk <;> exact nears_new

end LocalProof
