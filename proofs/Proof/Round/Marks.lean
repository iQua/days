import Proof.Round.Link
import Proof.Local.RowsLive

/-! # What a start at a switch does to the packets

`starts_marks`: when a switch starts a transmission, a packet that was stored stays stored, and its header changes at most in the congestion bit. The
proof reads each function of the arm and needs only the invariant of the packet store. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchReady (Leads leads_ok leads_bind)
open DispatchProof.SwitchArm (packets)

private abbrev Store := packet_store.PacketStore scalar.ResidentPacket
private abbrev table (s : Store) := StoreProof.specOf StoreProof.storeView s

/-- The packets of `a` are still in `b`, with the same headers but for the congestion bit. -/
structure Keeps (a b : Store) : Prop where
  store : StoreProof.StoreInv StoreProof.payloadOf a → StoreProof.StoreInv StoreProof.payloadOf b
  kept : StoreProof.StoreInv StoreProof.payloadOf a → ∀ p e, table a p = some e → ∃ e', table b p = some e' ∧ Near e'.descriptor e.descriptor

theorem Keeps.refl (a : Store) : Keeps a a := ⟨id, fun _ _ e is => ⟨e, is, .refl _⟩⟩

theorem Keeps.trans {a b c : Store} (x : Keeps a b) (y : Keeps b c) : Keeps a c :=
  ⟨y.store ∘ x.store, fun inv p e is => by
    obtain ⟨e₁, is₁, near₁⟩ := x.kept inv p e is
    obtain ⟨e₂, is₂, near₂⟩ := y.kept (x.store inv) p e₁ is₁
    exact ⟨e₂, is₂, near₂.trans near₁⟩⟩

/-! ## Reading a call -/

theorem leads_known {α β : Type} {m : Result α} {f : α → Result β} {Q : α → Prop} {P : β → Prop} (known : Leads m Q) (rest : ∀ a, Q a → Leads (f a) P) :
    Leads (m >>= f) P := fun b run => by
  obtain ⟨a, is, run⟩ := Completion.bound run
  exact rest a (known a is) b run

theorem leads_try {α β : Type} {r : core.result.Result α scalar.ExecutionError}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never scalar.ExecutionError) α → Result β} {P : β → Prop}
    (good : ∀ a, r = .Ok a → Leads (f (.Continue a)) P) (bad : ∀ e, r = .Err e → Leads (f (.Break (.Err e))) P) :
    Leads (core.result.Result.Insts.CoreOpsTry.branch r >>= f) P := fun b run => by
  rcases SwitchReady.passed run with ⟨a, is, run⟩ | ⟨e, is, run⟩
  · exact good a is b run
  · exact bad e is b run

theorem leads_failed {α β : Type} {e : scalar.ExecutionError} {f : core.result.Result α scalar.ExecutionError → Result β} {P : β → Prop} (rest : Leads (f (.Err e)) P) :
    Leads (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame scalar.ExecutionError) (.Err e) >>= f) P := fun b run =>
  rest b (by simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using run)

theorem leads_ite {β : Type} {c : Prop} [Decidable c] {a b : Result β} {P : β → Prop} (yes : c → Leads a P) (no : ¬c → Leads b P) : Leads (if c then a else b) P := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- A call that returns keeps the packets of `s`. -/
abbrev Keeping (s : Store) {α β : Type} (now : β → Store) (out : core.result.Result α scalar.ExecutionError × β) : Prop := ∀ a, out.1 = .Ok a → Keeps s (now out.2)

/-! ## The store -/

theorem started_keeps {s : Store} {id : event.NodeId} {p : event.PayloadId} {ps : Store} {a : image.PacketDescriptor}
    (run : scalar.residency.start packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore s id p = ok (.Ok a, ps)) : Keeps s ps := by
  have all : ∀ inv : StoreProof.StoreInv StoreProof.payloadOf s, StoreProof.StoreInv StoreProof.payloadOf ps ∧
      ∀ p e, table s p = some e → ∃ e', table ps p = some e' ∧ Near e'.descriptor e.descriptor := fun inv => by
    obtain ⟨inv', spec, _⟩ := DispatchProof.Host.start inv run
    refine ⟨inv', fun q e is => ?_⟩
    unfold StoreSpec.start at spec
    split at spec
    · cases spec
    · split at spec
      · cases spec
      · rename_i v there _
        obtain ⟨_, eq⟩ := Prod.mk.inj (Except.ok.inj spec)
        rw [table, ← eq]
        by_cases same : q = p.val
        · subst same
          cases Option.some.inj (is.symm.trans there)
          exact ⟨_, ite_eq_left rfl, .refl _⟩
        · exact ⟨e, (ite_eq_right same).trans is, .refl _⟩
  exact ⟨fun inv => (all inv).1, fun inv => (all inv).2⟩

theorem start_keeps (s : Store) {ps : Store} (K : Keeps s ps) (id : event.NodeId) (p : event.PayloadId) :
    Leads (scalar.residency.start packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore ps id p) (Keeping s _root_.id) := by
  rintro ⟨r, ps⟩ run a rfl
  exact K.trans (started_keeps run)

variable (s : Store) {x : State}

theorem transmission_keeps (K : Keeps s x.packets) (id : event.NodeId) (p : event.PayloadId) :
    Leads (scalar.TransitionState.start_transmission x id p) (Keeping s (·.packets)) := by
  unfold scalar.TransitionState.start_transmission
  refine leads_known (start_keeps s K id p) ?_
  rintro ⟨r, ps⟩ h
  exact leads_ok h

theorem marked_keeps (K : Keeps s x.packets) (p : event.PayloadId) (packet : image.PacketDescriptor) :
    Leads (scalar.record.marked scalar.TransitionState.Insts.Days_executorScalarRecordSink x p packet) (Keeping s (·.packets)) := by
  rintro ⟨r, y⟩ run a rfl
  refine K.trans ⟨fun inv => ?_, fun inv q e is => ?_⟩
  · obtain ⟨_, ps, rfl, kept, _⟩ := SwitchReady.marked_store inv run
    exact kept
  · obtain ⟨_, ps, rfl, _, _, eq⟩ := SwitchReady.marked_store inv run
    show ∃ e', table ps q = some e' ∧ _
    rw [table, eq]
    by_cases same : q = p.val
    · refine ⟨_, (ite_eq_left same).trans (congrArg _ is), e.descriptor.ecn_marked, ?_, fun _ => ?_⟩ <;> simp
    · exact ⟨e, (ite_eq_right same).trans is, .refl _⟩

theorem observe_keeps (K : Keeps s x.packets) (packet : image.PacketDescriptor) :
    Leads (scalar.record.observe scalar.TransitionState.Insts.Days_executorScalarRecordSink x packet) (Keeping s (·.packets)) := by
  rintro ⟨r, y⟩ run a rfl
  obtain ⟨_, _, _, _, rfl⟩ := Completion.observed run
  exact K

/-- A call that enters a control packet keeps the others. -/
theorem published_keeps (K : Keeps s x.packets) {slot : Usize} {parent : event.Event} {suffix : scalar.pfc.egress.Suffix} {before out : alloc.vec.Vec event.Event}
    {w : image.SwitchState} {f y} (P : StoreProof.StoreInv StoreProof.payloadOf x.packets → SwitchReady.Published x y slot.val parent suffix before out w f) : Keeps s y.packets := by
  refine K.trans ⟨fun inv => ?_, fun inv q e is => ?_⟩
  · obtain ⟨_, _, _, _, ps, _, _, _, rfl, kept, _⟩ := P inv
    exact kept
  · obtain ⟨_, _, _, _, ps, _, _, new, _, _, eq, _⟩ := P inv
    show ∃ e', packets y q = some e' ∧ _
    rw [eq]
    cases f with
    | none => exact ⟨e, is, .refl _⟩
    | some f =>
      have ne : q ≠ f.1.event.payload.val := fun h => by rw [h] at is; exact nomatch is.symm.trans (new f rfl)
      exact ⟨e, (ite_eq_right ne).trans is, .refl _⟩

theorem publish_keeps (K : Keeps s x.packets) (slot : Usize) (parent : event.Event) (plan : Option scalar.PfcFramePlan) (suffix : scalar.pfc.egress.Suffix) (before : alloc.vec.Vec event.Event) :
    Leads (scalar.switch.TransitionState.publish_switch_children x slot parent plan suffix before) (Keeping s (·.1.packets)) := by
  rintro ⟨r, y, out⟩ run a rfl
  have read := run
  unfold scalar.switch.TransitionState.publish_switch_children at read
  obtain ⟨selected, _, read⟩ := Completion.bound read
  obtain ⟨_, _, read⟩ := Completion.bound read
  obtain ⟨_, _, read⟩ := Completion.bound read
  obtain ⟨⟨w, _⟩, look, _⟩ := Completion.bound read
  exact published_keeps s K fun inv => SwitchReady.published (SwitchArm.taken look).1 inv run

theorem return_keeps (K : Keeps s x.packets) (slot : Usize) (parent : event.Event) (plan : Option scalar.CreditReturnPlan) (suffix : scalar.pfc.egress.Suffix) (before : alloc.vec.Vec event.Event) :
    Leads (scalar.switch.TransitionState.emit_credit_return x slot parent plan suffix before) (Keeping s (·.1.packets)) := by
  rintro ⟨r, y, out⟩ run a rfl
  have read := run
  unfold scalar.switch.TransitionState.emit_credit_return at read
  obtain ⟨_, _, read⟩ := Completion.bound read
  obtain ⟨_, _, read⟩ := Completion.bound read
  obtain ⟨⟨w, _⟩, look, _⟩ := Completion.bound read
  exact published_keeps s K fun inv => SwitchReady.published_return (SwitchArm.taken look).1 inv run

/-! ## The parts of the arm -/

theorem live_keeps {bit} (K : Keeps s x.packets) (n : Node) :
    Leads (scalar.sack.TransitionState.live_sack x n bit) fun out => ∀ t, out.1 = .Ok t → ∀ u, Keeps s (out.2 (.Ok u)).packets := by
  rintro ⟨r, b⟩ run t rfl u
  have rest := (Rowed.live run u).rest
  dsimp only at rest ⊢
  rw [rest]; exact K

theorem take_keeps (K : Keeps s x.packets) (n : Node) (id : event.PayloadId) (bit : Bool) : Leads (scalar.sack.TransitionState.take_sack x n id bit) (Keeping s (·.packets)) := by
  rintro ⟨r, y⟩ run a rfl
  obtain ⟨_, _, u, live, _, rfl⟩ := take_parts run
  exact live_keeps s K n _ live _ rfl u

theorem put_keeps (K : Keeps s x.packets) (n : Node) (id : event.PayloadId) (row : image.SackReply) :
    Leads (scalar.sack.TransitionState.put_sack x n id row) (Keeping s (·.packets)) := by
  rintro ⟨r, y⟩ run a rfl
  obtain ⟨_, _, u, live, _, rfl⟩ := put_parts run
  exact live_keeps s K n _ live _ rfl u

theorem service_keeps (K : Keeps s x.packets) (node : Node) (parent : event.Event) (slot : Usize) (packet : image.PacketDescriptor)
    (threshold : Option mechanism_trace.PfcThresholdTransitionRecord) (row : Option mechanism_trace.MechanismTransitionRecord) :
    Leads (scalar.switch.TransitionState.observe_service x node parent slot packet threshold row) (Keeping s (·.packets)) := by
  rintro ⟨r, y⟩ run a rfl
  obtain ⟨_, rfl⟩ := SwitchReady.observed run
  exact K

/-- Reads a call. Each part changes no packet, or it is one of the calls `known`. -/
local syntax "reads" ident "[" ident,* "]" : tactic
local macro_rules
  | `(tactic| reads $s [$known,*]) => do
    let alts ← known.getElems.mapM fun k => `(tactic| ((first | refine leads_known ($k $s ?_) ?_ | refine leads_known ($k $s ?_ _) ?_ | refine leads_known ($k $s ?_ _ _) ?_ | refine leads_known ($k $s ?_ _ _ _) ?_ | refine leads_known ($k $s ?_ _ _ _ _) ?_ | refine leads_known ($k $s ?_ _ _ _ _ _) ?_ | refine leads_known ($k $s ?_ _ _ _ _ _ _) ?_); (try dsimp only); solve_by_elim; rintro ⟨_, _⟩ _))
    `(tactic| repeat' first
      $[| $alts:tactic]*
      | (refine leads_ok fun _ _ => ?_; (try dsimp only); solve_by_elim)
      | (refine leads_ok fun _ no => ?_; cases no; done)
      | refine leads_failed ?_
      | refine leads_try (fun _ _ => ?_) (fun _ _ => ?_)
      | refine leads_bind fun _ => ?_
      | refine leads_ite (fun _ => ?_) (fun _ => ?_)
      | dsimp only [uncurry]
      | split)

theorem forward_keeps (K : Keeps s x.packets) (n : Node) (t : core.result.Result event.NodeId scalar.ExecutionError) (packet : image.PacketDescriptor) :
    Leads (scalar.sack.TransitionState.forward_sack x n t packet) (Keeping s (·.packets)) := by
  unfold scalar.sack.TransitionState.forward_sack
  reads s [take_keeps, put_keeps]

theorem mark_keeps (K : Keeps s x.packets) (parent : event.Event) (port : scalar.switch.SwitchPort) (packet : image.PacketDescriptor) (policy : model.EcnRampPolicy) :
    Leads (scalar.switch.TransitionState.mark_leaving x parent port packet policy) (Keeping s (·.1.packets)) := by
  unfold scalar.switch.TransitionState.mark_leaving
  reads s [marked_keeps, observe_keeps]

theorem install_keeps (K : Keeps s x.packets) (n : Node) (packet : image.PacketDescriptor) (record : hpcc.HpccPacketInt) :
    Leads (scalar.TransitionState.install_hpcc_int_at x n packet record) (Keeping s (·.packets)) := by
  unfold scalar.TransitionState.install_hpcc_int_at
  reads s []

theorem deliver_keeps (K : Keeps s x.packets) (t : event.NodeId) (packet : image.PacketDescriptor) (record : hpcc.HpccPacketInt) (bag) :
    Leads (scalar.TransitionState.deliver_hpcc_int x t packet record bag) (Keeping s (·.1.packets)) := by
  unfold scalar.TransitionState.deliver_hpcc_int
  reads s [install_keeps]

theorem dequeue_keeps (K : Keeps s x.packets) (node : event.NodeId) (port : scalar.switch.SwitchPort) (t : event.NodeId) (packet : image.PacketDescriptor) (now : U64) (bag) :
    Leads (scalar.switch.TransitionState.switch_hpcc_dequeue x node port t packet now bag) (Keeping s (·.1.packets)) := by
  unfold scalar.switch.TransitionState.switch_hpcc_dequeue
  reads s [deliver_keeps]

theorem launch_keeps {HPCC : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) (packet : image.PacketDescriptor)
    (t : core.result.Result event.NodeId scalar.ExecutionError) (bag) :
    Leads (scalar.switch.TransitionState.launch HPCC x node parent port packet t bag) (Keeping s (·.1.packets)) := by
  unfold scalar.switch.TransitionState.launch
  reads s [dequeue_keeps]

/-! ## The packet that the port serves -/

theorem eligible_keeps {HPCC : Bool} (K : Keeps s x.packets) (port : scalar.switch.SwitchPort) :
    Leads (scalar.switch.TransitionState.eligible_packets HPCC x port) (Keeping s (·.packets)) := by
  unfold scalar.switch.TransitionState.eligible_packets
  reads s []

theorem round_keeps {HPCC SPRAY : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) :
    Leads (scalar.switch.TransitionState.serve_round_robin HPCC SPRAY x node parent port) (Keeping s (·.packets)) := by
  unfold scalar.switch.TransitionState.serve_round_robin
  reads s [eligible_keeps, transmission_keeps]

theorem first_keeps {HPCC SPRAY : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) :
    Leads (scalar.switch.TransitionState.serve_first HPCC SPRAY x node parent port) (Keeping s (·.packets)) := by
  unfold scalar.switch.TransitionState.serve_first
  reads s [start_keeps]

theorem head_keeps {SPRAY : Bool} (K : Keeps s x.packets) (parent : event.Event) (port : scalar.switch.SwitchPort) :
    Leads (scalar.switch.TransitionState.serve_head SPRAY x parent port) (Keeping s (·.packets)) := by
  unfold scalar.switch.TransitionState.serve_head
  reads s [start_keeps]

theorem high_keeps {SPRAY : Bool} (K : Keeps s x.packets) (parent : event.Event) (port : scalar.switch.SwitchPort) (p : event.PayloadId) :
    Leads (scalar.switch.TransitionState.serve_high SPRAY x parent port p) (Keeping s (·.packets)) := by
  unfold scalar.switch.TransitionState.serve_high
  reads s [start_keeps, transmission_keeps]

set_option maxHeartbeats 4000000 in
theorem serve_keeps {HPCC SPRAY TRIM : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) :
    Leads (scalar.switch.TransitionState.serve HPCC SPRAY TRIM x node parent port) (Keeping s (·.packets)) := by
  unfold scalar.switch.TransitionState.serve
  reads s [eligible_keeps, start_keeps, transmission_keeps, round_keeps, first_keeps, head_keeps, high_keeps]

set_option maxHeartbeats 4000000 in
theorem credit_keeps {HPCC SPRAY : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (port : scalar.switch.SwitchPort) (before : alloc.vec.Vec event.Event) (bag) :
    Leads (scalar.switch.TransitionState.switch_credit_tx_ready HPCC SPRAY x node parent port before bag) (Keeping s (·.1.packets)) := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  reads s [start_keeps, transmission_keeps, launch_keeps, service_keeps, return_keeps]

set_option maxHeartbeats 4000000 in
/-- **A start at a switch keeps each stored packet**, with the same header but for the congestion bit. -/
theorem ready_keeps {HPCC SPRAY TRIM : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (before : alloc.vec.Vec event.Event) (bag) :
    Leads (scalar.switch.TransitionState.switch_tx_ready_with HPCC SPRAY TRIM x node parent before bag) (Keeping s (·.1.packets)) := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  reads s [credit_keeps, serve_keeps, mark_keeps, launch_keeps, service_keeps, forward_keeps, publish_keeps]

/-- The call of a handler at a switch for the event `.TxReady` is the start above. -/
theorem selected_keeps {HPCC SPRAY TRIM : Bool} (K : Keeps s x.packets) (node : Node) (parent : event.Event) (before : alloc.vec.Vec event.Event) (bag) :
    Leads (scalar.TransitionState.dispatch_selected HPCC SPRAY TRIM x node .SwitchTxReady parent before bag) (Keeping s (·.1.packets)) := by
  unfold scalar.TransitionState.dispatch_selected
  refine leads_bind fun _ => ?_
  dsimp only
  refine leads_known (ready_keeps s ?_ node parent before bag) ?_
  · exact K
  rintro ⟨_, _⟩ kept
  dsimp only [uncurry]
  refine leads_try (fun _ is => leads_ok fun _ _ => kept _ is) fun _ _ => leads_failed (leads_ok fun _ no => ?_)
  cases no

/-- **A start at a switch changes the header of a packet at most in the congestion bit.** -/
theorem starts_marks {HPCC S F T : Bool} {n : Node} {a : Raw} {g g' : State} {cs : List Raw} (call : Calls HPCC S F T n a g g' cs) (switch : n.kind = .Switch) (due : a.kind = .TxReady)
    (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) {q : Nat} {x₀ x : Entry} (was : packets g q = some x₀) (now : packets g' q = some x) : Near x.descriptor x₀.descriptor := by
  obtain ⟨h, out, target, run, _⟩ := call
  obtain ⟨_, _, _, role⟩ := dispatch_target target
  have kindA : kind a.kind = .txReady := by rw [due]; rfl
  have kindN : (descriptor n).kind = .switch := by simp only [descriptor, switch]; rfl
  rw [kindA, kindN] at role
  obtain rfl : h = .SwitchTxReady := by cases h <;> first | rfl | cases role
  have kept : Keeps g.packets g'.packets := by
    cases F with
    | false =>
      obtain ⟨o, run⟩ := run
      exact selected_keeps _ (.refl _) _ _ _ _ _ run _ rfl
    | true =>
      have other : model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq n.kind .Host = ok false := by
        rw [switch]; simp [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq, model.NodeKind.read_discriminant]
      simp only [ite_true] at run
      unfold scalar.TransitionState.dispatch_swift_selected at run
      rw [other, bind_ok] at run
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨r, y, c, o⟩, inner, run⟩ := Completion.bound run
      dsimp only [uncurry] at run
      cases Completion.same run
      exact selected_keeps _ (.refl _) _ _ _ _ _ inner _ rfl
  obtain ⟨x', now', near⟩ := kept.kept store q x₀ was
  cases now.symm.trans now'
  exact near

/-- Each step of the serial engine is a call of the handler. -/
theorem Serial.called {m : Mark} {HPCC S F T : Bool} {horizon : Nat} {g g' : State} {es es' : List Event} {log : List Step} (run : Serial m HPCC S F T horizon g es log g' es') {s : Step}
    (mem : s ∈ log) : ∃ n, Calls HPCC S F T n s.parent s.before s.called s.children := by
  induction run with
  | over => cases mem
  | step u n at' _ _ call _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨n, at'.1 ▸ call⟩
    · exact ih later

end RoundProof
