import Proof.Accept.Validated

/-! # A TCP attempt present at the cut is data of its sender

The map and packet lookup establish ownership by flow. Direction
and allocation rule out feedback and switch control frames. The
remaining cases use the token, notice and trim checks. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live
open DispatchProof.Start DispatchProof.Model DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf flowOf receiversOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- Transport of any timer packet when its flow has a sender. The two receiver
timers use the receiver tables, even if the generator has finished. -/
theorem Accepted.timer_transport (a : Accepted HPCC SPRAY SWIFT TRIM im last)
    {s : image.HostState} (hs : s ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val)
    {d : Packet} (md : d ∈ im.initial_packets.val) (flow : d.flow = g.flow) (timer : kindOf d.kind = .rocePacingTimer) :
    (∃ r, d.kind = .RocePacingTimer ∧ g.kind = .Roce r) ∨
    (∃ q, d.kind = .HpccPacingTimer ∧ g.kind = .Hpcc q) ∨
    (∃ q, (d.kind = .SwiftPacingTimer ∨ d.kind = .SwiftDrainTimer) ∧ g.kind = .Swift q) ∨
    (∃ h, (d.kind = .FalconPacingTimer ∨ d.kind = .FalconAckTimer) ∧ g.kind = .Falcon h) ∨
    (∃ t, d.kind = .TcpPacingTimer ∧ g.kind = .Tcp t) := by
  obtain ⟨f, id, owns⟩ := a.packets.owned d md timer
  have single : ∀ t ∈ im.host_states.val, ∀ g' ∈ t.generators.val, g'.flow = f.id → g' = g :=
    fun _ ht _ mg' eq => (sender_once a.lone ht hs mg' mg (eq.trans (id.trans flow))).2
  have sent : ∀ {k : image.FlowGeneratorKind}, (senderOf im f.id).map (·.1.kind) = some k → g.kind = k := fun {k} found => by
    obtain ⟨sender, look, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨t, ht, _, mg', rfl, eq⟩ := sender_found look
    exact single t ht _ mg' eq ▸ rfl
  have paced := fun kind => ownToken_bbr (im := im) (q := d) (f := f) kind owns
  unfold ownToken at owns
  cases kind : d.kind <;> rw [kind] at timer <;> simp only [kind] at owns <;> cases timer
  case SwiftDrainTimer =>
    obtain ⟨r, mr, eq⟩ := List.any_eq_true.mp owns
    obtain ⟨t, ht, mr⟩ := List.mem_flatMap.mp mr
    obtain ⟨u, hu, g', mg', q', own, swift, _⟩ := a.vetted.receivers t ht r mr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
    exact .inr (.inr (.inl ⟨q', .inr rfl, single u hu g' mg' (own.trans eq.1) ▸ swift⟩))
  case FalconAckTimer =>
    obtain ⟨u, hu, g', mg', own, h, tag⟩ := a.falcons.senders a.lone d md (by rw [kind]; rfl)
    exact .inr (.inr (.inr (.inl ⟨h, .inr rfl, single u hu g' mg' (own.trans id.symm) ▸ tag⟩)))
  case TcpPacingTimer =>
    obtain ⟨_, run, _⟩ := paced kind
    obtain ⟨u, hu, g', mg', own, t, _, _, tcp, _⟩ := a.bbrs.owner a.hosts run
    exact .inr (.inr (.inr (.inr ⟨t, rfl, single u hu g' mg' own ▸ tcp⟩)))
  all_goals
    cases found : (senderOf im f.id).map (·.1.kind) with
    | none => simp [found] at owns
    | some k => cases k <;> simp [found] at owns; simp [sent found]


theorem Accepted.attempt_data (a : Accepted HPCC SPRAY SWIFT TRIM im last)
    (controls : TcpClaims.ControlRows im) : TcpClaims.DataAt im := by
  intro n s g q mq source flow
  have ms := List.mem_of_getElem? source.slot
  have mg := source.member
  obtain ⟨t, e, tcp, status, active, which⟩ := source.tcp
  have pos : im.nodes.val.length ≠ 0 := by
    intro empty
    have mem := source.node
    rw [List.length_eq_zero_iff.mp empty] at mem
    cases mem
  cases kind : kindOf q.kind with
  | data => rfl
  | feedback =>
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
    obtain ⟨f, start, id, lookup, _⟩ := Senders.placed_at a.sends source.node source.host source.slot at'
    have mf := List.mem_of_getElem? lookup
    have apart := (a.flows.different a.staging a.single ms mg (fun c k => by rw [tcp] at k; cases k) mf id).2
    obtain ⟨f', mf', id', _, _, _, nodes, owner, seq, size, run, _⟩ := a.numbered q mq
    have ids : (im.flows.val.map (·.id.val)).Nodup := by simpa [slice_val] using flow_ids_unique a.flowIds
    cases List.inj_on_of_nodup_map ids mf mf' (congrArg UScalar.val ((id.trans flow).trans id'.symm))
    have eq := (owner_checked (size ▸ pos) run).1
    rw [size] at eq
    exact (apart (UScalar.eq_of_val_eq (by rw [start, source.owner, ← eq, TcpClaims.receiver run kind]))).elim
  | pfc h =>
    obtain ⟨d, md, role, own⟩ := controls.switch mq ⟨h, kind⟩ pos
    cases List.inj_on_of_nodup_map a.nodup source.node md (source.owner.trans own.symm)
    cases source.host.symm.trans role
  | rocePacingTimer =>
    rcases a.timer_transport ms mg mq flow.symm kind with
      ⟨_, _, tag⟩ | ⟨_, _, tag⟩ | ⟨_, _, tag⟩ | ⟨_, _, tag⟩ | ⟨_, token, _⟩
    iterate 4 cases tcp.symm.trans tag
    -- The token of the departures of this sender is no attempt.
    obtain ⟨f, id, owns⟩ := a.packets.owned q mq kind
    obtain ⟨row, run, named⟩ := ownToken_bbr token owns
    obtain ⟨u, hu, g', mg', own, t', _, _, tcp', checked⟩ := a.bbrs.owner a.hosts run
    obtain ⟨_, rfl⟩ := sender_once a.lone ms hu mg mg' (flow.trans (id.symm.trans own.symm))
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (tcp.symm.trans tcp')
    obtain ⟨one, two⟩ := checked.unclaimed active status mq token named
    rcases which with is | is
    · exact (one is).elim
    · exact (two is).elim
  | stageNotify =>
    have notice : q.kind = .StageNotify := by
      cases k : q.kind <;> rw [k] at kind <;> cases kind
    obtain ⟨h, mh, pair, mem, label, run⟩ := a.durations.notices q mq notice
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
    have entry := (List.getElem?_zip_eq_some.mp at').1
    have eq := a.single h mh pair.1 (List.mem_of_getElem? entry) s ms g mg (label.trans flow.symm)
    simp [validate.senders.notified, validate.senders.notifies, eq, tcp] at run
  | roceTrimmed =>
    have seq := a.sequenced.1 q mq s ms g mg flow
    rw [tcp] at seq
    cases shape : q.kind <;> rw [shape] at kind <;> cases kind
    simp [edgeOf, shape] at seq

theorem Accepted.reservations (a : Accepted HPCC SPRAY SWIFT TRIM im last) (active : OnSpec.Falcon.Active im) :
    OnSpec.Attempts.Reservations im := by
  obtain ⟨claims, controls⟩ := a.attempts active
  exact TcpClaims.reservations claims a.attempted a.unstarted a.hosts ⟨a.dense, a.hosts.1⟩ a.asked (a.attempt_data controls)

end DispatchProof.Accept
