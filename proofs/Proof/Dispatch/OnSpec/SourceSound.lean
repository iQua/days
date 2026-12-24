import Proof.Dispatch.HostMoves
import Proof.Dispatch.OnSpec.HostStands
import Proof.Source.Admit
import Proof.Source.Preserve

/-! # The state of a constant source in a run

`SourceSpec.Constant.Consistent` says that the source counted its packets and bytes, and that its next emission is the
one of the specification. Each packet that the source makes keeps it so (`constant_emits`), and no other call writes a constant source
(`Steady.moved`). [StageSource.lean](StageSource.lean) proves from this that it holds in the whole run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

/-- **The sender `g` that started as `g₀` keeps to its specification**, if `g₀` is a constant source. The configuration
    never changes. -/
def Steady (stop : U64) (g₀ g : image.FlowGeneratorState) : Prop := ∀ c, g₀.kind = .Constant c → g.kind = .Constant c ∧
  (SourceProof.spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission)

section
variable {g g' : image.FlowGeneratorState} {c : image.ConstantGenerator}

/-- **A step of the source that returns was due.** -/
theorem constant_due {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' : U64} {out}
    (step : scalar.source.constant node nodes stop a packet g seq = ok (.Ok out, g', seq')) : ∃ c, g.kind = .Constant c ∧
      g.next_emission.status = .Scheduled ∧ g.next_emission.departure_time_ns = a.key.time_ns ∧ g.next_emission.payload = a.payload := by
  obtain ⟨_, c, kind, _⟩ | ⟨c, kind⟩ : (∃ _ : Unit, ∃ c, g.kind = .Constant c ∧ True) ∨ ∃ c, g.kind = .Constant c := by
    have all : Sizes.Holds (scalar.source.constant node nodes stop a packet g seq) fun res => ∀ t, res.1 = .Ok t → ∃ c, g.kind = .Constant c := by
      unfold scalar.source.constant
      unwind
      all_goals intro t eq
      all_goals first
        | (simp at eq; done)
        | exact ⟨_, ‹g.kind = .Constant _›⟩
    exact .inr (all _ step _ rfl)
  all_goals
    refine ⟨c, kind, ?_⟩
    unfold scalar.source.constant at step
    simp only [SourceProof.ne_status, SourceProof.ne_payload, bind_ok] at step
    by_cases status : g.next_emission.status = .Scheduled
    case neg => cases is : g.next_emission.status <;> simp_all [SourceProof.status]
    by_cases time : g.next_emission.departure_time_ns = a.key.time_ns
    case neg => simp [status, time] at step
    by_cases token : g.next_emission.payload = a.payload
    case neg => simp [status, time, token] at step
    exact ⟨status, time, token⟩

/-- **The step of a constant source is the one of the specification**, and it keeps the source consistent. -/
theorem constant_emits {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' : U64} {out}
    (step : scalar.source.constant node nodes stop a packet g seq = ok (.Ok out, g', seq')) (kind : g.kind = .Constant c)
    (size : packet.size_bytes = c.packet_size_bytes)
    (good : (SourceProof.spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission)) :
    SourceProof.Emitted c stop node nodes seq packet g g' out seq' ∧ g'.kind = .Constant c ∧
      (SourceProof.spec c).Consistent stop.val g'.packets_emitted.val g'.bytes_emitted.val (SourceProof.next g'.next_emission) := by
  obtain ⟨_, _, due⟩ := constant_due step
  obtain ⟨_, _, _, run, spec⟩ := SourceProof.constant_refines node nodes stop a packet g c seq kind due size good
  have eq := Completion.same (step.symm.trans run)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have spec : SourceProof.Emitted c stop node nodes seq packet g g' out seq' := spec
  have ⟨counted, sent, next, _, _, _, kind', _⟩ := spec
  refine ⟨spec, kind'.trans kind, ?_⟩
  rw [counted, sent, next]
  exact SourceSpec.Constant.emit_consistent _ _ _

/-! ## The other calls refuse a constant source -/

/-- The restart after a pause serves only queue pairs. -/
theorem constant_unrestarted {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {pairs records o records'} (kind : g.kind = .Constant c)
    (step : scalar.pfc.resume.restart_one read a stop g pairs ctx records = ok (.Ok o, g', records')) : False := by
  have all : Sizes.Holds (scalar.pfc.resume.restart_one read a stop g pairs ctx records)
      fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.pfc.resume.restart_one scalar.selective.resume_one
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

/-- No pair ticks for a constant source. -/
theorem constant_unticked {HPCC some : Bool} {x next sourced pfc sel rows t seq total pfc' sel' rows'} (kind : g.kind = .Constant c)
    (step : scalar.host.pair.tick (transportOf g.kind some) HPCC x g next sourced pfc sel rows =
      ok (.Ok t, g', seq, total, pfc', sel', rows')) : False := by
  rw [kind] at step
  cases some with
  | false =>
    have all : Sizes.Holds (scalar.host.pair.go_back_n HPCC x g next sourced pfc rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.go_back_n
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_left rfl] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := Completion.bound step
    cases Completion.same done
    exact all _ step _ rfl
  | true =>
    have all : Sizes.Holds (scalar.host.pair.selective_repeat x g next sourced pfc sel rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.selective_repeat
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_right (by simp [scalar.host.pair.GO_BACK_N, scalar.host.pair.SELECTIVE]), ite_eq_left rfl] at step
    exact all _ step _ rfl

/-- No rate source and no DCQCN source ticks for it. -/
theorem constant_untimed {a : Raw} {d next sourced seq total o source} (kind : g.kind = .Constant c)
    (step : SourceSteps net a d g next sourced o g' seq total source) : False := by
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨_, _, _, run, _⟩ := step
    obtain ⟨_, is⟩ := due run
    cases kind.symm.trans is.1
  | Rate =>
    obtain ⟨nodes, _, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.source.rate a.target nodes net.stop_time_ns a d g next sourced) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.source.rate
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    exact all _ step _ rfl

/-- **No other listed call writes a constant source**, on a host without stages. The feedback counter is no part of its state. The
    two exceptions are the arrival of its own packet and a pacing timer, which may be for a stage message. -/
theorem Steady.moved {HPCC : Bool} {a : Raw} {stop : U64} {g₀ : image.FlowGeneratorState} (move : Moved HPCC k a g g')
    (alone : ¬Staged k.state.stages.val) (other : a.kind ≠ .PacketArrival) (still : a.kind ≠ .PacingTimer) (old : Steady stop g₀ g) :
    Steady stop g₀ g' := by
  intro c is
  obtain ⟨kind, good⟩ := old c is
  cases move with
  | start staged _ => exact absurd staged alone
  | tallied one => exact ⟨kind, good⟩
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | restart step => exact (constant_unrestarted kind step).elim
  | pairTimeout own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', _⟩ | ⟨_, kind', _⟩ <;> cases kind.symm.trans kind'
  | pairTick here own which size step => exact (constant_unticked kind step).elim
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | hpccAck on step =>
    obtain ⟨_, _, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | constant => exact absurd ‹a.kind = .PacketArrival› other
  | source step => exact (constant_untimed kind step).elim
  | cnp step => obtain ⟨_, is⟩ := noticed step; cases kind.symm.trans is
  | ends => exact absurd ‹a.kind = .PacingTimer› still

end

/-! ## The whole run -/

/-- The image has no stage message if it has no stages. The validator accepts such a packet only for a stage. -/
def Silent (im : image.SimulationImage) : Prop := ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → Edges.Noticed im q.flow

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- Two descriptors with the same facts are both stage messages, or neither is. -/
theorem notice_kind {k : image.PacketKind} : kindOf k = .stageNotify ↔ k = .StageNotify := by
  cases k <;> simp [kindOf]

/-- **What the run says of the packet of a pacing timer.** -/
theorem told_timed (fits : r.fits = Edges.Fits r.net) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u) :
    Given r.net (factsOf u.2) ∨ Edges.Fits r.net (factsOf u.2) := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨c, here, there, _⟩ := during.carries _ pending ⟨congrArg EventProof.kind kind, carries⟩
  cases Option.some.inj (there.symm.trans known)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl := Option.some.inj is
    have := during.fits _ (factsOf e.descriptor) (by change (SwitchArm.packets x _).map _ = _; rw [stored]; rfl)
    have this : Given r.net _ ∨ r.fits _ := this.imp (·.2) id
    rwa [fits] at this

/-- **The image names the flow of the packet of a pacing timer.** -/
theorem timed_flow (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u) :
    u.2.flow.val = tokenFlow r.image a := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨c, here, there, _⟩ := during.carries _ pending ⟨congrArg EventProof.kind kind, carries⟩
  cases Option.some.inj (there.symm.trans known)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl := Option.some.inj is
    have held : r.facts.identity x a.payload.val = some (factsOf e.descriptor) := by
      change (SwitchArm.packets x a.payload.val).map _ = _; rw [show SwitchArm.packets x a.payload.val = some e from stored]; rfl
    unfold tokenFlow
    rw [listed.packet (identified_iff.mpr ⟨during.known _ _ held, (during.fits _ _ held).imp (·.1) id⟩)]
    rfl

/-- **A packet that arrives at its source is data.** -/
theorem brought_data (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacketArrival) {packet : image.PacketDescriptor}
    (brings : Brings r.values.content a packet) : kindOf packet.kind = .data := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨_, brought⟩ := brings
  obtain ⟨c, here, there, _⟩ := during.comes _ pending (.inr (congrArg EventProof.kind kind))
  cases Option.some.inj (there.symm.trans brought)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl : e.descriptor = packet := congrArg Prod.snd (Option.some.inj is)
    have data : (r.image.packetIdentity a.payload.val).kind = .data := ((during.begins _ pending).source (congrArg EventProof.kind kind)).1
    have held : r.facts.identity x a.payload.val = some (factsOf e.descriptor) := by
      change (SwitchArm.packets x a.payload.val).map _ = _; rw [show SwitchArm.packets x a.payload.val = some e from stored]; rfl
    rwa [listed.packet (identified_iff.mpr ⟨during.known _ _ held, (during.fits _ _ held).imp (·.1) id⟩)] at data

/-- A path of steps that each keep `P`. -/
theorem kept_senders {T : Type} {R P : T → T → Prop} (step : ∀ {x y z}, P x y → R y z → P x z) {l m n : List T}
    (old : List.Forall₂ P l m) (path : List.Forall₂ (Relation.ReflTransGen R) m n) : List.Forall₂ P l n := by
  induction old generalizing n with
  | nil => cases path; exact .nil
  | cons h _ ih =>
    cases path with
    | cons first rest =>
      refine .cons ?_ (ih rest)
      induction first with
      | refl => exact h
      | tail _ last more => exact step more last

/-- A change of one sender keeps the others. -/
theorem replaced_sender {T : Type} {P : T → T → Prop} {l m : List T} {i : Nat} {g g' : T} (old : List.Forall₂ P l m) (at' : m[i]? = some g)
    (one : ∀ g₀, l[i]? = some g₀ → P g₀ g → P g₀ g') : List.Forall₂ P l (m.set i g') := by
  induction old generalizing i with
  | nil => cases at'
  | @cons g₀ _ _ _ h _ ih =>
    cases i with
    | zero => cases Option.some.inj at'; exact .cons (one g₀ rfl h) ‹_›
    | succ i => exact .cons h (ih at' one)

end DispatchProof.OnSpec
