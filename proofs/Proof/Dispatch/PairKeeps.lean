import Proof.Dispatch.PairMade
import Proof.Dispatch.Facts

/-! # What a pacing tick keeps of its queue pair

A tick sends at most the next packet. So the flow's constants stay, what is acknowledged
stays, each packet still starts at a packet boundary, and a pair that is done stays done.
This is the part of `Still` (`Facts.lean`) that a tick owes. -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime Sizes
open HostArm (Counted Edge Idle Counts fixedOf)

/-! ## Go-back-N -/

/-- The sequence number moves from `sent` by one packet, or stays. -/
structure Moves (r r' : image.RoceGenerator) (bytes bytes' : U64) : Prop where
  mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes
  total : r'.pacer.total_bytes = r.pacer.total_bytes
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  una : r'.snd_una = r.snd_una
  sent : (r'.next_psn = r.next_psn ∧ bytes' = bytes) ∨
    r.next_psn.val < r.pacer.total_bytes.val ∧
    r'.next_psn.val = r.next_psn.val + min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.next_psn.val) ∧
    ((r.next_psn.val < bytes.val ∧ bytes' = bytes) ∨ (bytes.val ≤ r.next_psn.val ∧ bytes' = r'.next_psn))

theorem Moves.refl {r : image.RoceGenerator} {bytes : U64} : Moves r r bytes bytes :=
  ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

/-- A step that writes none of these fields. -/
theorem Moves.same {r r1 r2 : image.RoceGenerator} {bytes bytes' : U64} (m : Moves r r1 bytes bytes')
    (mtu : r2.pacer.mtu_bytes = r1.pacer.mtu_bytes) (total : r2.pacer.total_bytes = r1.pacer.total_bytes)
    (token : r2.pacing_timer_payload = r1.pacing_timer_payload) (una : r2.snd_una = r1.snd_una)
    (next : r2.next_psn = r1.next_psn) : Moves r r2 bytes bytes' :=
  ⟨mtu.trans m.mtu, total.trans m.total, token.trans m.token, una.trans m.una, by rw [next]; exact m.sent⟩

theorem sized {r : image.RoceGenerator} {psn n : U64} (run : roce.packet_size r psn = ok n) :
    n.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - psn.val) := by
  unfold roce.packet_size at run
  obtain ⟨left, sub, run⟩ := Completion.bound run
  exact lesser (minus sub).2 run

theorem grows {x y z : U64} (run : x + y = ok z) : z.val = x.val + y.val := by
  have value := UScalar.add_equiv x y
  rw [run] at value
  exact value.2.1

/-- One packet more. -/
theorem after {r s : image.RoceGenerator} {n next : U64} (size : roce.packet_size s s.next_psn = ok n)
    (add : r.next_psn + n = ok next) (psn : s.next_psn = r.next_psn) (mtu : s.pacer.mtu_bytes = r.pacer.mtu_bytes)
    (total : s.pacer.total_bytes = r.pacer.total_bytes) :
    next.val = r.next_psn.val + min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.next_psn.val) := by
  rw [grows add, sized size, psn, mtu, total]

/-- The settled status is `Finished` exactly if all bytes are acknowledged. -/
theorem finishes {s : image.RoceGenerator} {status : image.GeneratorStatus} (parked : status ≠ .Finished) :
    Holds (roce.settled_status s status) fun now => now = .Finished ↔ s.pacer.total_bytes.val ≤ s.snd_una.val := by
  unfold roce.settled_status
  refine fun now run => ?_
  split at run <;> rename_i all <;> simp only [UScalar.le_equiv, ge_iff_le] at all
  · cases Completion.same run; simp [all]
  · refine ⟨fun is => ?_, fun is => absurd is all⟩
    split at run
    · have live : Holds (roce.armed_status s) (· ≠ .Finished) := by
        unfold roce.armed_status
        unwind
        all_goals simp
      exact absurd is (live _ run)
    · cases Completion.same run; exact absurd is parked

/-- `settle` writes the status and the feedback only. -/
theorem settles {g : image.FlowGeneratorState} {s : image.RoceGenerator} {status : image.GeneratorStatus}
    (parked : status ≠ .Finished) :
    Holds (scalar.settle_roce_sender g s status) fun g' =>
      g'.kind = g.kind ∧ g'.bytes_emitted = g.bytes_emitted ∧ (Idle g' ↔ s.pacer.total_bytes.val ≤ s.snd_una.val) := by
  unfold scalar.settle_roce_sender
  unwind
  exact ⟨rfl, rfl, finishes parked _ ‹roce.settled_status _ _ = _›⟩

theorem qp_moves {g : image.FlowGeneratorState} {r : image.RoceGenerator} {next sourced count now : U64}
    {node : event.NodeId} {flow : event.FlowId} (more : r.next_psn.val < r.pacer.total_bytes.val) :
    Holds (scalar.qp.send g r next sourced node count now flow) fun res =>
      ∀ v, res.1 = .Ok v → Moves r res.2.2.1 g.bytes_emitted res.2.1.bytes_emitted ∧ res.2.1.kind = g.kind := by
  unfold scalar.qp.send
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | exact ⟨.same .refl rfl rfl rfl rfl rfl, rfl⟩
    | (have value := after ‹roce.packet_size _ _ = _› ‹_ + _ = _› rfl rfl rfl
       refine ⟨⟨rfl, rfl, rfl, rfl, .inr ⟨more, value, ?_⟩⟩, rfl⟩
       first
         | exact .inl ⟨‹r.next_psn < g.bytes_emitted›, rfl⟩
         | exact .inr ⟨Nat.not_lt.mp ‹¬r.next_psn < g.bytes_emitted›, rfl⟩)

theorem qp_rests {g : image.FlowGeneratorState} {r : image.RoceGenerator} {flow : event.FlowId}
    {e : Option roce.RoceEmission} {now stop : U64} {bytes : U64} {r₀ : image.RoceGenerator}
    (m : Moves r₀ r bytes g.bytes_emitted) :
    Holds (scalar.qp.reschedule g r flow e now stop) fun res =>
      ∀ status tick, res.1 = .Ok (status, tick) →
        Moves r₀ res.2.2 bytes res.2.1.bytes_emitted ∧ res.2.1.kind = g.kind ∧ status ≠ .Finished := by
  unfold scalar.qp.reschedule
  dsimp only
  unwind
  all_goals intro status tick eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨m.same rfl rfl rfl rfl rfl, rfl, by simp⟩)

/-- What the pace step leaves. -/
structure Paced (g g' : image.FlowGeneratorState) (r r' : image.RoceGenerator) : Prop where
  moves : Moves r r' g.bytes_emitted g'.bytes_emitted
  kind : g'.kind = .Roce r'
  idle : Idle g' ↔ r'.pacer.total_bytes.val ≤ r'.snd_una.val

theorem qp_keeps {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {next sourced count stop : U64}
    {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} {priority : T} :
    Holds (scalar.qp.pace cls g r next sourced node count parent flow stop priority) fun res =>
      ∀ tick, res.1 = .Ok tick → Paced g res.2.1 r res.2.2.1 := by
  unfold scalar.qp.pace
  unwind
  all_goals intro tick eq
  all_goals first
    | (simp at eq; done)
    | (obtain ⟨_, bytes, idle⟩ := settles (by simp) _ ‹scalar.settle_roce_sender _ _ .Blocked = _›
       exact ⟨by dsimp only; rw [bytes]; exact .same .refl rfl rfl rfl rfl rfl, rfl, idle⟩)
    | (obtain ⟨moves, _, live⟩ := qp_rests (by
         first
           | exact (qp_moves (by simpa using ‹r.next_psn < r.pacer.total_bytes›) _ ‹scalar.qp.send _ _ _ _ _ _ _ _ = _› _ (went ‹_›)).1
           | exact (Moves.refl : Moves r r g.bytes_emitted g.bytes_emitted)) _ ‹scalar.qp.reschedule _ _ _ _ _ _ = _› _ _ (went ‹_›)
       obtain ⟨_, bytes, idle⟩ := settles live _ ‹scalar.settle_roce_sender _ _ _ = _›
       exact ⟨by dsimp only; rw [bytes]; exact moves, rfl, idle⟩)

/-- A closed link commits the park. An open link leaves the pair. -/
theorem parks_keeps {gate : scalar.pfc.park.Gate} {cls : U8} {position : Usize} {g : image.FlowGeneratorState}
    {s : image.RoceGenerator} : Holds (scalar.pfc.park.tick gate cls position g s) fun res =>
      (res.1 = none ∧ res.2 = g) ∨ (res.1 ≠ none ∧ Paced g res.2 s s) := by
  unfold scalar.pfc.park.tick
  unwind
  all_goals first
    | exact .inl ⟨rfl, rfl⟩
    | (obtain ⟨_, bytes, idle⟩ := settles (by simp) _ ‹scalar.settle_roce_sender _ _ .Blocked = _›
       exact .inr ⟨by simp, by dsimp only; rw [bytes]; exact .refl, rfl, idle⟩)

theorem link_keeps {A B C : Type} {a : scalar.pfc.reception.Controllers A} {b : scalar.pfc.reception.Parked B}
    {c : core.ops.function.FnOnce C Unit (core.result.Result U8 scalar.ExecutionError)} {position : Usize}
    {g : image.FlowGeneratorState} {s : image.RoceGenerator} {link : Option (scalar.pfc.host.Link A B)} {cls : C} :
    Holds (scalar.pfc.host.tick a b c position g s link cls) fun res =>
      ∀ v, res.1 = .Ok v → (v = none ∧ res.2.1 = g) ∨ (v ≠ none ∧ Paced g res.2.1 s s) := by
  unfold scalar.pfc.host.tick
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact .inl ⟨rfl, rfl⟩)
    | (cases eq
       rcases parks_keeps _ ‹scalar.pfc.park.tick _ _ _ _ _ = _› with ⟨none', same⟩ | ⟨some', kept⟩
       · first
           | exact .inl ⟨rfl, same⟩
           | (simp_all; done)
       · first
           | exact .inr ⟨some', kept⟩
           | exact .inr ⟨Option.some_ne_none _, kept⟩
           | (rename_i eq; exact absurd eq some'))

/-- **What a tick keeps of its pair**, with the pair's fields before and after it. -/
structure Keeps (g g' : image.FlowGeneratorState) (r r' : image.RoceGenerator) : Prop where
  before : g.kind = .Roce r
  after : g'.kind = .Roce r'
  moves : Moves r r' g.bytes_emitted g'.bytes_emitted
  idle : Idle g' ↔ r'.pacer.total_bytes.val ≤ r'.snd_una.val

theorem go_back_n_keeps {HPCC : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.go_back_n HPCC c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    ∃ r r', Keeps g g' r r' := by
  obtain ⟨roce, controller, due, g1, kind, _, active, how⟩ := go_back_n_ticked run
  have start : ∀ {r' : image.RoceGenerator} {b b' : U64}, Moves due r' b b' → Moves roce r' b b' := by
    intro r' b b' m
    unfold scalar.pfc.host.activate at active
    obtain ⟨⟨o, dc⟩, _, active⟩ := Completion.bound active
    cases Completion.same active
    exact ⟨m.mtu, m.total, m.token, m.una, m.sent⟩
  have gate : ∀ {b}, scalar.host.link_gate HPCC (gateClass HPCC) link c.position g due (c.network, c.flow) =
      ok (.Ok b, pfc, g1) → (b = none ∧ g1 = g) ∨ (b ≠ none ∧ Paced g g1 due due) := by
    intro b run
    have all : Holds (scalar.host.link_gate HPCC (gateClass HPCC) link c.position g due (c.network, c.flow))
        fun res => ∀ v, res.1 = .Ok v → (v = none ∧ res.2.2 = g) ∨ (v ≠ none ∧ Paced g res.2.2 due due) := by
      unfold scalar.host.link_gate
      unwind
      all_goals intro v eq
      all_goals first
        | (simp at eq; done)
        | (cases eq; exact .inl ⟨rfl, rfl⟩)
        | exact link_keeps _ ‹scalar.pfc.host.tick _ _ _ _ _ _ _ _ = _› _ eq
    exact all _ run _ rfl
  rcases how with ⟨blocked, closed, _, rfl, _, _⟩ | ⟨opened, paced, roce', pace, _⟩
  · rcases gate closed with ⟨none', _⟩ | ⟨_, P⟩
    · cases none'
    · exact ⟨roce, due, kind, P.kind, start P.moves, P.idle⟩
  · have P := qp_keeps _ pace _ rfl
    rcases gate opened with ⟨_, rfl⟩ | ⟨off, _⟩
    · exact ⟨roce, roce', kind, P.kind, start P.moves, P.idle⟩
    · exact absurd rfl off

/-- **The counters after the tick**, without a selective record. -/
theorem Keeps.renews {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {sel : Option roce_selective.HostSelectiveRoceState} (K : Keeps g g' r r') (flow : g'.flow = g.flow)
    (bare : ∃ back, scalar.selective.find_sender_mut sel g.flow = ok (none, back)) :
    fixedOf g' = fixedOf g ∧ (Idle g → Counted sel g → Idle g') ∧ (Counted sel g → Counted sel g') := by
  obtain ⟨back, none'⟩ := bare
  have m := K.moves
  refine ⟨?_, fun idle counted => ?_, fun counted => ?_⟩
  · simp only [fixedOf, K.before, K.after, flow, m.token, m.mtu, m.total]
  all_goals
    unfold Counted at counted
    rw [K.before] at counted
    obtain ⟨counts, una, next, order⟩ := counted.1 back none'
  · rw [K.idle, m.una, m.total]; exact counts.all idle
  · unfold Counted
    rw [K.after]
    refine ⟨fun _ _ => ⟨⟨?_, fun idle => K.idle.mp idle⟩, ?_, ?_, ?_⟩, fun s back' some' => ?_⟩
    · rw [m.total]
      rcases m.sent with ⟨_, same⟩ | ⟨more, value, ⟨_, same⟩ | ⟨_, same⟩⟩
      · rw [same]; exact counts.within
      · rw [same]; exact counts.within
      · rw [same, value]; omega
    · rw [m.una, m.mtu, m.total]; exact una
    · rw [m.mtu, m.total]
      rcases m.sent with ⟨same, _⟩ | ⟨more, value, _⟩
      · rw [same]; exact next
      · rw [value]
        rcases next with all | whole
        · omega
        · by_cases full : r.pacer.mtu_bytes.val ≤ r.pacer.total_bytes.val - r.next_psn.val
          · right; rw [Nat.min_eq_left full, Nat.add_mod_right]; exact whole
          · left; omega
    · rw [m.una]
      rcases m.sent with ⟨same, _⟩ | ⟨_, value, _⟩
      · rw [same]; exact order
      · rw [value]; omega
    · rw [flow, none'] at some'
      cases Completion.same some'

end DispatchProof.PairTick
