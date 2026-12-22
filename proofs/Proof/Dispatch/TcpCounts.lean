import Proof.Dispatch.TcpMade
import Proof.Dispatch.Facts
import Proof.Tcp.Initial
import Proof.Source.Constant

/-! # The counters of a TCP sender

`tcp::initial` and `tcp::prepare` keep what the run says of a TCP sender
(`HostArm.Counted`): it never sends beyond its bytes, what is neither acknowledged
nor in flight was not sent, an armed timer has data in flight, and the congestion
controller is valid. Everything follows from the success of the call. -/

namespace DispatchProof.TcpCounts

open Aeneas Aeneas.Std Result RustTime Sizes HostArm

/-- `Counted` for a TCP sender that has sent `bytes` bytes, without its status. -/
structure Tallies (t : image.TcpGenerator) (bytes : U64) : Prop where
  within : t.next_sequence.val ≤ t.total_bytes.val
  sent : bytes = t.next_sequence
  flight : t.highest_ack.val + t.bytes_in_flight.val = t.next_sequence.val
  rto : 0 < t.rto_ns.val
  timer : ∀ timer, t.active_timer = some timer → t.highest_ack.val < t.next_sequence.val ∧ 0 < timer.rto_ns.val
  valid : TcpProof.Host.Valid t

/-- What sending keeps of a sender. -/
structure Sends (t t' : image.TcpGenerator) : Prop where
  mss : t'.mss_bytes = t.mss_bytes
  total : t'.total_bytes = t.total_bytes
  acked : t'.highest_ack = t.highest_ack
  control : t'.control = t.control

theorem Sends.refl (t : image.TcpGenerator) : Sends t t := ⟨rfl, rfl, rfl, rfl⟩

theorem Sends.trans {a b c : image.TcpGenerator} (one : Sends a b) (two : Sends b c) : Sends a c :=
  ⟨two.mss.trans one.mss, two.total.trans one.total, two.acked.trans one.acked,
    two.control.trans one.control⟩

/-- The counters of a sender are its tallies, and a sender that is done has all acknowledged. -/
theorem counted_tcp {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) :
    Counted sel g ↔ Tallies t g.bytes_emitted ∧ (Idle g → t.total_bytes.val ≤ t.highest_ack.val) := by
  unfold Counted
  rw [kind]
  constructor
  · rintro ⟨⟨a, b⟩, c, d, e, f, v⟩; exact ⟨⟨a, c, d, e, f, v⟩, b⟩
  · rintro ⟨⟨a, c, d, e, f, v⟩, b⟩; exact ⟨⟨a, b⟩, c, d, e, f, v⟩

attribute [local irreducible] U64.checked_add in
/-- A checked sum. -/
theorem added {node : event.NodeId} {n d v : U64} {r : core.result.Result U64 scalar.ExecutionError}
    (run : scalar.tcp.add node n d = ok r)
    (went' : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : v.val = n.val + d.val := by
  unfold scalar.tcp.add at run
  obtain ⟨o, sum, named⟩ := Completion.bound run
  cases present went' named
  exact plus (Completion.same sum)

/-- The window never opens beyond the flow's last byte. -/
theorem allowed {t : image.TcpGenerator} {n : U64} (within : t.next_sequence.val ≤ t.total_bytes.val)
    (run : scalar.tcp.allowance t = ok n) : t.next_sequence.val + n.val ≤ t.total_bytes.val := by
  have all : Holds (scalar.tcp.allowance t) fun n => t.next_sequence.val + n.val ≤ t.total_bytes.val := by
    unfold scalar.tcp.allowance
    unwind
    all_goals first
      | simpa using within
      | (have rest := minus ‹t.total_bytes - t.next_sequence = ok _›
         have least := Completion.same ‹lift (core.cmp.impls.OrdU64.min t.mss_bytes _) = ok _›
         have small := core.cmp.impls.OrdU64.min_val t.mss_bytes ‹U64›
         simp only [← least, core.cmp.impls.OrdU64.min_val]
         omega)
  exact all _ run

/-- One more segment. -/
theorem Tallies.more {t : image.TcpGenerator} {bytes size next flight bytes' : U64} {id : event.PayloadId}
    (was : Tallies t bytes) (room : t.next_sequence.val + size.val ≤ t.total_bytes.val)
    (a : next.val = t.next_sequence.val + size.val) (b : flight.val = t.bytes_in_flight.val + size.val)
    (c : bytes'.val = bytes.val + size.val) :
    Tallies { t with next_sequence := next, bytes_in_flight := flight, last_attempt := id } bytes' where
  within := by simp only; omega
  sent := UScalar.eq_of_val_eq (by rw [c, was.sent, a])
  flight := by have := was.flight; simp only; omega
  rto := was.rto
  timer timer at' := by have := was.timer timer at'; simp only; omega
  valid := ⟨by have := was.valid.ack; simp only; omega, by simp only; omega,
    by have := was.flight; simp only; omega, was.valid.mss, TcpProof.Control.valid_mono was.valid.control (by simp only; omega)⟩

attribute [local irreducible] scalar.tcp.add core.result.Result.Insts.CoreOpsTry.branch

theorem filled (x : scalar.tcp.Source) : ∀ sender cursor count bytes packets, Tallies sender bytes →
    Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res =>
      res.1 = .Ok () → Tallies res.2.1 res.2.2.2.2.1 ∧ Sends sender res.2.1 := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets, Tallies sender bytes →
      Holds (loop sender cursor count bytes packets) fun res =>
        res.1 = .Ok () → Tallies res.2.1 res.2.2.2.2.1 ∧ Sends sender res.2.1) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets was
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | exact fun _ => ⟨was, .refl _⟩
      | (have a := added ‹scalar.tcp.add _ sender.next_sequence _ = _› ‹_›
         have b := added ‹scalar.tcp.add _ sender.bytes_in_flight _ = _› ‹_›
         have c := added ‹scalar.tcp.add _ bytes _ = _› ‹_›
         have room := allowed was.within ‹scalar.tcp.allowance sender = ok _›
         first
           | exact fun _ => ⟨was.more room a b c, ⟨rfl, rfl, rfl, rfl⟩⟩
           | (intro res run eq
              obtain ⟨good, keep⟩ := ih _ _ _ _ _ (was.more room a b c) res run eq
              exact ⟨good, ⟨keep.mss, keep.total, keep.acked, keep.control⟩⟩))

/-- A timer is armed for data in flight only. -/
theorem armed {x : scalar.tcp.Source} {t : image.TcpGenerator} {bytes : U64} {reserved : Bool} (was : Tallies t bytes) :
    Holds (scalar.tcp.arm x t reserved) fun res => ∀ o, res.1 = .Ok o → Tallies res.2 bytes ∧ Sends t res.2 := by
  unfold scalar.tcp.arm
  dsimp only
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | exact ⟨was, .refl _⟩
    | (have some' : ¬t.bytes_in_flight = 0#u64 := ‹_›
       refine ⟨⟨was.within, was.sent, was.flight, was.rto, ?_,
         ⟨was.valid.ack, was.valid.sent, was.valid.flight, was.valid.mss, was.valid.control⟩⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
       intro timer at'
       obtain rfl := Option.some.inj at'
       refine ⟨?_, was.rto⟩
       have := was.flight
       have : t.bytes_in_flight.val ≠ 0 := fun none => some' (UScalar.eq_of_val_eq none)
       simp only; omega)

/-- The step's check of its packet. -/
theorem next {packet : image.PacketDescriptor} {size total sent : U64} {v : Unit}
    {r : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.source.next_packet packet size total sent = ok r)
    (went' : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) :
    packet.size_bytes.val = min size.val (total.val - sent.val) := by
  rw [went went', SourceProof.next_packet_checks] at run
  split at run
  · assumption
  · cases Completion.same run

/-- How `prepare` ends: the status says whether everything is acknowledged. -/
private theorem closed {A : Type} {a b c : U64} {e : image.ScheduledEmission} {t : image.TcpGenerator} {ps : A}
    {reserved : Bool} {x : U64 × U64 × image.ScheduledEmission × U64 × image.TcpGenerator × A}
    (run : (if reserved = true then ok (a, b, e, c, t, ps)
      else do
        let gs ← if t.highest_ack ≥ t.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked
        ok (a, b, { e with status := gs }, c, t, ps)) = ok x) :
    x.2.1 = b ∧ x.2.2.2.2.1 = t ∧ (x.2.2.1.status = .Finished → e.status = .Finished ∨ t.total_bytes.val ≤ t.highest_ack.val) := by
  split at run
  · cases Completion.same run; exact ⟨rfl, rfl, .inl⟩
  · split at run <;> simp only [bind_ok] at run
    · rename_i all
      cases Completion.same run
      exact ⟨rfl, rfl, fun _ => .inr all⟩
    · cases Completion.same run
      exact ⟨rfl, rfl, fun eq => nomatch eq⟩

private theorem closed' {c : U64} {e : image.ScheduledEmission} {t : image.TcpGenerator} {reserved : Bool}
    {x : image.ScheduledEmission × U64 × image.TcpGenerator}
    (run : (if reserved = true then ok (e, c, t)
      else do
        let gs ← if t.highest_ack ≥ t.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked
        ok ({ e with status := gs }, c, t)) = ok x) :
    x.2.2 = t ∧ (x.1.status = .Finished → e.status = .Finished ∨ t.total_bytes.val ≤ t.highest_ack.val) := by
  split at run
  · cases Completion.same run; exact ⟨rfl, .inl⟩
  · split at run <;> simp only [bind_ok] at run
    · rename_i all
      cases Completion.same run
      exact ⟨rfl, fun _ => .inr all⟩
    · cases Completion.same run
      exact ⟨rfl, fun eq => nomatch eq⟩

private theorem closed2 {e : image.ScheduledEmission} {t : image.TcpGenerator} {reserved : Bool}
    {x : image.ScheduledEmission × image.TcpGenerator}
    (run : (if reserved = true then ok (e, t)
      else do
        let gs ← if t.highest_ack ≥ t.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked
        ok ({ e with status := gs }, t)) = ok x) :
    x.2 = t ∧ (x.1.status = .Finished → e.status = .Finished ∨ t.total_bytes.val ≤ t.highest_ack.val) := by
  split at run
  · cases Completion.same run; exact ⟨rfl, .inl⟩
  · split at run <;> simp only [bind_ok] at run
    · rename_i all
      cases Completion.same run
      exact ⟨rfl, fun _ => .inr all⟩
    · cases Completion.same run
      exact ⟨rfl, fun eq => nomatch eq⟩

/-- The sender is stored with its new tallies. -/
private theorem finish_acked {sel : Option roce_selective.HostSelectiveRoceState} {g g1 g' : image.FlowGeneratorState}
    {t t1 t' : image.TcpGenerator} {bytes : U64} (counted : Counted sel g) (kind : g.kind = .Tcp t)
    (stored : scalar.tcp.store g1 t1 = ok g') (flow : g1.flow = g.flow) (sender : t1 = t') (sent : g1.bytes_emitted = bytes)
    (now : Tallies t' bytes) (keep : Sends t t')
    (all : g1.next_emission.status = .Finished → g.next_emission.status = .Finished ∨ t'.total_bytes.val ≤ t'.highest_ack.val) :
    Counted sel g' ∧ fixedOf g' = fixedOf g ∧ ∀ u, g.kind = .Tcp u → ∃ v, g'.kind = .Tcp v ∧ v.highest_ack = u.highest_ack := by
  subst sender sent
  have done := ((counted_tcp kind).mp counted).2
  unfold scalar.tcp.store at stored
  cases Completion.same stored
  refine ⟨(counted_tcp rfl).mpr ⟨now, fun idle => ?_⟩, ?_, fun u is => ?_⟩
  · rcases all idle with idle | all
    · rw [keep.total, keep.acked]; exact done idle
    · exact all
  · unfold fixedOf
    simp only [kind, flow, keep.mss, keep.total, keep.control]
  · cases kind.symm.trans is
    exact ⟨_, rfl, keep.acked⟩

private theorem finish {sel : Option roce_selective.HostSelectiveRoceState} {g g1 g' : image.FlowGeneratorState}
    {t t1 t' : image.TcpGenerator} {bytes : U64} (counted : Counted sel g) (kind : g.kind = .Tcp t)
    (stored : scalar.tcp.store g1 t1 = ok g') (flow : g1.flow = g.flow) (sender : t1 = t') (sent : g1.bytes_emitted = bytes)
    (now : Tallies t' bytes) (keep : Sends t t')
    (all : g1.next_emission.status = .Finished → g.next_emission.status = .Finished ∨ t'.total_bytes.val ≤ t'.highest_ack.val) :
    Counted sel g' ∧ fixedOf g' = fixedOf g :=
  have := finish_acked counted kind stored flow sender sent now keep all
  ⟨this.1, this.2.1⟩

/-- **`tcp::prepare` keeps the counters**, with a retry or without, and with or without
    filling the window. It acknowledges nothing. -/
theorem prepared_acked {sel : Option roce_selective.HostSelectiveRoceState} {x : scalar.tcp.Source}
    {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64} {retry : Option (U64 × U64)}
    {fill reserved : Bool} {plan : scalar.TcpSendPlan} (counted : Counted sel g)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    Counted sel g' ∧ fixedOf g' = fixedOf g ∧ ∀ u, g.kind = .Tcp u → ∃ v, g'.kind = .Tcp v ∧ v.highest_ack = u.highest_ack := by
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → Counted sel res.2.1 ∧ fixedOf res.2.1 = fixedOf g ∧
        ∀ u, g.kind = .Tcp u → ∃ v, res.2.1.kind = .Tcp v ∧ v.highest_ack = u.highest_ack := by
    unfold scalar.tcp.prepare scalar.tcp.fill
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         have kind : g.kind = .Tcp _ := ‹_›
         have start := ((counted_tcp kind).mp counted).1
         have stored := ‹scalar.tcp.store _ _ = _›
         first
           | (obtain ⟨b, t, done⟩ := closed ‹_›
              have made := fun was => filled x _ _ _ _ _ was _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _› (went ‹_›)
              obtain ⟨now, keep⟩ := made ⟨start.1, start.2, start.3, start.4, start.5,
                ⟨start.6.ack, start.6.sent, start.6.flight, start.6.mss, start.6.control⟩⟩
              obtain ⟨now', keep'⟩ := armed now _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              exact finish_acked counted kind stored rfl t b now'
                ⟨keep'.mss.trans keep.mss, keep'.total.trans keep.total, keep'.acked.trans keep.acked,
                  keep'.control.trans keep.control⟩ done)
           | (obtain ⟨t, done⟩ := closed' ‹_›
              have made := fun was => armed (bytes := g.bytes_emitted) was _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              obtain ⟨now', keep'⟩ := made ⟨start.1, start.2, start.3, start.4, start.5,
                ⟨start.6.ack, start.6.sent, start.6.flight, start.6.mss, start.6.control⟩⟩
              exact finish_acked counted kind stored rfl t rfl now' ⟨keep'.mss, keep'.total, keep'.acked, keep'.control⟩ done)
           | (obtain ⟨t, done⟩ := closed2 ‹_›
              obtain ⟨now', keep'⟩ := armed start _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              exact finish_acked counted kind stored rfl t rfl now' keep' done))
  exact all _ run _ rfl

theorem prepared {sel : Option roce_selective.HostSelectiveRoceState} {x : scalar.tcp.Source}
    {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64} {retry : Option (U64 × U64)}
    {fill reserved : Bool} {plan : scalar.TcpSendPlan} (counted : Counted sel g)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    Counted sel g' ∧ fixedOf g' = fixedOf g :=
  have := prepared_acked counted run
  ⟨this.1, this.2.1⟩

/-- **A first segment keeps the counters.** The step checks that it is the flow's next
    one, so it does not go beyond the flow's bytes. -/
theorem initial {sel : Option roce_selective.HostSelectiveRoceState} {node : event.NodeId} {now sourced sourced' : U64}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (counted : Counted sel g)
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) :
    Counted sel g' ∧ fixedOf g' = fixedOf g := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      Counted sel res.2.1 ∧ fixedOf res.2.1 = fixedOf g := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         have kind : g.kind = .Tcp _ := ‹_›
         have start := ((counted_tcp kind).mp counted).1
         have fits := next ‹scalar.source.next_packet packet (image.TcpGenerator.mss_bytes _) _ _ = _› ‹_›
         have within := start.within
         have now := start.more (size := packet.size_bytes) (by omega) (added ‹scalar.tcp.add _ (image.TcpGenerator.next_sequence _) _ = _› ‹_›)
           (added ‹scalar.tcp.add _ (image.TcpGenerator.bytes_in_flight _) _ = _› ‹_›) (added ‹scalar.tcp.add _ g.bytes_emitted _ = _› ‹_›)
           (id := packet.id)
         have stored := ‹scalar.tcp.store _ _ = _›
         exact finish counted kind stored rfl rfl rfl now ⟨rfl, rfl, rfl, rfl⟩ fun eq => nomatch eq)
  exact all _ run rfl

end DispatchProof.TcpCounts
