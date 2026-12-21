import Proof.Tcp.Assemble

/-! A prepared send plan agrees with the independent ordered burst and
installation. Sourced packets count all attempts, emitted packets and
bytes count only initial transmissions of new data. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 1000000

structure BatchResult (x : Source) (s : Sender) (cursor count : U64) (r : Retry) (enable : Bool)
    (t : Sender) (c a : U64) (ps : Packets) : Prop where
  frame : t = advance s t.next_sequence t.bytes_in_flight t.last_attempt
  valid : Valid t
  seq : t.next_sequence.val = s.next_sequence.val + (chosen enable s).sum
  flight : t.bytes_in_flight.val = s.bytes_in_flight.val + (chosen enable s).sum
  last : t.last_attempt.val = lastId x cursor.val s.last_attempt.val (attempts s r enable)
  used : c.val = cursor.val + attempts s r enable
  sent : a.val = count.val + (chosen enable s).length
  data : List.Forall₂ wire ps.val (batch x s r enable cursor)

theorem finished {x : Source} {s u t : Sender} {cursor count c c' a' : U64}
    {q ps : Packets} {r : Retry} {enable : Bool} {ds : List Packet}
    (start : Began x s cursor r u c q) (out : ps.val = q.val ++ ds)
    (more : Filled x u c count (chosen enable u) t c' a' ds) :
    BatchResult x s cursor count r enable t c' a' ps := by
  obtain ⟨frame, valid, seq, fly, last, used, sent, packets⟩ := more
  cases start
  case skip =>
    refine ⟨frame, valid, seq, fly, ?_, ?_, sent, ?_⟩
    · simpa [attempts] using last
    · simpa [attempts] using used
    · rw [out]
      exact packets
  case retry k n id lt label alloc cv push qv =>
    have cost : attempts s (some (k,n)) enable = (chosen enable s).length + 1 := by
      simp [attempts, Nat.add_comm]
    refine ⟨frame, valid, seq, fly, ?_, ?_, sent, ?_⟩
    · rw [cost, last_cons, last, cv, ← label]
      rfl
    · rw [cost, used, cv, Nat.add_assoc, Nat.add_comm 1]
      rfl
    · rw [out, qv, List.singleton_append]
      simp only [batch, burst, retryOf, Option.map_some]
      refine .cons ?_ ?_
      · rw [← label]
        exact (segment_eq _ _ _ _ _).2
      · rw [← cv]
        exact packets

theorem batch_count {x : Source} {s t : Sender} {cursor count c a : U64} {q : Packets}
    {r : Retry} {enable : Bool} (b : BatchResult x s cursor count r enable t c a q) :
    q.val.length = attempts s r enable := by
  rw [← batch_length x s r enable cursor]
  exact b.data.length_eq

/-- Timer work is needed only for unreserved senders left with bytes
outstanding and no running timer. -/
def Needs (s : Sender) (enable reserved : Bool) : Prop :=
  reserved = false ∧ s.active_timer = none ∧
  s.highest_ack.val < s.next_sequence.val + (chosen enable s).sum

theorem need {x : Source} {s t : Sender} {cursor count c a : U64} {q : Packets}
    {r : Retry} {enable : Bool} (b : BatchResult x s cursor count r enable t c a q)
    {reserved : Bool} : CanArm t reserved ↔ Needs s enable reserved := by
  have one := congrArg image.TcpGenerator.highest_ack b.frame
  have two := congrArg image.TcpGenerator.active_timer b.frame
  simp only [advance] at one two
  rw [CanArm, one, two, b.seq]; rfl

theorem prepare (x : Source) (g : Gen) (s : Sender) (cursor sourced : U64) (r : Retry)
    (enable reserved : Bool) (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (v : Valid s) (gap : ∀ p ∈ r, Gap s p.1)
    (ids : Space x.node x.nodes cursor (attempts s r enable))
    (space : attempts s r enable ≤ Usize.max)
    (cap : g.packets_emitted.val + (chosen enable s).length ≤ word)
    (source : sourced.val + attempts s r enable ≤ word)
    (room : Needs s enable reserved → s.timer_generation.val < word)
    (time : Needs s enable reserved → x.now.val + s.rto_ns.val ≤ word) :
    ∃ t tm c a src ps,
      scalar.tcp.prepare x g cursor sourced r enable reserved =
        ok (.Ok ⟨ps,tm⟩, planned g (armed t tm) a reserved, c, src) ∧
      BatchResult x s cursor g.packets_emitted r enable t c a ps ∧
      tm.map clock = install x t reserved ∧ Valid (armed t tm) ∧
      src.val = sourced.val + attempts s r enable ∧
      Admit.Balanced (armed t tm) (planned g (armed t tm) a reserved).feedback := by
  obtain ⟨u, c, q, start, valid, eq, more, vec⟩ := begin_send x s cursor r enable v gap ids space
  obtain ⟨t, c', a, ps, ds, run, out, sent⟩ :=
    fill x enable u c g.packets_emitted q valid more (by rw [eq]; exact cap) vec
  have b := finished start out sent
  have old : t.timer_generation = s.timer_generation := by rw [b.frame]; rfl
  have rto : t.rto_ns = s.rto_ns := by rw [b.frame]; rfl
  obtain ⟨tm, timer, result⟩ := arm x t reserved b.valid
    (by rw [old, need b]; exact room) (by rw [rto, need b]; exact time)
  obtain ⟨src, total, val⟩ := add x.node sourced (UScalar.cast .U64 ps.len)
    (by rw [plan_size, batch_count b]; exact source)
  rw [plan_size, batch_count b] at val
  have edge : (armed t tm).next_sequence = t.next_sequence := by cases tm <;> rfl
  have final := armed_valid b.valid tm
  exact ⟨t, tm, c', a, src, ps, prepare_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kind bytes
    start run timer edge total, b, result, final, val,
    balanced final {g with
      packets_emitted := a, bytes_emitted := (armed t tm).next_sequence
      next_emission := emission g (armed t tm) reserved}⟩

end TcpProof.Host
