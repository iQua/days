import Proof.Dispatch.BbrStepped
import Proof.Dispatch.TcpCounts
import Proof.Dispatch.TcpIssued
import Proof.Dispatch.TcpLedger

/-! # What the run may rely on after a step of a BBR sender

`Went` joins what a step leaves behind (`Left`) with what its rule keeps (`Held`). From it follow the counters of the sender, the numbers
of its packets, the ids that the host issued, and its timer, in the words that the run uses for each TCP sender. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open HostArm
open SackProof (segmentOf)
open BbrProof.Host
open RustTime.image (HostState TcpAckHeader)
open RustTime.scalar.host.bbr (Step Input)

/-- **A step of a sender with BBR**, from the rows `a` to the rows `o`. `old` is the timer that ran, and `out` are the segments. -/
structure Went (src : Source) (host : HostState) (pos : Usize) (a : Rows) (old : Option Timer) (live : Replies) (arrivals : ℕ)
    (completed : Option TcpAckHeader) (step : Step) (host' : HostState) (o : Rows) (out : List sack.Segment) : Prop where
  rows : At src host pos a
  left : Left src host pos a old live arrivals completed (out.map segmentOf) step host' o
  held : Held a o out
  before : ∀ e, old = some e → a.tcp.active_timer = some e
  keeps : Kept a.tcp a.board

variable {src : Source} {host host' : HostState} {pos : Usize} {a o : Rows} {old : Option Timer} {live : Replies} {arrivals : ℕ}
  {completed : Option TcpAckHeader} {step : Step} {out : List sack.Segment} {sel : Option roce_selective.HostSelectiveRoceState}

namespace Went

theorem place (W : Went src host pos a old live arrivals completed step host' o out) : At src host' pos o := W.left.at W.rows

theorem kind (W : Went src host pos a old live arrivals completed step host' o out) : o.gen.kind = .Tcp o.tcp := by rw [W.left.gen]; rfl

theorem flow (W : Went src host pos a old live arrivals completed step host' o out) : o.gen.flow = a.gen.flow := by rw [W.left.gen]; rfl

theorem status (W : Went src host pos a old live arrivals completed step host' o out) :
    o.gen.next_emission.status = if o.tcp.highest_ack ≥ o.tcp.total_bytes then .Finished else .Blocked := by rw [W.left.gen]; rfl

theorem unscheduled (W : Went src host pos a old live arrivals completed step host' o out) : o.gen.next_emission.status ≠ .Scheduled := by
  rw [W.status]; split <;> simp

theorem count (W : Went src host pos a old live arrivals completed step host' o out) : step.plan.packets.val.length = out.length := by
  rw [W.left.length, List.length_map]

theorem used (W : Went src host pos a old live arrivals completed step host' o out) :
    host'.next_payload_seq.val = host.next_payload_seq.val + step.plan.packets.val.length := by
  rw [W.left.next, W.left.length]

/-- A packet of the step and its segment. -/
theorem made (W : Went src host pos a old live arrivals completed step host' o out) {p : Packet} (mem : p ∈ step.plan.packets.val) :
    ∃ i x, out[i]? = some x ∧ Carries src (src.node.val + src.nodes.val * (host.next_payload_seq.val + i)) (segmentOf x) p := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have fits := (List.getElem?_eq_some_iff.mp at').1
  rw [W.count] at fits
  obtain ⟨q, here, carries⟩ := W.left.packet i (segmentOf out[i]) (by rw [List.getElem?_map, List.getElem?_eq_getElem fits]; rfl)
  obtain rfl := Option.some.inj (at'.symm.trans here)
  exact ⟨i, _, List.getElem?_eq_getElem fits, carries⟩

/-- A packet of the step has an id that the host takes from its counter. -/
theorem numbered (W : Went src host pos a old live arrivals completed step host' o out) (small : src.node.val < src.nodes.val) {p : Packet}
    (mem : p ∈ step.plan.packets.val) : p.id.val % src.nodes.val = src.node.val ∧ host.next_payload_seq.val ≤ p.id.val / src.nodes.val ∧
      p.id.val / src.nodes.val < host'.next_payload_seq.val := by
  obtain ⟨i, x, here, carries⟩ := W.made mem
  have fits := (List.getElem?_eq_some_iff.mp here).1
  have used := W.used
  have count := W.count
  have quotient : p.id.val / src.nodes.val = host.next_payload_seq.val + i := by
    rw [carries.1, Nat.mul_comm, Nat.add_comm]; exact idOf_div small
  refine ⟨?_, by omega, by omega⟩
  rw [carries.1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt small

/-- Each packet of the step is a segment of the flow. -/
theorem each (W : Went src host pos a old live arrivals completed step host' o out) {p : Packet} (mem : p ∈ step.plan.packets.val) :
    p.flow = src.flow ∧ (∃ d, p.kind = .TcpData d) ∧ p.ecn_marked = false ∧ TcpLedger.Inside a.tcp.total_bytes p := by
  obtain ⟨i, x, here, _, flow, plain, size, d, kind, first, _⟩ := W.made mem
  have F := W.held.fits x (List.mem_of_getElem? here)
  have size : p.size_bytes.val = x.size.val := size
  have first : d.sequence.val = x.start.val := first
  have within := F.within
  have least := F.least
  have high := (W.held.kept.rep none).sound.nxt
  have total : o.tcp.total_bytes = a.tcp.total_bytes := W.left.tcp.1
  have high : o.tcp.next_sequence.val ≤ a.tcp.total_bytes.val := by rw [← total]; exact high
  exact ⟨flow, ⟨d, kind⟩, plain, by omega, d, kind, by omega⟩

/-- **The counters of the sender and its status.** -/
theorem counted (W : Went src host pos a old live arrivals completed step host' o out) (counted : Counted sel a.gen) :
    Counted sel o.gen ∧ fixedOf o.gen = fixedOf a.gen := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp W.rows.kind).mp counted
  have H := W.held
  have L := W.left
  obtain ⟨total, mss, _⟩ := L.tcp
  obtain ⟨r, reno, high⟩ := H.kept.reno
  obtain ⟨r0, reno0, _⟩ := W.keeps.reno
  have within : o.tcp.next_sequence.val ≤ o.tcp.total_bytes.val := (H.kept.rep none).sound.nxt
  have una : o.tcp.highest_ack.val ≤ o.tcp.next_sequence.val := (H.kept.rep none).sound.una
  have flight := H.flight
  have mode : TcpProof.mode o.tcp.control = TcpProof.mode a.tcp.control := by rw [reno, reno0]; rfl
  refine ⟨(TcpCounts.counted_tcp W.kind).mpr ⟨⟨within, UScalar.eq_of_val_eq ?_, by omega, H.rto T.rto, fun timer is => ?_,
    ⟨una, within, flight, by rw [mss]; exact T.valid.mss,
      by have R := (H.kept.rep none).ready; rw [reno] at R ⊢; exact R, by have R := (H.kept.rep none).mss.symm; rw [reno] at R ⊢; exact R, ?_⟩⟩, fun over => ?_⟩, ?_⟩
  · rw [L.bytes, T.sent]; exact H.sent.symm
  · refine ⟨?_, ?_⟩
    · by_contra no
      have := H.timer.mpr (by omega)
      rw [is] at this; cases this
    · rcases L.timer with ⟨same', _⟩ | ⟨same', _⟩
      · exact (T.timer timer (W.before timer (same'.symm.trans is))).2
      · have := congrArg TcpHost.Timer.rto (L.new timer (same'.trans is))
        have this : timer.rto_ns.val = o.tcp.rto_ns.val := this
        rw [this]; exact H.rto T.rto
  · rw [reno]; exact high
  · have over : o.gen.next_emission.status = .Finished := over
    rw [W.status] at over
    split at over
    · assumption
    · cases over
  · unfold fixedOf
    simp only [W.kind, W.rows.kind, W.flow, total, mss, mode]

/-- A sender whose last octet has an acknowledgment is done. -/
theorem finished (W : Went src host pos a old live arrivals completed step host' o out) (all : a.tcp.total_bytes.val ≤ o.tcp.highest_ack.val) : Idle o.gen := by
  unfold Idle
  rw [W.status, ite_eq_left (show o.tcp.highest_ack ≥ o.tcp.total_bytes by rw [W.left.tcp.1]; exact all)]

/-- A sender that is done sends nothing and stays done. -/
theorem rests (W : Went src host pos a old live arrivals completed step host' o out) (counted : Counted sel a.gen) (idle : Idle a.gen) :
    step.plan.packets.val = [] ∧ Idle o.gen := by
  have all := (((TcpCounts.counted_tcp W.rows.kind).mp counted).2 idle).trans W.held.una
  have top := (W.held.kept.rep none).sound.nxt
  refine ⟨List.length_eq_zero_iff.mp ?_, W.finished all⟩
  rw [W.count, List.length_eq_zero_iff]
  by_contra some'
  have := W.held.runs some'
  have total : o.tcp.total_bytes.val = a.tcp.total_bytes.val := by rw [W.left.tcp.1]
  have top : o.tcp.next_sequence.val ≤ o.tcp.total_bytes.val := top
  omega

/-- The octets in flight are those between the two pointers. -/
theorem flight (W : Went src host pos a old live arrivals completed step host' o out) (none' : out = [])
    (before : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val) : o.tcp.bytes_in_flight.val ≤ a.tcp.bytes_in_flight.val := by
  have sent := W.held.sent
  have now := W.held.flight
  have una := W.held.una
  rw [none'] at sent
  simp only [List.map_nil, freshBytes, Nat.add_zero] at sent
  omega

/-- Either a packet of the step is the last attempt, or no packet left. -/
theorem attempt (W : Went src host pos a old live arrivals completed step host' o out) :
    (∃ q ∈ step.plan.packets.val, q.id = o.tcp.last_attempt) ∨ out = [] ∧ o.tcp.last_attempt = a.tcp.last_attempt := by
  rw [W.left.last]
  unfold lastAttempt
  cases top : step.plan.packets.val.getLast? with
  | some p => exact .inl ⟨p, List.mem_of_getLast? top, rfl⟩
  | none => exact .inr ⟨List.length_eq_zero_iff.mp (by rw [← W.count, List.getLast?_eq_none_iff.mp top]; rfl), rfl⟩

/-- A timer that starts in the step is the one of the sender, and data is in flight. -/
theorem starts (W : Went src host pos a old live arrivals completed step host' o out) {e : Timer} (is : step.plan.timer = some e) :
    o.tcp.active_timer = some e ∧ e.attempt = o.tcp.last_attempt ∧ e.deadline_ns.val = src.now.val + o.tcp.rto_ns.val ∧ o.tcp.bytes_in_flight.val ≠ 0 := by
  have active : o.tcp.active_timer = some e := by
    rcases W.left.timer with ⟨_, none', _⟩ | ⟨same', _⟩
    · rw [none'] at is; cases is
    · exact same'.symm.trans is
  have new := W.left.new e is
  have runs : ¬ o.tcp.next_sequence.val ≤ o.tcp.highest_ack.val := fun over => by
    rw [W.held.timer.mpr over] at active; cases active
  have now := W.held.flight
  exact ⟨active, UScalar.eq_of_val_eq (congrArg TcpHost.Timer.attempt new), congrArg TcpHost.Timer.deadline new, by omega⟩

/-- **The host issued the attempts of the sender.** The timer of a sender that had nothing in flight carries the id of a new segment. -/
theorem drawn (W : Went src host pos a old live arrivals completed step host' o out) (small : src.node.val < src.nodes.val)
    (before : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val)
    (had : TcpIssued.Drawn src.nodes.val host.next_payload_seq.val a.tcp) : TcpIssued.Drawn src.nodes.val host'.next_payload_seq.val o.tcp ∧
      (a.tcp.bytes_in_flight.val = 0 → ∀ e, step.plan.timer = some e → ∃ q ∈ step.plan.packets.val, q.id = e.attempt) := by
  have grows : host.next_payload_seq.val ≤ host'.next_payload_seq.val := by have := W.used; omega
  have last : o.tcp.bytes_in_flight.val ≠ 0 → o.tcp.last_attempt.val / src.nodes.val < host'.next_payload_seq.val := by
    intro some'
    rcases W.attempt with ⟨q, mem, eq⟩ | ⟨none', eq⟩
    · rw [← eq]; exact (W.numbered small mem).2.2
    · have := W.flight none' before
      rw [eq]; exact (had.last (by omega)).trans_le grows
  refine ⟨⟨last, fun e is => ?_⟩, fun none' e is => ?_⟩
  · rcases W.left.timer with ⟨same', _⟩ | ⟨same', _⟩
    · exact (had.timer e (W.before e (same'.symm.trans is))).trans_le grows
    · obtain ⟨_, tag, _, some'⟩ := W.starts (same'.trans is)
      rw [tag]; exact last some'
  · obtain ⟨_, tag, _, some'⟩ := W.starts is
    rcases W.attempt with ⟨q, mem, eq⟩ | ⟨empty, _⟩
    · exact ⟨q, mem, eq.trans tag.symm⟩
    · have := W.flight empty before
      omega

/-- A timer starts only if none ran, or if the step withdrew the old one. -/
theorem fresh (W : Went src host pos a old live arrivals completed step host' o out) (none' : step.superseded = none) {e : Timer}
    (is : step.plan.timer = some e) : old = none := by
  rcases W.left.timer with ⟨_, off, _⟩ | ⟨_, sup⟩
  · rw [off] at is; cases is
  · rw [none'] at sup; exact Option.map_eq_none_iff.mp sup.symm

/-- The same in the words of the host. -/
theorem issued (W : Went src host pos a old live arrivals completed step host' o out) (small : src.node.val < src.nodes.val)
    (before : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val) (first : a.gen.next_emission.status = .Scheduled → a.tcp.bytes_in_flight.val = 0)
    (had : IdsIssued src.nodes.val host.next_payload_seq.val a.gen) : IdsIssued src.nodes.val host'.next_payload_seq.val o.gen := by
  obtain ⟨_, last, timer⟩ := had a.tcp W.rows.kind
  obtain ⟨last', timer'⟩ := (W.drawn small before ⟨fun some' => last (fun is => some' (first is)) some', fun e is => (timer e is).2⟩).1
  intro t kind
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (W.kind.symm.trans kind)
  exact ⟨fun is => absurd is W.unscheduled, fun _ => last', fun e is => ⟨W.unscheduled, timer' e is⟩⟩

/-- **The sender between this step and the next one.** -/
theorem steady (W : Went src host pos a old live arrivals completed step host' o out) : Steady o.gen o.tcp o.board := by
  have now := W.held.flight
  exact ⟨W.held.kept, fun off => by have := W.held.timer.mp off; omega, fun is => absurd is W.unscheduled⟩

/-- A timer that starts in the step is due later. -/
theorem due (W : Went src host pos a old live arrivals completed step host' o out) (rto : 0 < a.tcp.rto_ns.val) {e : Timer}
    (is : step.plan.timer = some e) : src.now.val < e.deadline_ns.val := by
  have := (W.starts is).2.2.1
  have := W.held.rto rto
  omega

/-- **The departure event** carries the packet of the row. -/
theorem departs (W : Went src host pos a old live arrivals completed step host' o out) {c : scalar.ChildEmission} (is : step.departure = some c) :
    c = ⟨src.node, .PacingTimer, a.row.token, c.time_ns⟩ ∧ (src.flow, a.row.token) ∈ tickersOf (scores host.tcp_receivers) := by
  refine ⟨W.left.event c is, ?_⟩
  obtain ⟨t, bbr, entries⟩ := W.rows.bbr
  rw [W.rows.mode]
  simp [tickersOf, scores, bbr, entries]

/-- The senders with BBR and their departure events stay. -/
theorem tickers (W : Went src host pos a old live arrivals completed step host' o out) :
    tickersOf (scores host'.tcp_receivers) = tickersOf (scores host.tcp_receivers) := by
  obtain ⟨t, bbr, entries⟩ := W.rows.bbr
  have token : o.row.token = a.row.token := by rw [W.left.row]
  rw [W.left.frame, W.rows.mode]
  simp [tickersOf, scores, BbrProof.Host.place, BbrProof.Host.tableOf, bbr, entries, token]

theorem paced (W : Went src host pos a old live arrivals completed step host' o out) : WithBbr (scores host.tcp_receivers) src.flow := by
  obtain ⟨t, bbr, entries⟩ := W.rows.bbr
  exact ⟨(src.flow, a.row.token), by rw [W.rows.mode]; simp [tickersOf, scores, bbr, entries], rfl⟩

end Went

end DispatchProof.BbrCall
