import Proof.Bbr.Receiver
import Proof.Dispatch.OnSpec.BbrHistory

/-! # Every packet of a flow with BBR is one whole packet

BBR keeps one record for each packet in flight, and packet `k` begins at `k` times the segment size. A step puts the segment that it sends
into these records, so the segment is a whole packet too (`Known.whole`). -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime
open BbrProof BbrProof.Host
open BbrSpec (Sender)
open SackSpec (Segment)

/-- The octets from `start` to `stop` are packet `k` of a flow with `t` octets. -/
def Piece (m t start stop : ℕ) : Prop := start < stop ∧ ∃ k, start = k * m ∧ stop = min (k * m + m) t

theorem Piece.edges {m t start stop : ℕ} (is : Piece m t start stop) : Edge m t start ∧ Edge m t stop := by
  obtain ⟨_, k, rfl, rfl⟩ := is
  exact ⟨.inl ⟨k, Nat.mul_comm k m⟩, Edge.stop⟩

/-- **The records have the segments of the step.** -/
def InFlight (s : Sender) (list : List Segment) : Prop :=
  ∀ g ∈ list, ∃ p ∈ s.packets, p.start = g.start ∧ p.stop = g.start + g.size

variable {s : Sender} {now : ℕ}

theorem flying_act : InFlight (s.act now).1 (s.act now).2 := by
  unfold BbrSpec.Sender.act
  cases s.next with
  | none => intro g mem; cases mem
  | some x =>
    obtain ⟨t, g⟩ := x
    dsimp only
    split
    · intro g' mem
      obtain rfl := List.mem_singleton.mp mem
      have inside : ∃ p ∈ (s.transmit t g' now).packets, p.start = g'.start ∧ p.stop = g'.start + g'.size :=
        ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
      split <;> exact inside
    · intro g' mem; cases mem

theorem flying_finish {again : Bool} : InFlight (s.finish now again).1 (s.finish now again).2 := flying_act (s := s)

theorem flying_tick : InFlight (s.onTick now).1 (s.onTick now).2 := by
  unfold BbrSpec.Sender.onTick
  split
  · exact flying_finish
  · intro g mem; cases mem

theorem flying_timeout : InFlight (s.onTimeout now).1 (s.onTimeout now).2 := by
  unfold BbrSpec.Sender.onTimeout
  split
  · intro g mem; cases mem
  · exact flying_finish

theorem flying_ack {ack : SackSpec.Ack} : InFlight (s.onAck ack now).1 (s.onAck ack now).2 := flying_finish

theorem flying_begin {seed key smss total : ℕ} {srtt : Option ℕ} :
    InFlight (Sender.begin seed key smss total srtt now).1 (Sender.begin seed key smss total srtt now).2 := flying_finish

/-- **Each segment of a step is a whole packet.** -/
theorem Known.whole {T n : ℕ} {a : Rows} {pending : List ℕ} {list : List Segment} (k : Known T a pending n s) (all : InFlight s list) :
    ∀ g ∈ list, Piece a.tcp.mss_bytes.val a.tcp.total_bytes.val g.start (g.start + g.size) := by
  intro g mem
  obtain ⟨p, inside, start, stop⟩ := all g mem
  have h := k.holds.whole
  rw [h.packets] at inside
  obtain ⟨i, _, last, rfl⟩ := mem_window inside
  have room := h.records.inside i last
  have some' : 0 < a.tcp.mss_bytes.val := k.holds.rep.mss ▸ k.holds.rep.sound.smss
  change i * a.tcp.mss_bytes.val < a.tcp.total_bytes.val at room
  have size : g.start + g.size = min (i * a.tcp.mss_bytes.val + a.tcp.mss_bytes.val) a.tcp.total_bytes.val := by
    refine stop.symm.trans ?_
    change i * a.tcp.mss_bytes.val + min a.tcp.mss_bytes.val (a.tcp.total_bytes.val - i * a.tcp.mss_bytes.val) = _
    omega
  have from' : g.start = i * a.tcp.mss_bytes.val := start.symm
  exact ⟨by rw [size, from']; omega, i, from', size⟩

end DispatchProof.OnSpec.Bbr
