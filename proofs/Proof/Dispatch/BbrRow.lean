import Proof.Bbr.Act

/-! # What holds of the rows of a BBR sender between two events

`Kept` is what each step of a BBR sender keeps (`BbrKept.lean`). It is about the TCP state and the scoreboard alone, and has no limit on the
state of BBR. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open SackProof (Gen Board Rep)
open BbrProof (Edge)

variable {g : Gen} {b : Board}

/-- The relation of SACK does not name the timer. -/
theorem rep_any {tm : Option ℕ} (rep : Rep g b tm) (tm' : Option ℕ) : Rep g b tm' := by
  obtain ⟨good, ⟨una, nxt, board, limited, smss, point, high, below⟩, ready, mss, room, again⟩ := rep
  exact ⟨good, ⟨una, nxt, board, limited, smss, point, high, below⟩, ready, mss, room, again⟩

/-- **What holds of the rows of a sender between two events.** Only new data moves SND.NXT, by one whole packet. -/
structure Kept (g : Gen) (b : Board) : Prop where
  rep : ∀ tm, Rep g b tm
  reno : ∃ r, g.control = .Reno r ∧ r.recovery_high_sequence.val ≤ g.next_sequence.val
  limited : b.limited.val = 0
  edge : Edge g.mss_bytes.val g.total_bytes.val g.next_sequence.val

/-- The timer and the last attempt are not among them. -/
theorem Kept.hosted (k : Kept g b) (last generation : U64) (active : Option image.TcpTimerState) :
    Kept { g with last_attempt := last, timer_generation := generation, active_timer := active } b := by
  obtain ⟨rep, reno, limited, edge⟩ := k
  refine ⟨fun tm => ?_, reno, limited, edge⟩
  obtain ⟨good, sound, ready, mss, room, again⟩ := rep tm
  exact ⟨good, sound, ready, mss, room, again⟩

/-- What a BBR sender with the scoreboard `b` keeps between two events. A sender without a timer has nothing in flight, and one that waits for
its first departure has sent nothing. -/
structure Steady (g : image.FlowGeneratorState) (s : image.TcpGenerator) (b : Board) : Prop where
  kept : Kept s b
  calm : s.active_timer = none → s.bytes_in_flight.val = 0
  first : g.next_emission.status = .Scheduled → s.bytes_in_flight.val = 0

end DispatchProof.BbrCall
