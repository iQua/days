import Proof.Accept.SackReceivers
import Proof.Dispatch.SackTimeout

/-! # What the validator says about the SACK tables of a host

`SackRows.scoreboard` and `SackRows.holds` are about one row. `boards` and `held` are about a host, in the form that a run needs. -/

namespace DispatchProof.Accept.SackHosts

open Aeneas Aeneas.Std Result RustTime
open SackProof (Holds Ring.view)

private theorem ready {c : tcp.TcpCongestionControl} (h : (TcpProof.controlOf c).Admitted) : SackProof.Ready (SackProof.controlOf c) := by
  cases c <;> exact h

private theorem mss {c : tcp.TcpCongestionControl} {n : ℕ} (h : (TcpProof.controlOf c).smss = n) : n = (SackProof.controlOf c).smss := by
  subst h; cases c <;> rfl

/-- **Each scoreboard of a host agrees with its TCP sender.** `validate::sack` asks `sack::sender` for each sender with a row. The invariant of a
TCP sender is what each TCP image has. A map of the library has each key once. -/
theorem boards {h : image.HostState}
    (each : ∀ table, h.tcp_receivers = .WithSack table → ∀ g ∈ h.generators.val, ∀ s b, g.kind = .Tcp s → (g.flow, b) ∈ table.senders.entries →
      validate.sack.sender b s g.next_emission.status = ok true)
    (good : ∀ g ∈ h.generators.val, TcpProof.Host.Good g)
    (keys : ∀ table, h.tcp_receivers = .WithSack table → (table.senders.entries.map Prod.fst).Nodup) : DispatchProof.TcpTimeout.Boards h := by
  intro table rows
  refine ⟨keys table rows, fun g mem s b kind row => ?_⟩
  have valid := good g mem s kind
  obtain ⟨rep, room, _⟩ := SackRows.scoreboard (each table rows g mem s b kind row) valid.sent (ready valid.control.1) (mss valid.control.2.1) (OnSpec.Sack.deadline s)
  exact ⟨rep, room⟩

/-- **The ranges of each SACK receiver** are a state of the specification at the frontier of its TCP row. `total` is the size of the flow. -/
theorem held {row : image.TcpReceiverState} {ranges : sack.SackReceiver} {total : U64}
    (run : validate.sack.receiver ranges row.next_expected_sequence total = ok true) (room : 2 * total.val + 3 ≤ Usize.max) :
    Holds ranges row.next_expected_sequence.val total.val ⟨row.next_expected_sequence.val, SackProof.Ring.view ranges.recent⟩ :=
  (SackRows.holds run (by have : 8 ≤ Usize.max := by scalar_tac
                          omega)).1

end DispatchProof.Accept.SackHosts
