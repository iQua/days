import Proof.Sp.Spec

/-!
# Why a port chooses only when its service starts

A port sends packet 1 (4 ns, low priority) and packet 2 (1 ns, high priority). It is
free at 10 ns. Packet 1 waits from 0 ns, packet 2 arrives at 5 ns. Strict priority
(`SpSpec.select`) sends packet 2 first. A port that chooses packet 1 at 0 ns, for its
start at 10 ns, sends the same packets in the other order. Both departures then
change. So `Starts.ready` must name the queue at the ready token.
-/

namespace DispatchProof.EagerStart

structure Packet where
  id : Nat
  level : Nat
  ns : Nat
  deriving DecidableEq

def low : Packet := ⟨1, 0, 4⟩
def urgent : Packet := ⟨2, 1, 1⟩

/-- The packet that strict priority names. -/
def named (queue : List Packet) : Option Packet := SpSpec.select Packet.level (fun _ => true) queue

/-- The departures of a port that is free at time `t`. A packet `chosen` in advance
    goes first. -/
def serve : Nat → Option Packet → Nat → List Packet → List (Nat × Nat)
  | 0, _, _, _ => []
  | more + 1, chosen, t, queue => match chosen.or (named queue) with
    | none => []
    | some p => (p.id, t + p.ns) :: serve more none (t + p.ns) (queue.erase p)

/-- **An early choice changes the result of the run.** The pairs are a packet and the
    time of its departure. -/
theorem early_choice_differs :
    serve 2 none 10 [low, urgent] = [(2, 11), (1, 15)] ∧
    serve 2 (named [low]) 10 [low, urgent] = [(1, 14), (2, 15)] := by decide

end DispatchProof.EagerStart
