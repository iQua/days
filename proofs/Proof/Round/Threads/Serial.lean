import Proof.Round.Threads.Open

/-! # The threads of a run end in the last state of the serial engine

`Shipped.threads` puts `threads` ([Open.lean](Open.lean)) and `Shipped.multicore` together. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly

variable {HeapT M A Y T U : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {last : Queue HeapT M} {final a : State}
  {before : MachineState Rows} {log : List (Visit HeapT M State)}

/-- **The threads of the multicore engine give the state of the serial engine**, for a run without Swift and HPCC. At a point of the serial run all workers
    together have its state, and no message is on the way. Then the threads run until each returns `Ok`. At the end, the state of the LPs of all workers
    is the last state of the serial engine, and the coordinator has these LPs. -/
theorem Shipped.threads
    (E : Shipped r t false) (off : r.HPCC = false) (uncut : r.d.cut = none) (pinned : Pinned r pin) (spread : Spread r) (unrouted : Unrouted r false)
    {delay : Option U64} {stop : U128} (least : delay.map (·.val) = minimumChannelDelay r.image) (ends : stop.val = r.image.stopTimeNs + 1)
    (P : Point r last final a before log) (W : Whole r.c.marks (Left r) pin o a before.pending [] x) (form : ∀ n ∈ a.image.nodes.val, Formed false n (x n).state)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {n : Usize} {lps : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M}
    {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes r.c) (hears : Hears L out said heard) (leads : Leads C told took) (fits : stop.val ≤ U64.max)
    (placed : ∀ w, Placed r.c p (number w) (lps w) x pin) (split : r.net.nodes.val.Perm ((List.finRange n.val).flatMap fun w => (lps w).val.map (·.node)))
    (runs : ∀ w, Worker.Thread r.c p r.SPRAY L out said heard n (number w) (lps w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k) :
    ∃ after z, Point r last final final after [] ∧ Whole r.c.marks (Left r) pin o final after.pending [] z ∧ (∀ w, Holds r.c p (workers w) z pin) ∧
      coordinator.lps.val.Perm ((List.finRange n.val).flatMap fun w => (workers w).lps.val) := by
  obtain ⟨z, rounds, holds, lps⟩ := ThreadCode.threads (c := r.c) (p := p) (S := r.SPRAY) L out said heard C told took pushes hears leads fits placed split runs leading delivered
  obtain ⟨after, point, whole⟩ := E.multicore off uncut pinned spread unrouted least ends rounds P W form
  exact ⟨after, z, point, whole, holds, lps⟩

end RoundProof
