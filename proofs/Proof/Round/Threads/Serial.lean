import Proof.Round.Threads.Open
import Proof.Round.Rounds

/-! # The threads of a run end in the last state of the serial engine

`Shipped.threads` puts `threads` ([Open.lean](Open.lean)) and `Shipped.multicore` together. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly

variable {HeapT M A Y T U : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {last : Queue HeapT M} {final a : State}
  {before : MachineState Rows} {log : List (Visit HeapT M State)} {SWIFT : Bool}

/-- **The threads of the multicore engine give the state of the serial engine.** At a point of the serial run all workers
    together have its state, and no message is on the way. In a run with HPCC the tables of telemetry records are in order there (`Clear`). Then the threads run until each returns `Ok`. At the end, the state of the LPs of all workers
    is the last state of the serial engine, and the coordinator has these LPs, one for each node of the image. -/
theorem Shipped.threads
    (E : Shipped r t SWIFT) (clear : Clear r.HPCC a) (full : ∀ t ∈ r.d.cut, r.image.stopTimeNs < t) (pinned : Pinned r pin)
    {delay : Option U64} {stop : U128} (least : delay.map (·.val) = minimumChannelDelay r.image) (ends : stop.val = r.image.stopTimeNs + 1)
    (P : Point r last final a before log) (prior : Prior r (Start.ranBodies SWIFT r) before)
    (W : Whole r.c.marks (Left r) pin o a before.pending [] x) (form : ∀ n ∈ a.image.nodes.val, Formed SWIFT n (x n).state)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {n : Usize} {lps : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M}
    {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes r.c) (hears : Hears L out said heard) (leads : Leads C told took) (fits : stop.val ≤ U64.max)
    (placed : ∀ w, Placed r.c p (number w) (lps w) x pin) (split : r.net.nodes.val.Perm ((List.finRange n.val).flatMap fun w => (lps w).val.map (·.node)))
    (runs : ∀ w, Worker.Thread r.c p r.HPCC r.SPRAY L out said heard n (number w) (lps w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k)
    (pairs : SWIFT = true → SwiftPairs r := by nofun) :
    ∃ after z, Point r last final final after [] ∧ Whole r.c.marks (Left r) pin o final after.pending [] z ∧ (∀ w, Holds r.c p (workers w) z pin) ∧
      coordinator.lps.val.Perm ((List.finRange n.val).flatMap fun w => (workers w).lps.val) ∧ (coordinator.lps.val.map (·.node)).Perm r.net.nodes.val := by
  have image : a.image = r.net := (still_of P.sync).image
  have suited : Suited r.HPCC r.SPRAY r.net.nodes.val x := fun on => ⟨(E.single on).2.1, fun n mem => by
    have mem : n ∈ a.image.nodes.val := image ▸ mem
    refine ⟨by rw [(W.part n mem).net, image]; exact E.straight on, fun e inside => ?_⟩
    rw [W.events n mem] at inside
    simpa using ((List.mem_filter.mp inside).2 : decide _ = true) |> of_decide_eq_true |>.1⟩
  have selected (n) (mem : n ∈ r.net.nodes.val) : workerPorts (x n).state.image = ok r.TRIM := by
    rw [(W.part n (image ▸ mem)).net, image]; exact E.ports
  obtain ⟨z, rounds, holds, lps⟩ := ThreadCode.threads (c := r.c) (p := p) (HPCC := r.HPCC) (S := r.SPRAY) L out said heard C told took pushes hears leads fits placed split suited selected runs leading delivered
  obtain ⟨after, point, whole⟩ := E.multicore clear full pinned least ends rounds P prior W form pairs
  exact ⟨after, z, point, whole, holds, lps⟩

end RoundProof
