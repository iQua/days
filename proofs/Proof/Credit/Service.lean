import Proof.Credit.Start
import Proof.RoundRobin.Credit
import Proof.Sp.Select

/-! Service after a grant. The discipline theorems of Q2, Q3 and Q4 stop
at the proposal. Here the proposal meets the grant: a shortage changes
nothing, and a grant removes exactly the proposed packet and commits the
scheduler state the discipline theorem predicts. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec
open Aeneas.Std.alloc.vec (Vec)
open PfcControl.HostRole (Deque)

variable {Q T C : Type} {ops : pfc.host.Queue Q} {commit : Commit Q T}
  {contents : Q → List PayloadId} {queue : Q} {trial : T}
  {node : NodeId} {input : Option LinkId} {ms : Trackers} {out : Option CreditEgressState}
  {depth : U64}

/-- Head-serving disciplines keep their waiters in service order: FIFO by
arrival, strict priority by the Q2 insertion rank, WFQ by the Q4 finish
tag. The credited service takes position zero, the head. -/
theorem serves_head (Fair : Type) (priorities : Vec U64) (wfq : Fair) :
    scheduler_serves_head (Fair := Fair) .Fifo = ok true ∧
    scheduler_serves_head (Fair := Fair) (.StaticPriority priorities) = ok true ∧
    scheduler_serves_head (Fair := Fair) (.WeightedFairQueue wfq) = ok true :=
  ⟨rfl, (SpProof.scheduler_state Fair priorities).2.1, rfl⟩

/-- Granted head service. The commit step of a head discipline neither
installs a trial nor drains a deficit, so any successful commit works. -/
theorem head_service (pending : Bool) {next : Option CreditEgressState}
    {plan : Option CreditReturnPlan} {changed : Option CreditIngressState} {final : T}
    {pkt : PacketDescriptor}
    (line : Deque ops contents queue) (head : (contents queue).head? = some pkt.id)
    (granted : Authorized pkt.size_bytes out next)
    (transition : ∀ q', contents q' = (contents queue).tail →
      commit.call_mut trial (q', pkt.id) = ok (.Ok (), final))
    (release : credit.release node (lookup ms input) pkt = ok (.Ok plan, changed))
    (waiting : pkt.size_bytes.val ≤ depth.val) :
    ∃ rest updated bytes,
      credit.start ops commit node 0#usize pkt input pending out ms queue none depth trial =
        ok (.Ok (some (pkt.id, plan)), false, next, updated, rest, some pkt.id, bytes, final) ∧
      contents rest = (contents queue).tail ∧
      updated.val = replaced ms input changed ∧ bytes.val + pkt.size_bytes.val = depth.val ∧
      (port (contents queue) none pending out trial).start
          (some (0, pkt.size_bytes.val, final)) =
        some (port (contents rest) (some pkt.id) false next final) := by
  have atPos : (contents queue)[(0#usize).val]? = some pkt.id := by
    rw [← head]; cases contents queue <;> rfl
  have front : (contents queue).eraseIdx (0#usize).val = (contents queue).tail := by
    cases contents queue <;> rfl
  obtain ⟨rest, remove, values⟩ := line.remove 0#usize pkt.id atPos
  obtain ⟨updated, bytes, run, write, sum, spec⟩ := start_refines pending atPos remove values
    granted (transition rest (values.trans front)) release waiting
  exact ⟨rest, updated, bytes, run, values.trans front, write, sum, spec⟩

/-- The commit closure of `switch_credit_tx_ready`, as used by DRR and
WRR: it installs the trial scheduler and runs `round_robin::drain` on the
queue left after the removal. `sched` reads the scheduler it wrote. -/
def Drains {Fair : Type} (ops : pfc.host.Queue Q) (commit : Commit Q T)
    (find : RoundProof.Lookup C) (ctx : C) (trial : T) (sched : T → model.SchedulerKind Fair)
    (candidate : model.SchedulerKind Fair) : Prop :=
  ∀ q' id after, round_robin.drain ops find candidate q' ctx = ok after →
    ∃ final, commit.call_mut trial (q', id) = ok (.Ok (), final) ∧ sched final = after

/-- Round-robin service after a grant. Q3's trial on a copy proposes a
physical position. On a grant the credit step removes exactly that
packet and leaves the scheduler that Q3 specifies for the service. On a
shortage the queue, scheduler, grant and input pools are untouched. -/
theorem round_robin_service (Fair : Type) (kind : RoundSpec.Kind) (e : Event) (full : Bool)
    (q d : Vec U64) (u : U64) (xs : Slice PacketDescriptor) {find : RoundProof.Lookup C} {ctx : C}
    {sched : T → model.SchedulerKind Fair} (pending : Bool)
    (live : xs.val ≠ []) (wf : RoundProof.Shape q d u) (room : RoundProof.Capacity kind q d u xs)
    (deque : ∀ r, Deque ops contents r) (same : contents queue = xs.val.map PacketDescriptor.id)
    (unique : ((contents queue).map UScalar.val).Nodup)
    (read : RoundProof.Reads find ctx (xs.val.map RoundProof.packet))
    (hq : ∀ c ∈ out, 0 < c.unit_bytes.val) (incoming : PacketDescriptor → Option LinkId)
    (released : ∀ y ∈ xs.val, ∃ plan changed,
      credit.release node (lookup ms (incoming y)) y = ok (.Ok plan, changed))
    (waiting : ∀ y ∈ xs.val, y.size_bytes.val ≤ depth.val) :
    ∃ rank steps x paid u', scheduler_select_position (RoundProof.wrap Fair kind q d u) xs e.target =
        ok (.Ok (some (rank, steps)), RoundProof.wrap Fair kind q paid u') ∧
      xs.val[rank.val]? = some x ∧
      (∀ c ∈ out, c.available_credits.val * c.unit_bytes.val < x.size_bytes.val →
        credit.start ops commit node rank x (incoming x) pending out ms queue none depth trial =
          ok (.Ok none, false, out, ms, queue, none, depth, trial)) ∧
      ((∀ c ∈ out, x.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val) →
        Drains ops commit find ctx trial sched (RoundProof.wrap Fair kind q paid u') →
        ∃ plan next updated rest bytes final d',
          credit.start ops commit node rank x (incoming x) pending out ms queue none depth trial =
            ok (.Ok (some (x.id, plan)), false, next, updated, rest, some x.id, bytes, final) ∧
          contents rest = (contents queue).eraseIdx rank.val ∧
          sched final = RoundProof.wrap Fair kind q d' u' ∧
          (∀ c ∈ out, ∃ c', next = some c' ∧ grant c' = grant c ∧
            c'.available_credits.val = c.available_credits.val - cost c.unit_bytes.val x.size_bytes.val) ∧
          bytes.val + x.size_bytes.val = depth.val ∧
          RoundSpec.choose (RoundProof.profile kind q d u) (xs.val.map RoundProof.packet)
              (xs.val.map RoundProof.packet) =
            .ok (some ⟨RoundProof.packet x, RoundProof.profile kind q d' u', steps.val⟩)) := by
  obtain ⟨saved, rank, steps, x, paid, u', _, run, pos, rest0, d', row, remove, erase, drain,
    _, choose, _⟩ := RoundProof.credit_candidate_refines Fair kind e full q d u xs live wf room
      deque same unique read
  have member : x ∈ xs.val := List.mem_of_getElem? pos
  have atPos : (contents queue)[rank.val]? = some x.id := by
    rw [same, List.getElem?_map, pos]; rfl
  refine ⟨rank, steps, x, paid, u', run, pos, ?_, ?_⟩
  · intro c hc short
    cases hc
    exact (shortage ops commit node (incoming x) pending ms depth trial trial atPos
      (hq c rfl) short).1
  · intro fit drains
    obtain ⟨plan, changed, release⟩ := released x member
    obtain ⟨final, record, installed⟩ := drains rest0 x.id _ drain
    have charged : ∃ next, Authorized x.size_bytes out next ∧
        ∀ c ∈ out, ∃ c', next = some c' ∧ grant c' = grant c ∧
          c'.available_credits.val = c.available_credits.val - cost c.unit_bytes.val x.size_bytes.val := by
      cases out with
      | none => exact ⟨none, .openPort, fun _ h => by cases h⟩
      | some c =>
        obtain ⟨after, debit, same, left⟩ := authorize c x.size_bytes (hq c rfl) (fit c rfl)
        exact ⟨some after, debit, fun c' h => by cases h; exact ⟨after, rfl, same, left⟩⟩
    obtain ⟨next, granted, debited⟩ := charged
    obtain ⟨updated, bytes, call, _, sum, _⟩ := start_refines pending atPos remove erase granted
      record release (waiting x member)
    exact ⟨plan, next, updated, rest0, bytes, final, d', call, erase, installed, debited, sum, choose⟩

end CreditProof
