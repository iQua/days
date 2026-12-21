import Proof.Tcp.Publish
import Proof.Pfc.Append

/-! Timer publication precedes the transmitter wakeup in the output
vector. Each child is later than the parent in the executor order. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime RustTime.event TcpHost
open EventProof (key kind stamped Children emit_exact)

set_option maxHeartbeats 1200000

def eventOf (owner i : ℕ) : Child → DaysExecutor.Event
  | .expiry id deadline => ⟨⟨deadline, 1, owner, i⟩, owner, .retransmissionTimeout, id, false⟩
  | .ready id now => ⟨⟨now, 2, owner, i⟩, owner, .txReady, id, false⟩

def events (owner : ℕ) : ℕ → List Child → List DaysExecutor.Event
  | _, [] => []
  | i, c :: cs => eventOf owner i c :: events owner (i+1) cs

def tagged (e : Event) := EventProof.wire e false

theorem issue_one (p : Event) (k : EventKind) (id time seq : U64) (q : Children)
    (room : seq.val < U64.max) (space : q.val.length < Usize.max)
    (later : p.key.time_ns.val < time.val ∨
      p.key.time_ns = time ∧ p.key.phase.val < DaysExecutor.eventPhase (kind k)) :
    ∃ next out, scalar.switch.ChildEmission.emit ⟨p.target,k,id,time⟩ p.target seq p q =
        ok (.Ok (), next, out) ∧ next.val = seq.val + 1 ∧
      out.val.map tagged = q.val.map tagged ++
        [⟨⟨time.val, DaysExecutor.eventPhase (kind k), p.target.val, seq.val⟩,
          p.target.val, kind k, id.val, false⟩] ∧ out.val.length = q.val.length + 1 := by
  let proposal : Event := ⟨{p.key with time_ns := time}, p.target, k, id⟩
  rw [PfcControl.Switch.emit_eq p proposal seq q]
  obtain ⟨next, phase, step, _, hp, run⟩ := emit_exact p proposal seq q room
  have order : key p.key < key (stamped p proposal seq phase).key := by
    rcases later with t | ⟨t, ph⟩
    · exact Or.inl t
    · refine Or.inr ⟨congrArg UScalar.val t, Or.inl ?_⟩
      change p.key.phase.val < phase.val
      rw [hp]
      exact ph
  dsimp only at run
  rw [ite_eq_left order, ite_eq_left space] at run
  obtain ⟨out, call, val⟩ := run
  refine ⟨next, out, call, step, ?_, by simp [val]⟩
  simp only [val, List.map_append, List.map_singleton, tagged, EventProof.wire, key, stamped, hp,
    proposal]

def order (p : Event) (tm : Option Timer) (head : Option U64) :=
  children p.key.time_ns.val (tm.map clock) (head.map UScalar.val)

theorem issue (p : Event) (tm : Option Timer) (head : Option U64) (seq : U64) (q : Children)
    (later : ∀ t ∈ tm, p.key.time_ns.val < t.deadline_ns.val)
    (phase : p.key.phase.val < 2)
    (room : seq.val + (order p tm head).length ≤ U64.max)
    (space : q.val.length + (order p tm head).length ≤ Usize.max) :
    ∃ next out, scalar.tcp.issue p.target p tm head seq q = ok (.Ok (), next, out) ∧
      next.val = seq.val + (order p tm head).length ∧
      out.val.map tagged = q.val.map tagged ++ events p.target.val seq.val (order p tm head) := by
  cases tm with
  | none =>
    cases head with
    | none => exact ⟨seq, q, rfl, rfl, by simp [order, children, events]⟩
    | some id =>
      change seq.val + 1 ≤ U64.max at room
      change q.val.length + 1 ≤ Usize.max at space
      obtain ⟨n, out, run, step, val, _⟩ :=
        issue_one p .TxReady id p.key.time_ns seq q room space (.inr ⟨rfl,phase⟩)
      exact ⟨n, out, by simp only [scalar.tcp.issue, run, bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch], step, val⟩
  | some t =>
    have atLeast : 0 < (order p (some t) head).length := by cases head <;> exact Nat.zero_lt_succ _
    obtain ⟨n, mid, run, step, val, len⟩ :=
      issue_one p .RetransmissionTimeout t.attempt t.deadline_ns seq q (by omega) (by omega)
        (.inl (later t rfl))
    cases head with
    | none =>
      exact ⟨n, mid, by simp only [scalar.tcp.issue, run, bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch], step, val⟩
    | some id =>
      change seq.val + 2 ≤ U64.max at room
      change q.val.length + 2 ≤ Usize.max at space
      obtain ⟨n', out, run', step', val', _⟩ :=
        issue_one p .TxReady id p.key.time_ns n mid (by omega) (by omega) (.inr ⟨rfl,phase⟩)
      refine ⟨n', out, by simp only [scalar.tcp.issue, run, run', bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch], ?_, ?_⟩
      · rw [step', step]; rfl
      · rw [val', val, List.append_assoc, step]
        rfl

end TcpProof.Host
