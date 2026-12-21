import Proof.Tcp.Prepare

/-! Generation space follows from the run bound. An absolute deadline
may still overflow. On this path the Rust borrow writes back the fresh
packet counters and cursor, while the local sender copy is discarded. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 1400000

theorem prepare_error (x : Source) (g : Gen) (s : Sender) (cursor sourced : U64) (r : Retry)
    (enable reserved : Bool) (u : Sender) (c : U64) (q : Packets) (v : Sender)
    (c' a' : U64) (ps : Packets) (t : Sender) (err : Error)
    (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (start : Began x s cursor r u c q)
    (sent : fillCall x enable u c g.packets_emitted q = ok (.Ok (), v, c', a', v.next_sequence, ps))
    (timer : scalar.tcp.arm x v reserved = ok (.Err err, t)) :
    scalar.tcp.prepare x g cursor sourced r enable reserved =
      ok (.Err err,{g with packets_emitted := a', bytes_emitted := v.next_sequence},c',sourced) := by
  cases start
  case' skip => simp only [scalar.tcp.prepare, kind, bytes]
  case' retry k n id lt _ alloc _ push _ =>
    simp only [scalar.tcp.prepare, kind, bytes, UScalar.lt_equiv, lt, ↓reduceIte, alloc, bind_ok,
      uncurry, core.result.Result.Insts.CoreOpsTry.branch, (segment_eq x id k n true).1, push]
    unfold resent at sent
  all_goals
    cases enable <;> simp only [fillCall, Bool.false_eq_true, ↓reduceIte] at sent ⊢
  all_goals
    first
    | simp only [ok.injEq, Prod.mk.injEq, true_and] at sent
      obtain ⟨vs, cs, as', _, qs⟩ := sent
      subst v c' a' ps
    | simp only [sent, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  all_goals
    simp only [timer,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  all_goals rw [← bytes, ← kind]

theorem prepare_late (x : Source) (g : Gen) (s : Sender) (cursor sourced : U64) (r : Retry)
    (enable reserved : Bool) (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (v : Valid s) (gap : ∀ p ∈ r, Gap s p.1)
    (ids : Space x.node x.nodes cursor (attempts s r enable))
    (space : attempts s r enable ≤ Usize.max)
    (cap : g.packets_emitted.val + (chosen enable s).length ≤ word)
    (en : Needs s enable reserved) (room : s.timer_generation.val < word)
    (late : word < x.now.val + s.rto_ns.val) :
    ∃ t c a ps,
      scalar.tcp.prepare x g cursor sourced r enable reserved =
        ok (.Err (.GeneratorTimeOverflow x.flow),
          {g with packets_emitted := a, bytes_emitted := t.next_sequence},c,sourced) ∧
      BatchResult x s cursor g.packets_emitted r enable t c a ps := by
  obtain ⟨u, c, q, start, valid, eq, more, vec⟩ := begin_send x s cursor r enable v gap ids space
  obtain ⟨t, c', a, ps, ds, run, out, sent⟩ :=
    fill x enable u c g.packets_emitted q valid more (by rw [eq]; exact cap) vec
  have b := finished start out sent
  have old : t.timer_generation = s.timer_generation := by rw [b.frame]; rfl
  have rto : t.rto_ns = s.rto_ns := by rw [b.frame]; rfl
  obtain ⟨_,timer,_⟩ := time_overflow x t reserved b.valid ((need b).mpr en)
    (by rw [old]; exact room) (by rw [rto]; exact late)
  exact ⟨t,c',a,ps,
    prepare_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kind bytes start run timer,b⟩

end TcpProof.Host
