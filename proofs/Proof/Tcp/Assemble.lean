import Proof.Tcp.Plan

/-! Join the extracted calls in `prepare` in execution order. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 1800000

theorem prepare_run (x : Source) (g : Gen) (s : Sender) (cursor sourced : U64) (r : Retry)
    (enable reserved : Bool) (u : Sender) (c : U64) (q : Packets) (v : Sender)
    (c' a' : U64) (ps : Packets) (t : Sender) (tm : Option Timer) (src : U64)
    (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (start : Began x s cursor r u c q)
    (sent : fillCall x enable u c g.packets_emitted q = ok (.Ok (), v, c', a', v.next_sequence, ps))
    (timer : scalar.tcp.arm x v reserved = ok (.Ok tm, t)) (edge : t.next_sequence = v.next_sequence)
    (count : scalar.tcp.add x.node sourced (UScalar.cast .U64 ps.len) = ok (.Ok src)) :
    scalar.tcp.prepare x g cursor sourced r enable reserved =
      ok (.Ok ⟨ps,tm⟩, planned g t a' reserved, c', src) := by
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
    simp only [timer, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
    cases reserved <;>
      simp only [planned, emission, Bool.false_eq_true, ↓reduceIte, ge_iff_le, store, bind_ok, uncurry,
        RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift,
        core.result.Result.unwrap_or, count, edge] <;>
      first | rfl | split_ifs <;> simp only [bind_ok, uncurry, count] <;> rfl

end TcpProof.Host
