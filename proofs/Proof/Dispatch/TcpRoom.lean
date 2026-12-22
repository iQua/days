import Proof.Dispatch.TcpLedger
import Proof.Dispatch.TcpMade
import Proof.Dispatch.Fresh
import Proof.Tcp.Expire
import Proof.Tcp.Prepare

/-! # A TCP plan that was made did not overflow

`prepare` checks every counter that it advances and returns an error on an overflow.
So its success gives the bounds that `TcpProof.Host.prepare` asks for. -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion
open TcpProof.Host (Valid)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What the counters and the clock leave free before a repeated segment. -/
structure Room (x : scalar.tcp.Source) (cursor sourced : U64) (s : image.TcpGenerator) : Prop where
  counter : cursor.val + 1 ≤ TcpProof.Host.word
  id : TcpHost.payload x.node.val x.nodes.val cursor.val ≤ TcpProof.Host.word
  total : sourced.val + 1 ≤ TcpProof.Host.word
  generation : s.timer_generation.val < TcpProof.Host.word
  time : x.now.val + s.rto_ns.val ≤ TcpProof.Host.word

theorem added {node : event.NodeId} {n d m : U64} (run : scalar.tcp.add node n d = ok (.Ok m)) :
    m.val = n.val + d.val := by
  unfold scalar.tcp.add at run
  simp only [lift, bind_ok] at run
  cases o : U64.checked_add n d with
  | none => rw [o] at run; simp [core.option.Option.ok_or] at run
  | some v =>
    rw [o] at run
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at run
    subst run
    have spec := U64.checked_add_bv_spec n d
    rw [o] at spec
    exact spec.2.1

theorem roomy {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {s : image.TcpGenerator}
    {cursor sourced cursor' sourced' seq n : U64} {plan : scalar.TcpSendPlan}
    (kind : g.kind = .Tcp s) (inside : seq.val < s.total_bytes.val) (off : s.active_timer = none)
    (flight : 0 < s.bytes_in_flight.val)
    (run : scalar.tcp.prepare x g cursor sourced (some (seq, n)) false false =
      ok (.Ok plan, g', cursor', sourced')) : Room x cursor sourced s := by
  unfold scalar.tcp.prepare at run
  simp only [kind, uncurry] at run
  rw [ite_eq_left ((UScalar.lt_equiv ..).mpr inside)] at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨r, c1⟩, alloc, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok id =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨p, _, run⟩ := bound run
  obtain ⟨packets, push, run⟩ := bound run
  obtain ⟨⟨r, t⟩, arms, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok timer =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨se, c2, t2⟩, _, run⟩ := bound run
  obtain ⟨g1, _, run⟩ := bound run
  obtain ⟨r2, conv, run⟩ := bound run
  simp only [lift, bind_ok] at run
  obtain ⟨r3, adds, run⟩ := bound run
  cases r3 with
  | Err e => simp at run
  | Ok total =>
  have free : cursor.val + 1 ≤ TcpProof.Host.word ∧
      TcpHost.payload x.node.val x.nodes.val cursor.val ≤ TcpProof.Host.word := by
    unfold scalar.tcp.allocate at alloc
    obtain ⟨o, named, alloc⟩ := bound alloc
    have named : event.PayloadId.from_node_sequence x.node x.nodes cursor = ok o := named
    have spec := EventProof.from_node_sequence_refines x.node x.nodes cursor
    rw [named] at spec
    dsimp only at spec
    split at spec
    · rename_i fits
      simp only [U64.max_eq] at fits
      unfold TcpProof.Host.word TcpStream.word TcpHost.payload
      omega
    · simp only [ok.injEq] at spec
      subst spec
      simp [core.option.Option.ok_or] at alloc
  have one : packets.val = [p] := by
    rw [CollectiveProof.push_inv _ _ _ push]; simp
  have source : sourced.val + 1 ≤ TcpProof.Host.word := by
    have sum := added adds
    have size : (core.result.Result.unwrap_or r2 core.num.U64.MAX).val = 1 := by
      simp only [RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok, ok.injEq] at conv
      subst conv
      simp [core.result.Result.unwrap_or, one]
    rw [size] at sum
    have := total.hBounds
    unfold TcpProof.Host.word TcpStream.word
    scalar_tac
  have clock : s.timer_generation.val < TcpProof.Host.word ∧ x.now.val + s.rto_ns.val ≤ TcpProof.Host.word := by
    unfold scalar.tcp.arm at arms
    have busy : ¬s.bytes_in_flight = 0#u64 := by
      intro zero; rw [zero] at flight; simp at flight
    simp only [Bool.false_eq_true, ite_false, off, core.option.Option.is_some, Option.isSome, busy] at arms
    obtain ⟨r, next, arms⟩ := bound arms
    cases r with
    | Err e => simp at arms
    | Ok generation =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at arms
    cases o : U64.checked_add x.now s.rto_ns with
    | none => rw [o] at arms; simp [core.option.Option.ok_or] at arms
    | some deadline =>
      have spec := U64.checked_add_bv_spec x.now s.rto_ns
      rw [o] at spec
      have after := added next
      have := generation.hBounds
      have := deadline.hBounds
      unfold TcpProof.Host.word TcpStream.word
      constructor <;> scalar_tac
  exact ⟨free.1, free.2, source, clock.1, clock.2⟩

end DispatchProof.TcpTimeout
