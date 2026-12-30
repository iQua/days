import Proof.Dispatch.HostChoice

/-! # The two early exits of a host arrival

An arrival can finish at the selective RoCE check, then at the SACK check after
the flow lookup. Otherwise the same packet reaches the ordinary kind switch. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

abbrev ArrivalResult (α : Type) :=
  Result (core.result.Result α scalar.ExecutionError × Rust × Children)

/-- Invert a read followed by the Rust `?` operator without reducing its continuation. -/
macro "arrival_read " value:ident read:ident " at " run:ident : tactic => `(tactic| (
  obtain ⟨r, $read:ident, $run:ident⟩ := Completion.bound $run
  rcases r with $value:ident | _
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $run:ident
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $run:ident))

/-- A successful early exit, or the state and children passed to the next check. -/
theorem probe {enabled : Bool} {test : ArrivalResult Bool} {x y : Rust} {blank out : Children}
    {next : Rust → Children → ArrivalResult Unit}
    (run : (if enabled then do
      let (r, w, mid) ← test
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue hit =>
        if hit then ok (.Ok (), w, mid) else next w mid
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (err, w, mid)
      else next x blank) = ok (.Ok (), y, out)) :
    (enabled = true ∧ test = ok (.Ok true, y, out)) ∨
    ∃ w mid, ((enabled = false ∧ w = x ∧ mid = blank) ∨
      (enabled = true ∧ test = ok (.Ok false, w, mid))) ∧ next w mid = ok (.Ok (), y, out) := by
  cases enabled
  · exact .inr ⟨x, blank, .inl ⟨rfl, rfl, rfl⟩, run⟩
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r, w, mid⟩, call, run⟩ := bound run
  rcases r with (_|_) | err <;>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
      ite_false, ite_true] at run
  · exact .inr ⟨w, mid, .inr ⟨rfl, call⟩, run⟩
  · have eq : (w, mid) = (y, out) := congrArg Prod.snd (same run)
    cases eq
    exact .inl ⟨rfl, call⟩
  · simp at run

/-- When a kind is outside a check, bypassing that check changes neither output. -/
theorem bypass {enabled : Bool} {test : ArrivalResult Bool} {x w : Rust} {blank mid : Children}
    (passed : (enabled = false ∧ w = x ∧ mid = blank) ∨
      (enabled = true ∧ test = ok (.Ok false, w, mid)))
    (off : enabled = true → test = ok (.Ok false, x, blank)) : w = x ∧ mid = blank := by
  rcases passed with ⟨_, eq⟩ | ⟨on, run⟩
  · exact eq
  · simpa using run.symm.trans (off on)

/-- The two kinds of ACK consult the sender. Only data consults the receiver. -/
def sackRole : image.PacketKind → Option Bool
  | .TcpData _ => some false
  | .TcpAck _ | .TcpSackAck _ => some true
  | _ => none

/-- Only the packets of TCP can end at the SACK check. -/
theorem unsacked {SPRAY : Bool} {x : Rust} {node : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor} {blank : Children}
    (kind : sackRole p.kind = none) :
    scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok false, x, blank) := by
  unfold scalar.host.TransitionState.try_sack_arrival
  cases tag : p.kind <;> rw [tag] at kind <;> first | rfl | cases kind

/-- The kinds that the check of selective RoCE handles. Go-back-N data passes it after a lookup of the receiver. -/
def selectiveKind : image.PacketKind → Bool
  | .RoceSelectiveAck _ | .RoceNsccAck _ | .RoceSelectiveNack _ | .RoceTrimmed _ | .RoceData _ => true
  | _ => false

theorem unselected {SPRAY : Bool} {x : Rust} {node : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor} {blank : Children}
    (kind : selectiveKind p.kind = false) :
    scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY x node a p blank = ok (.Ok false, x, blank) := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  cases tag : p.kind <;> rw [tag] at kind <;> first | rfl | cases kind

/-- **The arrival of a packet that ends at neither check.** `off` says that it passes the check of selective RoCE, and `kind`
    names its kind. `look` is the lookup of its flow, and `last` the branch of its kind. -/
macro "kind_lookup " store:ident stored:ident off:term:max kind:ident " at " run:ident " with " flow:ident look:ident last:ident : tactic =>
  `(tactic| (
  unfold scalar.host.TransitionState.host_remote_arrival at $run:ident
  arrival_read packet read at $run:ident
  obtain ⟨entry, stored', got⟩ := packet_read $store read
  subst packet
  have eq := Option.some.inj (stored'.symm.trans $stored)
  subst entry
  obtain hit | ⟨w, mid, tested, more⟩ := probe $run
  · exact absurd (hit.2.symm.trans ($off hit.1)) (by simp)
  obtain ⟨back, sameOut⟩ := bypass tested $off
  subst w mid
  arrival_read $flow $look at more
  arrival_read enabled host at more
  unfold scalar.TransitionState.flow at $look:ident
  obtain ⟨_, sack⟩ | ⟨w, mid, tried, $last:ident⟩ := probe more
  · exact absurd (sack.symm.trans (unsacked (by rw [$kind:ident]; rfl))) (by simp)
  obtain ⟨back, sameOut⟩ := bypass tried fun _ => (unsacked (by rw [$kind:ident]; rfl))
  subst w mid
  simp only [$kind:ident] at $last:ident))

end DispatchProof.HostArm
