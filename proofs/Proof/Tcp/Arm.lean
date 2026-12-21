import Proof.Tcp.Burst
import Proof.Tcp.Timeout

/-! Installation, retention and the checked failure at the end of the
clock. The timer generation increases only on a new installation. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 750000

def install (x : Source) (s : Sender) (reserved : Bool) : Option TcpHost.Timer :=
  installation reserved (s.active_timer.map clock) s.highest_ack.val s.next_sequence.val
    s.last_attempt.val s.timer_generation.val x.now.val s.rto_ns.val

def CanArm (s : Sender) (reserved : Bool) : Prop :=
  reserved = false ∧ s.active_timer = none ∧ s.highest_ack.val < s.next_sequence.val

def armed (s : Sender) : Option Timer → Sender
  | none => s
  | some tm => {s with timer_generation := tm.generation, active_timer := some tm}

theorem armed_valid {s : Sender} (v : Valid s) (tm : Option Timer) :
    Valid (armed s tm) := by
  cases tm <;> exact ⟨v.ack,v.sent,v.flight,v.mss,v.control⟩

theorem installs_iff (x : Source) (s : Sender) (reserved : Bool) :
    (install x s reserved).isSome = true ↔ CanArm s reserved := by
  cases reserved <;> cases a : s.active_timer <;> simp [install, installation, CanArm, a]

theorem install_eq (x : Source) (s : Sender) (reserved : Bool) (enabled : CanArm s reserved) :
    install x s reserved = some ⟨s.last_attempt.val, s.highest_ack.val,
      x.now.val + s.rto_ns.val, s.timer_generation.val + 1, s.rto_ns.val⟩ := by
  obtain ⟨rfl, a, live⟩ := enabled
  simp [install, installation, a, live]

theorem no_install (x : Source) (s : Sender) (reserved : Bool) (v : Valid s)
    (off : ¬ CanArm s reserved) :
    scalar.tcp.arm x s reserved = ok (.Ok none, s) ∧ install x s reserved = none := by
  have no : install x s reserved = none := by
    cases eq : install x s reserved with
    | none => rfl
    | some a => exact False.elim (off ((installs_iff x s reserved).mp (by simp [eq])))
  refine ⟨?_, no⟩
  have flight := v.flight
  cases reserved with
  | true => rfl
  | false =>
    cases h : s.active_timer with
    | some a =>
      simp only [scalar.tcp.arm, Bool.false_eq_true, ↓reduceIte, h, core.option.Option.is_some, Option.isSome]
    | none =>
      have zero : s.bytes_in_flight.val = 0 := by simp [CanArm, h] at off; omega
      simp only [scalar.tcp.arm, Bool.false_eq_true, ↓reduceIte, h, core.option.Option.is_some,
        Option.isSome, UScalar.eq_equiv, zero_val, zero]

theorem live_bytes {s : Sender} {reserved : Bool} (v : Valid s) (en : CanArm s reserved) :
    s.bytes_in_flight ≠ 0#u64 := by
  rw [ne_eq, UScalar.eq_equiv, zero_val, v.flight]
  have := en.2.2
  omega

theorem arm (x : Source) (s : Sender) (reserved : Bool) (v : Valid s)
    (room : CanArm s reserved → s.timer_generation.val < word)
    (time : CanArm s reserved → x.now.val + s.rto_ns.val ≤ word) :
    ∃ tm, scalar.tcp.arm x s reserved = ok (.Ok tm, armed s tm) ∧ tm.map clock = install x s reserved := by
  by_cases en : CanArm s reserved
  · obtain ⟨gen, count, gv⟩ := inc x.node s.timer_generation (room en)
    obtain ⟨deadline, clock', dv⟩ := checked x.now s.rto_ns (time en)
    refine ⟨some ⟨s.last_attempt,s.highest_ack,deadline,gen,s.rto_ns⟩, ?_, ?_⟩
    · simp only [scalar.tcp.arm, en.1, Bool.false_eq_true, ↓reduceIte, en.2.1, core.option.Option.is_some,
        Option.isSome, live_bytes v en, count, clock', bind_ok, lift, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, armed]
    · rw [install_eq _ _ _ en]
      simp only [clock, Option.map_some, dv, gv]
  · obtain ⟨run, eq⟩ := no_install x s reserved v en
    exact ⟨none, run, eq.symm⟩

theorem generation_overflow (x : Source) (s : Sender) (reserved : Bool) (v : Valid s)
    (en : CanArm s reserved) (full : s.timer_generation.val = word) :
    scalar.tcp.arm x s reserved = ok (.Err (.CounterOverflow x.node), s) := by
  have bad := overflow x.node s.timer_generation 1#u64 (by rw [full]; simp)
  simp only [scalar.tcp.arm, en.1, Bool.false_eq_true, ↓reduceIte, en.2.1, core.option.Option.is_some,
    Option.isSome, live_bytes v en, bad, bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem time_overflow (x : Source) (s : Sender) (reserved : Bool) (v : Valid s)
    (en : CanArm s reserved) (room : s.timer_generation.val < word)
    (bad : word < x.now.val + s.rto_ns.val) :
    ∃ gen, scalar.tcp.arm x s reserved =
      ok (.Err (.GeneratorTimeOverflow x.flow), {s with timer_generation := gen}) ∧
      gen.val = s.timer_generation.val + 1 := by
  obtain ⟨gen, count, gv⟩ := inc x.node s.timer_generation room
  have fail := Admit.add_opt x.now s.rto_ns
  rw [ite_eq_right (not_le.mpr bad), Option.map_eq_none_iff] at fail
  refine ⟨gen, ?_, gv⟩
  simp only [scalar.tcp.arm, en.1, Bool.false_eq_true, ↓reduceIte, en.2.1, core.option.Option.is_some,
    Option.isSome, live_bytes v en, count, fail, bind_ok, lift, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end TcpProof.Host
