import Proof.Dispatch.SwitchDrop
import Proof.Dispatch.HostInjected
import Proof.Dispatch.PairTick
import Proof.Dispatch.Recording

/-! # What a pacing tick stores, with per-packet spraying

A rate or DCQCN source sends the packet of its timer, and then the shipped `store_tick`
gives this packet its path. A queue pair makes a new data packet and `host_pair_timer`
gives it the path. A timer whose packet is not sent only releases it. -/

namespace DispatchProof.SourceTick

open Aeneas Aeneas.Std Result RustTime
open Completion SwitchArm

/-- What the tick does to the path choices: it injects the packet that it sends. Otherwise
    no packet gets another choice. -/
def Settles (SPRAY : Bool) (w y : Rust) (packet : image.PacketDescriptor) (emitted : Bool) : Prop :=
  if emitted then Draws SPRAY w y packet else KeepsPaths w y ∧ (SPRAY = false → y.spray = w.spray)

/-- The part of the call before the injection leaves the sprayer and the packets alone. -/
theorem Settles.before {SPRAY : Bool} {x w y : Rust} {d : image.PacketDescriptor} {emitted : Bool} (settles : Settles SPRAY w y d emitted)
    (net : w.image = x.image) (spray : w.spray = x.spray) (packets : w.packets = x.packets) : Settles SPRAY x y d emitted := by
  cases emitted with
  | false => exact ⟨settles.1.around net spray rfl rfl rfl fun _ _ was => packets ▸ was, fun off => (settles.2 off).trans spray⟩
  | true => exact Draws.before settles net spray

/-- **What `store_tick` does**, with and without spraying. The packets are settled as
    `Token` and `Enters` say, and the choices as `Settles` says. The packet that leaves is
    the only record. -/
theorem stored_tick {SPRAY : Bool} {w y : Rust} {node : event.NodeId} {parent : event.Event}
    {packet : image.PacketDescriptor} {emitted terminal : Bool}
    {fresh : Option image.PacketDescriptor} (inv : Inv w.packets) (sent : ∀ f, fresh = some f → emitted = true)
    (run : scalar.host.TransitionState.store_tick SPRAY w node parent packet emitted terminal
      fresh = ok (.Ok (), y)) :
    (∃ ps sprayer, Recorded { w with packets := ps, spray := sprayer } y) ∧
      Wrote (if emitted then [.sourced packet] else []) w y ∧ Inv y.packets ∧
      Settles SPRAY w y packet emitted ∧
      ∃ mid, Token (entries w) mid packet.id.val parent.key.time_ns emitted terminal ∧
        Enters mid (entries y) fresh := by
  -- The last step, from any state.
  have last : ∀ {z : Rust}, (∃ ps sprayer, Recorded { w with packets := ps, spray := sprayer } z) → Inv z.packets →
      (match fresh with
        | none => ok (.Ok (), z)
        | some f => scalar.TransitionState.insert_packet z f none) = ok (.Ok (), y) →
      (∃ ps sprayer, Recorded { w with packets := ps, spray := sprayer } y) ∧ ledger y = ledger z ∧ Inv y.packets ∧ y.spray = z.spray ∧
        Enters (entries z) (entries y) fresh := by
    intro z rest kept run
    cases fresh with
    | none => cases same run; exact ⟨rest, rfl, kept, rfl, rfl⟩
    | some f =>
      obtain ⟨absent, ⟨ps, rfl⟩, kept', view⟩ := entered kept run
      obtain ⟨_, s, a, b, c, d, rfl⟩ := rest
      exact ⟨⟨ps, s, a, b, c, d, rfl⟩, rfl, kept', rfl, absent, view⟩
  unfold scalar.host.TransitionState.store_tick at run
  cases emitted with
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨r, z⟩, date, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    obtain ⟨e, found, ⟨ps, rfl⟩, kept, view⟩ := dated inv date
    obtain ⟨z', inject, run⟩ : ∃ z', Arrival.Injection SPRAY { w with packets := ps } z' packet parent.key.time_ns ∧ (do
        let (r1, v) ← scalar.record.sourced scalar.TransitionState.Insts.Days_executorScalarRecordSink z' node packet
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          match fresh with
          | none => ok (core.result.Result.Ok (), v)
          | some f => scalar.TransitionState.insert_packet v f none
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame scalar.ExecutionError) residual
          ok (r2, v)) = ok (.Ok (), y) := by
      cases SPRAY with
      | false =>
        simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
        refine ⟨_, rfl, ?_⟩
        cases fresh <;> exact run
      | true =>
        simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true] at run
        obtain ⟨⟨r0, v⟩, inject, run⟩ := bound run
        cases r0 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok u =>
          simp only [uncurry, bind_ok] at run
          refine ⟨v, inject, ?_⟩
          cases fresh <;> exact run
    obtain ⟨sprayer, rfl, draws⟩ := inject.draws
    obtain ⟨⟨r, v⟩, log, rest⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    | Ok u =>
    replace run : (match fresh with
        | none => ok (.Ok (), v)
        | some f => scalar.TransitionState.insert_packet v f none) = ok (.Ok (), y) := by
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
      cases fresh <;> exact rest
    have rows := recorded log
    have store := rows.packets
    have table : entries v = (entries w).put packet.id.val
        { e with sourceTime := some parent.key.time_ns.val } := by
      rw [← view]; simp only [entries, store]
    have sprayV : v.spray = sprayer := by obtain ⟨_, _, _, _, rfl⟩ := rows; rfl
    obtain ⟨rest, same', kept', sprayY, enters⟩ := last (z := v) ⟨ps, sprayer, rows⟩ (by rw [store]; exact kept) run
    have net : y.image = w.image := by obtain ⟨_, _, _, _, _, _, rfl⟩ := rest; rfl
    exact ⟨rest, by rw [ite_eq_left rfl]; exact (sourced_wrote log).frame rfl same', kept', by simp only [Settles, ite_true]; exact draws net rfl rfl (sprayY.trans sprayV), entries v,
      by simp only [Token, ite_true]; exact ⟨e, found, table⟩, enters⟩
  | false =>
  cases terminal with
  | false =>
    obtain ⟨rest, same', kept, spray, enters⟩ := last (z := w) ⟨w.packets, w.spray, .refl w⟩ inv run
    have net : y.image = w.image := by obtain ⟨_, _, _, _, _, _, rfl⟩ := rest; rfl
    exact ⟨rest, by rw [ite_eq_right (by simp)]; exact .silent same', kept, by simp only [Settles, Bool.false_eq_true, ite_false]; exact ⟨.of net spray, fun _ => spray⟩, entries w,
      by simp [Token], enters⟩
  | true =>
    simp only [Bool.false_eq_true, ite_false, ite_true] at run
    obtain ⟨⟨r, z⟩, retire, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨ps, sprayer, rfl, kept, view, keeps⟩ := SwitchArrive.retired_paths inv retire
    obtain rfl : fresh = none := by
      cases f : fresh with
      | none => rfl
      | some f' => cases sent f' f
    obtain rfl : { w with packets := ps, spray := sprayer } = y := congrArg Prod.snd (same run)
    exact ⟨⟨ps, sprayer, .refl _⟩, by rw [ite_eq_right (by simp)]; exact .silent rfl, kept, by
        simp only [Settles, Bool.false_eq_true, ite_false]
        refine ⟨keeps, fun off => ?_⟩
        subst off
        obtain ⟨⟨_, eq⟩, _⟩ := retired inv retire
        exact congrArg (·.spray) eq, _,
      by simp only [Token, Bool.false_eq_true, ite_false, ite_true]; exact view, rfl⟩

/-- **What a queue pair's pacing timer does after `pair_tick`**, for every transport, with and
    without spraying. The packet that the tick sends becomes resident with this instant as
    its source time, and gets its path. -/
theorem pair_stored {PAIR : U8} {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {packet : image.PacketDescriptor} {before out : alloc.vec.Vec event.Event}
    (run : scalar.host.pair.TransitionState.host_pair_timer PAIR HPCC SPRAY x node parent packet before =
      ok (.Ok (), y, out)) :
    ∃ w rows sent,
      scalar.host.pair.TransitionState.pair_tick PAIR HPCC x node parent packet
        { controller := none, sender := none } before = ok (.Ok sent, w, rows, out) ∧
      (Inv w.packets →
        (∃ ps sprayer, Recorded { w with packets := ps, spray := sprayer } y) ∧
        Wrote (sent.toList.map .sourced) w y ∧ Inv y.packets ∧
        match sent with
        | none => y.spray = w.spray ∧ entries y = entries w
        | some d => Draws SPRAY w y d ∧ entries w d.id.val = none ∧
          entries y = (entries w).put d.id.val ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩) := by
  unfold scalar.host.pair.TransitionState.host_pair_timer at run
  obtain ⟨⟨r, w, rows, mid⟩, tick, run⟩ := bound run
  cases r with
  | Err e =>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sent =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨v, _, run⟩ := bound run
  cases sent with
  | none =>
    cases same run
    exact ⟨w, rows, none, tick, fun inv => ⟨⟨w.packets, w.spray, _, _, _, _, rfl⟩, .silent rfl, inv, rfl, rfl⟩⟩
  | some d =>
    dsimp only at run
    obtain ⟨⟨r1, z⟩, enter, run⟩ := bound run
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨z', inject, log, rfl⟩ : ∃ z', Arrival.Injection SPRAY z z' d parent.key.time_ns ∧
        scalar.record.sourced scalar.TransitionState.Insts.Days_executorScalarRecordSink z' node.id d = ok (.Ok (), y) ∧ mid = out := by
      cases SPRAY with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨⟨r2, u'⟩, log, run⟩ := bound run
        cases same run
        exact ⟨_, rfl, log, rfl⟩
      | true =>
        simp only [ite_true] at run
        obtain ⟨⟨r0, v'⟩, inject, run⟩ := bound run
        cases r0 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok u =>
        simp only [uncurry, bind_ok] at run
        obtain ⟨⟨r2, u'⟩, log, run⟩ := bound run
        cases same run
        exact ⟨v', inject, log, rfl⟩
    refine ⟨w, rows, some d, tick, fun inv => ?_⟩
    obtain ⟨absent, ⟨ps, rfl⟩, kept, view⟩ :=
      entered (x := { w with mechanism_transitions := v }) inv enter
    obtain ⟨sprayer, rfl, draws⟩ := inject.draws
    have noted := recorded log
    have store := noted.packets
    refine ⟨⟨ps, sprayer, .trans ⟨_, _, _, _, rfl⟩ noted⟩, (sourced_wrote log).frame rfl rfl, by rw [store]; exact kept, ?_, absent, ?_⟩
    · exact draws (by obtain ⟨_, _, _, _, rfl⟩ := noted; rfl) rfl rfl (by obtain ⟨_, _, _, _, rfl⟩ := noted; rfl)
    · simp only [entries, store]
      exact view

end DispatchProof.SourceTick
