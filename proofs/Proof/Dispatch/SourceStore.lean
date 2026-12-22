import Proof.Dispatch.SourceTick

/-! # The store part of a source's pacing tick, on the shipped code

`TransitionState::store_tick` (`executor/src/scalar/host.rs`) follows the host
part of a rate or DCQCN tick. The packet that left gets its source time and is
recorded. A token with no further tick is released. The next tick's fresh
token becomes resident. This file covers runs without spraying. -/

namespace DispatchProof.SourceTick

open Aeneas Aeneas.Std Result RustTime
open Completion

abbrev Inv := StoreProof.StoreInv StoreProof.payloadOf
abbrev entries (x : Rust) := StoreProof.specOf StoreProof.storeView x.packets

/-- `y` is `x` with another packet store. -/
def Restored (x y : Rust) : Prop := ∃ ps, y = { x with packets := ps }

/-- Recording leaves the packet store alone. -/
theorem _root_.DispatchProof.Completion.Recorded.packets {x y : Rust} (h : Recorded x y) :
    y.packets = x.packets := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl

/-- The packet that leaves takes its source time. -/
theorem dated {x y : Rust} {payload : event.PayloadId} {time : U64} (inv : Inv x.packets)
    (run : scalar.TransitionState.set_source_time x payload time = ok (.Ok (), y)) :
    ∃ e, entries x payload.val = some e ∧ Restored x y ∧ Inv y.packets ∧
      entries y = (entries x).put payload.val { e with sourceTime := some time.val } := by
  unfold scalar.TransitionState.set_source_time at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  obtain ⟨back', read', _, write⟩ := StoreProof.packet_store_ops.get_mut x.packets payload inv
  change packet_store.PacketStore.get_mut _ _ x.packets payload = _ at read'
  rw [read] at read'
  obtain ⟨found, rfl⟩ := Prod.mk.inj (same read')
  cases o with
  | none => cases same run
  | some r =>
    cases same run
    have here : StoreProof.storeView x.packets payload.val = some r := found.symm
    have key := StoreProof.packet_store_ops.keys _ inv _ _ here
    obtain ⟨kept, view⟩ := write { r with source_time_ns := some time }
      (UScalar.eq_of_val_eq key) (by rw [here]; simp)
    refine ⟨StoreProof.entryOf r, by simp [entries, StoreProof.specOf, here], ⟨_, rfl⟩, kept, ?_⟩
    funext k
    simp only [entries, StoreProof.specOf, view, StoreSpec.Map.put]
    split <;> simp [StoreProof.entryOf]

/-- Recording a sourced packet changes only the observation fields. -/
theorem recorded {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.sourced sink x node packet = ok (status, y)) : Recorded x y := by
  unfold scalar.record.sourced at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨z, first, run⟩ := bound run
  have head : Recorded x z := by
    split at first
    · exact observed first
    · cases same first; exact .refl x
  obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
  obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
  cases same run
  refine head.trans ?_
  cases same read
  exact ⟨_, _, _, _, rfl⟩

/-- A new packet becomes resident with the given source time. -/
theorem entered {x y : Rust} {packet : image.PacketDescriptor} {time : Option U64} (inv : Inv x.packets)
    (room : StoreProof.storeView x.packets packet.id.val = none → StoreProof.storeRoom x.packets)
    (run : scalar.TransitionState.insert_packet x packet time = ok (.Ok (), y)) :
    entries x packet.id.val = none ∧ Restored x y ∧ Inv y.packets ∧
      entries y = (entries x).put packet.id.val ⟨packet, time.map (·.val), ⟨0, false⟩⟩ := by
  unfold scalar.TransitionState.insert_packet at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  have spec := StoreProof.shipped_enter x.packets inv packet time packet.flow room
  unfold StoreSpec.enter at spec
  cases at' : entries x packet.id.val with
  | some e =>
    simp only [entries] at at'
    rw [at'] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (step.symm.trans ran)
  | none =>
    simp only [entries] at at'
    rw [at'] at spec
    obtain ⟨t, ran, kept, view⟩ := spec
    cases same (step.symm.trans ran)
    exact ⟨rfl, ⟨_, rfl⟩, kept, view⟩

/-- A token with no further tick is terminal, and released unless it is still on the wire. -/
theorem retired {x y : Rust} {payload : event.PayloadId} (inv : Inv x.packets)
    (run : scalar.TransitionState.mark_terminal_mode false x payload = ok (.Ok (), y)) :
    Restored x y ∧ Inv y.packets ∧
      StoreSpec.drop (entries x) payload.val false = .ok (entries y) := by
  unfold scalar.TransitionState.mark_terminal_mode at run
  obtain ⟨⟨r, z⟩, mark, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
    ite_false] at run
  cases same run
  unfold scalar.TransitionState.mark_terminal at mark
  obtain ⟨⟨r, ps⟩, step, mark⟩ := bound mark
  cases same mark
  have spec := StoreProof.shipped_terminal x.packets inv payload payload false
  cases dropped : StoreSpec.drop (entries x) payload.val false with
  | error e =>
    simp only [entries] at dropped
    rw [dropped] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (step.symm.trans ran)
  | ok m =>
    simp only [entries] at dropped
    rw [dropped] at spec
    obtain ⟨t, ran, kept, view⟩ := spec
    cases same (step.symm.trans ran)
    exact ⟨⟨_, rfl⟩, kept, congrArg Except.ok view.symm⟩

/-- The packet table after the token itself is settled: it left, it retired, or it
    carries the next tick. -/
def Token (before after : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (token : Nat)
    (time : U64) (emitted terminal : Bool) : Prop :=
  if emitted then ∃ e, before token = some e ∧
    after = before.put token { e with sourceTime := some time.val }
  else if terminal then StoreSpec.drop before token false = .ok after
  else after = before

/-- The packet table after the next tick's fresh token enters. -/
def Enters (before after : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) :
    Option image.PacketDescriptor → Prop
  | none => after = before
  | some f => before f.id.val = none ∧ after = before.put f.id.val ⟨f, none, ⟨0, false⟩⟩

/-- **What `store_tick` does, on a run without spraying.** Only the packet
    store and the observation fields change. The token is settled first, then
    the fresh token enters. `room` is the store's capacity: a store that holds
    no payload `w` lacks has room for one more. -/
theorem stored_tick {w y : Rust} {node : event.NodeId} {parent : event.Event}
    {packet : image.PacketDescriptor} {emitted terminal : Bool}
    {fresh : Option image.PacketDescriptor} (inv : Inv w.packets)
    (room : ∀ z : Rust, Inv z.packets → (∀ k, entries w k = none → entries z k = none) →
      StoreProof.storeRoom z.packets)
    (run : scalar.host.TransitionState.store_tick false w node parent packet emitted terminal
      fresh = ok (.Ok (), y)) :
    (∃ ps, Recorded { w with packets := ps } y) ∧ Inv y.packets ∧
      ∃ mid, Token (entries w) mid packet.id.val parent.key.time_ns emitted terminal ∧
        Enters mid (entries y) fresh := by
  -- The last step, from any state that holds no new payload.
  have last : ∀ {z : Rust}, (∃ ps, Recorded { w with packets := ps } z) → Inv z.packets →
      (∀ k, entries w k = none → entries z k = none) →
      (match fresh with
        | none => ok (.Ok (), z)
        | some f => scalar.TransitionState.insert_packet z f none) = ok (.Ok (), y) →
      (∃ ps, Recorded { w with packets := ps } y) ∧ Inv y.packets ∧
        Enters (entries z) (entries y) fresh := by
    intro z rest kept fewer run
    cases fresh with
    | none => cases same run; exact ⟨rest, kept, rfl⟩
    | some f =>
      obtain ⟨absent, ⟨ps, rfl⟩, kept', view⟩ := entered kept (fun _ => room z kept fewer) run
      obtain ⟨_, a, b, c, d, rfl⟩ := rest
      exact ⟨⟨ps, a, b, c, d, rfl⟩, kept', absent, view⟩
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
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
      ite_false] at run
    obtain ⟨⟨r, v⟩, log, rest⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    | Ok u =>
    replace run : (match fresh with
        | none => ok (.Ok (), v)
        | some f => scalar.TransitionState.insert_packet v f none) = ok (.Ok (), y) := by
      simp only [uncurry, bind_ok] at rest
      cases fresh <;> exact rest
    obtain ⟨e, found, ⟨ps, rfl⟩, kept, view⟩ := dated inv date
    have rows := recorded log
    have store := rows.packets
    have table : entries v = (entries w).put packet.id.val
        { e with sourceTime := some parent.key.time_ns.val } := by
      rw [← view]; simp only [entries, store]
    obtain ⟨rest, kept', enters⟩ := last (z := v) ⟨ps, rows⟩ (by rw [store]; exact kept) (by
      intro k none'
      rw [table]
      by_cases here : k = packet.id.val
      · subst here; rw [found] at none'; cases none'
      · simp [StoreSpec.Map.put, here, none']) run
    exact ⟨rest, kept', entries v, by simp only [Token, ite_true]; exact ⟨e, found, table⟩, enters⟩
  | false =>
  cases terminal with
  | false =>
    obtain ⟨rest, kept, enters⟩ := last (z := w) ⟨w.packets, .refl w⟩ inv (fun _ h => h) run
    exact ⟨rest, kept, entries w, by simp [Token], enters⟩
  | true =>
    simp only [Bool.false_eq_true, ite_false, ite_true] at run
    obtain ⟨⟨r, z⟩, retire, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨ps, rfl⟩, kept, view⟩ := retired inv retire
    obtain ⟨rest, kept', enters⟩ := last (z := { w with packets := ps }) ⟨ps, .refl _⟩ kept (by
      intro k none'
      unfold StoreSpec.drop at view
      split at view
      · cases view
      · rename_i e found
        have eq := Except.ok.inj view
        rw [← eq]
        have other : k ≠ packet.id.val := by
          intro here; subst here; rw [found] at none'; cases none'
        unfold StoreSpec.settle
        split <;> simp [StoreSpec.Map.erase, StoreSpec.Map.put, other, none']) run
    exact ⟨rest, kept', _, by simp only [Token, Bool.false_eq_true, ite_false, ite_true]; exact view,
      enters⟩

/-- **What a Go-back-N pacing timer does after `roce_tick`.** The tick's trace
    rows are recorded, and the packet it sends becomes resident with this
    instant as its source time. Nothing else changes. -/
theorem roce_stored {HPCC : Bool} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {packet : image.PacketDescriptor}
    {before out : alloc.vec.Vec event.Event}
    (run : scalar.host.TransitionState.host_roce_pacing_timer HPCC x node parent packet before =
      ok (.Ok (), y, out)) :
    ∃ w rows sent,
      scalar.host.TransitionState.roce_tick HPCC x node parent packet
        { controller := none, sender := none } before = ok (.Ok sent, w, rows, out) ∧
      (Inv w.packets →
        (∀ d, sent = some d → StoreProof.storeView w.packets d.id.val = none →
          StoreProof.storeRoom w.packets) →
        (∃ ps, Recorded { w with packets := ps } y) ∧ Inv y.packets ∧
        match sent with
        | none => entries y = entries w
        | some d => entries w d.id.val = none ∧
          entries y = (entries w).put d.id.val ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩) := by
  unfold scalar.host.TransitionState.host_roce_pacing_timer at run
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
    exact ⟨w, rows, none, tick, fun inv _ => ⟨⟨w.packets, _, _, _, _, rfl⟩, inv, rfl⟩⟩
  | some d =>
    dsimp only at run
    obtain ⟨⟨r1, z⟩, enter, run⟩ := bound run
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r2, u'⟩, log, run⟩ := bound run
    cases r2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    refine ⟨w, rows, some d, tick, fun inv room => ?_⟩
    obtain ⟨absent, ⟨ps, rfl⟩, kept, view⟩ :=
      entered (x := { w with mechanism_transitions := v }) inv (room d rfl) enter
    have noted := recorded log
    have store := noted.packets
    refine ⟨⟨ps, .trans ⟨_, _, _, _, rfl⟩ noted⟩, by rw [store]; exact kept, absent, ?_⟩
    simp only [entries, store]
    exact view

end DispatchProof.SourceTick
