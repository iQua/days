import Proof.Local.SwitchClose

/-! # The start of a transmission at a switch, in both engines

The serial engine hands the SACK blocks of a packet to the next LP in the call that starts its transmission. So its state after the call is a
state `z` that belongs to the worker's state, after a handover. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets saved)

variable {n m : Node} {A : Owned} {o : State × State} {g g' l l' k k' x y z : State} {parent : event.Event} {H S C : Bool} {q : Usize} {e : event.LinkId} {children c c' : alloc.vec.Vec event.Event} {out out' : Option Outgoing}

/-! ## The handover comes last -/

/-- A port of switch `n` works with credits. The code admits no SACK in a run with such a port. -/
def Credited (H : Bool) (n : Node) (x : State) : Prop := ∃ i s u c, scalar.TransitionState.local_state_slot x n = ok (.Ok i) ∧ x.switch_states.val[i.val]? = some s ∧
  u ∈ s.queues.val ∧ image.SwitchLinkControl.credit_in H u.pfc = ok (some c)

/-- The port of a call is one of its node. -/
theorem port_slot {p : event.PayloadId} {i j : Usize} (find : scalar.TransitionState.switch_port x n p = ok (.Ok (i, j))) : scalar.TransitionState.local_state_slot x n = ok (.Ok i) := by
  unfold scalar.TransitionState.switch_port at find
  obtain ⟨r, slot, find⟩ := bound find
  cases r with
  | Err => stopped find
  | Ok v =>
  obtain ⟨k, s⟩ := v
  have is : k = i := by
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at find
    dsimp only [uncurry] at find
    split at find
    · cases same find; rfl
    · unfold scalar.TransitionState.routed_port at find
      obtain ⟨r, _, find⟩ := bound find
      cases r <;> [skip; stopped find]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at find
      obtain ⟨r, _, find⟩ := bound find
      cases r <;> [skip; stopped find]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at find
      obtain ⟨_, _, find⟩ := bound find
      obtain ⟨_, _, find⟩ := bound find
      split at find <;> cases same find; rfl
  subst is
  unfold scalar.TransitionState.switch_slot_and_state at slot
  obtain ⟨r, look, slot⟩ := bound slot
  cases r with
  | Err => stopped slot
  | Ok m =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at slot
  split at slot
  · obtain ⟨_, _, slot⟩ := bound slot
    cases same slot; exact look
  · cases same slot

/-- **What a start at switch `n` did with SACK blocks.** Either it moved the blocks of the packet that it sent, if this packet has any. Or it moved nothing,
    and this is a start of a run without SACK: the engine runs without the flag for it, or the switch has a port with credits. -/
def Switched (H C : Bool) (n : Node) (parent : event.Event) (g : State) (before c : alloc.vec.Vec event.Event) (z y : State) : Prop :=
  Handing n parent before c z y ∨ y = z ∧ (C = false ∨ Credited H n g)

theorem Switched.handed (whole : z.local_node = none) (W : Switched H C n parent g children c z y) : HandedOver n z y :=
  W.elim (·.handed whole) fun ⟨eq, _⟩ => eq ▸ .none n z

/-- **The same in the form of Round**, as `Handing.passed`. A run without the flag for SACK, or a port with credits, moves no blocks: Round shows that such a
    switch has no table for them. -/
theorem Switched.passed (W : Switched H C n parent g children c z y) (none : children.val = []) (whole : z.local_node = .none) (home : parent.target = n.id)
    (away : ∀ e ∈ c.val, e.kind = .RemoteArrival → Bears z e.payload → e.target ≠ n.id) :
    (y = z ∧ ((∀ e ∈ c.val, e.target ≠ n.id → ∀ x, packets z e.payload.val = some x → HostArm.SackTable.carries x.descriptor.kind = false) ∨ C = false ∨ Credited H n g)) ∨
    ∃ e ∈ c.val, ∃ t ∈ z.image.nodes.val, ∃ row z₁ x, e.target ≠ n.id ∧ t.id = e.target ∧ packets z e.payload.val = some x ∧ HostArm.SackTable.carries x.descriptor.kind = true ∧
      scalar.sack.TransitionState.take_sack z n e.payload (HostArm.SackTable.bitmap x.descriptor.kind) = ok (.Ok row, z₁) ∧ scalar.sack.TransitionState.put_sack z₁ t e.payload row = ok (.Ok (), y) ∧
      ∀ e' ∈ c.val, e'.target ≠ n.id → e' ≠ e → ∀ x, packets z e'.payload.val = some x → HostArm.SackTable.carries x.descriptor.kind = false :=
  W.elim (fun W => (W.passed none whole home away).imp_left fun ⟨eq, plain⟩ => ⟨eq, .inl plain⟩) fun ⟨eq, off⟩ => .inl ⟨eq, .inr off⟩

/-- **A start of the serial engine is a start that keeps the blocks, and then a handover.** -/
theorem switch_over {r} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.switch.TransitionState.switch_tx_ready_with H S C x n parent children out = ok (.Ok r, y, c, out')) :
    ∃ z, switchOf (closing H) H S C x n parent children out = ok (.Ok r, z, c, out') ∧ HandedOver n z y ∧ (z.local_node = none → Switched H C n parent x children c z y) := by
  have close : ∀ {w : State} {packet target plan transition row bit port}, Stored w.packets packet → closes H C w n parent port packet target plan transition row children out bit = ok (.Ok r, y, c, out') →
      ∃ z, closing H w n parent port packet target plan transition row children out bit = ok (.Ok r, z, c, out') ∧ HandedOver n z y ∧ (z.local_node = none → Switched H C n parent x children c z y) := fun there run => by
    obtain ⟨z, run, over, all⟩ := closes_over there run
    exact ⟨z, run, over, fun whole => (all whole).imp_right fun ⟨a, b⟩ => ⟨a, .inl b⟩⟩
  rw [switches_as] at run
  unfold switchOf at run ⊢
  obtain ⟨r₀, find, run⟩ := bound run
  rw [find, bind_ok]
  cases r₀ with
  | Err => stopped run
  | Ok v =>
  obtain ⟨i, j⟩ := v
  kept run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  dsimp only [uncurry]
  obtain ⟨s, here, run⟩ := bound run
  obtain ⟨u, at', run⟩ := bound run
  rw [here, bind_ok, at', bind_ok]
  cases egress : u.egress_link with
  | none => rw [egress] at run; cases same run
  | some link =>
  rw [egress] at run
  dsimp only at run ⊢
  obtain ⟨credit, asks, run⟩ := bound run
  rw [asks, bind_ok]
  cases credit with
  | some credit =>
    refine ⟨y, run, .none .., fun _ => .inr ⟨rfl, .inr ⟨i, s, u, credit, port_slot find, index_get here, List.mem_of_getElem? (index_get at'), asks⟩⟩⟩
  | none =>
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false] at run ⊢
  obtain ⟨⟨r₁, x₁⟩, serve, run⟩ := bound run
  rw [serve, bind_ok]
  dsimp only [uncurry] at run ⊢
  cases r₁ with
  | Err => stopped run
  | Ok served =>
  simp only [bind_ok] at run ⊢
  cases served with
  | none => exact ⟨y, run, .none .., fun _ => by cases same run; exact .inl (.nothing .refl)⟩
  | some sp =>
  have there := serve_held store serve
  dsimp only at run ⊢
  obtain ⟨_, checked, run⟩ := bound run
  rw [checked, bind_ok]
  split at run
  swap
  · rw [if_neg ‹_›]; exact close there run
  rw [if_pos ‹_›]
  obtain ⟨s₁, here₁, run⟩ := bound run
  obtain ⟨u₁, at₁, run⟩ := bound run
  rw [here₁, bind_ok, at₁, bind_ok]
  cases mark : u₁.drop_mark with
  | TailDrop => rw [mark] at run; exact close there run
  | EcnRamp => rw [mark] at run; exact close there run
  | EcnRampAtDeparture policy =>
  rw [mark] at run
  dsimp only at run ⊢
  obtain ⟨state, trims, run⟩ := bound run
  rw [trims, bind_ok]
  have marked : ∀ {port : scalar.switch.SwitchPort}, (do
      let (r2, self2, packet) ← scalar.switch.TransitionState.mark_leaving x₁ parent port sp.packet policy
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        closes H C self2 n parent port packet sp.target sp.update.1 sp.update.2 sp.row children out val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool (core.convert.FromSame scalar.ExecutionError) residual
        ok (r3, self2, children, out)) = ok (.Ok r, y, c, out') → ∃ z, (do
      let (r2, self2, packet) ← scalar.switch.TransitionState.mark_leaving x₁ parent port sp.packet policy
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        closing H self2 n parent port packet sp.target sp.update.1 sp.update.2 sp.row children out val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool (core.convert.FromSame scalar.ExecutionError) residual
        ok (r3, self2, children, out)) = ok (.Ok r, z, c, out') ∧ HandedOver n z y ∧ (z.local_node = none → Switched H C n parent x children c z y) := fun run => by
    obtain ⟨⟨r₂, x₂, p⟩, leave, run⟩ := bound run
    rw [leave, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases r₂ with
    | Err => stopped run
    | Ok bit =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    exact close (mark_held there leave) run
  split at run
  · rw [if_pos ‹_›]; exact marked run
  rw [if_neg ‹_›]
  obtain ⟨data, asks', run⟩ := bound run
  rw [asks', bind_ok]
  split at run
  · rw [if_pos ‹_›]; exact marked run
  · rw [if_neg ‹_›]; exact close there run

/-! ## The start without the handover -/

@[agree] theorem closing_agree {p p' : Packet} {target plan transition row row' bit bit'} (T : Twin n A o g l) (near : Near p p') (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2)
      (closing H g n parent ⟨home n, q, e⟩ p target plan transition row children out bit) (closing H l n parent ⟨0#usize, q, e⟩ p' target plan transition row' children out' bit') := by
  unfold closing
  walk

set_option maxHeartbeats 1600000 in
theorem switch_start_agree (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (dry : Dry o) (clear : CaughtUp o) (free : ∀ p, ¬A.busy p) (ready : Ready n A o) (once : (queued l).Nodup) (fits : Suits l (Departs A o)) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2)
      (switchOf (closing H) H S C g n parent children out) (switchOf (closing H) H S C l n parent children out') := by
  have due : Available A o parent.payload.val := .inr (clear _)
  unfold switchOf
  cases C <;> simp only [if_true, Bool.false_eq_true, if_false]
  · walk
  · walk

/-- A worker keeps the blocks, so its start is a start without the handover. -/
theorem switch_start_same {r r' w w'} (P : Part n g l) (kind : n.kind = .Switch) (ready : Ready n nothing (g, l)) (clear : CaughtUp (g, l)) (once : (queued l).Nodup) (dry : ∀ p, saved g.packets p = 0#u32) (boxes : Boxes H out out')
    (serial : scalar.switch.TransitionState.switch_tx_ready_with H S C g n parent children out = ok (.Ok r, g', c, w))
    (local' : scalar.switch.TransitionState.switch_tx_ready_with H S C l n parent children out' = ok (.Ok r', l', c', w')) :
    c = c' ∧ Boxed H out out' w w' ∧ ∃ z, Switched H C n parent g children c z g' ∧ Twin n (leaving l) (g, l) z l' := by
  have T := P.twin (leaving l) fun _ h => h.elim
  obtain ⟨z, serial, _, over⟩ := switch_over T.store serial
  obtain ⟨z', local', over', _⟩ := switch_over T.lstore local'
  have ⟨T', e, box⟩ := switch_start_agree T kind (fun _ => id) dry clear (fun _ => id) ready once
    (fun p mem d ⟨y, here, same⟩ => by
      cases same
      have ids : y.descriptor.id = p := UScalar.eq_of_val_eq ((P.twin nothing fun _ h => h.elim).asked here).1
      exact ⟨ids ▸ mem, by rw [ids, here]; exact nofun⟩) boxes _ _ serial local' _ _ rfl rfl
  cases over'.local T'.mine
  exact ⟨e, box, z, over T'.whole, T'⟩

/-- **The start of a transmission at switch `n` does the same on the state of its worker**: the same events and the same records. The worker's
    state is the part of the serial state before the handover of the SACK blocks (`z`), and `Switched` says which blocks the serial engine then
    handed over. `ready`: each packet of a sprayed flow at the switch has its path choice. `once`: no packet waits twice at the switch.
    `dry`: no packet has a saved length. `clear`: every simultaneous upstream completion has run. -/
theorem switch_tx_ready_same {r r'} (P : Part n g l) (kind : n.kind = .Switch) (ready : Ready n nothing (g, l)) (clear : CaughtUp (g, l)) (once : (queued l).Nodup)
    (dry : ∀ p, saved g.packets p = 0#u32)
    (serial : scalar.switch.TransitionState.switch_tx_ready_with false S C g n parent children none = ok (.Ok r, g', c, none))
    (local' : scalar.switch.TransitionState.switch_tx_ready_with false S C l n parent children none = ok (.Ok r', l', c', none)) :
    c = c' ∧ ∃ z, Switched false C n parent g children c z g' ∧ Twin n (leaving l) (g, l) z l' :=
  have ⟨e, _, over⟩ := switch_start_same P kind ready clear once dry .off serial local'
  ⟨e, over⟩

/-- **A start at another switch keeps the part of `n`**, until the handover of the SACK blocks. `alone`: `n` has a packet that waits at the other
    switch only while it transmits it. `bits`: the call changes no header of a packet of `n`, up to the congestion bit. -/
theorem switch_tx_ready_elsewhere {r r'} (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (kind : m.kind = .Switch) (ready : Ready m nothing (g, k)) (clear : CaughtUp (g, k)) (once : (queued k).Nodup)
    (dry : ∀ p, saved g.packets p = 0#u32)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (alone : ∀ p ∈ queued k, ∀ y, packets l p = some y → y.resident.transmitters ≠ 0)
    (bits : ∀ p ∈ queued k, packets l p ≠ none → ∀ x₀ x, packets g p = some x₀ → packets g' p = some x → Near x.descriptor x₀.descriptor)
    (serial : scalar.switch.TransitionState.switch_tx_ready_with false S C g m parent children none = ok (.Ok r, g', c, none))
    (local' : scalar.switch.TransitionState.switch_tx_ready_with false S C k m parent children none = ok (.Ok r', k', c', none)) :
    ∃ z, Switched false C m parent g children c z g' ∧ Part n z l := by
  obtain ⟨_, z, W, T⟩ := switch_tx_ready_same Q kind ready clear once dry serial local'
  have table : packets g' = packets z := by rw [(W.handed T.whole).rowed.rest]
  exact ⟨z, W, T.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim)
    (fun p cut => absurd (dry p) cut) fun p mem y here => ⟨alone p mem y here, table ▸ bits p mem (by rw [here]; nofun)⟩⟩

end LocalProof
