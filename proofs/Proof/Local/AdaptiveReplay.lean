import Proof.Local.AdaptiveCompare

/-! # A successful adaptive choice on the state of a worker

Inspect the successful serial step. The worker sees the same arriving
packet and the same memory row, so it draws the same two samples. The
only reads that can differ between the engines are the three queue
loads, compared at their physical links. -/

namespace LocalProof.Adaptive

open Aeneas Aeneas.Std Result RustTime DispatchProof AdaptiveProof
open DispatchProof.Completion
open DispatchProof.SwitchArm (packets)
open DispatchProof.AdaptiveArm (Point Inspection)
open scalar.adaptive.TransitionState

variable {n : Node} {g l w v : State} {id : event.PayloadId} {plan : spray.SprayImage}

private theorem memory {rt : scalar.SprayRuntime} {st : adaptive.AdaptiveState} (P : Part n g l)
    (kind : n.kind = .Switch) (has : g.spray = some rt)
    (atRow : rt.switches.val[n.state_slot.val]? = some st) :
    ∃ row, l.spray = some row ∧ row.switches.val[0]? = some st ∧
      adaptive_state l 0#usize n.id = ok (.Ok st) := by
  have eq := P.sprays.memory
  unfold OwnMemory home memoryAt at eq
  rw [ite_eq_left kind, has, Option.bind_some, SprayProof.u32_to_usize_val, atRow] at eq
  cases got : l.spray with
  | none => rw [got] at eq; cases eq
  | some row =>
    rw [got, Option.bind_some] at eq
    refine ⟨row, rfl, eq, ?_⟩
    have inside : 0#usize < alloc.vec.Vec.len row.switches := (List.getElem?_eq_some_iff.mp eq).1
    simp only [adaptive_state, got, inside, ↓reduceIte, readVec (i := 0#usize) eq, bind_ok]

set_option maxHeartbeats 1600000 in
theorem replay (P : Part n g l) (W : Service g l) (point : Point g.image plan n)
    (joined : Joined g.image plan.fabric) (choosing : Choosing g) (on : g.spray.isSome = g.image.spray.isSome)
    (fresh : ∀ y, packets l id.val = some y → y.resident.transmitters = 0) (plain : Plain g l id)
    (run : adaptive_choice g n id = ok (.Ok (), w)) (local' : adaptive_choice l n id = ok (.Ok (), v)) :
    Before n id g l w v := by
  have checked := point.checked
  obtain ⟨e, found, key, inspected⟩ := AdaptiveArm.inspect_stored checked (fun _ _ _ => point.state)
    rfl P.whole choosing on P.store run
  subst id
  have T := P.twin (arrival e.descriptor.id) (fun _ h => h ▸ fresh)
  have slot : l.local_state_slot n = ok (.Ok 0#usize) := by
    rw [scalar.TransitionState.local_state_slot, P.mine, local_slot_self]
  simp only [adaptive_choice, P.net, checked.present, spray.SprayImage.adaptive,
    checked.policy, bind_ok, ↓reduceIte, choose_uplink, slot,
    core.result.Result.Insts.CoreOpsTry.branch] at local'
  obtain ⟨packet, read, local'⟩ := bound local'
  cases packet with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at local'
  | Ok d =>
  obtain ⟨y, stored, rfl⟩ := HostArm.packet_read P.lstore read
  obtain ⟨x, here, copy⟩ := (P.held _).copy y stored
  cases Option.some.inj (found.symm.trans here)
  have named := (copy.exact (fresh _ stored)).1
  rcases inspected with ⟨frame, rfl⟩ | ⟨routed, f, rt, st, leaf, flow, last, has, row, step⟩
  · simp only [← named, frame, bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq, true_and] at local'
    subst v
    exact ⟨T, rfl, rfl, plain⟩
  obtain ⟨lr, lrHas, localRow, readRow⟩ := memory P point.switch has row
  let a := AdaptiveArm.arrival g n plan rt st e.descriptor f leaf
  have seat := readVec (i := UScalar.cast .Usize e.descriptor.flow) flow
  simp only [← named, routed, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, seat, HostArm.travels_forward, slots_for, uncurry_apply_pair,
    readVec last, readRow] at local'
  rcases step with ⟨rfl, direct⟩ | ⟨i, j, port, next, r, rank, write⟩
  · rcases direct with ⟨_, probe⟩ | ⟨_, probe⟩
    all_goals
      simp only [Arrival.probe, AdaptiveArm.arrival, AdaptiveArm.pair] at probe
      simp only [probe, bind_ok, ok.injEq, Prod.mk.injEq, true_and] at local'
      subst v
      exact ⟨T, rfl, rfl, plain⟩
  have probe := write.probe
  simp only [Arrival.probe, AdaptiveArm.arrival, AdaptiveArm.pair] at probe
  simp only [probe, bind_ok] at local'
  have mode := Routing.adaptive_iff.mpr ⟨plan, checked.present, checked.policy⟩
  have readSame := fun {m b b'} => sample (a := a) (rt := lr) (m := m) (b := b) (b' := b') P W rfl
    write.toPoll joined point.shape
  obtain ⟨x, y, z, one, two, prior, pick⟩ := write.reads
  obtain ⟨left, first, local'⟩ := bound local'
  cases left with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at local'
  | Ok left =>
  cases readSame (.inl rfl) one first
  simp only [bind_ok] at local'
  obtain ⟨right, second, local'⟩ := bound local'
  cases right with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at local'
  | Ok right =>
  cases readSame (.inr (.inl rfl)) two second
  simp only [bind_ok] at local'
  have finish := compared (a := a) (v := v) T mode point.switch rfl (Option.ne_none_iff_exists'.mpr ⟨_, stored⟩) plain lrHas localRow write pick run
  rcases prior with ⟨empty, rfl⟩ | ⟨m, saved, third⟩
  · change st.memory = none at empty
    rw [empty] at local'
    exact finish local'
  · change st.memory = some m at saved
    rw [saved] at local'
    obtain ⟨last, remembered, local'⟩ := bound local'
    cases last with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at local'
    | Ok last =>
      cases readSame (.inr (.inr saved)) third remembered
      simp only [bind_ok] at local'
      exact finish local'

end LocalProof.Adaptive
