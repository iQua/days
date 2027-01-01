import Proof.Dispatch.OnSpec.DepthPfc
import Proof.Dispatch.OnSpec.PortControl
import Proof.Dispatch.OnSpec.DepthEntry
import Proof.Dispatch.OnSpec.PortArrival

/-! # Installing an admission preserves the counters of the whole switch -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly SwitchReady SwitchArrive

variable {H M A Y : Type} {r : Setting H M A Y} {a : Raw} {mark : Bool}
  {st : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {ps : List PortRow} {j : Nat} {k : Kept} {b : Landing Kept} {line : List Seen}

private theorem install_totals (prior : Totals (k.focus j) line)
    (next : Totals b.rest (b.waiting line)) (id : Nat) (record : SideRecords) :
    Totals ((k.install j (b.bring id record).rest).focus j) (b.waiting line) := by
  obtain ⟨q, qs, _, _, m, stored, _⟩ := prior
  obtain ⟨after, one, fit, top, n, wrote, low⟩ := next
  have inside : j < k.queues.length := by
    by_contra outside
    simp [Kept.focus, List.getElem?_eq_none (Nat.le_of_not_lt outside)] at qs
  have fields : (b.bring id record).rest.queues = [after] ∧ (b.bring id record).rest.bytes = b.rest.bytes := by
    cases e : b.place <;> simp [Landing.bring, e, one]
  refine ⟨after, ?_, fit, top, n, ?_, low⟩
  · simp only [Kept.install, Kept.focus, fields.1, List.getElem?_set_self inside, Option.toList_some]
  · change (Kept.byteAt _ j).bind _ = _ at stored ⊢
    rw [byte_read] at stored ⊢
    obtain ⟨v, read, here⟩ := Option.bind_eq_some_iff.mp stored
    simp [Kept.install, fields.2, Kept.writeByte, wrote, read,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]

theorem metered_totals {qs : List image.SwitchQueueState} {via : HostArm.Paths}
    {wake idle : Bool} {c : Option Content} {seq : U64} {q : image.SwitchQueueState}
    (counts : Totals k line) (one : k.queues = [q]) (mix : Compatible q.pfc)
    (run : meteredArrivalAt j qs via k wake idle line c a seq = some b)
    (within : ∀ i, b.place = some i → i ≤ line.length) :
    Totals b.rest (b.waiting line) := by
  unfold meteredArrivalAt at run
  rw [one] at run
  split at run
  rotate_left
  · cases run
  rename_i q0 v time packet eq bytes
  obtain rfl := List.singleton_inj.mp eq
  split at run
  rotate_left
  · cases run
  rename_i p held arrived f which first count known
  split at run
  · cases run
  split at run
  · cases run
  rename_i choice signals p' gauged
  split at run
  · dsimp only at run
    split at run
    rotate_left
    · cases run
    rename_i place after charged next joins charge _
    obtain rfl := Option.some.inj run
    have bound := within place rfl
    have empty := high_pause mix which
    obtain ⟨m, read, size⟩ := counts.low one empty
    rw [bytes, Option.bind_some, first] at read
    cases Option.some.inj read
    refine counts.updated one which empty (after := after) (p' := p') rfl charged ?_ ?_
    · simp [alloc.vec.Vec.set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp first).1]
    · rw [sum_of charge, size]
      simp only [Landing.waiting, insert_volume bound]
      rfl
  · obtain ⟨lost, _, rfl⟩ := Option.map_eq_some_iff.mp run
    exact counts.control one which (after := q) (p' := p') rfl rfl

theorem AtGate.totals {p : PortRow} (entry : AtGate r a mark st res ps j p b)
    (counts : Totals (st.privateState.rest.focus j) (waitingAt ps j p st.privateState.waiting))
    (within : ∀ i, b.place = some i → i ≤ (waitingAt ps j p st.privateState.waiting).length) :
    Totals b.rest (b.waiting (waitingAt ps j p st.privateState.waiting)) := by
  obtain ⟨seq, step, _⟩ := entry.step
  simp only [gateAt] at step
  split at step
  · obtain ⟨_, _, q, _, ctl, _, sets, _, one, _, which, _, _, rfl⟩ := pause_effect step
    exact counts.control one which (after := q) (p' := {ctl with paused_by_controller := sets}) rfl rfl
  · rename_i no
    unfold queueingAt at step
    split at step
    · obtain ⟨q, one⟩ := entry.port.single
      exact metered_totals counts one (entry.port.lined.controls _ one) step within
    · rename_i off
      exact (entry.plain no (Bool.eq_false_iff.mpr off)).totals counts within

theorem BalancedPorts.received (before : BalancedPorts st) (input : PortPairs st) (output : PortPairs res.nextState)
    (layout : st.privateState.layout = some ps) (beside : Neighbours st res.nextState ps j)
    (join : PortReceives r a mark st res ps j) : BalancedPorts res.nextState := by
  apply before.update input output layout beside
  intro qs write w lookup
  obtain ⟨p, b, found, entry, place, done, rest, waiting, _⟩ := join
  have here := before ps layout j p found
  have length := input.line layout found
  have total := entry.totals here (by
    intro i at'
    rw [length]
    exact place i at')
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have update := Option.some.inj (write.symm.trans done)
  rw [update, List.getElem?_set_self inside] at lookup
  cases Option.some.inj lookup
  rw [update, rest, waiting]
  have ok := install_totals (b := b) here total a.payload.val (r.values.carried a.payload.val a.target.val)
  cases pos : b.place with
  | none =>
    rw [same_interval (w := b.enqueue a p) found (by simp [Landing.enqueue, Landing.queue, pos])]
    simpa only [Landing.waiting, pos] using ok
  | some i =>
    have bound := place i pos
    have size : (b.enqueue a p).queue.length = p.queue.length + 1 := by
      simp only [Landing.enqueue, Landing.queue, pos, List.length_insertIdx_of_le_length bound]
    rw [interval_insert found (input.bound layout j) length size bound]
    simpa only [Landing.waiting, pos] using ok

end DispatchProof.OnSpec
