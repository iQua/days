import Proof.Dispatch.OnSpec.DepthEntry
import Proof.Dispatch.OnSpec.PortArrival

/-! # Installing an admission preserves the counters of the whole switch -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly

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
    change i ≤ (waitingAt ps j p st.privateState.waiting).length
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
