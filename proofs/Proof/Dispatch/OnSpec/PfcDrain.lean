import Proof.Dispatch.OnSpec.PfcWinner

/-! # The service debit and the resulting frame

The discipline and the threshold both use the descriptor at the
selected index. A port without a monitor may still be selected on
an adaptive switch whose other ports use PFC. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)

structure Drained (st : State) (site : Site) (n : Node) (via : HostArm.Paths)
    (v w : View) (a : Raw) (seq : U64) (b : Transmission) (q : image.SwitchQueueState)
    (u : Threshold.Update) : Prop where
  chose : ∃ after, OnSpec.Chosen q (unpaused v.privateState.rest) v.privateState.waiting
    b.service.payload.val after
  spec : let t := b.item via v q
    Threshold.drain (t.trigger (wire a false)) (t.incoming.bind fun l => st.monitor n l t.priority) = some u
  post : let t := b.item via v q
    ∃ z, w.privateState.rest.queues = [z] ∧ z.egress_link = q.egress_link ∧ held z = held q ∧
      ∀ l p, monitor z l p = if t.incoming = some l ∧ p = t.priority then u.state else monitor q l p
  net : w.privateState.rest.net = v.privateState.rest.net
  dropped : w.privateState.rest.dropped = v.privateState.rest.dropped
  send : ∃ plan, b.control = (frameOf v.privateState.rest.net plan a seq).map (·.1) ∧
    Option.Rel (MatchesDelivery a.key.time_ns.val seq.val) (frameOf v.privateState.rest.net plan a seq)
      (st.send site n a.key.time_ns.val u)

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}

theorem chosen_keeps {allow : image.PacketDescriptor → Bool} {line : List Seen}
    {id : Nat} {after : image.SwitchQueueState} (selected : OnSpec.Chosen q allow line id after) :
    after.egress_link = q.egress_link ∧ after.pfc = q.pfc := by
  unfold OnSpec.Chosen at selected
  split at selected <;> first
    | (rw [selected.2]; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, _, _, _, _, rfl⟩ := selected; exact ⟨rfl, rfl⟩)

theorem drained_plain (site : Site) (go : Launched r qs j v w a seq events b)
    (read : Reads st (HostArm.pathsOf r.values.chosen) n q v)
    (one : v.privateState.rest.queues = [q]) (credit : onCredit v.privateState.rest = false)
    (quiet : r.HPCC = false) (low : SwitchArm.headers v.privateState.rest = 0)
    (absent : pfcOf q.pfc = none) :
    Drained st site n (HostArm.pathsOf r.values.chosen) v w a seq b q ⟨none, none⟩ := by
  have pc : SwitchReady.paused v.privateState.rest = false := by
    simp only [SwitchReady.paused, one, absent]; rfl
  obtain ⟨after, picked, start⟩ := starts_chosen (r := r) one ⟨credit, pc, quiet⟩ go.pick go.atIndex go.packet a
  simp only [Picked, low, ite_true] at picked
  obtain ⟨same, keep⟩ := chosen_keeps picked
  have allowed : unpaused v.privateState.rest = fun _ => true := by
    funext d; simp only [unpaused, one, absent]; rfl
  have installed : w.privateState.rest.queues = [after] := by rw [go.installed, start]
  have silent := go.publication after none installed (proposal_off pc) (by
    change (switched _).sends _ _ _ _ _ = _
    rw [switched, (Policy.by_no credit).2.2, controlled, (Policy.by_no pc).2.2]
    simp only [SwitchReady.trimmed, low, ite_true]; rfl)
  refine ⟨⟨after, by rw [allowed]; exact picked⟩, ?_, ⟨after, installed, same, ?_, ?_⟩,
    by rw [go.installed, start]; rfl, by rw [go.installed, start]; rfl, none, silent.1, .none⟩
  · dsimp only
    rw [read.cells]
    cases (b.item (HostArm.pathsOf r.values.chosen) v q).incoming <;> simp [monitor, absent, Threshold.drain]
  · simp only [held, keep]
  · intro l p; simp [monitor, keep, absent]

end DispatchProof.OnSpec.Adaptive.Pause
