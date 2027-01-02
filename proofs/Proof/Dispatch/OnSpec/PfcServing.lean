import Proof.Dispatch.OnSpec.PfcPair

/-! # The selected output after starting a transmission -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)

def engaged (p : QueueSpec.Port) (i : Nat) (x : QueueSpec.Packet) : QueueSpec.Port :=
  { p with waiting := p.waiting.eraseIdx i, busy := some x, ready := false }

def serving (st : State) (n : Node) (via : HostArm.Paths) (v : View)
    (q : image.SwitchQueueState) (b : Transmission) (u : Threshold.Update) (es : List DaysExecutor.Event) :=
  let t := b.item via v q
  let base := st.base.setPort n (engaged (st.base.port n) b.index (b.base v q))
  st.update base n ((st.waiting n).erase t) t u.state es

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}

theorem Launched.spec (f : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (go : Launched r qs j v w a seq events b) (read : Reads st via n q v)
    (len : v.privateState.waiting.length = v.serviceQueue.length)
    (debit : Drained st site n via v w a seq b q u)
    (allowed : b.item via v q ∈ st.contenders n) :
    let t := b.item via v q
    let sent := st.send site n a.key.time_ns.val u
    let es := serviceEvents site n a st.cursor t sent
    st.step f seed policy site (.ready (wire a false) n (some t)) =
      some (serving st n via v q b u es, ⟨n, some (.started n (some (b.base v q))), sent, es⟩) := by
  have base : (st.base.port n).serve (fun x => (b.item via v q).payload == x.payload) =
      some (engaged (st.base.port n) b.index (b.base v q), some (b.base v q)) := by
    have free : (st.base.port n).busy = none := by rw [read.port, queue, go.idle]; rfl
    rw [QueueSpec.Port.serve, free, read.port]
    simp only [go.first len q via, engaged]
  dsimp only
  simp only [AdaptivePfcSpec.State.step, AdaptiveSpec.Switch.step, Option.any_some, base, Option.bind_eq_bind,
    Option.bind_some, allowed, ↓reduceIte, debit.spec]
  rfl

theorem Launched.matches {es : List DaysExecutor.Event} (go : Launched r qs j v w a seq events b)
    (read : Reads st via n q v) (len : v.privateState.waiting.length = v.serviceQueue.length)
    (debit : Drained st site n via v w a seq b q u)
    (spent : w.privateState.cursor = st.cursor + es.length) :
    Matches (serving st n via v q b u es) via n w := by
  obtain ⟨z, one, cable, holds, cell⟩ := debit.post
  refine ⟨?_, ⟨z, one, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [serving, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort, ↓reduceIte,
      read.port, read.traffic, go.erase len, sizes, lengthsOf, engaged, queue, List.eraseIdx_map,
      go.removed, List.map_map]
    exact List.Perm.refl _
  · simp only [serving, AdaptivePfcSpec.State.update, ↓reduceIte, read.traffic, go.erase len]
    rw [waiting, debit.net, traffic_egress cable]
  · exact read.controllers.trans holds.symm
  · funext l i
    simp only [serving, AdaptivePfcSpec.State.update, read.cells, cell, true_and]
  · simp only [serving, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort, ↓reduceIte,
      engaged, go.busy, go.sentCopy]; rfl
  · simp only [serving, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort, ↓reduceIte,
      engaged, go.ready]
  · simp only [serving, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort, ↓reduceIte,
      engaged, read.port, debit.dropped]; rfl
  · simp only [serving, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort, ↓reduceIte,
      engaged, read.port, go.tally]; rfl
  · exact spent.symm

end DispatchProof.OnSpec.Adaptive.Pause
