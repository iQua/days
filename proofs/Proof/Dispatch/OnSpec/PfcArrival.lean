import Proof.Dispatch.OnSpec.PfcAdmission

/-! # The arrival equation, including silent crossings and drops -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive
open PfcControl.Threshold (Delivery Update)
open PfcControl.SwitchRole (Traffic children)
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

def arrivalState (st : State) (sw : AdaptiveSpec.Switch) (n : Node) (x : QueueSpec.Packet)
    (act : QueueSpec.Action) (wake : Bool) (line : List Traffic) (t : Traffic)
    (u : Update) (events : List DaysExecutor.Event) : State :=
  let q := (st.base.port n).accept x act
  st.update (sw.setPort n { q with ready := q.ready || wake }) n line t u.state events

def arrivalWake (st : State) (n : Node) (x : QueueSpec.Packet)
    (priority : Nat) (act : QueueSpec.Action) : Bool :=
  (st.base.port n).wake true (fun _ => (st.held n).opens priority) x act

def entering (x : QueueSpec.Packet) (flow priority link : Nat) : Traffic :=
  ⟨x.payload, flow, x.bytes, priority, some link⟩

variable {st : State} {sw : AdaptiveSpec.Switch} {site : Site} {n src : Node}
    {f : SpraySpec.Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy}
    {target : AdaptiveSpec.Target} {x : QueueSpec.Packet} {u : Update} {act : QueueSpec.Action}
    {parent : DaysExecutor.Event} {draw : Node → Nat} {flow priority link place : Nat}
    {line : List Traffic} {wake : Bool} {events : List DaysExecutor.Event}

theorem arrival_step (route : st.base.route f seed target = some (n, sw))
    (source : site.into src = link)
    (entry : Admitted (policy n) (st.base.port n) x (draw n) (st.monitor n link priority)
      ((entering x flow priority link).trigger parent) act u)
    (joins : AdaptivePfcSpec.join act (st.waiting n) place (entering x flow priority link) = some line)
    (wakes : arrivalWake st n x priority act = wake)
    (sent : children parent st.cursor (st.send site n parent.key.timeNs u)
        (.wake (if wake then some x.payload else none)) = events) :
    st.step f seed policy site (.arrival parent src target x flow priority draw place) =
      some (arrivalState st sw n x act wake line (entering x flow priority link) u events,
        ⟨n, some (.arrived n act wake), st.send site n parent.key.timeNs u, events⟩) := by
  obtain ⟨⟨_, base⟩, _, pressure⟩ := entry
  unfold arrivalWake at wakes
  unfold entering at pressure joins
  simp only [AdaptivePfcSpec.State.step, source, AdaptiveSpec.Switch.step, route, Option.bind_eq_bind,
    Option.bind_some, base, wakes, pressure, Except.toOption, sent, joins]
  rfl

theorem arrival_other {t : Traffic} (same : sw.port = st.base.port) :
    DifferentPort st (arrivalState st sw n x act wake line t u events) n := by
  intro other ne
  simp only [arrivalState, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort,
    same, ne, ↓reduceIte, false_and, and_self]

/-- A base enqueue appends, while the physical queue inserts at
    the scheduler's position. Both contain the same payload lengths. -/
theorem join_parallel {t : Traffic} (payload : t.payload = x.payload) (bytes : t.bytes = x.bytes)
    (before : (sizes (st.waiting n)).Perm (lengthsOf (st.base.port n).waiting))
    (join : AdaptivePfcSpec.join act (st.waiting n) place t = some line) :
    (sizes line).Perm (lengthsOf ((st.base.port n).accept x act).waiting) := by
  cases act with
  | drop =>
    cases join
    exact before
  | enqueue | mark =>
    simp only [AdaptivePfcSpec.join, QueueSpec.kept, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at join
    split at join
    · rename_i inside
      cases join
      unfold sizes lengthsOf
      rw [List.map_insertIdx]
      refine (List.perm_insertIdx _ _ (by simpa using inside)).trans ?_
      simp only [QueueSpec.Port.accept, QueueSpec.Packet.after, List.map_append, List.map_singleton,
        payload, bytes]
      exact (List.Perm.cons _ before).trans (List.perm_append_singleton ..).symm
    · cases join

end DispatchProof.OnSpec.Adaptive.Pause
