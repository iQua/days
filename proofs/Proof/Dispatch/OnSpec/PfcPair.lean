import Proof.Dispatch.OnSpec.PfcResume

/-! # Children of a service

The threshold model leaves ECN to the queue. Retain the optional
control event verbatim and give the two service children the bit
read from the selected packet and its departure decision. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)

def carry (bit : Bool) (sent : Option Threshold.Delivery) (es : List DaysExecutor.Event) :=
  es.take sent.toList.length ++ (es.drop sent.toList.length).map fun e => {e with ecnMarked := bit}

def serviceEvents (site : Site) (n : Node) (a : Raw) (cursor : Nat)
    (t : Traffic) (sent : Option Threshold.Delivery) : List DaysExecutor.Event :=
  let link := site.out n
  let times := QueueSpec.serviceTimes a.key.time_ns.val t.bytes link.rateBps link.propagationNs
  children (wire a false) cursor sent (.serve t.payload times.1 times.2 (site.peer n))

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}
    {sent : Option Threshold.Delivery} {frame : Option FrameCopy}

theorem Launched.timing (go : Launched r qs j v w a seq events b)
    (cable : site.out n = TimeProof.link b.service.link) (via : HostArm.Paths) (q : image.SwitchQueueState) :
    QueueSpec.serviceTimes a.key.time_ns.val (b.item via v q).bytes
      (site.out n).rateBps (site.out n).propagationNs = (b.due.val, b.arrival.val) ∧
    b.next.val = b.service.seq.val + 1 ∧ b.service.seq.val = seq.val + b.control.toList.length := by
  obtain ⟨before, last, out, batch, call⟩ := go.sent
  obtain ⟨due, arrival, next, _⟩ := sent_result call
  have rate := ((TimeProof.arrival_iff _ _ _ _).mp call.1).1
  refine ⟨?_, next, (batch_result batch).2.1⟩
  rw [cable, TimeProof.link]
  dsimp only
  rw [QueueRole.service_times _ _ _ _ rate, arrival, due, Service.start, go.parent, go.bytes]
  rfl

private theorem suffix {s : Service} {due arr next : U64} {offset : Nat}
    (parent : s.parent = a) (count : s.seq.val = offset) (more : next.val = s.seq.val + 1) :
    ((PfcControl.SwitchRole.Suffix.serve s.payload.val due.val arr.val s.target.val).events
      (wire a false) offset).map (fun e => {e with ecnMarked := s.marked}) =
      (servicePair s due arr next).map Recorded.wire := by
  rw [← parent, ← count]
  change ([_, ⟨⟨arr.val, 0, s.parent.target.val, s.seq.val + 1⟩, s.target.val, .remoteArrival,
    s.payload.val, s.marked⟩] : List DaysExecutor.Event) = _
  rw [← more]
  rfl

theorem Launched.pair (go : Launched r qs j v w a seq events b)
    (cable : site.out n = TimeProof.link b.service.link) (peer : site.peer n = b.service.target.val)
    (via : HostArm.Paths) (q : image.SwitchQueueState)
    (control : b.control = frame.map (·.1))
    (agreement : Option.Rel (MatchesDelivery a.key.time_ns.val seq.val) frame sent) :
    carry b.service.marked sent (serviceEvents site n a seq.val (b.item via v q) sent) = events ∧
    w.privateState.cursor = seq.val + (serviceEvents site n a seq.val (b.item via v q) sent).length := by
  obtain ⟨times, more, count⟩ := go.timing cable via q
  have size : b.control.toList.length = sent.toList.length := by rw [control]; cases agreement <;> rfl
  rw [size] at count
  have pair := suffix (due := b.due) (arr := b.arrival) go.parent count more
  have id : (b.item via v q).payload = b.service.payload.val := rfl
  simp only [serviceEvents, times, peer, id, PfcControl.SwitchRole.children, go.cursor, go.children, List.map_append]
  constructor
  · rw [← pair, control]
    cases agreement with
    | none => rfl
    | some yes => simp only [Option.map_some, Option.toList_some, List.map_singleton, yes.1]; rfl
  · simp only [List.length_append, List.length_map, PfcControl.SwitchRole.Suffix.events,
      List.length_cons, List.length_nil, count, Nat.add_assoc]

end DispatchProof.OnSpec.Adaptive.Pause
