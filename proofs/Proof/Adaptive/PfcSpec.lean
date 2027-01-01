import Proof.Adaptive.Spec
import Proof.Pfc.SwitchRole
import Proof.Pfc.Controllers
import Proof.Pfc.ScopeRule
import Proof.Pfc.Admission
import Proof.Card.Spec

/-!
# PFC beside adaptive routing

This file composes two specifications and adds no rule to either: DRILL(2, 1) in
`Proof/Adaptive/Spec.lean`, and Days' PFC in `Proof/Pfc/Control.lean` (a frame
arrives), `Threshold.lean` (a frame is sent), `SwitchRole.lean` (service),
`Admission.lean` (headroom) and `Scope.lean` (deadlock). Their sources and their
differences from the standard hold here too.

## Sources for the points where the two meet

* **PFC at a port.** IEEE Std 802.1Qbb-2011, §8.6.8: "In a port of a Bridge or
  station that supports PFC, a frame of priority n is not available for
  transmission if that priority is paused … on that port." §36.1.3.2: one variable
  `Priority_Paused[n]` for each of the eight priorities. §36.2.2: "The PFC Receiver
  entity acts per physical port." §36.2.1: a request is generated "when
  appropriate (e.g., when an input buffer reaches a certain threshold)". §O.1:
  "receivers must ensure that a PFC M_CONTROL.request primitive is invoked while
  there is sufficient receive buffer to absorb the data that can continue to be
  received during the time needed by the remote system to react".
* **What the choice compares.** DRILL (SIGCOMM 2017), §3.2.2: "the current minimum
  queue occupancy". The paper has no lossless network: its only pause is in
  footnote 6 (p. 235), "link-level pauses at ToRs", a technique of another fabric.
  NVIDIA's Spectrum-X paper (arXiv 2605.21187) has a "Lossless Link Layer" with
  PFC, and its §4.1 scores "every egress port in the ECMP group by its current queue
  depth". htsim (`uet-htsim` 65ea315b2572, `fat_tree_switch.cpp`) can compare
  pauses first (`compare_pause`, `compare_pq`, `compare_pb`, `compare_pqb`), but
  only on request (`-ar_method`). Its default is `compare_queuesize`.

## Decisions

1. **The choice does not see a pause** (DRILL is silent). It compares queue
   lengths, as DRILL and Spectrum-X do. A paused port sends nothing of the paused
   class, so its queue grows and it loses comparisons. Until then packets still
   choose it.
2. **Each port has its own monitors**, one for each incoming link and class, as in
   Days without this policy. A port therefore pauses by its own queue. The
   standard leaves the trigger open. Other models count per incoming port, over
   all output ports (`switch-mmu.cc` of HPCC, `queue_lossless_input.cpp` of htsim).
3. **The switch holds the pause, not a port.** The standard has one variable for each
   class of a link, and a link has two stations (§36.1.2). All ports of a switch are
   one process here, and that process is the controller. It sends a PAUSE when the
   first of its ports asks for an incoming link and class, and a RESUME when the last
   one stops asking (`State.others`). `run_told` proves that the neighbour is closed
   exactly while a port asks. So it is closed at the same moments as if each port sent
   its own frames and the neighbour waited for all of them.
4. **The arrival event records the incoming link** (`Traffic.incoming`), beside
   the class. The queue keeps it. Two events read it: the arrival, which counts
   the bytes up and may pause that link, and the start of the transmission, which
   counts them down and may resume it.
5. **A paused port keeps everything but the start of new packets.** The packet in
   service finishes. The queue stays and counts in full in the comparison. For
   service, PFC only says which waiting packets compete (`State.contenders`).
   The discipline (FIFO, SP, DRR, WRR) chooses among them.

## Where this file does not call the PFC specification

* `Pfc.PauseMask` is a hash map, on which `decide` cannot compute. A port here
  keeps the function `Holders` from a class to its controllers. `control_is_pfc`
  proves that a frame does to it what `PfcControl.step` does to every mask with
  the same controllers.
* The requests to start after an arrival and after a completion come from
  `Switch.step`. `arrival_is_pfc` and `complete_is_pfc` prove that they are those
  of `SwitchRole.arrival` and `SwitchRole.completion`, under every discipline. The
  queue of `Switch` is in the order of arrival. The list of this file beside it
  (`State.waiting`) is in physical order, as in `PfcControl.Port`, so a request
  names the packet that comes first there. Both hold the same packets (`State.Ok`).
-/

namespace AdaptivePfcSpec

open AdaptiveSpec (Switch Target)
open RailSpec (Node)
open SpraySpec (Fabric)
open DaysExecutor (NodeId LinkId PayloadId Event LinkDescriptor serializationTimeNs)
open LeanGuard.Days.Semantics
open LeanGuard.Days.LinkReplay (Monitor)
open PfcControl (Frame Waiting)
open PfcControl.SwitchRole (Traffic waitingBytes)
open PfcControl.Threshold (overflow Delivery Lane Update Record)

/-! ## Who holds a class -/

/-- The controllers that pause each class of a port, ascending. -/
abbrev Holders := Nat → List NodeId

/-- `Pfc.eligible`: nobody holds the class. -/
def Holders.opens (h : Holders) (priority : Nat) : Bool := (h priority).isEmpty

/-- `Pfc.applyControl`: a frame sets or clears the bit of its controller, for one
class. -/
def Holders.assign (h : Holders) (f : Frame) : Holders := fun p =>
  if p = f.header.priority then
    (h p).filter (· < f.controller) ++
      (if f.header.pause then [f.controller] else []) ++ (h p).filter (f.controller < ·)
  else h p

/-! ## The switch -/

/-- What a switch knows of the network around it. `port`, `lane` and `count` are
the tables of the PFC specification. -/
structure Site where
  /-- The process of the switch, and the number of processes. -/
  node : NodeId
  count : Nat
  /-- The ports of the switch. -/
  ports : List Node
  /-- The link on which each port sends, and the process behind it. -/
  out : Node → LinkDescriptor
  peer : Node → NodeId
  /-- The link from each neighbour, and the port that sends on a link. -/
  into : Node → LinkId
  port : LinkId → Option Node
  /-- For each incoming link: the reverse link, and the process that sends on it. -/
  lane : LinkId → Lane

structure State where
  /-- Queues, packets in service, memory and decisions. -/
  base : Switch
  /-- Flow, class and incoming link of the packets that wait at each port, in
  physical order: the order in which the discipline keeps them. -/
  waiting : Node → List Traffic
  held : Node → Holders
  /-- By port, incoming link and class. `none` where PFC does not control the link. -/
  monitor : Node → LinkId → Nat → Option Monitor
  /-- The next sequence number of the process. All ports share it. -/
  cursor : Nat

/-- The waiting packets that may start: those of a class that nobody holds. -/
def State.contenders (st : State) (out : Node) : List Traffic :=
  (st.waiting out).filter fun t => (st.held out).opens t.priority

/-- A port as the PFC specification sees it. -/
def State.control (st : State) (out : Node) (mask : Pfc.PauseMask) : PfcControl.Port :=
  ⟨mask, (st.waiting out).map Traffic.waiter, (st.base.port out).busy.map (·.payload),
    (st.base.port out).ready, st.cursor⟩

inductive Input where
  /-- A packet has arrived from the neighbour `src`. `u` is its ECN draw at each port. `place` is
  the answer of the discipline of the chosen port: where the packet joins the queue, if it stays.
  FIFO, DRR and WRR name the tail. SP names the place behind all packets of its rank or a better
  one, and WFQ the place of its finish tag (`arrival_place` in `scalar/switch.rs`). -/
  | arrival (parent : Event) (src : Node) (target : Target) (packet : QueueSpec.Packet)
      (flow priority : Nat) (u : Node → Nat) (place : Nat)
  /-- A PAUSE or RESUME has arrived. -/
  | control (frame : Frame)
  /-- Port `out` may start a transmission. `choice` is the answer of its discipline. -/
  | ready (parent : Event) (out : Node) (choice : Option Traffic)
  /-- Port `out` has sent the last bit of the packet of the event. -/
  | complete (parent : Event) (out : Node)

structure Output where
  out : Node
  base : Option AdaptiveSpec.Output
  control : Option Delivery
  children : List Event

/-- Port `out` asks its neighbour behind link `l` to send nothing of class `p`. -/
def State.asserted (st : State) (out : Node) (l : LinkId) (p : Nat) : Bool :=
  (st.monitor out l p).any (·.asserted)

/-- Some port of the switch asks for it. -/
def State.asks (st : State) (site : Site) (l : LinkId) (p : Nat) : Bool :=
  site.ports.any fun n => st.asserted n l p

/-- A port other than `out` asks for it. -/
def State.others (st : State) (site : Site) (out : Node) (l : LinkId) (p : Nat) : Bool :=
  site.ports.any fun n => n != out && st.asserted n l p

/-- The frame for a change at a monitor of port `out`. While another port asks for the same link
and class, the neighbour has to stay closed, and no frame goes out. -/
def State.send (st : State) (site : Site) (out : Node) (now : Nat) (u : Update) : Option Delivery :=
  (u.record.bind Record.request).bind fun r =>
    if st.others site out r.header.controlledLink r.header.priority then none
    else some (PfcControl.Threshold.deliver r (site.lane r.header.controlledLink) site.node site.count
      now st.cursor)

def aqm : QueueSpec.Action → Aqm.Action
  | .enqueue => .enqueue
  | .mark => .mark
  | .drop => .drop

/-- The queue after an arrival: a packet that stays joins at `place`. A place beyond the end is
no answer of a discipline. -/
def join (action : QueueSpec.Action) (q : List Traffic) (place : Nat) (t : Traffic) : Option (List Traffic) :=
  if !QueueSpec.kept action then some q
  else if place ≤ q.length then some (q.insertIdx place t) else none

def State.update (st : State) (base : Switch) (out : Node) (waiting : List Traffic)
    (t : Traffic) (after : Option Monitor) (children : List Event) : State :=
  { st with
    base
    waiting := fun n => if n = out then waiting else st.waiting n
    monitor := fun n l p =>
      if n = out ∧ t.incoming = some l ∧ p = t.priority then after else st.monitor n l p
    cursor := st.cursor + children.length }

/-- One event. `none` is an error of one of the composed specifications, or an answer of the
discipline that PFC does not allow.

* **Arrival.** `Switch.step` chooses the port and admits, marks or drops there. The
  packet is refused if the monitor of its link and class at the chosen port has no
  room. That monitor alone counts the packet, and the switch may send a PAUSE over the link.
  A packet that stays joins the queue at the place that the discipline names.
* **Frame.** It changes the holders of one class at the port that sends on the
  controlled link. If nobody holds the class any more, an idle port may start.
* **Start.** The discipline names a contender, or nothing if there is none. The
  packet leaves the queue and the monitor of the link that it came over.
* **Completion.** An idle port may start if there is a contender. -/
def State.step (f : Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy) (site : Site)
    (st : State) : Input → Option (State × Output)
  | .arrival parent src target x flow priority u place => do
    let link := site.into src
    let t : Traffic := ⟨x.payload, flow, x.bytes, priority, some link⟩
    let (base, o) ← st.base.step f seed policy (fun out _ => (st.held out).opens priority)
      (.arrival target x u fun out => (st.monitor out link priority).any (overflow · x.bytes))
    match o with
    | .arrived out action wake =>
      let a ← (PfcControl.Threshold.arrive (t.trigger parent) (st.monitor out link priority)
        (.ok (aqm action)) : Except Unit _).toOption
      let sent := st.send site out parent.key.timeNs a.update
      let children := PfcControl.SwitchRole.children parent st.cursor sent
        (.wake (if wake then some x.payload else none))
      let waiting ← join action (st.waiting out) place t
      some (st.update base out waiting t a.update.state children, ⟨out, some o, sent, children⟩)
    | _ => none
  | .control frame => do
    let out ← site.port frame.header.controlledLink
    let q := st.base.port out
    let held := (st.held out).assign frame
    let released := !(st.held out).opens frame.header.priority && held.opens frame.header.priority
    let token := if released && q.busy.isNone && !q.ready then
        ((st.waiting out).find? fun t => held.opens t.priority).map Traffic.payload
      else none
    let children := token.toList.map (PfcControl.child frame st.cursor)
    some ({ st with
      base := st.base.setPort out { q with ready := q.ready || token.isSome }
      held := fun n => if n = out then held else st.held n
      cursor := st.cursor + children.length }, ⟨out, none, none, children⟩)
  | .ready parent out choice => do
    let (base, o) ← st.base.step f seed policy
      (fun _ x => choice.any fun t => t.payload == x.payload) (.ready out)
    match choice with
    | none =>
      if st.contenders out = [] then some ({ st with base }, ⟨out, some o, none, []⟩) else none
    | some t =>
      if t ∈ st.contenders out then
        let u ← PfcControl.Threshold.drain (t.trigger parent)
          (t.incoming.bind fun l => st.monitor out l t.priority)
        let link := site.out out
        let sent := st.send site out parent.key.timeNs u
        let (departure, delivery) :=
          QueueSpec.serviceTimes parent.key.timeNs t.bytes link.rateBps link.propagationNs
        let children := PfcControl.SwitchRole.children parent st.cursor sent
          (.serve t.payload departure delivery (site.peer out))
        some (st.update base out ((st.waiting out).erase t) t u.state children,
          ⟨out, some o, sent, children⟩)
      else none
  | .complete parent out => do
    let (base, o) ← st.base.step f seed policy
      (fun n x => (st.contenders n).any fun t => t.payload == x.payload) (.complete out parent.payload)
    let token := match o with
      | .completed _ true => (st.contenders out).head?.map Traffic.payload
      | _ => none
    let children := PfcControl.SwitchRole.children parent st.cursor none (.wake token)
    some ({ st with base, cursor := st.cursor + children.length }, ⟨out, some o, none, children⟩)

/-! ## A frame is a step of the PFC specification -/

/-- The mask and the function name the same controllers. -/
def Reads (mask : Pfc.PauseMask) (h : Holders) : Prop := ∀ p, mask.getD p [] = h p

private theorem split_mem {c a : NodeId} {pause : Bool} {xs : List NodeId} :
    a ∈ xs.filter (· < c) ++ (if pause then [c] else []) ++ xs.filter (c < ·) ↔
      if a = c then pause = true else a ∈ xs := by
  by_cases e : a = c
  · subst e; cases pause <;> simp
  · have : a < c ∨ c < a := Nat.lt_or_gt_of_ne e
    cases pause <;> simp [e] <;> grind

private theorem split_strict {c : NodeId} {pause : Bool} {xs : List NodeId}
    (h : xs.Pairwise (· < ·)) :
    (xs.filter (· < c) ++ (if pause then [c] else []) ++ xs.filter (c < ·)).Pairwise (· < ·) := by
  simp only [List.pairwise_append]
  refine ⟨⟨h.filter _, by cases pause <;> simp, ?_⟩, h.filter _, ?_⟩
  · intro a ha b hb; cases pause <;> simp at hb; subst hb; simpa using (List.mem_filter.mp ha).2
  · intro a ha b hb
    have hb : c < b := by simpa using (List.mem_filter.mp hb).2
    rcases List.mem_append.mp ha with ha | ha
    · have : a < c := by simpa using (List.mem_filter.mp ha).2
      exact Nat.lt_trans this hb
    · cases pause <;> simp at ha; subst ha; exact hb

/-- Setting or clearing one bit gives the controllers that the PFC specification gives. -/
theorem assign_is_pfc {mask : Pfc.PauseMask} {h : Holders} (f : Frame) (reads : Reads mask h)
    (strict : (h f.header.priority).Pairwise (· < ·)) : Reads (f.maskAfter mask) (h.assign f) := by
  intro p
  let port : PfcControl.Port := ⟨mask, [], none, false, 0⟩
  by_cases e : p = f.header.priority
  · subst e
    have before : (port.mask.getD f.header.priority []).Pairwise (· < ·) := (reads _).symm ▸ strict
    have left := PfcControl.step_strict port f f.header.priority before
    have right : (h.assign f f.header.priority).Pairwise (· < ·) := by
      simp only [Holders.assign, ↓reduceIte]; exact split_strict strict
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => absurd x (Nat.lt_asymm y)) left right ?_
    refine (List.perm_ext_iff_of_nodup (left.imp Nat.ne_of_lt) (right.imp Nat.ne_of_lt)).mpr fun a => ?_
    rw [PfcControl.step_controller_mem port f a (before.imp Nat.ne_of_lt)]
    simp only [Holders.assign, ↓reduceIte]
    rw [split_mem, ← reads]
  · have := PfcControl.step_other_priority port f e
    simp only [Holders.assign, e, ↓reduceIte]
    exact this.trans (reads p)

theorem opens_is_pfc {mask : Pfc.PauseMask} {h : Holders} (reads : Reads mask h) (p : Nat) :
    Pfc.eligible mask p = h.opens p := by rw [Pfc.eligible, reads, Holders.opens]

/-- **A frame does to a port of an adaptive switch what `PfcControl.step` does**: the same
controllers after it, the same ready bit, the same event and the same cursor. -/
theorem control_is_pfc {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy} {site : Site}
    {st st' : State} {o : Output} {frame : Frame} {mask : Pfc.PauseMask}
    (h : st.step f seed policy site (.control frame) = some (st', o))
    (reads : Reads mask (st.held o.out))
    (strict : (st.held o.out frame.header.priority).Pairwise (· < ·)) :
    let s := PfcControl.step (st.control o.out mask) frame
    Reads s.port.mask (st'.held o.out) ∧ (st'.base.port o.out).ready = s.port.ready ∧
      o.children = s.children ∧ st'.cursor = s.port.cursor := by
  simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨out, _, rfl, rfl⟩ := h
  simp only at reads strict
  have after := assign_is_pfc frame reads strict
  have wake : PfcControl.wake (st.control out mask) frame =
      (if (!(st.held out).opens frame.header.priority &&
          ((st.held out).assign frame).opens frame.header.priority) &&
          (st.base.port out).busy.isNone && !(st.base.port out).ready then
        ((st.waiting out).find? fun t => ((st.held out).assign frame).opens t.priority).map
          Traffic.payload else none) := by
    simp only [PfcControl.wake, PfcControl.released, PfcControl.eligible, State.control,
      opens_is_pfc reads, opens_is_pfc after, Option.isNone_map, List.find?_map, Option.map_map]
    rfl
  simp only [PfcControl.step, wake, Switch.setPort, ↓reduceIte]
  exact ⟨after, rfl, rfl, rfl⟩

/-! ## The books of a port -/

section Base

variable {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy}
  {open_ : Node → QueueSpec.Packet → Bool} {sw sw' : Switch} {o : AdaptiveSpec.Output}

private theorem route_port {target : Target} {out : Node}
    (h : sw.route f seed target = some (out, sw')) : sw'.port = sw.port := by
  simp only [Switch.route] at h
  split at h
  · cases h; rfl
  obtain ⟨⟨n, mid⟩, h, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  simp only [Switch.select] at h
  split at h
  · cases h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl

/-- An arrival touches the queue of the chosen port alone. The choice reads neither a
pause nor a monitor: they are no argument of `Switch.route`. -/
private theorem base_arrival {target : Target} {x : QueueSpec.Packet} {u : Node → Nat}
    {veto : Node → Bool}
    (h : sw.step f seed policy open_ (.arrival target x u veto) = some (sw', o)) :
    ∃ out action wake, (sw.route f seed target).map (·.1) = some out ∧
      o = .arrived out action wake ∧ (∀ n, n ≠ out → sw'.port n = sw.port n) ∧
      (sw'.port out).waiting = ((sw.port out).accept x action).waiting ∧
      (sw'.port out).busy = (sw.port out).busy ∧
      if veto out then action = .drop else
        (policy out).decide (sw.port out).waiting.length (sw.port out).depth x (u out) = some action := by
  simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨out, mid⟩, route, ⟨q, action, row⟩, arrive, rfl, rfl⟩ := h
  have same := route_port route
  refine ⟨out, action, _, by simp [route], rfl, fun n ne => by simp [Switch.setPort, ne, same], ?_⟩
  simp only [QueueSpec.arrival] at arrive
  split at arrive
  · rename_i vetoed
    cases arrive
    simp [Switch.setPort, vetoed, QueueSpec.Port.accept]
  · rename_i free
    obtain ⟨a, decided, e⟩ := Option.map_eq_some_iff.mp arrive
    cases e
    simp only [Switch.setPort, ↓reduceIte, free, decided, and_true, true_and, Bool.false_eq_true]
    cases action <;> rfl

private theorem base_ready {out : Node}
    (h : sw.step f seed policy open_ (.ready out) = some (sw', o)) :
    (∀ n, n ≠ out → sw'.port n = sw.port n) ∧ (sw.port out).busy = none ∧
      match QueueSpec.first (open_ out) (sw.port out).waiting with
      | none => o = .started out none ∧ (sw'.port out).waiting = (sw.port out).waiting
      | some (i, x) => o = .started out (some x) ∧
          (sw'.port out).waiting = (sw.port out).waiting.eraseIdx i := by
  simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨q, started⟩, serve, rfl, rfl⟩ := h
  refine ⟨fun n ne => by simp [Switch.setPort, ne], ?_⟩
  simp only [QueueSpec.Port.serve] at serve
  split at serve
  · cases serve
  rename_i idle
  refine ⟨idle, ?_⟩
  split at serve <;> cases serve <;> simp_all [Switch.setPort]

private theorem base_complete {out : Node} {payload : Nat}
    (h : sw.step f seed policy open_ (.complete out payload) = some (sw', o)) :
    ∀ n, (sw'.port n).waiting = (sw.port n).waiting := by
  simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨q, wake⟩, complete, rfl, rfl⟩ := h
  intro n
  by_cases e : n = out
  · subst e
    simp only [QueueSpec.Port.complete] at complete
    split at complete
    · split at complete
      · cases complete; simp [Switch.setPort]
      · cases complete
    · cases complete
  · simp [Switch.setPort, e]

end Base

/-- What a port knows of its queue, and what its monitors count. -/
structure State.Ok (st : State) : Prop where
  /-- The queue of `Switch`, in the order of arrival, and the physical queue hold the same packets. -/
  parallel : ∀ out, ((st.waiting out).map fun t => (t.payload, t.bytes)).Perm
    ((st.base.port out).waiting.map fun x => (x.payload, x.bytes))
  unique : ∀ out, ((st.waiting out).map Traffic.payload).Nodup
  /-- **An active monitor holds the bytes that wait at its port and came over its link
  in its class**, as the arrival event recorded them. -/
  counted : ∀ out l p m, st.monitor out l p = some m → m.xoff ≠ 0 →
    m.occupancy = waitingBytes (st.waiting out) l p

/-- An arriving packet is not one that waits here already. -/
def State.Fresh (st : State) : Input → Prop
  | .arrival _ _ _ x .. => ∀ out, x.payload ∉ (st.waiting out).map Traffic.payload
  | _ => True

private theorem change_state (t : PfcControl.Threshold.Trigger) (m : Monitor)
    (a : PfcControl.Threshold.Movement) (n : Nat) :
    ∃ b, (PfcControl.Threshold.change t m a n).state = some { m with occupancy := n, asserted := b } :=
  ⟨_, rfl⟩

/-- A monitor after an arrival: it counts the packet if it stays. -/
private theorem arrive_state {t : PfcControl.Threshold.Trigger} {before : Option Monitor}
    {action : QueueSpec.Action} {a : PfcControl.Threshold.Arrival} {m' : Monitor}
    (h : (PfcControl.Threshold.arrive t before (.ok (aqm action)) : Except Unit _).toOption = some a)
    (veto : before.any (overflow · t.bytes) = true → action = .drop)
    (after : a.update.state = some m') (on : m'.xoff ≠ 0) :
    ∃ m b, before = some m ∧ m.xoff ≠ 0 ∧ m' = { m with
      occupancy := m.occupancy + if QueueSpec.kept action then t.bytes else 0, asserted := b } := by
  simp only [PfcControl.Threshold.arrive] at h
  split at h
  · rename_i full
    cases h
    refine ⟨m', m'.asserted, after, on, ?_⟩
    simp [veto full, QueueSpec.kept]
  · simp only [Except.map, Except.toOption, Option.some.injEq] at h
    subst h
    cases before with
    | none => cases after
    | some m =>
      simp only at after
      split at after
      · rename_i still
        obtain rfl := Option.some.inj after
        refine ⟨m, m.asserted, rfl, on, ?_⟩
        have : action = .drop := by
          cases action <;> simp_all [aqm]
        simp [this, QueueSpec.kept]
      · rename_i moved
        obtain ⟨b, e⟩ := change_state t m .enqueue (m.occupancy + t.bytes)
        rw [e] at after
        cases after
        refine ⟨m, b, rfl, on, ?_⟩
        have : action ≠ .drop := by rintro rfl; simp [aqm] at moved
        cases action <;> simp_all [QueueSpec.kept]

/-- A monitor after a start: the bytes of the packet have left it. -/
private theorem drain_state {t : PfcControl.Threshold.Trigger} {before : Option Monitor}
    {u : Update} {m' : Monitor} (h : PfcControl.Threshold.drain t before = some u)
    (after : u.state = some m') (on : m'.xoff ≠ 0) :
    ∃ m b, before = some m ∧ m.xoff ≠ 0 ∧ t.bytes ≤ m.occupancy ∧
      m' = { m with occupancy := m.occupancy - t.bytes, asserted := b } := by
  cases before with
  | none => cases h; cases after
  | some m =>
    simp only [PfcControl.Threshold.drain] at h
    split at h
    · cases h; cases after; contradiction
    · split at h
      · rename_i fits
        obtain ⟨b, e⟩ := change_state t m .drain (m.occupancy - t.bytes)
        cases h
        rw [e] at after
        cases after
        exact ⟨m, b, rfl, on, fits, rfl⟩
      · cases h

private theorem join_perm {action : QueueSpec.Action} {q q' : List Traffic} {place : Nat} {t : Traffic}
    (h : join action q place t = some q') :
    if QueueSpec.kept action then q'.Perm (t :: q) else q' = q := by
  unfold join at h
  cases stays : QueueSpec.kept action <;> simp only [stays, Bool.not_true, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true] at h ⊢
  · exact (Option.some.inj h).symm
  · split at h
    · rename_i inside; cases h; exact List.perm_insertIdx t q inside
    · cases h

private theorem bytes_join {q q' : List Traffic} {t : Traffic} (perm : q'.Perm (t :: q)) (l : LinkId) (p : Nat) :
    waitingBytes q' l p =
      waitingBytes q l p + if t.incoming = some l ∧ p = t.priority then t.bytes else 0 := by
  rw [show waitingBytes q' l p = waitingBytes (t :: q) l p from ((perm.filter _).map _).sum_nat]
  by_cases e : t.incoming = some l ∧ p = t.priority
  · simp [waitingBytes, e.1, e.2, Nat.add_comm]
  · have : (t.incoming == some l && t.priority == p) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases a : t.incoming = some l
      · exact .inr fun b => e ⟨a, b.symm⟩
      · exact .inl a
    simp [waitingBytes, e, this]

private theorem bytes_erase {q : List Traffic} {t : Traffic} (mem : t ∈ q) (l : LinkId) (p : Nat) :
    waitingBytes (q.erase t) l p + (if t.incoming = some l ∧ p = t.priority then t.bytes else 0) =
      waitingBytes q l p :=
  (bytes_join (List.perm_cons_erase mem) l p).symm

/-- The packet that the discipline names is the one that the queue gives up. -/
private theorem same_packet {ts : List Traffic} {xs : List QueueSpec.Packet} {t : Traffic}
    (parallel : (ts.map fun t => (t.payload, t.bytes)).Perm (xs.map fun x => (x.payload, x.bytes)))
    (unique : (ts.map Traffic.payload).Nodup) (mem : t ∈ ts) :
    ∃ i x, QueueSpec.first (fun x => t.payload == x.payload) xs = some (i, x) ∧
      x.payload = t.payload ∧ x.bytes = t.bytes ∧
      ((ts.erase t).map fun t => (t.payload, t.bytes)).Perm
        ((xs.eraseIdx i).map fun x => (x.payload, x.bytes)) := by
  induction xs generalizing ts with
  | nil => rw [List.map_nil, List.perm_nil, List.map_eq_nil_iff] at parallel; subst parallel; cases mem
  | cons x xs ih =>
    obtain ⟨a, there, same⟩ := List.mem_map.mp (parallel.mem_iff.mpr (List.mem_cons_self ..))
    simp only [Prod.mk.injEq] at same
    have rest : ((ts.erase a).map fun t => (t.payload, t.bytes)).Perm (xs.map fun x => (x.payload, x.bytes)) := by
      have := ((List.perm_cons_erase there).map fun t => (t.payload, t.bytes)).symm.trans parallel
      simp only [List.map_cons, same.1, same.2] at this
      exact this.cons_inv
    by_cases e : t = a
    · subst e
      exact ⟨0, x, by simp [QueueSpec.first, same.1], same.1.symm, same.2.symm, by simpa using rest⟩
    · have ne : t.payload ≠ a.payload := fun h => e (List.inj_on_of_nodup_map unique mem there h)
      have left : t ∈ ts.erase a := (List.mem_erase_of_ne e).mpr mem
      obtain ⟨i, y, found, hid, hsize, tail⟩ :=
        ih rest (((List.erase_sublist (a := a)).map _).nodup unique) left
      refine ⟨i + 1, y, by simp [QueueSpec.first, ← same.1, ne, found], hid, hsize, ?_⟩
      have := (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm e)).mpr there)).map
        fun t : Traffic => (t.payload, t.bytes)
      rw [List.erase_comm] at this
      simpa [same.1, same.2] using this.trans (by simpa [same.1, same.2] using tail)

section Step

variable {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy} {site : Site}
  {st st' : State} {o : Output}

/-- **Every event keeps the books**: the active monitors of every port count the packets that
wait there, by the link and the class that their arrivals recorded. -/
theorem step_ok {e : Input} (ok : st.Ok) (fresh : st.Fresh e)
    (h : st.step f seed policy site e = some (st', o)) : st'.Ok := by
  cases e with
  | arrival parent src target x flow priority u place =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨out, action, wake, -, rfl, others, queue, -, decided⟩ := base_arrival ran
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, arrive, _, joined, rfl, rfl⟩ := h
    have joined := join_perm joined
    refine ⟨fun n => ?_, fun n => ?_, fun n l p m' at' on => ?_⟩
    · by_cases e : n = out
      · subst e
        simp only [State.update, ↓reduceIte, queue]
        cases action <;> simp only [QueueSpec.kept, ↓reduceIte, Bool.false_eq_true] at joined
        case drop => subst joined; simpa [QueueSpec.Port.accept] using ok.parallel n
        all_goals
          refine (joined.map _).trans ?_
          simpa [QueueSpec.Port.accept, QueueSpec.Packet.after] using
            ((ok.parallel n).cons _).trans (List.perm_append_singleton _ _).symm
      · simpa [State.update, e, others n e] using ok.parallel n
    · by_cases e : n = out
      · subst e
        simp only [State.update, ↓reduceIte]
        split at joined
        · rw [(joined.map _).nodup_iff]
          exact List.nodup_cons.mpr ⟨fresh n, ok.unique n⟩
        · rw [joined]; exact ok.unique n
      · simpa [State.update, e] using ok.unique n
    · simp only [State.update, Option.some.injEq] at at' ⊢
      by_cases here : n = out ∧ site.into src = l ∧ p = priority
      · obtain ⟨rfl, rfl, rfl⟩ := here
        simp only [and_self, ↓reduceIte] at at' ⊢
        obtain ⟨m, b, before, active, rfl⟩ := arrive_state arrive (fun full => by
          have full : ((st.monitor n (site.into src) p).any (overflow · x.bytes)) = true := full
          rw [ite_eq_left full] at decided; exact decided) at' on
        have count := ok.counted _ _ _ _ before active
        simp only
        split at joined
        · rename_i stays; rw [bytes_join joined, count]; simp [Traffic.trigger, stays]
        · rename_i gone; rw [joined, count]; simp [gone]
      · rw [ite_eq_right here] at at'
        rw [ok.counted _ _ _ _ at' on]
        by_cases e : n = out
        · subst e
          simp only [↓reduceIte]
          split at joined
          · rw [bytes_join joined, ite_eq_right]; · rfl
            simpa using here
          · rw [joined]
        · simp [e]
  | control frame =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨out, _, rfl, rfl⟩ := h
    refine ⟨fun n => ?_, ok.unique, ok.counted⟩
    by_cases e : n = out
    · subst e; simpa [Switch.setPort] using ok.parallel n
    · simpa [Switch.setPort, e] using ok.parallel n
  | ready parent out choice =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨others, -, served⟩ := base_ready ran
    cases choice with
    | none =>
      simp only at h
      split at h
      · cases h
        have none' : ∀ xs, QueueSpec.first (fun _ => false) xs = none := by
          intro xs; induction xs <;> simp_all [QueueSpec.first]
        simp only [Option.any_none, none'] at served
        refine ⟨fun n => ?_, ok.unique, ok.counted⟩
        by_cases e : n = out
        · subst e; simpa [served.2] using ok.parallel n
        · simpa [others n e] using ok.parallel n
      · cases h
    | some t =>
      simp only at h
      split at h
      · rename_i mem
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨d, drain, rfl, rfl⟩ := h
        have mem : t ∈ st.waiting out := (List.mem_filter.mp mem).1
        obtain ⟨i, x, found, -, -, left⟩ := same_packet (ok.parallel out) (ok.unique out) mem
        simp only [Option.any_some, found] at served
        refine ⟨fun n => ?_, fun n => ?_, fun n l p m' at' on => ?_⟩
        · by_cases e : n = out
          · subst e; simpa [State.update, served.2] using left
          · simpa [State.update, e, others n e] using ok.parallel n
        · by_cases e : n = out
          · subst e
            simp only [State.update, ↓reduceIte]
            exact ((List.erase_sublist (a := t)).map _).nodup (ok.unique n)
          · simpa [State.update, e] using ok.unique n
        · simp only [State.update] at at' ⊢
          have count := bytes_erase mem l p
          by_cases here : n = out ∧ t.incoming = some l ∧ p = t.priority
          · obtain ⟨rfl, link, rfl⟩ := here
            simp only [link, and_self, ↓reduceIte] at at' count ⊢
            obtain ⟨m, b, before, active, fits, rfl⟩ := drain_state drain at' on
            simp only [link, Option.bind_some] at before
            have := ok.counted _ _ _ _ before active
            simp only [Traffic.trigger] at fits ⊢
            omega
          · rw [ite_eq_right here] at at'
            rw [ok.counted _ _ _ _ at' on]
            by_cases e : n = out
            · subst e
              rw [ite_eq_right (by simpa using here)] at count
              simp only [↓reduceIte]
              omega
            · simp [e]
      · cases h
  | complete parent out =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨base, b⟩, ran, rfl, rfl⟩ := h
    have same := base_complete ran
    exact ⟨fun n => by simpa [same] using ok.parallel n, ok.unique, ok.counted⟩

/-- The request of an arrival is the one of the PFC specification (`SwitchRole.arrival`). -/
theorem arrival_is_pfc {parent : Event} {src : Node} {target : Target} {x : QueueSpec.Packet}
    {flow priority : Nat} {u : Node → Nat} {place : Nat} {mask : Pfc.PauseMask}
    (h : st.step f seed policy site (.arrival parent src target x flow priority u place) = some (st', o))
    (reads : Reads mask (st.held o.out)) :
    let t : Traffic := ⟨x.payload, flow, x.bytes, priority, some (site.into src)⟩
    ∃ action a, (PfcControl.Threshold.arrive (t.trigger parent)
        (st.monitor o.out (site.into src) priority) (.ok action) : Except Unit _).toOption = some a ∧
      o.children = PfcControl.SwitchRole.children parent st.cursor o.control
        (.wake (PfcControl.SwitchRole.arrival (st.control o.out mask) true t a)) := by
  simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨base, b⟩, ran, h⟩ := h
  simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at ran
  obtain ⟨⟨out, mid⟩, -, ⟨q, action, row⟩, queue, -, rfl⟩ := ran
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a, arrive, _, -, -, rfl⟩ := h
  refine ⟨aqm action, a, arrive, ?_⟩
  have kept : PfcControl.SwitchRole.admitted a = QueueSpec.kept action := by
    simp only [PfcControl.Threshold.arrive] at arrive
    split at arrive
    · rename_i full
      have full : ((st.monitor out (site.into src) priority).any (overflow · x.bytes)) = true := full
      cases arrive
      simp only [QueueSpec.arrival, full, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at queue
      rw [← queue.2.1]; rfl
    · simp only [Except.map, Except.toOption, Option.some.injEq] at arrive
      subst arrive
      cases action <;> rfl
  simp only [PfcControl.SwitchRole.arrival, kept, State.control, opens_is_pfc reads,
    QueueSpec.Port.wake, Option.isNone_map]
  rfl

/-- The request of a completion is the one of the PFC specification
(`SwitchRole.completion`): for the first packet, in physical order, whose class is open. -/
theorem complete_is_pfc {parent : Event} {out : Node} {mask : Pfc.PauseMask} (ok : st.Ok)
    (h : st.step f seed policy site (.complete parent out) = some (st', o))
    (reads : Reads mask (st.held out)) :
    o.children = PfcControl.SwitchRole.children parent st.cursor none
      (.wake (PfcControl.SwitchRole.completion (st.control out mask))) := by
  simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨base, b⟩, ran, -, rfl⟩ := h
  simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at ran
  obtain ⟨⟨q, wake⟩, complete, -, rfl⟩ := ran
  have raised : wake = ((QueueSpec.first
      (fun x => (st.contenders out).any fun t => t.payload == x.payload)
      (st.base.port out).waiting).isSome && !(st.base.port out).ready) := by
    simp only [QueueSpec.Port.complete] at complete
    split at complete
    · split at complete
      · cases complete; rfl
      · cases complete
    · cases complete
  have found : ∀ (p : QueueSpec.Packet → Bool) xs, (QueueSpec.first p xs).isSome = xs.any p := by
    intro p xs
    induction xs with
    | nil => rfl
    | cons a xs ih => cases e : p a <;> simp [QueueSpec.first, e, ih]
  have some' : ((st.base.port out).waiting.any fun x =>
      (st.contenders out).any fun t => t.payload == x.payload) = (st.contenders out).head?.isSome := by
    cases e : st.contenders out with
    | nil => simp
    | cons t ts =>
      have mem : t ∈ st.waiting out :=
        (List.mem_filter.mp (show t ∈ st.contenders out by simp [e])).1
      have := List.mem_map_of_mem (f := fun t : Traffic => (t.payload, t.bytes)) mem
      obtain ⟨x, there, same⟩ := List.mem_map.mp ((ok.parallel out).mem_iff.mp this)
      simp only [List.head?_cons, Option.isSome_some, List.any_eq_true]
      exact ⟨x, there, t, by simp, by simpa using (congrArg Prod.fst same).symm⟩
  have first : (PfcControl.eligible mask ((st.waiting out).map Traffic.waiter)).map Waiting.payload =
      (st.contenders out).head?.map Traffic.payload := by
    simp only [PfcControl.eligible, State.contenders, List.head?_filter, List.find?_map,
      Option.map_map, opens_is_pfc reads]
    rfl
  simp only [PfcControl.SwitchRole.completion, State.control, first]
  rw [found, some'] at raised
  subst raised
  cases (st.base.port out).ready <;> cases (st.contenders out).head? <;> simp

/-- **The choice does not see a pause**: the port of an arrival is the port that adaptive
routing gives alone, and `Switch.route` knows neither holders nor monitors. -/
theorem choice_blind {parent : Event} {src : Node} {target : Target} {x : QueueSpec.Packet}
    {flow priority : Nat} {u : Node → Nat} {place : Nat}
    (h : st.step f seed policy site (.arrival parent src target x flow priority u place) = some (st', o)) :
    (st.base.route f seed target).map (·.1) = some o.out := by
  simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨base, b⟩, ran, h⟩ := h
  obtain ⟨out, action, wake, chosen, rfl, -⟩ := base_arrival ran
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a, -, _, -, -, rfl⟩ := h
  exact chosen

end Step

/-! ## What the neighbour knows

The neighbour behind a link hears the frames of the switch in the order in which they were
sent: all of them take the same time. -/

/-- Every monitor belongs to a port of the switch. -/
def State.Ported (st : State) (site : Site) : Prop :=
  ∀ n l p m, st.monitor n l p = some m → n ∈ site.ports

/-- What a frame says about link `l` and class `p`, if it is about them. -/
def answer (c : Option Delivery) (l : LinkId) (p : Nat) : Option Bool :=
  (c.filter fun d => d.frame.header.controlledLink = l ∧ d.frame.header.priority = p).map
    (·.frame.header.pause)

section Told

variable {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy} {site : Site}
  {st st' : State} {o : Output}

private theorem asks_split {out : Node} (l : LinkId) (p : Nat) (port : out ∈ site.ports) :
    st.asks site l p = (st.asserted out l p || st.others site out l p) := by
  rw [Bool.eq_iff_iff]
  simp only [State.asks, State.others, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨n, mem, on⟩
    by_cases e : n = out
    · subst e; exact .inl on
    · exact .inr ⟨n, mem, e, on⟩
  · rintro (on | ⟨n, mem, -, on⟩)
    · exact ⟨out, port, on⟩
    · exact ⟨n, mem, on⟩

/-- A change at one monitor, and the frame that the switch sends for it. -/
private theorem change_tells {out : Node} {t : PfcControl.Threshold.Trigger} {m : Monitor}
    {a : PfcControl.Threshold.Movement} {depth now : Nat} (port : out ∈ site.ports)
    (before : st.monitor out t.link t.priority = some m)
    (after : ∀ n l p, st'.monitor n l p = if n = out ∧ l = t.link ∧ p = t.priority then
      (PfcControl.Threshold.change t m a depth).state else st.monitor n l p) (l : LinkId) (p : Nat) :
    let c := st.send site out now (PfcControl.Threshold.change t m a depth)
    st'.asks site l p = (answer c l p).getD (st.asks site l p) ∧
      ∀ b, answer c l p = some b → st.asks site l p = !b := by
  intro c
  have still : ∀ l p, st'.others site out l p = st.others site out l p := by
    intro l p
    simp only [State.others]
    congr 1
    funext n
    by_cases e : n = out
    · simp [e]
    · simp [State.asserted, after, e]
  rw [asks_split l p port, asks_split (st := st) l p port, still]
  by_cases here : l = t.link ∧ p = t.priority
  · obtain ⟨rfl, rfl⟩ := here
    have new : st'.asserted out t.link t.priority =
        (Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ depth).1.asserted := by
      simp [State.asserted, after, PfcControl.Threshold.change]
    have old : st.asserted out t.link t.priority = m.asserted := by simp [State.asserted, before]
    rw [new, old]
    cases other : st.others site out t.link t.priority <;> cases gate : m.asserted <;>
      by_cases x : m.xoff ≤ depth <;> by_cases y : depth ≤ m.xon <;>
      simp [c, State.send, PfcControl.Threshold.change, Record.request, Pfc.occupancyTransition, answer,
         PfcControl.Threshold.deliver, Option.filter_some, x, y, other, gate]
  · have same : st'.asserted out l p = st.asserted out l p := by simp [State.asserted, after, here]
    have silent : answer (st.send site out now (PfcControl.Threshold.change t m a depth)) l p = none := by
      simp only [State.send, PfcControl.Threshold.change, Option.bind_some, Record.request, answer]
      cases (Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ depth).2 with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.bind_some]
        split
        · rfl
        · simp only [PfcControl.Threshold.deliver, Option.filter_some]
          rw [ite_eq_right (by
            simp only [decide_eq_true_eq]
            exact fun e => here ⟨e.1.symm, e.2.symm⟩)]; rfl
    rw [same, show answer c l p = none from silent]
    exact ⟨rfl, by simp⟩

/-- **A frame goes out exactly when the answer changes**: whether some port asks for a link and
class. The frame says the new answer. -/
theorem step_tells {e : Input} (ported : st.Ported site)
    (h : st.step f seed policy site e = some (st', o)) (l : LinkId) (p : Nat) :
    st'.asks site l p = (answer o.control l p).getD (st.asks site l p) ∧
      ∀ b, answer o.control l p = some b → st.asks site l p = !b := by
  have quiet : st'.monitor = st.monitor → o.control = none → st'.asks site l p =
      (answer o.control l p).getD (st.asks site l p) ∧
        ∀ b, answer o.control l p = some b → st.asks site l p = !b := by
    intro same silent
    simp [silent, answer, State.asks, State.asserted, same]
  cases e with
  | arrival parent src target x flow priority u place =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨out, action, wake, -, rfl, -⟩ := base_arrival ran
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, arrive, _, joined, rfl, rfl⟩ := h
    have idle : a.update.state = st.monitor out (site.into src) priority → a.update.record = none →
        _ := fun same silent => quiet (by
          funext n k q
          simp only [State.update, Option.some.injEq]
          split
          · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; exact same
          · rfl) (by simp [State.send, silent])
    simp only [PfcControl.Threshold.arrive] at arrive
    split at arrive
    · cases arrive; exact idle rfl rfl
    simp only [Except.map, Except.toOption, Option.some.injEq] at arrive
    subst arrive
    cases before : st.monitor out (site.into src) priority with
    | none => simp only [before] at idle ⊢; exact idle trivial trivial
    | some m =>
      simp only [before] at idle ⊢
      by_cases still : m.xoff = 0 ∨ aqm action = .drop
      · simp only [still, ↓reduceIte] at idle ⊢; exact idle trivial trivial
      · simp only [still, ↓reduceIte]
        exact change_tells (t := ⟨parent.key, parent.target, site.into src, priority, flow, x.bytes⟩)
          (ported _ _ _ _ before) before
          (fun n k q => by simp only [State.update, Option.some.injEq, @eq_comm _ (site.into src) k]; rfl) l p
  | control frame =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨out, _, rfl, rfl⟩ := h
    exact quiet rfl rfl
  | complete parent out =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h
    exact quiet rfl rfl
  | ready parent out choice =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    cases choice with
    | none =>
      simp only at h
      split at h
      · cases h; exact quiet rfl rfl
      · cases h
    | some t =>
      simp only at h
      split at h
      rotate_left
      · cases h
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, drain, rfl, rfl⟩ := h
      cases link : t.incoming with
      | none =>
        simp only [link, Option.bind_none, PfcControl.Threshold.drain, Option.some.injEq] at drain
        subst drain
        exact quiet (by funext n k q; simp [State.update, link]) (by simp [State.send])
      | some k =>
        simp only [link, Option.bind_some] at drain
        have idle : d.state = st.monitor out k t.priority → d.record = none → _ :=
          fun same silent => quiet (by
            funext n j q
            simp only [State.update, link, Option.some.injEq]
            split
            · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; exact same
            · rfl) (by simp [State.send, silent])
        cases before : st.monitor out k t.priority with
        | none => rw [before] at drain; cases drain; exact idle before.symm rfl
        | some m =>
          simp only [before, PfcControl.Threshold.drain] at drain
          split at drain
          · cases drain; exact idle before.symm rfl
          split at drain
          rotate_left
          · cases drain
          cases drain
          have trigger : t.trigger parent =
              ⟨parent.key, parent.target, k, t.priority, t.flow, t.bytes⟩ := by simp [Traffic.trigger, link]
          simp only [trigger]
          exact change_tells (t := ⟨parent.key, parent.target, k, t.priority, t.flow, t.bytes⟩)
            (ported _ _ _ _ before) before
            (fun n j q => by simp only [State.update, link, Option.some.injEq, @eq_comm _ k j]) l p

private theorem arrive_some {t : PfcControl.Threshold.Trigger} {before : Option Monitor}
    {action : Aqm.Action} {a : PfcControl.Threshold.Arrival}
    (h : (PfcControl.Threshold.arrive t before (.ok action) : Except Unit _).toOption = some a) :
    a.update.state.isSome = before.isSome := by
  simp only [PfcControl.Threshold.arrive] at h
  split at h
  · cases h; rfl
  · simp only [Except.map, Except.toOption, Option.some.injEq] at h
    subst h
    cases before with
    | none => rfl
    | some m => simp only; split <;> rfl

private theorem drain_some {t : PfcControl.Threshold.Trigger} {before : Option Monitor} {u : Update}
    (h : PfcControl.Threshold.drain t before = some u) : u.state.isSome = before.isSome := by
  cases before with
  | none => cases h; rfl
  | some m =>
    simp only [PfcControl.Threshold.drain] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-- A step adds no monitor. -/
theorem step_ported {e : Input} (ported : st.Ported site)
    (h : st.step f seed policy site e = some (st', o)) : st'.Ported site := by
  have moved : ∀ (base : Switch) out waiting (t : Traffic) after children, (∀ l, t.incoming = some l →
      after.isSome = (st.monitor out l t.priority).isSome) →
      (st.update base out waiting t after children).Ported site := by
    intro base out waiting t after children same n l p m at'
    simp only [State.update] at at'
    split at at'
    · rename_i here
      obtain ⟨rfl, link, rfl⟩ := here
      have := same l link
      rw [at'] at this
      obtain ⟨m, before⟩ := Option.isSome_iff_exists.mp this.symm
      exact ported _ _ _ _ before
    · exact ported _ _ _ _ at'
  cases e with
  | arrival parent src target x flow priority u place =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨out, action, wake, -, rfl, -⟩ := base_arrival ran
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, arrive, _, -, rfl, -⟩ := h
    exact moved _ _ _ _ _ _ fun l link => by cases link; exact arrive_some arrive
  | control frame =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, -⟩ := h
    exact ported
  | complete parent out =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, -⟩ := h
    exact ported
  | ready parent out choice =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    cases choice with
    | none =>
      simp only at h
      split at h
      · cases h; exact ported
      · cases h
    | some t =>
      simp only at h
      split at h
      rotate_left
      · cases h
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, drain, rfl, -⟩ := h
      exact moved _ _ _ _ _ _ fun l link => by
        simp only [link, Option.bind_some] at drain; exact drain_some drain

private theorem send_frame {out : Node} {now : Nat} {u : Update} {d : Delivery}
    (h : st.send site out now u = some d) : d.frame.controller = site.node ∧
      d.frame.now = DaysExecutor.linkArrivalTimeNs (site.lane d.frame.header.controlledLink).reverse now 64 := by
  simp only [State.send, Option.bind_eq_some_iff] at h
  obtain ⟨r, -, h⟩ := h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

def Input.now : Input → Nat
  | .arrival parent .. | .ready parent .. | .complete parent .. => parent.key.timeNs
  | .control frame => frame.now

/-- The controller of every frame is the switch, which is also the origin of its event. The
frame arrives after its delay on the reverse link. -/
theorem step_frame {e : Input} {d : Delivery} (h : st.step f seed policy site e = some (st', o))
    (sent : o.control = some d) : d.frame.controller = site.node ∧
      d.frame.now = DaysExecutor.linkArrivalTimeNs (site.lane d.frame.header.controlledLink).reverse e.now 64 := by
  cases e with
  | arrival parent src target x flow priority u place =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨out, action, wake, -, rfl, -⟩ := base_arrival ran
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, -, _, -, -, rfl⟩ := h
    exact send_frame sent
  | control frame =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, -, rfl⟩ := h
    cases sent
  | complete parent out =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, -, rfl⟩ := h
    cases sent
  | ready parent out choice =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    cases choice with
    | none =>
      simp only at h
      split at h
      · cases h; cases sent
      · cases h
    | some t =>
      simp only at h
      split at h
      rotate_left
      · cases h
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, -, -, rfl⟩ := h
      exact send_frame sent

/-- The states and outputs of a list of events. -/
def State.run (f : Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy) (site : Site) (st : State) :
    List Input → Option (State × List Output)
  | [] => some (st, [])
  | e :: es => do
    let (mid, o) ← st.step f seed policy site e
    let (last, os) ← mid.run f seed policy site es
    some (last, o :: os)

/-- The holders at the neighbour behind link `l` after it has received the frames of a run. -/
def heard (l : LinkId) (h : Holders) (os : List Output) : Holders :=
  ((os.filterMap (·.control)).filter (·.frame.header.controlledLink = l)).foldl
    (fun h d => h.assign d.frame) h

/-- **What the neighbour holds is what the ports ask for.** After the frames of a run it holds the
switch against a class exactly if some port asks for it. This is true after every prefix of a
run, so the neighbour closes with the first port that asks and opens with the last one that
stops. With one frame for each crossing of each port, and a set of ports at the neighbour, that
set would be empty at the same moments. -/
theorem run_told {l : LinkId} {h : Holders} {es : List Input} {os : List Output}
    (ported : st.Ported site) (start : ∀ p, h p = if st.asks site l p then [site.node] else [])
    (ran : st.run f seed policy site es = some (st', os)) (p : Nat) :
    heard l h os p = if st'.asks site l p then [site.node] else [] := by
  induction es generalizing st h os with
  | nil => cases ran; exact start p
  | cons e es ih =>
    simp only [State.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at ran
    obtain ⟨⟨mid, o⟩, step, ⟨last, rest⟩, more, rfl, rfl⟩ := ran
    have tells := fun p => (step_tells ported step l p).1
    have split : heard l h (o :: rest) = heard l (heard l h [o]) rest := by
      simp only [heard, List.filterMap_cons, List.filterMap_nil]
      cases o.control with
      | none => rfl
      | some d => by_cases e : d.frame.header.controlledLink = l <;> simp [e]
    rw [split]
    refine ih (step_ported ported step) (fun q => ?_) more
    rw [tells]
    cases sent : o.control with
    | none => simp [heard, sent, answer, start]
    | some d =>
      by_cases link : d.frame.header.controlledLink = l
      · have who := (step_frame step sent).1
        by_cases class' : d.frame.header.priority = q
        · subst class'
          simp only [heard, List.filterMap_cons, sent, List.filterMap_nil, link, decide_true,
            List.filter_cons_of_pos, List.filter_nil, List.foldl_cons, List.foldl_nil, Holders.assign,
            ↓reduceIte, who, start, answer, Option.filter_some, and_self, Option.map_some, Option.getD_some]
          cases d.frame.header.pause <;> split <;> simp
        · have ne : ¬ q = d.frame.header.priority := fun e => class' e.symm
          simp [heard, sent, link, Holders.assign, ne, class', answer, start, Option.filter_some]
      · simp [heard, sent, link, answer, start, Option.filter_some]

/-- The neighbour is open for a class exactly when no port asks for it. -/
theorem neighbour_open {l : LinkId} {es : List Input} {os : List Output} (ported : st.Ported site)
    (quiet : ∀ p, st.asks site l p = false) (ran : st.run f seed policy site es = some (st', os)) (p : Nat) :
    (heard l (fun _ => []) os).opens p = !st'.asks site l p := by
  have := run_told (l := l) ported (h := fun _ => []) (fun p => by simp [quiet]) ran p
  rw [Holders.opens, this]
  cases st'.asks site l p <;> rfl

end Told

/-! ## Headroom: when no packet is lost (§O.1)

A PAUSE needs the time of its frame on the reverse link before the neighbour stops, and
what the neighbour has sent by then can all go to one port, since each packet chooses
anew. So **every monitor of an incoming link needs the whole reserve of the link**, at
every port that a packet of the link can choose. The reserve is that of a switch without
this policy (`Admission.reserve`), and its largest frame is taken over all flows that can
cross the link in the class, whatever port they choose there.

A port that asks while the neighbour is closed already is better off than the first one:
the PAUSE that helps it left earlier. -/

open PfcControl.Admission (Reaction reserve)

/-- When the last transmission on each link ended, of those whose packet has arrived,
and when the switch sent its present PAUSE for each link and class. -/
structure Clock where
  free : LinkId → Nat
  since : LinkId → Nat → Nat

/-- The clock after an event at `now`. `ended` names the link of an arrival, and when
the transmission of its packet ended. -/
def Clock.next (c : Clock) (site : Site) (st st' : State) (now : Nat) (ended : Option (LinkId × Nat)) :
    Clock where
  free l := match ended with
    | some (k, t) => if l = k then t else c.free l
    | none => c.free l
  since l p := if st'.asks site l p && !st.asks site l p then now else c.since l p

/-- The bytes of a monitor, bounded by the time for which its link has been busy
since the PAUSE. -/
def Room (r : Reaction) (frame free since : Nat) (m : Monitor) : Prop :=
  if m.asserted then m.occupancy * 8000000000 ≤
      (m.xoff - 1 + frame) * 8000000000 + r.rateBps * (free + r.propagationNs - since)
  else m.occupancy < m.xoff

/-- Every active monitor has its reserve, and is within the bound. -/
structure State.Safe (st : State) (site : Site) (c : Clock) (r : LinkId → Reaction)
    (frame : LinkId → Nat → Nat) : Prop where
  room : ∀ out l p m, st.monitor out l p = some m → m.xoff ≠ 0 →
    m.xon < m.xoff ∧ m.xoff + reserve (frame l p) (r l).lineBytes ≤ m.capacity ∧
      Room (r l) (frame l p) (c.free l) (c.since l p) m
  since : ∀ l p, st.asks site l p → c.since l p ≤ c.free l + (r l).propagationNs

/-- A packet of `bytes` bytes has crossed link `l` in class `p`, and its transmission
started at `start`: after the one before it, and before the PAUSE in force was there. -/
structure Timely (st : State) (site : Site) (c : Clock) (r : Reaction) (l : LinkId)
    (p bytes frame now start : Nat) : Prop where
  serial : c.free l ≤ start
  time : now = start + serializationTimeNs bytes r.rateBps + r.propagationNs
  size : 0 < bytes ∧ bytes ≤ frame
  heard : st.asks site l p → start < c.since l p + r.reverseDelayNs

private theorem sent_bytes {rate : Nat} (positive : 0 < rate) (bytes : Nat) :
    bytes * 8000000000 ≤ rate * serializationTimeNs bytes rate := by
  have e : bytes * 8000000000 = 8 * bytes * 1000000000 := by omega
  rw [e]
  unfold serializationTimeNs DaysExecutor.ceilDiv
  rw [Nat.mul_add]
  have balance := Nat.mod_add_div (8 * bytes * 1000000000) rate
  have remainder := Nat.mod_lt (8 * bytes * 1000000000) positive
  split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

private theorem line_bytes (r : Reaction) :
    r.rateBps * (r.propagationNs + r.reverseDelayNs) ≤ r.lineBytes * 8000000000 := by
  unfold Reaction.lineBytes DaysExecutor.ceilDiv Reaction.numerator
  generalize r.rateBps * (r.propagationNs + r.reverseDelayNs) = n
  split <;> omega

/-- The packet fits. -/
private theorem Room.fits {r : Reaction} {frame free since start bytes : Nat} {m : Monitor}
    (room : Room r frame free since m) (gap : m.xoff + reserve frame r.lineBytes ≤ m.capacity)
    (active : m.xoff ≠ 0) (size : 0 < bytes ∧ bytes ≤ frame) (serial : free ≤ start)
    (heard : m.asserted → start < since + r.reverseDelayNs) : overflow m bytes = false := by
  have some' : frame ≠ 0 := by omega
  simp only [reserve, some', ↓reduceIte] at gap
  suffices m.occupancy + bytes ≤ m.capacity by simp [overflow]; omega
  unfold Room at room
  split at room
  · rename_i on
    have late := heard on
    have span := Nat.mul_le_mul_left r.rateBps
      (show free + r.propagationNs - since ≤ r.propagationNs + r.reverseDelayNs by omega)
    have line := line_bytes r
    omega
  · omega

/-- The bound holds after the packet has joined. -/
private theorem Room.enter {r : Reaction} {frame free since since' start bytes : Nat} {m : Monitor}
    {t : PfcControl.Threshold.Trigger} {m' : Monitor} (rate : 0 < r.rateBps) (band : m.xon < m.xoff)
    (room : Room r frame free since m) (size : bytes ≤ frame) (serial : free ≤ start)
    (same : m.asserted → since' = since ∧ since ≤ free + r.propagationNs)
    (h : (PfcControl.Threshold.change t m .enqueue (m.occupancy + bytes)).state = some m') :
    Room r frame (start + serializationTimeNs bytes r.rateBps) since' m' := by
  have wire := sent_bytes rate bytes
  generalize serializationTimeNs bytes r.rateBps = s at *
  simp only [PfcControl.Threshold.change, Pfc.occupancyTransition, Option.some.injEq] at h
  subst h
  unfold Room at room ⊢
  cases on : m.asserted
  · simp only [on, Bool.false_eq_true, ↓reduceIte] at room
    by_cases cross : m.xoff ≤ m.occupancy + bytes
    · simp only [cross, Bool.not_false, decide_true, Bool.and_self, ↓reduceIte]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
    · simp [cross]; omega
  · simp only [on, ↓reduceIte] at room
    obtain ⟨rfl, before⟩ := same on
    by_cases low : m.occupancy + bytes ≤ m.xon
    · simp only [low, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        decide_true, Bool.and_self]
      omega
    · simp only [low, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        decide_false, Bool.and_false]
      have more := Nat.mul_le_mul_left r.rateBps
        (show free + r.propagationNs - since' + s ≤ start + s + r.propagationNs - since' by omega)
      rw [Nat.mul_add] at more
      rw [Nat.add_mul]
      calc _ ≤ _ := Nat.add_le_add room wire
        _ ≤ _ := by rw [Nat.add_assoc]; exact Nat.add_le_add_left more _

/-- It holds after a packet has left, and no port begins to ask then. -/
private theorem Room.leave {r : Reaction} {frame free since since' bytes : Nat} {m m' : Monitor}
    {t : PfcControl.Threshold.Trigger} (band : m.xon < m.xoff) (room : Room r frame free since m)
    (h : (PfcControl.Threshold.change t m .drain (m.occupancy - bytes)).state = some m')
    (same : m.asserted → since' = since) :
    Room r frame free since' m' ∧ (m'.asserted → m.asserted) := by
  simp only [PfcControl.Threshold.change, Pfc.occupancyTransition, Option.some.injEq] at h
  subst h
  unfold Room at room ⊢
  cases on : m.asserted
  · simp only [on, Bool.false_eq_true, ↓reduceIte] at room
    have : ¬ m.xoff ≤ m.occupancy - bytes := by omega
    simp [this]; omega
  · simp only [on, ↓reduceIte] at room
    obtain rfl := same on
    by_cases low : m.occupancy - bytes ≤ m.xon
    · simp [low]; omega
    · simp only [low, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_false,
        Bool.and_false, implies_true, and_true]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) room

/-- A link that is busy for longer leaves more room. -/
private theorem Room.later {r : Reaction} {frame free free' since since' : Nat} {m : Monitor}
    (room : Room r frame free since m) (le : free ≤ free') (same : m.asserted → since' = since) :
    Room r frame free' since' m := by
  unfold Room at room ⊢
  split at room
  · rename_i on
    obtain rfl := same on
    have := Nat.mul_le_mul_left r.rateBps
      (show free + r.propagationNs - since' ≤ free' + r.propagationNs - since' by omega)
    simp only [on, ↓reduceIte]
    omega
  · rename_i off
    simpa [off] using room

section Lossless

variable {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy} {site : Site}
  {st st' : State} {o : Output} {c : Clock} {r : LinkId → Reaction} {frame : LinkId → Nat → Nat}

private theorem asks_of {out : Node} {l : LinkId} {p : Nat} {m : Monitor} (ported : st.Ported site)
    (at' : st.monitor out l p = some m) (on : m.asserted) : st.asks site l p :=
  List.any_eq_true.mpr ⟨out, ported _ _ _ _ at', by simp [State.asserted, at', on]⟩

private theorem since_same {now : Nat} {e : Option (LinkId × Nat)} {l : LinkId} {p : Nat}
    (asks : st.asks site l p) : (c.next site st st' now e).since l p = c.since l p := by
  simp [Clock.next, asks]

/-- The end of the transmission that an arrival completes, if it started at `start`. -/
def Input.ended (site : Site) (r : LinkId → Reaction) (start : Nat) : Input → Option (LinkId × Nat)
  | .arrival _ src _ x .. =>
    some (site.into src, start + serializationTimeNs x.bytes (r (site.into src)).rateBps)
  | _ => none

/-- What an arrival asks of the neighbour that sent the packet. -/
def State.Obeys (site : Site) (st : State) (c : Clock) (r : LinkId → Reaction)
    (frame : LinkId → Nat → Nat) (start : Nat) : Input → Prop
  | .arrival parent src _ x _ priority .. => 0 < (r (site.into src)).rateBps ∧
      Timely st site c (r (site.into src)) (site.into src) priority x.bytes
        (frame (site.into src) priority) parent.key.timeNs start
  | _ => True

/-- An arriving packet fits at every port, whatever port it chooses. -/
theorem arrival_fits {parent : Event} {src : Node} {target : Target} {x : QueueSpec.Packet}
    {flow priority start : Nat} {u : Node → Nat} {place : Nat} (ported : st.Ported site) (safe : st.Safe site c r frame)
    (obeys : st.Obeys site c r frame start (.arrival parent src target x flow priority u place)) :
    ∀ out, (st.monitor out (site.into src) priority).all fun m => m.xoff = 0 || !overflow m x.bytes := by
  intro out
  cases at' : st.monitor out (site.into src) priority with
  | none => rfl
  | some m =>
    by_cases active : m.xoff = 0
    · simp [active]
    · obtain ⟨-, gap, room⟩ := safe.room _ _ _ _ at' active
      simp [room.fits gap active obeys.2.size obeys.2.serial fun on =>
        obeys.2.heard (asks_of ported at' on)]

/-- The bound survives every event. -/
theorem step_safe {e : Input} {start : Nat} (ported : st.Ported site) (safe : st.Safe site c r frame)
    (obeys : st.Obeys site c r frame start e) (h : st.step f seed policy site e = some (st', o)) :
    st'.Safe site (c.next site st st' e.now (e.ended site r start)) r frame := by
  have free : ∀ l, c.free l ≤ (c.next site st st' e.now (e.ended site r start)).free l := by
    intro l
    cases e <;> simp only [Clock.next, Input.ended, Nat.le_refl]
    split
    · rename_i e; subst e; have := obeys.2.serial; omega
    · exact Nat.le_refl _
  have known : ∀ {out l p m}, st.monitor out l p = some m → m.asserted →
      (c.next site st st' e.now (e.ended site r start)).since l p = c.since l p ∧
        c.since l p ≤ c.free l + (r l).propagationNs := fun at' on =>
    ⟨since_same (asks_of ported at' on), safe.since _ _ (asks_of ported at' on)⟩
  -- What a monitor keeps, and when a port may begin to ask.
  suffices ∀ out l p m', st'.monitor out l p = some m' →
      st.monitor out l p = some m' ∨ ∃ m, st.monitor out l p = some m ∧ (m'.xoff ≠ 0 → m.xoff ≠ 0) ∧
        (m.xoff ≠ 0 → m'.xon < m'.xoff ∧ m'.xoff + reserve (frame l p) (r l).lineBytes ≤ m'.capacity ∧
          Room (r l) (frame l p) ((c.next site st st' e.now (e.ended site r start)).free l)
            ((c.next site st st' e.now (e.ended site r start)).since l p) m') ∧
        (m'.asserted → m.asserted ∨ e.now ≤
          (c.next site st st' e.now (e.ended site r start)).free l + (r l).propagationNs) by
    constructor
    · intro out l p m' at' on
      rcases this out l p m' at' with before | ⟨m, before, active, room, -⟩
      · obtain ⟨band, gap, room⟩ := safe.room _ _ _ _ before on
        exact ⟨band, gap, room.later (free l) fun on => (known before on).1⟩
      · exact room (active on)
    · intro l p asks
      by_cases was : st.asks site l p
      · rw [since_same was]
        have := safe.since _ _ was; have := free l; omega
      · simp only [Bool.not_eq_true] at was
        obtain ⟨out, -, on⟩ := List.any_eq_true.mp asks
        simp only [State.asserted, Option.any_eq_true] at on
        obtain ⟨m', at', on⟩ := on
        have fresh : ∀ {m}, st.monitor out l p = some m → ¬ m.asserted := fun before on => by
          simp [asks_of ported before on] at was
        have since : (c.next site st st' e.now (e.ended site r start)).since l p = e.now := by
          simp [Clock.next, asks, was]
        rw [since]
        rcases this out l p m' at' with before | ⟨m, before, -, -, rises⟩
        · exact absurd on (fresh before)
        · exact (rises on).resolve_left (fresh before)
  cases e with
  | control frame =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨out, _, rfl, rfl⟩ := h
    exact fun _ _ _ _ at' => .inl at'
  | complete parent out =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h
    exact fun _ _ _ _ at' => .inl at'
  | arrival parent src target x flow priority u place =>
    have h' := h
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨out, action, wake, -, rfl, -⟩ := base_arrival ran
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, arrive, _, -, new, -⟩ := h
    intro n l p m' at'
    by_cases here : n = out ∧ site.into src = l ∧ p = priority
    rotate_left
    · refine .inl ?_
      rw [← new] at at'
      simp only [State.update, Option.some.injEq] at at'
      rwa [ite_eq_right here] at at'
    obtain ⟨rfl, rfl, rfl⟩ := here
    have at'' := at'
    rw [← new] at at'
    simp only [State.update, and_self, ↓reduceIte] at at'
    simp only [PfcControl.Threshold.arrive] at arrive
    split at arrive
    · cases arrive; exact .inl at'
    simp only [Except.map, Except.toOption, Option.some.injEq] at arrive
    subst arrive
    cases before : st.monitor n (site.into src) p with
    | none => simp only [before] at at'; cases at'
    | some m =>
      simp only [before] at at'
      split at at'
      · cases at'; exact .inl rfl
      rename_i moved
      obtain ⟨b, e⟩ := change_state (Traffic.trigger ⟨x.payload, flow, x.bytes, p,
        some (site.into src)⟩ parent) m .enqueue (m.occupancy + x.bytes)
      have e' := e.symm.trans at'
      cases e'
      refine .inr ⟨m, rfl, id, fun active => ?_, fun _ => .inr ?_⟩
      · obtain ⟨band, gap, room⟩ := safe.room _ _ _ _ before active
        refine ⟨band, gap, ?_⟩
        have next := room.enter (since' := (c.next site st st' parent.key.timeNs
          (Input.ended site r start (.arrival parent src target x flow p u place))).since (site.into src) p)
          obeys.1 band obeys.2.size.2 obeys.2.serial (known before) at'
        simpa only [Clock.next, Input.ended, Input.now, ↓reduceIte] using next
      · have := obeys.2.time
        simp only [Clock.next, Input.ended, Input.now, ↓reduceIte]
        omega
  | ready parent out choice =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    cases choice with
    | none =>
      simp only at h
      split at h
      · cases h; exact fun _ _ _ _ at' => .inl at'
      · cases h
    | some t =>
      simp only at h
      split at h
      rotate_left
      · cases h
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, drain, new, -⟩ := h
      intro n l p m' at'
      by_cases here : n = out ∧ t.incoming = some l ∧ p = t.priority
      rotate_left
      · refine .inl ?_
        rw [← new] at at'
        simp only [State.update] at at'
        rwa [ite_eq_right here] at at'
      obtain ⟨rfl, link, rfl⟩ := here
      rw [← new] at at'
      simp only [State.update, link, and_self, ↓reduceIte] at at'
      simp only [link, Option.bind_some] at drain
      cases before : st.monitor n l t.priority with
      | none => rw [before] at drain; cases drain; cases at'
      | some m =>
        simp only [before, PfcControl.Threshold.drain] at drain
        split at drain
        · cases drain; cases at'; exact .inl rfl
        rename_i active
        split at drain
        rotate_left
        · cases drain
        cases drain
        obtain ⟨band, gap, room⟩ := safe.room _ _ _ _ before active
        obtain ⟨b, e⟩ := change_state (t.trigger parent) m .drain
          (m.occupancy - (t.trigger parent).bytes)
        have e' := e.symm.trans at'
        cases e'
        have next := room.leave band at' fun on => (known before on).1
        exact .inr ⟨m, rfl, id, fun _ => ⟨band, gap, next.1⟩, fun on => .inl (next.2 on)⟩

/-- **The queue of the port drops nothing either**, if it can hold what all its monitors
can count together. `pairs` lists its feeders: with this policy these are all incoming
links and classes from which a packet can choose the port. The ramp is in bytes. For
a tail drop in packets, take no limit, or divide by the smallest frame.

No check of Days demands this room, under any routing policy: `docs/content/docs/configuration/l2.mdx`
tells the user to size the queue. -/
theorem port_holds {out : Node} {ramp : QueueSpec.Ramp} {x : QueueSpec.Packet} {l : LinkId}
    {p u : Nat} (pairs : List (LinkId × Nat)) (ok : st.Ok)
    (feeders : ∀ t ∈ st.waiting out, ∃ k, t.incoming = some k ∧ (k, t.priority) ∈ pairs)
    (active : ∀ a ∈ pairs, ∃ m, st.monitor out a.1 a.2 = some m ∧ m.xoff ≠ 0 ∧ m.occupancy ≤ m.capacity)
    (own : (l, p) ∈ pairs) (fits : (st.monitor out l p).all fun m => m.xoff = 0 || !overflow m x.bytes)
    (room : (pairs.map fun a => ((st.monitor out a.1 a.2).map (·.capacity)).getD 0).sum ≤ ramp.capacity)
    (word : ramp.capacity ≤ QueueSpec.maxWord) :
    ramp.decide x.capable (st.base.port out).depth x.bytes u ≠ .drop := by
  have depth : (st.base.port out).depth = ((st.waiting out).map Traffic.bytes).sum := by
    have := ((ok.parallel out).map Prod.snd).sum_nat
    simp only [List.map_map] at this
    exact this.symm
  have split : ∀ q : List Traffic, (∀ t ∈ q, ∃ k, t.incoming = some k ∧ (k, t.priority) ∈ pairs) →
      (q.map Traffic.bytes).sum ≤ (pairs.map fun a => waitingBytes q a.1 a.2).sum := by
    intro q
    induction q with
    | nil => simp
    | cons t q ih =>
      intro all
      obtain ⟨k, link, mem⟩ := all t (by simp)
      have rest := ih fun s hs => all s (by simp [hs])
      have one : ∀ ps : List (LinkId × Nat), (k, t.priority) ∈ ps →
          t.bytes + (ps.map fun a => waitingBytes q a.1 a.2).sum ≤
            (ps.map fun a => waitingBytes (t :: q) a.1 a.2).sum := by
        have more : ∀ a : LinkId × Nat, waitingBytes q a.1 a.2 ≤ waitingBytes (t :: q) a.1 a.2 := by
          intro a; simp only [waitingBytes, List.filter_cons]; split <;> simp
        have all' : ∀ ps : List (LinkId × Nat), (ps.map fun a => waitingBytes q a.1 a.2).sum ≤
            (ps.map fun a => waitingBytes (t :: q) a.1 a.2).sum := by
          intro ps; induction ps with
          | nil => simp
          | cons a ps ih => have := more a; simp only [List.map_cons, List.sum_cons]; omega
        intro ps
        induction ps with
        | nil => simp
        | cons a ps ih =>
          intro mem
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp mem with e | mem
          · subst e
            have : waitingBytes (t :: q) k t.priority = t.bytes + waitingBytes q k t.priority := by
              simp [waitingBytes, link]
            have := all' ps
            simp only at *
            omega
          · have := ih mem; have := more a; omega
      have := one pairs mem
      simp only [List.map_cons, List.sum_cons]
      omega
  have total := split _ feeders
  have slack : ∀ ps : List (LinkId × Nat), (∀ a ∈ ps, a ∈ pairs) → (l, p) ∈ ps →
      (ps.map fun a => waitingBytes (st.waiting out) a.1 a.2).sum + x.bytes ≤
        (ps.map fun a => ((st.monitor out a.1 a.2).map (·.capacity)).getD 0).sum := by
    have each : ∀ a ∈ pairs, waitingBytes (st.waiting out) a.1 a.2 ≤
        ((st.monitor out a.1 a.2).map (·.capacity)).getD 0 := by
      intro a mem
      obtain ⟨m, at', on, le⟩ := active a mem
      rw [← ok.counted _ _ _ _ at' on, at']; exact le
    have all' : ∀ ps : List (LinkId × Nat), (∀ a ∈ ps, a ∈ pairs) →
        (ps.map fun a => waitingBytes (st.waiting out) a.1 a.2).sum ≤
          (ps.map fun a => ((st.monitor out a.1 a.2).map (·.capacity)).getD 0).sum := by
      intro ps; induction ps with
      | nil => simp
      | cons a ps ih =>
        intro sub
        have := each a (sub a (by simp))
        have := ih fun b hb => sub b (by simp [hb])
        simp only [List.map_cons, List.sum_cons]; omega
    intro ps
    induction ps with
    | nil => simp
    | cons a ps ih =>
      intro sub mem
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with e | mem
      · subst e
        obtain ⟨m, at', on, le⟩ := active _ own
        have count := ok.counted _ _ _ _ at' on
        have := all' ps fun b hb => sub b (by simp [hb])
        simp only at at' count
        simp [at', on, overflow] at fits
        simp only [at', Option.map_some, Option.getD_some]
        omega
      · have := ih (fun b hb => sub b (by simp [hb])) mem
        have := each a (sub a (by simp))
        omega
  have := slack pairs (fun _ h => h) own
  simp only [QueueSpec.Ramp.decide]
  rw [ite_eq_right (by omega)]
  split <;> simp

end Lossless

/-! ## The neighbour, and a run without any premise about it

`arrival_fits` needs two facts about the sender of a packet: it starts one packet at a time, and
none of a class that is paused there. This section derives them from what a sender is. At the
other end of a link is a port of a switch of this specification, or the card of a host. Both do
only four things that matter to the link (`Talker.Step`): they hear a frame, start a packet of an
open class while they are idle, finish it, or do something else.

What remains is how events run, and no specification of a switch can say that. These are the
**assumptions**, written into `Net.Next`:

1. Events run in the order of their keys. So time does not go back, and a frame that arrives in
   the nanosecond of a start is heard before it: arrivals have phase 0, a start has phase 2
   (`eventPhase`). In the code: `EventKey` in `event.rs`, the event list of each engine, and
   `safe_horizon.rs` for the rounds.
2. An event runs at its time: the end of a transmission when the last bit has left, the packet
   after the propagation of the link, the frame after the delay of its lane. In the code:
   `service_times` and `deliver` make these events.
3. A link has the rate, the propagation and the reverse delay for which the reserve was computed,
   and no packet of a class is larger than its `frame`. In the code: the validator
   (`pfc::lane`, `validate_limits`, `derived_pfc_max_frame_bytes`). -/

/-- The sending side of a link: the classes that are paused there, and the packet in service. -/
structure Talker where
  held : Holders
  busy : Option PayloadId

inductive Act where
  | rest
  | hear (f : Frame)
  | start (id : PayloadId) (priority : Nat)
  | complete (id : PayloadId)

inductive Talker.Step : Talker → Act → Talker → Prop
  | rest (t : Talker) : Step t .rest t
  | hear (t : Talker) (f : Frame) : Step t (.hear f) { t with held := t.held.assign f }
  | start {h : Holders} (id : PayloadId) {p : Nat} (free : h.opens p) :
      Step ⟨h, none⟩ (.start id p) ⟨h, some id⟩
  | complete (h : Holders) (id : PayloadId) : Step ⟨h, some id⟩ (.complete id) ⟨h, none⟩

/-- A port of a switch as the sender on its link. -/
def State.talker (st : State) (n : Node) : Talker := ⟨st.held n, (st.base.port n).busy.map (·.payload)⟩

/-- What an event of a switch does at its port `n`. -/
def Input.act (site : Site) (n : Node) : Input → Act
  | .arrival .. => .rest
  | .control f => if site.port f.header.controlledLink = some n then .hear f else .rest
  | .ready _ out choice => if out = n then (choice.map fun t => .start t.payload t.priority).getD .rest else .rest
  | .complete parent out => if out = n then .complete parent.payload else .rest

/-- **Every port of an adaptive switch is such a sender.** -/
theorem switch_talks {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy} {site : Site}
    {st st' : State} {o : Output} {e : Input} (ok : st.Ok)
    (h : st.step f seed policy site e = some (st', o)) (n : Node) :
    (st.talker n).Step (e.act site n) (st'.talker n) := by
  have rest : st'.talker n = st.talker n → (st.talker n).Step .rest (st'.talker n) :=
    fun same => same ▸ .rest _
  cases e with
  | arrival parent src target x flow priority u place =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    obtain ⟨out, action, wake, -, rfl, others, -, busy, -⟩ := base_arrival ran
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, -, _, -, rfl, -⟩ := h
    refine rest ?_
    by_cases e : n = out
    · subst e; simp [State.talker, State.update, busy]
    · simp [State.talker, State.update, others n e]
  | control frame =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨out, port, rfl, -⟩ := h
    simp only [Input.act, port, Option.some.injEq]
    by_cases e : out = n
    · subst e
      simpa [State.talker, Switch.setPort] using Talker.Step.hear (st.talker out) frame
    · rw [ite_eq_right e]
      exact rest (by simp [State.talker, Switch.setPort, Ne.symm e])
  | complete parent out =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨base, b⟩, ran, rfl, -⟩ := h
    simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at ran
    obtain ⟨⟨q, wake⟩, complete, rfl, -⟩ := ran
    simp only [Input.act]
    by_cases e : out = n
    · subst e
      simp only [QueueSpec.Port.complete] at complete
      split at complete
      · rename_i x serving
        split at complete
        · rename_i same
          cases complete
          simpa [State.talker, Switch.setPort, serving, same] using
            Talker.Step.complete (st.held out) parent.payload
        · cases complete
      · cases complete
    · rw [ite_eq_right e]
      exact rest (by simp [State.talker, Switch.setPort, Ne.symm e])
  | ready parent out choice =>
    simp only [State.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨base, b⟩, ran, h⟩ := h
    have elsewhere := (base_ready ran).1
    simp only [Switch.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at ran
    obtain ⟨⟨q, started⟩, serve, rfl, rfl⟩ := ran
    simp only [Input.act]
    by_cases e : out = n
    rotate_left
    · rw [ite_eq_right e]
      refine rest ?_
      have other := elsewhere n (Ne.symm e)
      cases choice with
      | none =>
        simp only at h
        split at h
        · cases h; simp only [State.talker, other]
        · cases h
      | some t =>
        simp only at h
        split at h
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨d, -, rfl, -⟩ := h
          simp only [State.talker, State.update, other]
        · cases h
    subst e
    simp only [QueueSpec.Port.serve] at serve
    split at serve
    · cases serve
    rename_i idle
    cases choice with
    | none =>
      simp only at h
      split at h
      · cases h
        have none' : ∀ xs, QueueSpec.first (fun _ => false) xs = none := by
          intro xs; induction xs <;> simp_all [QueueSpec.first]
        simp only [Option.any_none, none'] at serve
        cases serve
        simp only [↓reduceIte, Option.map_none, Option.getD_none]
        exact rest (by simp [State.talker, Switch.setPort, idle])
      · cases h
    | some t =>
      simp only at h
      split at h
      rotate_left
      · cases h
      rename_i mem
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, -, rfl, -⟩ := h
      obtain ⟨waits, opens⟩ := List.mem_filter.mp mem
      obtain ⟨i, x, found, same, -⟩ := same_packet (ok.parallel out) (ok.unique out) waits
      simp only [Option.any_some, found, Option.some.injEq, Prod.mk.injEq] at serve
      obtain ⟨rfl, -⟩ := serve
      simpa [State.talker, State.update, Switch.setPort, idle, same] using
        Talker.Step.start t.payload opens

/-- **The card of a host is such a sender too.** By `Proof/Card/Spec.lean` it serves a sender only
if this one waits in a class that is not paused. Its queue gives its first packet of such a class
(`CardSpec.Packet`). A frame changes the paused classes as at a switch
(`PfcControl.Reception.host_refines`, `assign_is_pfc`). -/
theorem card_talks {c : CardSpec.Card} {senders place : Nat} {paused : CardSpec.Class → Bool}
    {front : Option CardSpec.Packet} (h : c.choose senders paused front = some (.sender place)) :
    ∃ k, paused k = false ∧ place ∈ c.waiting k := by
  simp only [CardSpec.Card.choose] at h
  split at h
  · cases h
  obtain ⟨p, first, e⟩ := Option.map_eq_some_iff.mp h
  split at e
  · cases e
  rename_i other
  cases e
  have mem : place ∈ c.ready senders paused front := by
    rw [← Finset.mem_sort (· ≤ ·)]
    simp only [CardSpec.Card.first] at first
    cases found : (c.ready senders paused front).sort.find? (c.next ≤ ·) with
    | some q =>
      simp [found] at first
      subst first; exact List.mem_of_find?_eq_some found
    | none =>
      simp [found] at first
      exact List.mem_of_mem_head? first
  simp only [CardSpec.Card.ready, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at mem
  rcases mem with found | plain
  · exact found
  · split at plain
    · exact absurd (Finset.mem_singleton.mp plain) other
    · simp at plain

/-- The times of a start in `State.step` are those of the link. -/
theorem start_times (now bytes : Nat) {rate : Nat} (propagation : Nat) (positive : 0 < rate) :
    QueueSpec.serviceTimes now bytes rate propagation =
      (now + serializationTimeNs bytes rate, now + serializationTimeNs bytes rate + propagation) := by
  have same : (8 * bytes * 1000000000 + rate - 1) / rate = serializationTimeNs bytes rate := by
    simp only [serializationTimeNs, DaysExecutor.ceilDiv]
    generalize 8 * bytes * 1000000000 = n
    have balance := Nat.div_add_mod n rate
    have small := Nat.mod_lt n positive
    split
    · rename_i zero
      rw [Nat.add_zero, Nat.div_eq_iff positive]
      rw [Nat.mul_comm] at balance
      omega
    · rw [Nat.div_eq_iff positive, Nat.add_mul, Nat.mul_comm (n / rate)]
      omega
  simp only [QueueSpec.serviceTimes, same]

/-- A packet on a link. -/
structure Sending where
  start : Nat
  bytes : Nat
  priority : Nat

/-- When its last bit leaves. -/
def Sending.ends (s : Sending) (r : Reaction) : Nat := s.start + serializationTimeNs s.bytes r.rateBps

/-- A link into the switch: its sender, the end of the last transmission that it started, the
packets on the way, and the frames on the way back, both in order. -/
structure Wire where
  talker : Talker
  free : Nat
  packets : List Sending
  frames : List Frame

/-- The switch and all links into it. -/
structure Net where
  st : State
  clock : Clock
  wire : LinkId → Wire
  time : Nat

/-- A frame of the switch goes onto the lane of its link. -/
def post (wire : LinkId → Wire) (c : Option Delivery) : LinkId → Wire := fun l =>
  { wire l with frames := (wire l).frames ++
      ((c.filter fun d => d.frame.header.controlledLink = l).map (·.frame)).toList }

def change (wire : LinkId → Wire) (l : LinkId) (w : Wire) : LinkId → Wire := fun k => if k = l then w else wire k

/-- One event of the switch, or of one of its neighbours. All else in the network is no event of
these links, and arbitrary: what neighbours send, when, and what other switches pause. -/
inductive Net.Next (f : Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy) (site : Site)
    (r : LinkId → Reaction) (frame : LinkId → Nat → Nat) (net : Net) : Net → Prop
  /-- The first packet on a link arrives at the switch. -/
  | arrival {st' : State} {o : Output} {parent : Event} {src : Node} {target : Target}
      {x : QueueSpec.Packet} {flow place : Nat} {u : Node → Nat} {s : Sending} {rest : List Sending}
      (order : net.time ≤ parent.key.timeNs)
      (first : (net.wire (site.into src)).packets = s :: rest) (bytes : x.bytes = s.bytes)
      (due : parent.key.timeNs = s.ends (r (site.into src)) + (r (site.into src)).propagationNs)
      (h : net.st.step f seed policy site (.arrival parent src target x flow s.priority u place) = some (st', o)) :
      Next f seed policy site r frame net
        ⟨st', net.clock.next site net.st st' parent.key.timeNs (some (site.into src, s.ends (r (site.into src)))),
          post (change net.wire (site.into src) { net.wire (site.into src) with packets := rest }) o.control,
          parent.key.timeNs⟩
  /-- Any other event of the switch. -/
  | other {st' : State} {o : Output} {e : Input} (order : net.time ≤ e.now)
      (other : e.ended site r 0 = none) (h : net.st.step f seed policy site e = some (st', o)) :
      Next f seed policy site r frame net
        ⟨st', net.clock.next site net.st st' e.now none, post net.wire o.control, e.now⟩
  /-- A neighbour starts a packet. It has heard every frame that was due. -/
  | start {l : LinkId} {s : Sending} {id : PayloadId} {t : Talker} (order : net.time ≤ s.start)
      (heard : ∀ g ∈ (net.wire l).frames, s.start < g.now)
      (size : 0 < s.bytes ∧ s.bytes ≤ frame l s.priority)
      (h : (net.wire l).talker.Step (.start id s.priority) t) :
      Next f seed policy site r frame net { net with
        time := s.start
        wire := change net.wire l { net.wire l with
          talker := t, free := s.ends (r l), packets := (net.wire l).packets ++ [s] } }
  /-- The last bit has left. -/
  | complete {l : LinkId} {id : PayloadId} {t : Talker} (order : net.time ≤ (net.wire l).free)
      (h : (net.wire l).talker.Step (.complete id) t) :
      Next f seed policy site r frame net { net with
        time := (net.wire l).free
        wire := change net.wire l { net.wire l with talker := t } }
  /-- The first frame on a lane arrives. -/
  | hear {l : LinkId} {g : Frame} {rest : List Frame} {t : Talker} (order : net.time ≤ g.now)
      (first : (net.wire l).frames = g :: rest) (h : (net.wire l).talker.Step (.hear g) t) :
      Next f seed policy site r frame net { net with
        time := g.now
        wire := change net.wire l { net.wire l with talker := t, frames := rest } }

/-- A PAUSE that is in force: the neighbour has heard it, or it is on the way. No later frame of
the class has been sent. -/
def InForce (r : Reaction) (since : Nat) (w : Wire) (p : Nat) : Prop :=
  (w.talker.held.opens p = false ∧ ∀ g ∈ w.frames, g.header.priority ≠ p) ∨
    ∃ before g after, w.frames = before ++ g :: after ∧ g.header.priority = p ∧ g.header.pause = true ∧
      g.now = since + r.reverseDelayNs ∧ ∀ q ∈ after, q.header.priority ≠ p

/-- The packets on a link were sent one after the other. -/
def Serial (r : Reaction) : Nat → List Sending → Nat → Prop
  | t, [], free => t ≤ free
  | t, s :: rest, free => t ≤ s.start ∧ Serial r (s.ends r) rest free

private theorem Serial.snoc {r : Reaction} {s : Sending} : ∀ {t free} {xs : List Sending},
    Serial r t xs free → free ≤ s.start → Serial r t (xs ++ [s]) (s.ends r)
  | _, _, [], h, le => ⟨Nat.le_trans h le, Nat.le_refl _⟩
  | _, _, _ :: _, h, le => ⟨h.1, h.2.snoc le⟩

/-- The links of the switch are those for which the reserve was computed. -/
structure Built (site : Site) (r : LinkId → Reaction) : Prop where
  rate : ∀ l, 0 < (r l).rateBps
  lane : ∀ l now, DaysExecutor.linkArrivalTimeNs (site.lane l).reverse now 64 = now + (r l).reverseDelayNs
  late : ∀ l, 0 < (r l).reverseDelayNs

structure Net.Good (site : Site) (r : LinkId → Reaction) (frame : LinkId → Nat → Nat) (net : Net) : Prop where
  ported : net.st.Ported site
  safe : net.st.Safe site net.clock r frame
  serial : ∀ l, Serial (r l) (net.clock.free l) (net.wire l).packets (net.wire l).free
  idle : ∀ l, (net.wire l).talker.busy = none → (net.wire l).free ≤ net.time
  sent : ∀ l, ∀ s ∈ (net.wire l).packets, (0 < s.bytes ∧ s.bytes ≤ frame l s.priority) ∧ s.start ≤ net.time ∧
    (net.st.asks site l s.priority → s.start < net.clock.since l s.priority + (r l).reverseDelayNs)
  force : ∀ l p, net.st.asks site l p → InForce (r l) (net.clock.since l p) (net.wire l) p

section Neighbours

variable {f : Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy} {site : Site}
  {r : LinkId → Reaction} {frame : LinkId → Nat → Nat} {net net' : Net}

/-- **The two facts about a neighbour**, for the packet that arrives next. -/
theorem Net.Good.obeys {parent : Event} {src : Node} {target : Target} {x : QueueSpec.Packet}
    {flow place : Nat} {u : Node → Nat} {s : Sending} {rest : List Sending} (built : Built site r)
    (good : net.Good site r frame) (first : (net.wire (site.into src)).packets = s :: rest)
    (bytes : x.bytes = s.bytes)
    (due : parent.key.timeNs = s.ends (r (site.into src)) + (r (site.into src)).propagationNs) :
    net.st.Obeys site net.clock r frame s.start (.arrival parent src target x flow s.priority u place) := by
  obtain ⟨size, -, heard⟩ := good.sent (site.into src) s (by simp [first])
  have serial := good.serial (site.into src)
  rw [first] at serial
  exact ⟨built.rate _, serial.1, by rw [due, bytes]; rfl, bytes ▸ size, heard⟩

/-- After an event of the switch every link and class for which a port asks has either the same
PAUSE as before, or a new one on the way. -/
private theorem asks_next {st st' : State} {o : Output} {e : Input} {c : Clock} {x : Option (LinkId × Nat)}
    (built : Built site r) (ported : st.Ported site)
    (h : st.step f seed policy site e = some (st', o)) {l : LinkId} {p : Nat} (asks : st'.asks site l p)
    (wire : LinkId → Wire) :
    let since := (c.next site st st' e.now x).since l p
    (st.asks site l p ∧ since = c.since l p ∧
      ∃ more, (post wire o.control l).frames = (wire l).frames ++ more ∧ ∀ g ∈ more, g.header.priority ≠ p) ∨
    (since = e.now ∧ ∃ g, (post wire o.control l).frames = (wire l).frames ++ [g] ∧ g.header.priority = p ∧
      g.header.pause = true ∧ g.now = since + (r l).reverseDelayNs) := by
  obtain ⟨new, old⟩ := step_tells ported h l p
  cases said : answer o.control l p with
  | none =>
    rw [said, Option.getD_none] at new
    rw [new] at asks
    refine .inl ⟨asks, since_same asks, _, rfl, fun g mem => ?_⟩
    simp only [Option.mem_toList, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at mem
    obtain ⟨d, ⟨sent, link⟩, rfl⟩ := mem
    intro same
    simp [answer, sent, link, same] at said
  | some b =>
    rw [said, Option.getD_some, asks] at new
    subst new
    have was := old true said
    simp only [answer, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at said
    obtain ⟨d, ⟨sent, link, priority⟩, pause⟩ := said
    have since : (c.next site st st' e.now x).since l p = e.now := by simp [Clock.next, asks, was]
    refine .inr ⟨since, d.frame, by simp [post, sent, link], priority, ?_, ?_⟩
    · exact pause
    · rw [since, (step_frame h sent).2, link, built.lane]

private theorem post_same (wire : LinkId → Wire) (c : Option Delivery) (l : LinkId) :
    (post wire c l).talker = (wire l).talker ∧ (post wire c l).free = (wire l).free ∧
      (post wire c l).packets = (wire l).packets := ⟨rfl, rfl, rfl⟩

/-- An event of the switch keeps what holds of its links. `keep` are the packets that stay. -/
private theorem switch_good {st' : State} {o : Output} {e : Input} {x : Option (LinkId × Nat)}
    {wire : LinkId → Wire} (built : Built site r) (good : net.Good site r frame) (order : net.time ≤ e.now)
    (h : net.st.step f seed policy site e = some (st', o))
    (safe : st'.Safe site (net.clock.next site net.st st' e.now x) r frame)
    (same : ∀ l, (wire l).talker = (net.wire l).talker ∧ (wire l).free = (net.wire l).free ∧
      (wire l).frames = (net.wire l).frames)
    (keep : ∀ l, ∀ s ∈ (wire l).packets, s ∈ (net.wire l).packets)
    (serial : ∀ l, Serial (r l) ((net.clock.next site net.st st' e.now x).free l) (wire l).packets (wire l).free) :
    Net.Good site r frame ⟨st', net.clock.next site net.st st' e.now x, post wire o.control, e.now⟩ where
  ported := step_ported good.ported h
  safe := safe
  serial := serial
  idle l busy := by
    have := good.idle l (by simpa [post, (same l).1] using busy)
    simp only [post, (same l).2.1]; omega
  sent l s mem := by
    obtain ⟨size, before, heard⟩ := good.sent l s (keep l s mem)
    refine ⟨size, Nat.le_trans before order, fun asks => ?_⟩
    rcases asks_next (c := net.clock) (x := x) built good.ported h asks wire with ⟨was, since, -⟩ | ⟨since, -⟩
    · simp only [since]; exact heard was
    · simp only [since]; have := built.late l; omega
  force l p asks := by
    rcases asks_next (c := net.clock) (x := x) built good.ported h asks wire with
      ⟨was, since, more, frames, others⟩ | ⟨since, g, frames, priority, pause, now⟩
    · simp only [InForce, since, frames, (same l).2.2, (post_same wire o.control l).1, (same l).1]
      rcases good.force l p was with ⟨closed, none'⟩ | ⟨before, g, after, all, priority, pause, now, last⟩
      · exact .inl ⟨closed, fun q mem => (List.mem_append.mp mem).elim (none' q) (others q)⟩
      · refine .inr ⟨before, g, after ++ more, by simp [all], priority, pause, now, fun q mem => ?_⟩
        exact (List.mem_append.mp mem).elim (last q) (others q)
    · exact .inr ⟨(wire l).frames, g, [], frames, priority, pause, now, by simp⟩

/-- Every event of the switch and of its neighbours keeps it. -/
theorem Net.Good.next (built : Built site r) (good : net.Good site r frame)
    (h : net.Next f seed policy site r frame net') : net'.Good site r frame := by
  cases h with
  | @arrival st' o parent src target x flow place u s rest order first bytes due h =>
    have obeys := good.obeys (target := target) (x := x) (flow := flow) (place := place) (u := u) built first bytes due
    have ends : s.ends (r (site.into src)) =
        s.start + serializationTimeNs x.bytes (r (site.into src)).rateBps := by rw [bytes]; rfl
    have serial := good.serial (site.into src)
    rw [first] at serial
    refine switch_good (e := .arrival parent src target x flow s.priority u place) built good order h ?_ ?_ ?_ ?_
    · rw [ends]; exact step_safe good.ported good.safe obeys h
    · intro l; simp only [change]; split
      · rename_i e; subst e; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · intro l s' mem
      simp only [change] at mem
      split at mem
      · rename_i e; subst e; rw [first]; exact List.mem_cons_of_mem _ mem
      · exact mem
    · intro l
      simp only [change, Clock.next]
      split
      · rename_i e; subst e; exact serial.2
      · exact good.serial l
  | @other st' o e order other h =>
    have none' : ∀ start, e.ended site r start = none := by cases e <;> simp_all [Input.ended]
    have safe := step_safe (start := 0) good.ported good.safe
      (by cases e <;> simp_all [Input.ended, State.Obeys]) h
    rw [none'] at safe
    exact switch_good built good order h safe (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ mem => mem) good.serial
  | @start l s id t order heard size h =>
    cases w : net.wire l with
    | mk talker free packets frames =>
    have serial := good.serial l
    have idle := good.idle l
    have sent := good.sent l
    have force := good.force l
    simp only [w] at h heard serial idle sent force
    cases h with
    | start _ opens =>
    refine ⟨good.ported, good.safe, fun k => ?_, fun k => ?_, fun k => ?_, fun k p asks => ?_⟩ <;>
      simp only [change] <;> split
    · rename_i e; subst e; exact serial.snoc (Nat.le_trans (idle rfl) order)
    · exact good.serial k
    · intro busy; cases busy
    · intro busy; exact Nat.le_trans (good.idle k busy) order
    · rename_i e; subst e
      intro q mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨a, b, c⟩ := sent q mem
        exact ⟨a, Nat.le_trans b order, c⟩
      · obtain rfl := List.mem_singleton.mp mem
        refine ⟨size, Nat.le_refl _, fun asks => ?_⟩
        rcases force _ asks with ⟨closed, -⟩ | ⟨before, g, after, all, -, -, now, -⟩
        · simp only at closed; rw [closed] at opens; cases opens
        · rw [← now]; exact heard g (by simp only at all; simp [all])
    · intro q mem
      obtain ⟨a, b, c⟩ := good.sent k q mem
      exact ⟨a, Nat.le_trans b order, c⟩
    · rename_i e; subst e; exact force p asks
    · exact good.force k p asks
  | @complete l id t order h =>
    cases w : net.wire l with
    | mk talker free packets frames =>
    have serial := good.serial l
    have sent := good.sent l
    have force := good.force l
    simp only [w] at h order serial sent force
    cases h with
    | complete held _ =>
    refine ⟨good.ported, good.safe, fun k => ?_, fun k => ?_, fun k => ?_, fun k p asks => ?_⟩ <;>
      simp only [change] <;> split
    · rename_i e; subst e; exact serial
    · exact good.serial k
    · intro _; exact Nat.le_refl _
    · intro busy; exact Nat.le_trans (good.idle k busy) order
    · intro q mem
      rename_i e; subst e
      obtain ⟨a, b, c⟩ := sent q mem
      exact ⟨a, Nat.le_trans b order, c⟩
    · intro q mem
      obtain ⟨a, b, c⟩ := good.sent k q mem
      exact ⟨a, Nat.le_trans b order, c⟩
    · rename_i e; subst e; exact force p asks
    · exact good.force k p asks
  | @hear l g rest t order first h =>
    cases w : net.wire l with
    | mk talker free packets frames =>
    have serial := good.serial l
    have idle := good.idle l
    have sent := good.sent l
    have force := good.force l
    simp only [w] at h first serial idle sent force
    subst first
    cases h with
    | hear _ _ =>
    refine ⟨good.ported, good.safe, fun k => ?_, fun k => ?_, fun k => ?_, fun k p asks => ?_⟩ <;>
      simp only [change] <;> split
    · rename_i e; subst e; exact serial
    · exact good.serial k
    · intro busy; exact Nat.le_trans (idle busy) order
    · intro busy; exact Nat.le_trans (good.idle k busy) order
    · intro q mem
      rename_i e; subst e
      obtain ⟨a, b, c⟩ := sent q mem
      exact ⟨a, Nat.le_trans b order, c⟩
    · intro q mem
      obtain ⟨a, b, c⟩ := good.sent k q mem
      exact ⟨a, Nat.le_trans b order, c⟩
    · rename_i e; subst e
      rcases force p asks with ⟨closed, none'⟩ | ⟨before, g', after, all, priority, pause, now, last⟩
      · refine .inl ⟨?_, fun q mem => none' q (List.mem_cons_of_mem _ mem)⟩
        have ne : ¬ p = g.header.priority := fun e => none' g (by simp) e.symm
        simpa [Holders.opens, Holders.assign, ne] using closed
      · cases before with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at all
          obtain ⟨rfl, rfl⟩ := all
          exact .inl ⟨by simp [Holders.opens, Holders.assign, priority, pause], last⟩
        | cons b before =>
          simp only [List.cons_append, List.cons.injEq] at all
          exact .inr ⟨before, g', after, all.2, priority, pause, now, last⟩
    · exact good.force k p asks

/-- The start of a run: every monitor belongs to a port, is empty, asks for nothing and has the
reserve of its link. Nothing is on the way. -/
structure Net.Initial (site : Site) (r : LinkId → Reaction) (frame : LinkId → Nat → Nat) (net : Net) : Prop where
  ported : net.st.Ported site
  quiet : ∀ l p, net.st.asks site l p = false
  provisioned : ∀ out l p m, net.st.monitor out l p = some m → m.xoff ≠ 0 → m.occupancy = 0 ∧
    m.xon < m.xoff ∧ m.xoff + reserve (frame l p) (r l).lineBytes ≤ m.capacity
  empty : ∀ l, (net.wire l).packets = [] ∧ (net.wire l).frames = []
  clock : ∀ l, net.clock.free l ≤ (net.wire l).free ∧ (net.wire l).free ≤ net.time

theorem Net.Initial.good (h : net.Initial site r frame) : net.Good site r frame where
  ported := h.ported
  safe := by
    refine ⟨fun out l p m at' on => ?_, fun l p asks => by simp [h.quiet] at asks⟩
    obtain ⟨zero, band, gap⟩ := h.provisioned out l p m at' on
    have off : m.asserted = false := by
      cases on : m.asserted
      · rfl
      · have := asks_of h.ported at' on; simp [h.quiet] at this
    exact ⟨band, gap, by simp [Room, off, zero]; omega⟩
  serial l := by rw [(h.empty l).1]; exact (h.clock l).1
  idle l _ := (h.clock l).2
  sent l s mem := by rw [(h.empty l).1] at mem; cases mem
  force l p asks := by simp [h.quiet] at asks

/-- The events of a run. -/
inductive Net.Run (f : Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy) (site : Site)
    (r : LinkId → Reaction) (frame : LinkId → Nat → Nat) (net : Net) : Net → Prop
  | refl : Run f seed policy site r frame net net
  | step {mid last : Net} : Run f seed policy site r frame net mid → mid.Next f seed policy site r frame last →
      Run f seed policy site r frame net last

/-- **PFC refuses no packet, whatever port it chooses.** In a run from empty monitors with the
reserve of their links, the packet that arrives next on any link fits at every port. Nothing is
assumed of the neighbours but the order and the times of events. -/
theorem lossless {parent : Event} {src : Node} {target : Target} {x : QueueSpec.Packet}
    {flow : Nat} {u : Node → Nat} {s : Sending} {rest : List Sending} (built : Built site r)
    (start : net.Initial site r frame) (run : net.Run f seed policy site r frame net')
    (first : (net'.wire (site.into src)).packets = s :: rest) (bytes : x.bytes = s.bytes)
    (due : parent.key.timeNs = s.ends (r (site.into src)) + (r (site.into src)).propagationNs) :
    ∀ out, (net'.st.monitor out (site.into src) s.priority).all fun m =>
      m.xoff = 0 || !overflow m x.bytes := by
  have good : net'.Good site r frame := by
    clear first due
    induction run with
    | refl => exact start.good
    | step _ next ih => exact ih.next built next
  exact arrival_fits (target := target) (flow := flow) (place := 0) (u := u) good.ported good.safe
    (good.obeys built first bytes due)

end Neighbours

/-! ## No cycle of pauses, on any path that a packet can choose

With this policy a flow has no path of its own. The dependencies must be free of cycles
over all paths together. They are, in both fabrics: a path goes up and then down, and never
up again. So the links have an order in which each one waits only for later ones. Replies are
paths of the same kind to the sender's leaf. Frames of PFC wait for nothing (they have their
own lane), and a host always takes what arrives. -/

open PfcControl.Scope (Path Vertex accepts relation uses Ranked)

/-- The switches of a path that packets can choose from switch `s` to leaf `dst`. -/
inductive Choosable (f : Fabric) (dst : Nat) : Nat → List Nat → Prop
  | last : Choosable f dst dst [dst]
  | hop {s n : Nat} {xs : List Nat} : n ∈ AdaptiveSpec.nextHops f s dst → Choosable f dst n xs →
      Choosable f dst s (s :: xs)

/-- Hosts are below the leaves, then come aggregation or spine switches, then cores. -/
def tier (f : Fabric) : Node → Nat
  | .host _ => 0
  | .switch s => match f with
    | .fatTree t => if s < t.leaves then 1 else if s < 2 * t.leaves then 2 else 3
    | .rail asws _ => if s < asws then 1 else 2

/-- The order of the links: up first, by tier, then down. -/
def rank (f : Fabric) (l : Node × Node) : Nat :=
  if tier f l.1 < tier f l.2 then tier f l.1 else 7 - tier f l.1

private theorem below {p i b k : Nat} (hp : p < k) (hi : i < b) : p * b + i < k * b := by
  have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at h
  omega

/-- The two hops of a tree or rail walk through switch `m`. -/
private theorem rises {f : Fabric} {dst s m n : Nat} (h1 : m ∈ AdaptiveSpec.nextHops f s dst)
    (h2 : n ∈ AdaptiveSpec.nextHops f m dst) :
    rank f (.switch s, .switch m) < rank f (.switch m, .switch n) := by
  cases f with
  | rail asws psws =>
    simp only [AdaptiveSpec.nextHops, AdaptiveSpec.uplinks] at h1 h2
    split at h1
    · cases h1
    split at h2
    · cases h2
    split at h1
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h1
      simp only [show ¬ asws + j < asws by omega, ↓reduceIte, List.mem_singleton] at h2
      subst h2
      simp only [rank, tier]
      (repeat' split) <;> omega
    · simp only [List.mem_singleton] at h1
      omega
  | fatTree t =>
    simp only [AdaptiveSpec.nextHops] at h1 h2
    split at h1
    · cases h1
    rename_i good
    split at h2
    · cases h2
    rename_i good'
    have up : ∀ a b, a < t.leaves → b ∈ t.uplinks a → t.leaves ≤ b ∧ b < 2 * t.leaves := by
      intro a b ha hb
      simp only [FatTreeSpec.Tree.uplinks, ha, ↓reduceIte, List.mem_map, List.mem_range] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      have := below ((Nat.div_lt_iff_lt_mul (by omega : 0 < t.width)).mpr ha) hg
      simp only [FatTreeSpec.Tree.agg, FatTreeSpec.Tree.pod, FatTreeSpec.Tree.leaves] at *
      omega
    have top : ∀ a b, ¬ a < t.leaves → b ∈ t.uplinks a → 2 * t.leaves ≤ b := by
      intro a b ha hb
      simp only [FatTreeSpec.Tree.uplinks, ha, ↓reduceIte, List.mem_map, List.mem_range] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      simp only [FatTreeSpec.Tree.core]
      omega
    split at h1
    · rename_i leaf
      obtain ⟨lo, hi⟩ := up s m leaf h1
      simp only [Nat.not_lt.mpr lo, hi, ↓reduceIte] at h2
      simp only [rank, tier, leaf, Nat.not_lt.mpr lo, hi, ↓reduceIte]
      (repeat' split) <;> omega
    · rename_i inner
      split at h1
      · rename_i low
        split at h1
        · simp only [List.mem_singleton] at h1; omega
        · have hi := top s m inner h1
          simp only [show ¬ m < t.leaves by omega, show ¬ m < 2 * t.leaves by omega, ↓reduceIte,
            List.mem_singleton] at h2
          simp only [rank, tier, inner, low, show ¬ m < t.leaves by omega,
            show ¬ m < 2 * t.leaves by omega, ↓reduceIte]
          (repeat' split) <;> omega
      · rename_i high
        simp only [List.mem_singleton] at h1
        have pos : 0 < t.width := by
          rcases Nat.eq_zero_or_pos t.width with z | p
          · simp only [FatTreeSpec.Tree.leaves, z] at good; omega
          · exact p
        have side : (s - 2 * t.leaves) / t.width < t.width := by
          refine (Nat.div_lt_iff_lt_mul pos).mpr ?_
          simp only [FatTreeSpec.Tree.nodes, FatTreeSpec.Tree.cores] at good
          omega
        have group : t.pod dst < t.k := (Nat.div_lt_iff_lt_mul pos).mpr (by
          simp only [FatTreeSpec.Tree.leaves] at good ⊢; omega)
        have row := below group side
        have place : m = t.leaves + (t.pod dst * t.width + (s - 2 * t.leaves) / t.width) :=
          h1.trans (Nat.add_assoc ..)
        have size : t.leaves = t.k * t.width := rfl
        have lo : t.leaves ≤ m := place ▸ Nat.le_add_right ..
        have hi : m < 2 * t.leaves := by
          generalize (s - 2 * t.leaves) / t.width = q at place row
          omega
        have pod : t.pod (m - t.leaves) = t.pod dst := by
          rw [place, Nat.add_sub_cancel_left, Nat.add_comm]
          exact (Nat.add_mul_div_right _ _ pos).trans (by rw [Nat.div_eq_of_lt side, Nat.zero_add])
        simp only [Nat.not_lt.mpr lo, hi, pod, ↓reduceIte, List.mem_singleton] at h2
        subst h2
        simp only [rank, tier, inner, high, Nat.not_lt.mpr lo, hi, show n < t.leaves by omega, ↓reduceIte]
        decide

/-- The last switch hop goes down. -/
private theorem lands {f : Fabric} {dst s : Nat} (leaf : f.isLeaf dst)
    (h : dst ∈ AdaptiveSpec.nextHops f s dst) : rank f (.switch s, .switch dst) < 6 := by
  cases f with
  | rail asws psws =>
    simp only [Fabric.isLeaf, decide_eq_true_eq] at leaf
    simp only [AdaptiveSpec.nextHops, AdaptiveSpec.uplinks] at h
    simp only [rank, tier, leaf, ↓reduceIte]
    split at h
    · cases h
    split at h
    · obtain ⟨j, -, e⟩ := List.mem_map.mp h; omega
    · simp [*]
  | fatTree t =>
    simp only [Fabric.isLeaf, decide_eq_true_eq] at leaf
    simp only [AdaptiveSpec.nextHops] at h
    simp only [rank, tier, leaf, ↓reduceIte]
    split at h
    · cases h
    split at h
    · rename_i low
      simp only [FatTreeSpec.Tree.uplinks, low, ↓reduceIte, List.mem_map, FatTreeSpec.Tree.agg] at h
      obtain ⟨g, -, e⟩ := h; omega
    · rename_i high
      simp only [high, ↓reduceIte]
      split <;> decide

/-- **On every path that packets can choose, the order of the links goes up.** -/
theorem choosable_rises {f : Fabric} {src dst host leaf : Nat} {xs : List Nat}
    (low : f.isLeaf dst) (path : Choosable f dst leaf xs) :
    (RailSpec.links src host xs).IsChain fun l l' => rank f l < rank f l' := by
  have base : tier f (.switch dst) = 1 := by cases f <;> simp_all [Fabric.isLeaf, tier]
  have some' : ∀ s, 1 ≤ tier f (.switch s) ∧ tier f (.switch s) ≤ 3 := by
    intro s; cases f <;> simp only [tier] <;> (repeat' split) <;> omega
  have start : ∀ h s l, rank f (.host h, .switch s) < rank f (.switch s, l) := by
    intro h s l
    have := some' s
    simp only [rank, show tier f (.host h) = 0 from rfl]
    (repeat' split) <;> omega
  -- The rest of a path after the link from `b`.
  suffices ∀ {s xs}, Choosable f dst s xs → xs.head? = some s ∧ ∃ last, xs.getLast? = some last ∧
      ∀ b, ((∃ h, b = .host h) ∨ ∃ a, b = .switch a ∧ s ∈ AdaptiveSpec.nextHops f a dst) →
        ((b, .switch s) :: (RailSpec.hops xs ++ [(.switch last, .host host)])).IsChain
          fun l l' => rank f l < rank f l' by
    obtain ⟨head, last, e, rest⟩ := this path
    simp only [RailSpec.links, head, e]
    exact rest _ (.inl ⟨_, rfl⟩)
  intro s xs path
  induction path with
  | last =>
    refine ⟨rfl, dst, rfl, fun b from_ => ?_⟩
    simp only [RailSpec.hops, List.nil_append, List.isChain_cons_cons,
      List.IsChain.singleton, and_true]
    rcases from_ with ⟨h, rfl⟩ | ⟨a, rfl, mem⟩
    · exact start ..
    · have : rank f (.switch dst, .host host) = 6 := by simp [rank, base, show tier f (.host host) = 0 from rfl]
      rw [this]; exact lands low mem
  | @hop s n xs mem path ih =>
    obtain ⟨head, last, e, rest⟩ := ih
    obtain ⟨ys, rfl⟩ : ∃ ys, xs = n :: ys := by cases xs <;> simp_all
    refine ⟨rfl, last, by rw [List.getLast?_cons_cons]; exact e, fun b from_ => ?_⟩
    simp only [RailSpec.hops, List.cons_append, List.isChain_cons_cons]
    refine ⟨?_, rest _ (.inr ⟨s, rfl, mem⟩)⟩
    rcases from_ with ⟨h, rfl⟩ | ⟨a, rfl, mem'⟩
    · exact start ..
    · exact rises mem' mem

/-- A route that the fabric lets some packet take, as numbered links. -/
def Routed (f : Fabric) (number : Node × Node → LinkId) (route : List LinkId) : Prop :=
  ∃ src leaf dst host xs, f.isLeaf dst ∧ Choosable f dst leaf xs ∧
    route = (RailSpec.links src host xs).map number

/-- **PFC and adaptive routing cannot deadlock on a fat tree or a rail fabric.** `paths` are
any paths and replies that packets can choose, for example all of them, in any classes. The
rule of the PFC specification accepts them for any set of controlled links and classes.
`hop` says that two links never share a number. -/
theorem no_deadlock {f : Fabric} {number : Node × Node → LinkId} {hop : LinkId → Node × Node}
    (named : ∀ l, hop (number l) = l) (controlled : List Vertex) (paths : List Path)
    (all : ∀ p ∈ paths, Routed f number p.route ∧ Routed f number p.reverse) :
    accepts controlled (relation paths) := by
  refine Ranked.accepted ⟨fun v => rank f (hop v.1), fun a _ b _ edge => ?_⟩
  have along : ∀ {route p first}, Routed f number route → uses route p first a b →
      rank f (hop a.1) < rank f (hop b.1) := by
    rintro route p first ⟨src, leaf, dst, host, xs, low, path, rfl⟩ used
    simp only [uses, Bool.and_eq_true, List.any_eq_true, Prod.exists] at used
    obtain ⟨-, link, i, mem, ⟨-, here⟩, next⟩ := used
    have chain := choosable_rises (src := src) (host := host) low path
    rw [List.mem_zipIdx_iff_getElem?] at mem
    simp only [beq_iff_eq, List.getElem?_map, Option.map_eq_some_iff] at here next mem
    obtain ⟨l, at1, rfl⟩ := mem
    obtain ⟨l', at2, e⟩ := next
    rw [← here, ← e, named, named]
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp at2
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp at1
    exact List.isChain_iff_getElem.mp chain i h2
  obtain ⟨p, mem, edge⟩ := List.any_eq_true.mp edge
  simp only [Path.edge, Bool.or_eq_true, List.any_eq_true] at edge
  rcases edge with (h | h) | ⟨first, -, h⟩
  · exact along (all p mem).1 h
  · exact along (all p mem).2 h
  · exact along (all p mem).2 h

end AdaptivePfcSpec
