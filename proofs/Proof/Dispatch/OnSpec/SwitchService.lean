import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.Occurs

/-! # The disciplines of a switch port

A wake-up of an idle port serves the head of the high FIFO if there is one. Otherwise the discipline selects a packet by FIFO, static
priority, WFQ, DRR or WRR. A completion moves the clock of WFQ and changes no other state. The rows here are for
ports without link control. With pause frames or credits the start also changes the monitors of the port. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady Assembly

/-- **The packet `id` is the choice of the discipline of the queue `q` among the packets `allowed`**, and `after` is the
    scheduler of the port when it has left. FIFO takes the oldest packet, static priority the oldest one of the highest
    class, and WFQ the one with the smallest finish tag. DRR and WRR choose by their round, which then moves on. -/
def Chosen (q : image.SwitchQueueState) (allowed : image.PacketDescriptor → Bool) (waiting : List Seen) (id : Nat)
    (after : image.SwitchQueueState) : Prop :=
  match q.scheduler with
  | .Fifo => (((descriptors waiting).find? allowed).map fun d => d.id.val) = some id ∧ after = q
  | .StaticPriority table =>
    ((SpSpec.select (levelOf table) allowed (descriptors waiting)).map fun d => d.id.val) = some id ∧ after = q
  | .WeightedFairQueue wfq =>
    WfqSpec.winner (WfqProof.tags Library.tag wfq.packet_finish_times) (((descriptors waiting).filter allowed).map fun d => d.id.val) =
      some id ∧ after = q
  | _ => ∃ state service, roundOf q.scheduler = some state ∧
      RoundSpec.choose state ((descriptors waiting).map RoundProof.packet) (((descriptors waiting).filter allowed).map RoundProof.packet) =
        .ok (some service) ∧ service.selected.id = id ∧ after = { q with scheduler := installed q.scheduler service.after }

/-- The port has no pause frames, no credits and no telemetry. -/
def Plain (HPCC : Bool) (kept : Kept) : Prop := onCredit kept = false ∧ SwitchReady.paused kept = false ∧ HPCC = false

/-- The high FIFO has priority over the data discipline. Taking its head only debits the high bytes. -/
def Picked (kept : Kept) (q : image.SwitchQueueState) (waiting : List Seen) (i id : Nat)
    (after : image.SwitchQueueState) : Prop :=
  if SwitchArm.headers kept = 0 then Chosen q (fun _ => true) waiting id after
  else i = 0 ∧ ∃ time packet, waiting[0]? = some (some (time, packet)) ∧
    after = { q with pfc := shortened packet.size_bytes q.pfc }

theorem data_control {q after : image.SwitchQueueState} {waiting : List Seen} {id : Nat}
    (chosen : Chosen q (fun _ => true) waiting id after) : after.pfc = q.pfc := by
  unfold Chosen at chosen
  split at chosen <;> first
    | rw [chosen.2]
    | (obtain ⟨_, _, _, _, _, rfl⟩ := chosen; rfl)

/-- Taking a packet from either class leaves the pause monitor unchanged. -/
theorem Picked.pfc {kept : Kept} {q after : image.SwitchQueueState} {waiting : List Seen} {i id : Nat}
    (selected : Picked kept q waiting i id after) : pfcOf after.pfc = pfcOf q.pfc := by
  unfold Picked at selected
  split at selected
  · rw [data_control selected]
  · obtain ⟨_, _, _, _, rfl⟩ := selected
    exact pfc_shortened ..

theorem trim_shortened {control : Option image.SwitchLinkControl} {port : trim.TrimQueueState} (size : U64)
    (which : trimOf control = some port) : trimOf (shortened size control) = some (shorter port size) := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> cases which <;> rfl

/-- **The service of the two classes.** In a matching idle port the selected position names the same packet.
    Only if the high FIFO is empty does the data discipline need to return the position of its chosen packet. -/
theorem Picked.trim_service {kept : Kept} {q after : image.SwitchQueueState} {waiting : List Seen} {i id : Nat}
    {port : trim.TrimQueueState} {p : TrimSpec.Port} (selected : Picked kept q waiting i id after)
    (one : kept.queues = [q]) (which : trimOf q.pfc = some port) (held : TrimProof.Holds port p)
    (idle : p.busy = none) (named : (p.high ++ p.data)[i]?.map TrimSpec.Packet.payload = some id)
    (sizes : ∀ time packet, waiting[i]? = some (some (time, packet)) →
      (p.high ++ p.data)[i]?.map TrimSpec.Packet.bytes = some packet.size_bytes.val)
    (discipline : List TrimSpec.Packet → Option Nat)
    (choice : p.high = [] → Chosen q (fun _ => true) waiting id after → discipline p.data = some i) :
    ∃ next p' x, trimOf after.pfc = some next ∧ (p.high ++ p.data)[i]? = some x ∧ x.payload = id ∧
      TrimSpec.serve discipline p = some (p', some x) ∧ TrimProof.Holds next p' ∧ next.config = port.config := by
  have count : SwitchArm.headers kept = p.high.length := by
    simpa only [SwitchArm.headers, one, high_trim, which, Option.map_some, Option.getD_some, List.length_map]
      using congrArg List.length held.order
  obtain ⟨x, pos, rfl⟩ := Option.map_eq_some_iff.mp named
  unfold Picked at selected
  rw [count] at selected
  cases first : p.high with
  | nil =>
    simp only [first, List.length_nil, ite_true] at selected
    have here : p.data[i]? = some x := by simpa only [first, List.nil_append] using pos
    refine ⟨port, { p with data := p.data.eraseIdx i, busy := some x }, x, by rw [data_control selected, which],
      here, rfl, ?_, ⟨held.order, held.bytes, held.count⟩, rfl⟩
    simp [TrimSpec.serve, idle, first, choice first selected, here]
  | cons y rest =>
    simp only [first, List.length_cons, Nat.succ_ne_zero, ite_false] at selected
    obtain ⟨rfl, time, packet, wait, rfl⟩ := selected
    have head : y = x := by simpa only [first, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] using pos
    subst y
    have size := sizes time packet wait
    rw [pos, Option.map_some] at size
    obtain ⟨id, next, p', _, _, take, spec, result, config⟩ :=
      TrimProof.serve_high discipline port p x rest packet.size_bytes held idle first (Option.some.inj size).symm
    have view := (taken_high take ⟨id, rfl⟩).2.2.1
    refine ⟨highView next, p', x, ?_, rfl, rfl, spec, ?_, config⟩
    · rw [view]; exact trim_shortened _ which
    · exact ⟨result.order, result.bytes, result.count⟩

/-- **What a switch port sends.** A service debits the class that held the packet and removes both side records. -/
def SwitchSends (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q after i id, kept.queues = [q] ∧ Picked kept q waiting i id after ∧
    input.serviceQueue[i]? = some id ∧ res.nextState.committedService = [id] ∧
    res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
    res.nextState.privateState.rest = { leaving kept waiting i with
      queues := [after], bytes := if SwitchArm.headers kept = 0 then charged kept.bytes waiting i else kept.bytes }

/-- **What the completion of a packet does to the clock of WFQ**: it is the completion of the WFQ specification. No other
    state of the port changes. -/
def SwitchEnds (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) : Prop :=
  ∃ q wfq after packet stamp, input.privateState.rest.queues = [q] ∧ q.scheduler = .WeightedFairQueue wfq ∧
    input.privateState.serving = [some (stamp, packet)] ∧
    res.nextState.privateState.rest = { input.privateState.rest with queues := [{ q with scheduler := .WeightedFairQueue after }] } ∧
    ∀ queue : List event.PayloadId, WfqSpec.complete (WfqProof.port Library.tag wfq queue (some packet.id))
        (rateOf input.privateState.rest.net q.egress_link).val a.key.time_ns.val (WfqProof.packet packet) =
      .ok (WfqProof.port Library.tag after queue none)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- The place of a packet names it. -/
theorem named_at {queue : List Nat} {i payload : Nat} (at' : queue[i]? = some payload) {x : Nat} (eq : i = queue.idxOf x) :
    payload = x := by
  subst eq
  obtain ⟨fits, same⟩ := List.getElem?_eq_some_iff.mp at'
  exact same.symm.trans (List.getElem_idxOf fits)

/-- The packet that a head of the queue serves is the choice of its discipline. -/
theorem chosen_head {kept : SwitchArm.Kept} {waiting : List Seen} {q : image.SwitchQueueState} {x : Nat}
    (one : kept.queues = [q]) (head : servesHead q = true) (found : selects kept (unpaused kept) waiting = some x) :
    Chosen q (unpaused kept) waiting x q := by
  unfold Chosen
  simp only [selects, one] at found
  cases kind : q.scheduler <;> simp only [kind, and_true] at found ⊢
  all_goals first | exact found | simp [servesHead, kind] at head

/-- The packet that a round serves is the choice of DRR or WRR. -/
theorem chosen_round {q : image.SwitchQueueState} {allowed : image.PacketDescriptor → Bool} {waiting : List Seen}
    {state : RoundSpec.State} {service : RoundSpec.Service} (head : servesHead q = false) (round : roundOf q.scheduler = some state)
    (spec : RoundSpec.choose state ((descriptors waiting).map RoundProof.packet)
      (((descriptors waiting).filter allowed).map RoundProof.packet) = .ok (some service)) :
    Chosen q allowed waiting service.selected.id { q with scheduler := installed q.scheduler service.after } := by
  unfold Chosen
  cases kind : q.scheduler <;> first
    | exact ⟨state, service, by simpa only [kind] using round, spec, rfl, by simp only⟩
    | simp [servesHead, kind] at head

/-- When the high FIFO is empty, the port follows its data discipline, moving the round of DRR and WRR. -/
theorem chosen {via : HostArm.Paths} {kept : SwitchArm.Kept} {queue : List Nat} {waiting : List Seen} {i payload : Nat}
    {q : image.SwitchQueueState} {a : Raw} (one : kept.queues = [q]) (credit : onCredit kept = false)
    (pfc : SwitchReady.paused kept = false) (picks : (disciplined via).pick kept queue waiting = some i)
    (low : SwitchArm.headers kept = 0) (at' : queue[i]? = some payload) :
    ∃ after, Chosen q (fun _ => true) waiting payload after ∧
      (disciplined via).start kept waiting i a = { leaving kept waiting i with queues := [after] } := by
  have open' : unpaused kept = fun _ => true := by
    funext d
    have none' : pfcOf q.pfc = none := by simpa [SwitchReady.paused, one] using pfc
    simp only [unpaused, one, none']; rfl
  have starts : (disciplined via).start kept = bare.start kept := by
    change (switched _).start kept = _
    rw [switched, (Policy.by_no credit).2.1, controlled, (Policy.by_no pfc).2.1]
    simp only [SwitchReady.trimmed, low, ite_true]
  rw [starts]
  simp only [disciplined, one, low, ne_eq, not_true_eq_false, ite_false] at picks
  cases head : servesHead q with
  | true =>
    simp only [head, ite_true, credit, Bool.not_false, Bool.true_or] at picks
    have : (selects kept (unpaused kept) waiting).map queue.idxOf = some i := by
      clear open' starts
      cases h : (selects kept (unpaused kept) waiting).map queue.idxOf <;> simp_all
    obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp this
    obtain rfl := named_at at' eq.symm
    refine ⟨q, open' ▸ chosen_head one head found, ?_⟩
    · have byH : byHead kept = true := by simp only [byHead, one, head]
      simp only [bare, byH, ite_true, heads, leaving, one]
  | false =>
    simp only [head, Bool.false_eq_true, ite_false] at picks
    rw [switched, (Policy.by_no credit).1, controlled, (Policy.by_no pfc).1] at picks
    have other : byHead kept = false := by simp only [byHead, one, head]
    simp only [SwitchReady.trimmed, low, ite_true, bare, other, Bool.false_eq_true, ite_false, rounds] at picks ⊢
    obtain ⟨service, turns, eq⟩ := Option.map_eq_some_iff.mp picks
    obtain rfl := named_at at' eq.symm
    refine ⟨{ q with scheduler := installed q.scheduler service.after }, ?_, by simp only [one, turns]⟩
    have found := turns
    simp only [turn, one] at found
    cases round : roundOf q.scheduler with
    | none => rw [round] at found; cases found
    | some state =>
      simp only [round] at found
      split at found
      · rename_i served spec
        subst found
        exact chosen_round head round (by simpa using spec)
      · cases found

/-- **The steps of a switch that change nothing.** -/
inductive SwitchRests (a : Raw) (input : RoleState Rows .switch) : Prop
  /-- A wake-up that finds no packet that may leave: the choice of the discipline has too few credits, or there is none. -/
  | wake (kind : a.kind = .TxReady) (none' : ∀ q id after, input.privateState.rest.queues = [q] →
      Chosen q (unpaused input.privateState.rest) input.privateState.waiting id after →
        onCredit input.privateState.rest = true ∧
          affords input.privateState.rest input.privateState.waiting (input.serviceQueue.idxOf id) = false)
  /-- The last bit of a packet has left. The discipline is not WFQ, or no packet is in service. -/
  | sent (kind : a.kind = .TxComplete) (none' : ∀ q wfq stamp packet, input.privateState.rest.queues = [q] →
      q.scheduler = .WeightedFairQueue wfq → input.privateState.serving ≠ [some (stamp, packet)])

/-- A wake-up can only find no packet when the high FIFO is empty. -/
theorem high_empty {via : HostArm.Paths} {kept : Kept} {queue : List Nat} {waiting : List Seen}
    (none' : (disciplined via).pick kept queue waiting = none) : SwitchArm.headers kept = 0 := by
  by_contra high
  simp only [disciplined, ite_eq_left high, reduceCtorEq] at none'

/-- **A port picks the choice of its discipline**, if the credits pay for it. -/
theorem picks_chosen {via : HostArm.Paths} {kept : SwitchArm.Kept} {queue : List Nat} {waiting : List Seen} {id : Nat}
    {q after : image.SwitchQueueState} (one : kept.queues = [q]) (choice : Chosen q (unpaused kept) waiting id after)
    (none' : (disciplined via).pick kept queue waiting = none) :
    onCredit kept = true ∧ affords kept waiting (queue.idxOf id) = false := by
  have low := high_empty none'
  simp only [disciplined, one, low, ne_eq, not_true_eq_false, ite_false] at none'
  cases head : servesHead q with
  | true =>
    have found : selects kept (unpaused kept) waiting = some id := by
      unfold Chosen at choice
      simp only [selects, one]
      cases kind : q.scheduler <;> simp only [kind] at choice ⊢ <;> first
        | exact choice.1
        | simp [servesHead, kind] at head
    simpa [head, found, Option.filter] using none'
  | false =>
    have other : byHead kept = false := by simp only [byHead, one, head]
    obtain ⟨state, service, round, spec, rfl⟩ : ∃ state service, roundOf q.scheduler = some state ∧
        RoundSpec.choose state ((descriptors waiting).map RoundProof.packet)
          (((descriptors waiting).filter (unpaused kept)).map RoundProof.packet) = .ok (some service) ∧ service.selected.id = id := by
      unfold Chosen at choice
      cases kind : q.scheduler <;> simp only [kind] at choice <;> first
        | (obtain ⟨state, service, round, spec, is, _⟩ := choice; exact ⟨state, service, round, spec, is⟩)
        | simp [servesHead, kind] at head
    simp only [head, Bool.false_eq_true, ite_false] at none'
    have open' (control : pfcOf q.pfc = none) : unpaused kept = fun _ => true := by
      funext d
      simp only [unpaused, one, control]; rfl
    have turns (control : pfcOf q.pfc = none) : turn kept waiting = some service := by
      rw [open' control] at spec
      simp only [turn, one, round]
      rw [show (descriptors waiting).filter (fun _ => true) = descriptors waiting by simp] at spec
      rw [spec]
    have rested : bare.pick kept queue waiting = (turn kept waiting).map fun service => queue.idxOf service.selected.id := by
      simp only [bare, other, Bool.false_eq_true, ite_false, rounds]
    cases credit : onCredit kept with
    | true =>
      have control : pfcOf q.pfc = none := by
        obtain ⟨c, paid⟩ : ∃ c, creditOf q.pfc = some c := by
          simpa only [onCredit, one, Option.isSome_iff_exists] using credit
        exact credit_alone paid
      rw [switched, (Policy.by_yes credit).1] at none'
      change (bare.pick kept queue waiting).filter _ = none at none'
      rw [rested, turns control] at none'
      simpa [Option.filter] using none'
    | false =>
      exfalso
      rw [switched, (Policy.by_no credit).1, controlled] at none'
      cases pfc : SwitchReady.paused kept with
      | false =>
        have control : pfcOf q.pfc = none := by simpa [SwitchReady.paused, one] using pfc
        rw [(Policy.by_no pfc).1] at none'
        simp only [SwitchReady.trimmed, low, ite_true, rested, turns control] at none'
        cases none'
      | true =>
        obtain ⟨p, which⟩ : ∃ p, pfcOf q.pfc = some p := by
          simpa only [SwitchReady.paused, one, Option.isSome_iff_exists] using pfc
        have open' : unpaused kept = fun d => (flowAt kept.net d.flow).all fun f =>
            openAt p.paused_by_controller (PfcControl.Admission.packetClass f d.kind) := by
          funext d; simp only [unpaused, one, which, Option.all_some]
        rw [(Policy.by_yes pfc).1, (Policy.by_no other).1] at none'
        change (openTurn kept waiting).map _ = none at none'
        rw [open'] at spec
        simp only [openTurn, one, round, which, contending, spec, Option.map_some] at none'
        cases none'

/-- The local scheduler step, before installing its state back into
    the switch. It depends only on the selected queue. -/
theorem starts_chosen {k : Kept} {line : List Seen} {ids : List Nat} {q : image.SwitchQueueState}
    {i payload : Nat} {time : Option Nat} {packet : image.PacketDescriptor}
    (one : k.queues = [q]) (plain : Plain r.HPCC k)
    (picks : (disciplined (HostArm.pathsOf r.values.chosen)).pick k ids line = some i)
    (at' : ids[i]? = some payload) (wait : line[i]? = some (some (time, packet))) (a : Raw) :
    ∃ after, Picked k q line i payload after ∧
      r.port.start .switch k line i a = { leaving k line i with
        queues := [after], bytes := if SwitchArm.headers k = 0 then charged k.bytes line i else k.bytes } := by
  obtain ⟨credit, pfc, telemetry⟩ := plain
  let via := HostArm.pathsOf r.values.chosen
  change (disciplined via).pick k ids line = some i at picks
  by_cases low : SwitchArm.headers k = 0
  · obtain ⟨after, choice, eq⟩ := chosen (a := a) one credit pfc picks low at'
    refine ⟨after, by simpa only [Picked, low, ite_true] using choice, ?_⟩
    change (counting r.HPCC (disciplined via)).start k line i a = _
    simp only [counting, telemetry, Bool.false_eq_true, ite_false, low, ite_true, eq]
    rfl
  · obtain rfl : i = 0 := by simpa only [disciplined, ite_eq_left low, Option.some.injEq, eq_comm] using picks
    refine ⟨{ q with pfc := shortened packet.size_bytes q.pfc }, ?_, ?_⟩
    · simp only [Picked, low, ite_false, true_and]
      exact ⟨time, packet, wait, rfl⟩
    · change (counting r.HPCC (disciplined via)).start k line 0 a = _
      simp only [counting, telemetry, Bool.false_eq_true, ite_false, disciplined]
      rw [switched, (Policy.by_no credit).2.1, controlled, (Policy.by_no pfc).2.1]
      simp only [SwitchReady.trimmed, low, ite_false, headersFirst, one, List.map_cons, List.map_nil, wait, Option.join_some]

/-- **A plain switch port serves the high FIFO before its data discipline**, or nothing waits and nothing changes. -/
theorem switch_sends (port : OnSpec.Port a.key.time_ns.val input) (plain : Plain r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwitchSends input res ∨ SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨q0, one⟩ := port.single
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one port.layout).mp call
  have single : p.layout = none := port.layout
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready fun q id after one choice => picks_chosen one choice none', by simp [idleFrame, Private.spend, single, spent]⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  obtain ⟨time, packet, wait, _⟩ := leaves.packet
  obtain ⟨after, choice, eq⟩ := starts_chosen (r := r) one plain picks leaves.at' wait a
  exact .inl ⟨q0, after, i, s.payload.val, one, choice, leaves.at',
    by simp only [serveFrame, Private.engage, single], rfl, eq⟩

/-- Without a packet in service a completion changes nothing. -/
theorem stepped_other {kept : SwitchArm.Kept} {serving : List Seen} {a : Raw}
    (shape : ¬∃ stamp packet, serving = [some (stamp, packet)]) : stepped kept serving a = kept := by
  unfold stepped
  split
  · exact absurd ⟨_, _, rfl⟩ shape
  · rfl

/-- Completing a link advances the local WFQ clock, independently
    of the state of any other link at this node. -/
theorem finish_clock (port : OnSpec.Port a.key.time_ns.val input)
    (ends : a.kind = .TxComplete) (busy : input.committedService = [a.payload.val])
    (effect : res.nextState.privateState.rest = stepped input.privateState.rest input.privateState.serving a) :
    SwitchEnds a input res ∨ SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨p, q, active, marks⟩ := input
  dsimp only at busy effect
  subst active
  obtain ⟨_, clock, behind, _⟩ := port
  have clock : Clock p.rest (q ++ [a.payload.val]) (p.waiting ++ p.serving) := clock
  by_cases which : ∃ q0 wfq stamp packet, p.rest.queues = [q0] ∧ q0.scheduler = .WeightedFairQueue wfq ∧ p.serving = [some (stamp, packet)]
  swap
  · refine .inr ⟨.sent ends fun q wfq stamp packet one kind serving => which ⟨q, wfq, stamp, packet, one, kind, serving⟩, ?_⟩
    rw [effect]
    rcases stepped_eq p.rest p.serving a with same | ⟨q0, wfq, after, one, kind, _⟩
    · exact same
    · refine stepped_other fun ⟨stamp, packet, serving⟩ => which ⟨q0, wfq, stamp, packet, one, kind, serving⟩
  obtain ⟨q0, wfq, stamp, packet, one, kind, serving⟩ := which
  rw [serving] at clock
  have which : wfqOf p.rest = some wfq := by simp only [wfqOf, one, kind]
  have meets := clock.meets_spec which (behind wfq which)
  obtain ⟨after, same⟩ : ∃ after, stepped p.rest [some (stamp, packet)] a =
      { p.rest with queues := [{ q0 with scheduler := .WeightedFairQueue after }] } := by
    rcases stepped_eq p.rest [some (stamp, packet)] a with same | ⟨q1, _, after, one', _, same⟩
    · refine ⟨wfq, same.trans ?_⟩
      rw [show ({ q0 with scheduler := .WeightedFairQueue wfq } : image.SwitchQueueState) = q0 by rw [← kind], ← one]
      rfl
    · obtain rfl := List.singleton_inj.mp (one'.symm.trans one)
      exact ⟨after, same⟩
  refine .inl ⟨q0, wfq, after, packet, stamp, one, kind, serving, ?_, fun queue => ?_⟩
  · rw [effect, serving, same]
  · obtain ⟨q', after', one', now', spec⟩ := meets queue
    obtain rfl := List.singleton_inj.mp (one'.symm.trans one)
    rw [same] at now'
    obtain rfl : after = after' := Option.some.inj now'
    exact spec

/-- **Each completion at a switch port is the one of WFQ**, or the port has another discipline and nothing changes. -/
theorem switch_ends {disc : Discipline (Role HostArm.Kept)} (port : OnSpec.Port a.key.time_ns.val input)
    (call : Completes r.image (ports disc) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwitchEnds a input res ∨ SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  replace call := (Completes.one port.layout).mp call
  obtain ⟨p, q, marks, next, reserve, _, _, ends, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
  exact finish_clock port ends rfl rfl

end DispatchProof.OnSpec
