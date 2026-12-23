import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.Occurs

/-! # The disciplines of a switch port

A wake-up of an idle port serves the packet that the specification of the discipline selects: FIFO, static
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

/-- **What a switch port sends.** The packet leaves the queue, and its bytes leave the byte counter of the queue. -/
def SwitchSends (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) : Prop :=
  ∃ q after i id, input.privateState.rest.queues = [q] ∧ Chosen q (fun _ => true) input.privateState.waiting id after ∧
    input.serviceQueue[i]? = some id ∧ res.nextState.committedService = [id] ∧
    res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
    res.nextState.privateState.rest = { leaving input.privateState.rest input.privateState.waiting i with queues := [after] }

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
    | exact ⟨state, service, by simpa only [kind] using round, spec, rfl, by simp only [kind]⟩
    | simp [servesHead, kind] at head

/-- The packet that a plain port picks is the choice of its discipline, and the start moves the round of DRR and WRR. -/
theorem chosen {via : HostArm.Paths} {kept : SwitchArm.Kept} {queue : List Nat} {waiting : List Seen} {i payload : Nat}
    {q : image.SwitchQueueState} {a : Raw} (one : kept.queues = [q]) (credit : onCredit kept = false)
    (pfc : SwitchReady.paused kept = false) (picks : (disciplined via).pick kept queue waiting = some i)
    (at' : queue[i]? = some payload) :
    ∃ after, Chosen q (fun _ => true) waiting payload after ∧
      (disciplined via).start kept waiting i a = { leaving kept waiting i with queues := [after] } := by
  have open' : unpaused kept = fun _ => true := by
    funext d
    have none' : pfcOf q.pfc = none := by simpa [SwitchReady.paused, one] using pfc
    simp only [unpaused, one, none']; rfl
  have starts : (disciplined via).start kept = bare.start kept := by
    change (switched _).start kept = _
    rw [switched, (Policy.by_no credit).2.1, controlled, (Policy.by_no pfc).2.1]
  rw [starts]
  simp only [disciplined, one] at picks
  cases head : servesHead q with
  | true =>
    simp only [head, ite_true, credit, Bool.not_false, Bool.true_or] at picks
    have : (selects kept (unpaused kept) waiting).map queue.idxOf = some i := by
      clear open' starts
      cases h : (selects kept (unpaused kept) waiting).map queue.idxOf <;> simp_all
    obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp this
    obtain rfl := named_at at' eq.symm
    refine ⟨q, open' ▸ chosen_head one head found, ?_⟩
    · clear open' starts
      obtain ⟨_, _, _, _, _, _, _, _⟩ := kept
      simp only at one
      subst one
      simp [bare, byHead, head, heads, leaving]
  | false =>
    simp only [head, Bool.false_eq_true, ite_false] at picks
    rw [switched, (Policy.by_no credit).1, controlled, (Policy.by_no pfc).1] at picks
    have other : byHead kept = false := by simp only [byHead, one, head]
    simp only [bare, other, Bool.false_eq_true, ite_false, rounds] at picks ⊢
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

/-- **Each packet that a plain switch port sends is the choice of its discipline**, or nothing waits and nothing changes. -/
theorem switch_sends (port : OnSpec.Port a.key.time_ns.val input) (plain : Plain r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwitchSends input res ∨ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨credit, pfc, telemetry⟩ := plain
  obtain ⟨q0, one⟩ := port.single
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
  split at pick
  · obtain ⟨_, rfl⟩ := pick; exact .inr rfl
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  obtain ⟨after, chosen, eq⟩ := chosen (via := HostArm.pathsOf r.values.chosen) (a := a) one credit pfc picks leaves.at'
  refine .inl ⟨q0, after, i, s.payload.val, one, chosen, leaves.at', rfl, rfl, ?_⟩
  change (counting r.HPCC (disciplined _)).start p.rest p.waiting i a = _
  rw [← eq]
  simp only [counting, telemetry, Bool.false_eq_true, ite_false]

/-- Without a packet in service a completion changes nothing. -/
theorem stepped_other {kept : SwitchArm.Kept} {serving : List Seen} {a : Raw}
    (shape : ¬∃ stamp packet, serving = [some (stamp, packet)]) : stepped kept serving a = kept := by
  unfold stepped
  split
  · exact absurd ⟨_, _, rfl⟩ shape
  · rfl

/-- **Each completion at a switch port is the one of WFQ**, or the port has another discipline and nothing changes. -/
theorem switch_ends {disc : Discipline (Role HostArm.Kept)} (port : OnSpec.Port a.key.time_ns.val input)
    (call : Completes r.image (ports disc) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwitchEnds a input res ∨ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨_, clock, behind, _⟩ := port
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
  have clock : Clock p.rest (q ++ [a.payload.val]) (p.waiting ++ p.serving) := clock
  rcases stepped_eq p.rest p.serving a with same | ⟨q0, wfq, after, one, kind, same⟩
  · exact .inr same
  by_cases shape : ∃ stamp packet, p.serving = [some (stamp, packet)]
  swap
  · exact .inr (stepped_other shape)
  obtain ⟨stamp, packet, serving⟩ := shape
  rw [serving] at clock same
  have which : wfqOf p.rest = some wfq := by simp only [wfqOf, one, kind]
  refine .inl ⟨q0, wfq, after, packet, stamp, one, kind, serving, ?_, fun queue => ?_⟩
  · change stepped p.rest p.serving a = _
    rw [serving, same]
  · obtain ⟨q', after', one', now', spec⟩ := clock.meets_spec which (behind wfq which) queue
    obtain rfl := List.singleton_inj.mp (one'.symm.trans one)
    rw [same] at now'
    obtain rfl : after = after' := Option.some.inj now'
    exact spec

end DispatchProof.OnSpec
