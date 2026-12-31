import Proof.Dispatch.OnSpec.NsccPlace

/-! # The selected stage and all other stages -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}

/-- Everything a host plan must preserve, including its waiting ACKs.
    `h` is the state before the event, even in the middle of a list of
    starts. At most one start can affect this flow. -/
def Progress (p : Pair) (stop time : Nat) (u : MachineState Rows) (node : NodeDescriptor) (h : Book)
    (sel : Option HostSelectiveRoceState) (gens : List image.FlowGeneratorState) (stages : Records) (w : List Seen) : Prop :=
  ∃ h', Change p stop time node h h' ∧
    (node = p.source → Sender p stop u h' sel gens stages) ∧ Peer p h'.copies sel ∧ Queued p u h'.copies w

variable {stop : Nat} {now : U64} {host : event.NodeId} {net : image.SimulationImage}
    {t t' : Tables} {ms : List Begun} {i : Nat} {s : image.CollectiveStage}
    {next : U64} {port port' : TcpBurst.Port} {b : Begun}

/-- A burst at launch is made entirely by a TCP sender. -/
theorem Queued.line {H : Nscc.Sent} {time : U64} : ∀ {ds : List image.PacketDescriptor} {l : List Nat × List Seen},
    Queued p u H l.2 → (∀ d ∈ ds, Waits p u H d) → Queued p u H (HostArm.line time l ds).2
  | [], _, old, _ => old
  | d :: ds, l, old, made => by
    refine Queued.line (ds := ds) (l := enter time l d) (fun time pkt mem => ?_) fun pkt mem => made pkt (List.mem_cons_of_mem _ mem)
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
    · cases eq; exact made d List.mem_cons_self
    · exact old time pkt mem

theorem previous (start : Launches net host now sel g s next port b port') :
    b.sender.flow = g.flow ∧ (QueuePair b.sender → QueuePair g) := by
  cases start with
  | timer => exact ⟨rfl, id⟩
  | falcon => exact ⟨rfl, fun pair => by rcases pair with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> cases k⟩
  | pair starts _ flow =>
    refine ⟨flow, fun _ => ?_⟩
    cases starts with
    | goBackN kind | selective kind => exact .inl ⟨_, kind⟩
    | hpcc kind => exact .inr (.inl ⟨_, kind⟩)
  | sack _ _ _ began => exact ⟨began.flow, fun pair => absurd pair (Sourced.tcp (g := g) began.kind').other⟩
  | paced _ kind' flow => exact ⟨flow, fun pair => absurd pair (Sourced.tcp (g := g) kind').other⟩
  | window => exact ⟨rfl, fun pair => absurd pair (Sourced.tcp (g := g) rfl).other⟩

theorem Located.previous (loc : Located p node (gens.set i b.sender)) (at' : gens[i]? = some g)
    (start : Launches net host now sel g s next port b port') : Located p node gens := by
  obtain ⟨same, pair⟩ := Nscc.previous start
  constructor
  · intro j g' was flow
    by_cases eq : i = j
    · subst j
      cases at'.symm.trans was
      obtain ⟨source, pos, is⟩ := loc.unique (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (same.trans flow)
      exact ⟨source, pos, pair is⟩
    exact loc.unique (by rw [List.getElem?_set_ne eq, was]) flow
  · intro here
    obtain ⟨g', there, own⟩ := loc.has here
    rcases at_place at' there with ⟨eq, rfl⟩ | ⟨_, was⟩
    · subst i; exact ⟨g, at', same.symm.trans own⟩
    exact ⟨g', was, own⟩

theorem Located.launches (loc : Located p node t'.senders) (all : Launched net host now sel t ms t') :
    Located p node t.senders := by
  induction all with
  | done => exact loc
  | more _ at' _ start _ _ ih => exact (ih loc).previous at' start

theorem Located.fed {side flow action} (loc : Located p node t'.senders) (all : Feeds net host now sel side flow action t ms t') :
    Located p node t.senders := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | starts⟩ := all
  · exact loc
  · have before := loc.launches starts; exact before

/-- The concrete call that initialized the controller is also the call
    that made this sender and its first tick. -/
theorem launch_roce (start : Launches net host now sel g s next port b port') {r : image.RoceGenerator}
    (kind : g.kind = .Roce r) {before} (update : StartsTable g host now before sel') :
    b.sender.flow = g.flow ∧ ∃ child, scalar.stage.start_roce g before host now = ok (child, b.sender, sel') := by
  refine ⟨(previous start).1, ?_⟩
  cases start with
  | timer is => simp [StageProof.classify, kind] at is
  | falcon h => cases kind.symm.trans h
  | window tcp => cases kind.symm.trans tcp
  | sack _ _ _ began => cases kind.symm.trans began.kind
  | paced tcp => cases kind.symm.trans tcp
  | pair _ _ _ _ tick =>
    obtain ⟨child, _, run⟩ := update
    cases same ((start_tick run).symm.trans tick)
    exact ⟨_, run⟩

/-- One release. The index test and the flow test agree, even if there
    are several starts at the same time. -/
theorem Progress.launch
    (old : Progress p stop now.val u node h t.pairs t.senders t.stages t.port.queue.2)
    (later : Since u now.val) (loc : Located p node t.senders)
    (first : StageSpec.First (Eligible t) (some i)) (at' : t.senders[i]? = some g)
    (stage : t.stages[i]? = some (some s)) (start : Launches net host now sel g s t.next t.port b port')
    (update : StartsTable g host now t.pairs sel') :
    Progress p stop now.val u node h sel' (t.senders.set i b.sender) (t.stages.set i (some (started s))) port'.queue.2 := by
  obtain ⟨h', change, sender, receiver, queue⟩ := old
  obtain ⟨same, other, _⟩ := update.keeps
  have hears := receiver.kept same.receivers (same.received _)
  have queued : Queued p u h'.copies port'.queue.2 := by
    obtain ⟨eq, own⟩ := start.queued.1
    rw [eq]
    refine queue.line fun d mem flow => ?_
    obtain ⟨named, x, kind⟩ := own d mem
    exact absurd (named.symm.trans flow) (loc.tcps i g x at' kind)
  by_cases own : g.flow = p.flow
  · obtain ⟨home, rfl, _⟩ := loc.unique at' own
    obtain ⟨_, r, record, control, there, flow, kind, recd, ctrl, _, _, phase⟩ := sender home
    cases there.symm.trans at'
    cases phase with
    | active on => exact absurd ⟨_, stage, first_off first stage⟩ on
    | sleeping _ ready =>
      cases change.rule.to_sleep
      obtain ⟨named, _, call⟩ := launch_roce start kind update
      obtain ⟨r', n', kind', ctrl', c, k, known⟩ := ready.begins recd ctrl call
      refine ⟨_, ⟨.start, fun ne => absurd home ne⟩, fun _ => ?_, hears, queued⟩
      refine ⟨_, r', record, n', List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, named.trans flow, kind',
        ?_, ?_, c, k, .active ?_ known (.inl later)⟩
      · rw [named]; exact (same.record _).trans recd
      · rw [named]; exact ctrl'
      · rintro ⟨_, is, off⟩
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stage).1] at is
        cases is; cases off
  · refine ⟨_, change, fun home => ?_, hears, queued⟩
    have ne : i ≠ p.place := by
      rintro rfl
      obtain ⟨_, there, flow⟩ := loc.has home
      cases at'.symm.trans there
      exact own flow
    refine (sender home).retain ?_ (same.record _) (other _ (Ne.symm own)) ?_
    · intro _ _ there _; rw [List.getElem?_set_ne ne, there]
    · unfold OnSpec.Dormant; rw [List.getElem?_set_ne ne]

theorem Progress.launches (old : Progress p stop now.val u node h t.pairs t.senders t.stages t.port.queue.2)
    (later : Since u now.val) (loc : Located p node t'.senders) (all : Launched net host now sel t ms t') :
    Progress p stop now.val u node h t'.pairs t'.senders t'.stages t'.port.queue.2 := by
  induction all with
  | done => exact old
  | more first at' stage start update rest ih =>
    have prev := (loc.launches rest).previous at' start
    exact ih (old.launch later prev first at' stage start update) loc

/-- Counting predecessors changes the unmet dependencies, never the
    activation bit. Only the subsequent launches can open a gate. -/
theorem Progress.fed {side flow action}
    (old : Progress p stop now.val u node h t.pairs t.senders t.stages t.port.queue.2)
    (later : Since u now.val) (loc : Located p node t'.senders)
    (all : Feeds net host now sel side flow action t ms t') :
    Progress p stop now.val u node h t'.pairs t'.senders t'.stages t'.port.queue.2 := by
  obtain ⟨stages, count, how⟩ := all
  have gates : OnSpec.Dormant stages p.place ↔ OnSpec.Dormant t.stages p.place := by
    constructor
    · rintro ⟨_, at', off⟩
      obtain ⟨s, was, _⟩ := planned_back count.planned at'
      obtain ⟨_, there, live, _⟩ := count.counts _ s was
      cases at'.symm.trans there
      exact ⟨s, was, live.symm.trans off⟩
    · rintro ⟨s, was, off⟩
      obtain ⟨s', there, live, _⟩ := count.counts _ s was
      exact ⟨s', there, live.trans off⟩
  have mid : Progress p stop now.val u node h t.pairs t.senders stages t.port.queue.2 := by
    obtain ⟨_, change, sender, receiver, queue⟩ := old
    exact ⟨_, change, fun here => (sender here).retain (fun _ _ at' _ => at') rfl rfl gates, receiver, queue⟩
  rcases how with ⟨_, _, rfl⟩ | starts
  · exact mid
  · exact Progress.launches (t := {t with stages := stages}) mid later loc starts

end DispatchProof.OnSpec.Nscc
