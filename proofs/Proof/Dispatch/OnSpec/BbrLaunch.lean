import Proof.Dispatch.OnSpec.BbrTurn
import Proof.Dispatch.OnSpec.NsccLaunch

/-! # The start of a flow with BBR by its stage, and the starts of all others -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SackSpec (Segment)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {f : Frame Rows} {b b' : Book} {κ : Cause}
  {node : NodeDescriptor} {gens gens' : List image.FlowGeneratorState} {o o' : Scores} {stages stages' : Records} {now : U64}
  {rows : Nat → Option image.SackReply} {w w₀ : List Seen}

/-! ## Parts of an event that are not steps of the flow -/

/-- Everything that the steps of the flow read of its sender. -/
def Alike (g g' : image.FlowGeneratorState) : Prop := g'.flow = g.flow ∧ g'.kind = g.kind ∧ g'.next_emission = g.next_emission

/-- The sender at the position of the flow is the same, but for its statistics. -/
def Stays (p : Flow) (gens gens' : List image.FlowGeneratorState) : Prop :=
  ∀ g, gens[p.place]? = some g → ∃ g', gens'[p.place]? = some g' ∧ Alike g g'

theorem Stays.refl : Stays p gens gens := fun g at' => ⟨g, at', rfl, rfl, rfl⟩

theorem Stays.set {i : Nat} {g' : image.FlowGeneratorState} (ne : i ≠ p.place) : Stays p gens (gens.set i g') :=
  fun g at' => ⟨g, by rw [List.getElem?_set_ne ne, at'], rfl, rfl, rfl⟩

theorem Stays.put {v : alloc.vec.Vec image.FlowGeneratorState} {i : Usize} {g' : image.FlowGeneratorState} (ne : i.val ≠ p.place) :
    Stays p v.val (v.set i g').val := by
  rw [alloc.vec.Vec.set_val_eq]; exact .set ne

theorem Sends.retain (old : Sends p m b gens o stages) (sender : Stays p gens gens')
    (rows : Aside p.flow o o') (gate : OnSpec.Dormant stages' p.place ↔ OnSpec.Dormant stages p.place) : Sends p m b gens' o' stages' := by
  obtain ⟨g, t, k, r, at', flow, kind, board, row, token, mss, total, phase⟩ := old
  obtain ⟨g', there, flow', kind', next⟩ := sender g at'
  refine ⟨g', t, k, r, there, flow'.trans flow, kind'.trans kind, rows.board.trans board, rows.row.trans row, token, mss, total, ?_⟩
  cases phase with
  | asleep ready seed key rtt off => exact .asleep (ready.same rfl rfl rfl) seed key rtt fun c => by rw [next]; exact off (gate.mp c)
  | running on at_ => exact .running (fun c => on (gate.mp c)) ⟨at_.known.same rfl rfl rfl, at_.event, at_.since, by rw [next]; exact at_.sent⟩

/-- **A part of the event that is no step of the flow.** The queue can get packets of other flows, or answers. -/
theorem Progress.keeps {asks more : List scalar.ChildEmission} {l : List Nat × List Seen} {ds : List image.PacketDescriptor} (old : Progress p now.val κ u node b w₀ gens o stages rows l.2 asks)
    (sender : node = p.source → Stays p gens gens') (tables : node = p.source → Aside p.flow o o')
    (gate : node = p.source → (OnSpec.Dormant stages' p.place ↔ OnSpec.Dormant stages p.place)) (off : ∀ d ∈ ds, d.flow ≠ p.flow)
    (calm : node = p.source → ∀ op ∈ more, Calm p op) :
    Progress p now.val κ u node b w₀ gens' o' stages' rows (HostArm.line now l ds).2 (asks ++ more) := by
  obtain ⟨b', out, rule, away, quiet, told⟩ := old
  refine ⟨b', out, rule, away, fun home sleeps op mem => (List.mem_append.mp mem).elim (quiet home sleeps op) (calm home op), fun on => ?_⟩
  obtain ⟨sends, queue, sent⟩ := told on
  exact ⟨fun home => (sends home).retain (sender home) (tables home) (gate home), queue.line fun d mem _ => .foreign (off d mem),
    fun home => (sent home).line fun d mem is => off d mem (mine_iff.mp is).1⟩

/-! ## The step of the flow -/

/-- A packet of a step of the flow. -/
theorem travels {out : List Segment} {ds : List image.PacketDescriptor} {time : Nat} (bears : List.Forall₂ (Bears p time) out ds)
    (whole : ∀ x ∈ out, Piece p.mss p.total x.start (x.start + x.size)) {awake : Prop} (on : awake) :
    ∀ d ∈ ds, ∀ row, Travels p awake d row := by
  induction bears with
  | nil => intro d mem; cases mem
  | @cons x d _ _ one _ ih =>
    intro d' mem row
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨_, _, size, h, kind, first, _⟩ := one
      intro _ _
      refine ⟨on, ?_⟩
      rw [kind]
      change Piece _ _ h.sequence.val (h.sequence.val + d'.size_bytes.val)
      rw [first, size]
      exact whole x List.mem_cons_self
    · exact ih (fun x mem => whole x (List.mem_cons_of_mem _ mem)) d' mem row

/-- **A step of the flow is the first part of an event that changes the book.** -/
theorem Turned.progress {asks : List scalar.ChildEmission} {host' : image.HostState} {l : List Nat × List Seen} {ds : List image.PacketDescriptor} {old : Book}
    (turn : Turned p now.val κ u old gens' host' stages' ds) (same : b = old) (home : node = p.source) (queue : old ≠ .over → Queued p old.awake rows l.2)
    (sent : old ≠ .over → Sent p now.val w₀ [] l.2) :
    Progress p now.val κ u node b w₀ gens' (scores host'.tcp_receivers) stages' rows (HostArm.line now l ds).2 asks := by
  subst same
  obtain ⟨b', out, rule, told⟩ := turn
  refine ⟨b', out, rule, fun off => absurd home off, fun _ sleeps => ?_, fun on => ?_⟩
  · have awake := (told (by rw [sleeps]; exact nofun)).1
    rw [sleeps] at awake; exact awake.elim
  obtain ⟨awake, sends, bears, whole⟩ := told on
  have was := rule.over on
  exact ⟨fun _ => sends, ((queue was).later (rule.awake on)).line (travels bears whole awake), fun _ => (sent was).made bears⟩

/-! ## One start -/

variable {host : event.NodeId} {net : image.SimulationImage} {t t' : Tables} {ms : List Begun} {i : Nat} {g : image.FlowGeneratorState}
  {s : image.CollectiveStage} {next : U64} {port port' : TcpBurst.Port} {begun : Begun} {sel sel' : Option roce_selective.HostSelectiveRoceState}

theorem Located.previous (loc : Located p node (gens.set i begun.sender)) (at' : gens[i]? = some g)
    (start : Launches net host now sel g s next port begun port') : Located p node gens := by
  have same := (Nscc.previous start).1
  have back := start.queued.2
  constructor
  · intro j g' was flow
    by_cases eq : i = j
    · subst j
      cases at'.symm.trans was
      obtain ⟨source, pos, t, kind⟩ := loc.unique (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (same.trans flow)
      exact ⟨source, pos, (back t kind).2⟩
    exact loc.unique (by rw [List.getElem?_set_ne eq, was]) flow
  · intro here
    obtain ⟨g', there, own⟩ := loc.has here
    rcases at_place at' there with ⟨eq, rfl⟩ | ⟨_, was⟩
    · subst i; exact ⟨g, at', same.symm.trans own⟩
    exact ⟨g', was, own⟩

theorem Located.launches (loc : Located p node t'.senders) (all : Launched net host now sel t ms t') : Located p node t.senders := by
  induction all with
  | done => exact loc
  | more _ at' _ start _ _ ih => exact (ih loc).previous at' start

theorem Located.fed {side flow action} (loc : Located p node t'.senders) (all : Feeds net host now sel side flow action t ms t') :
    Located p node t.senders := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | starts⟩ := all
  · exact loc
  · have before := loc.launches starts; exact before

/-- A start of another sender reads and writes its own rows. -/
theorem launch_aside (start : Launches net host now sel g s next port begun port') (off : g.flow ≠ p.flow) : Aside p.flow port.boards port'.boards := by
  cases start with
  | timer | pair | falcon => exact .refl
  | window _ _ _ _ _ _ _ _ _ _ _ _ keeps => rw [keeps]; exact .refl
  | sack _ _ _ began =>
    have run := began.alone
    simpa [TcpTimeout.lone] using sack_aside run off
  | paced _ _ _ _ _ steps => simpa [TcpTimeout.lone] using start_aside steps off

/-- **What keeps the packet of the departure events of the flow for this flow**: no queue pair of the host has it, no other sender with BBR, and
    the host does not give it to a new packet. -/
structure Safe (p : Flow) (host nodes : Nat) (t : Tables) : Prop where
  pairs : ∀ g ∈ t.senders, ∀ token, tokenIn (fixedOf g) = some token → token ≠ p.token
  departs : ∀ k ∈ tickersOf t.port.boards, k.2 = p.token → k.1 = p.flow
  spent : Spent host nodes t.next.val p.token.val

private theorem tcp_tokenless {g : image.FlowGeneratorState} {q : image.TcpGenerator} (kind : g.kind = .Tcp q) : tokenIn (fixedOf g) = none := by
  unfold fixedOf; rw [kind]; rfl

/-- The card names the packet of the timers of a pair. -/
theorem card_token {g : image.FlowGeneratorState} {token : event.PayloadId} (is : scalar.card.token g = ok (some token)) :
    tokenIn (fixedOf g) = some token := by
  unfold scalar.card.token at is
  unfold fixedOf
  cases kind : g.kind <;> rw [kind] at is <;> cases same is <;> rfl

/-- A start keeps the timer packet of its sender. -/
theorem launch_token (start : Launches net host now sel g s next port begun port') : tokenIn (fixedOf begun.sender) = tokenIn (fixedOf g) := by
  cases start with
  | timer => rfl
  | falcon kind => unfold fixedOf startingFalcon; rw [kind]
  | pair _ _ _ _ run =>
    unfold startTick scalar.stage.start_roce at run
    unfold fixedOf
    cases kind : g.kind <;> simp only [kind, scalar.selective.find_sender_mut, bind_ok, uncurry] at run <;> cases same run <;> simp only [kind] <;> rfl
  | window kind => rw [tcp_tokenless kind]; exact tcp_tokenless rfl
  | sack _ _ _ began => rw [tcp_tokenless began.kind]; exact tcp_tokenless began.kind'
  | paced kind kind' => rw [tcp_tokenless kind]; exact tcp_tokenless kind'

/-- A start keeps the senders with BBR and the packets of their departure events. -/
theorem launch_tickers (start : Launches net host now sel g s next port begun port') : tickersOf port'.boards = tickersOf port.boards := by
  cases start with
  | timer | pair | falcon => rfl
  | window _ _ _ _ _ _ _ _ _ _ _ _ keeps => rw [keeps]
  | @sack _ next' g' _ _ _ _ _ _ port'' _ _ _ began =>
    obtain ⟨table, senders, _, _, _, mode, _, frame⟩ := began.frame
    have before : scores (TcpTimeout.lone g next port.sourced port.boards).tcp_receivers = some ⟨table.senders, table.bbr⟩ := by rw [mode]; rfl
    have after : scores (TcpTimeout.lone g' next' port'.sourced port'.boards).tcp_receivers = some ⟨senders, table.bbr⟩ := by rw [frame]; rfl
    simp only [TcpTimeout.lone, scores_scored] at before after
    rw [before, after]; rfl
  | paced kind _ _ _ _ steps _ _ _ _ _ _ flight => exact (BbrCall.start_tickers rfl kind flight steps).1

/-- **A start of another sender** asks for no departure event of the flow. -/
theorem launch_calm (start : Launches net host now sel g s next port begun port')
    (pairs : ∀ token, tokenIn (fixedOf g) = some token → token ≠ p.token) (departs : ∀ k ∈ tickersOf port.boards, k.2 = p.token → k.1 = p.flow)
    (spent : Spent host.val net.nodes.val.length next.val p.token.val) (off : g.flow ≠ p.flow) : ∀ op ∈ begun.ops, Calm p op := by
  intro op mem
  have ring : ∀ {timer ready}, op ∈ ringing host now timer ready → Calm p op := by
    intro timer ready inside
    cases timer <;> cases ready <;> simp [ringing] at inside <;> (try rcases inside with rfl | rfl) <;> (try subst inside) <;> exact nofun
  have shown : ∀ {timer ready} {tick : Option (event.PayloadId × U64)},
      op ∈ ringing host now timer ready ++ (tick.map fun k => TcpBurst.ticking host k).toList → (∀ k ∈ tick, k.1 ≠ p.token) → Calm p op := by
    intro timer ready tick inside other
    rcases List.mem_append.mp inside with inside | inside
    · exact ring inside
    · obtain ⟨k, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      exact fun _ => other k is
  cases start with
  | @timer t r start next' is spec does =>
    obtain ⟨x, eq, cursor, status, due, token, asks⟩ := does
    cases eq
    unfold StageSpec.start at spec
    simp only at spec
    split at spec
    · cases spec
    split at spec
    · cases spec
    cases spec
    unfold StageSpec.release at token asks
    simp only at token asks
    unfold Begun.ops Begun.op at mem
    cases ask : start.request with
    | none => rw [ask] at mem; simp at mem
    | some q =>
      obtain ⟨q, child⟩ := q
      rw [ask] at mem asks
      simp only [Option.map_some, Option.toList_some, List.nil_append, List.mem_singleton] at mem
      subst mem
      intro _ here
      by_cases early : now.val + (StageProof.timer t).waitNs ≤ net.stop_time_ns.val <;> simp only [early, ite_true, ite_false] at token asks
      · refine spent next.val le_rfl ?_
        rw [← here, asks.2.2.1]; exact token
      · cases asks.1
  | falcon kind =>
    obtain rfl : op = _ := by simpa [Begun.ops, Begun.op] using mem
    exact fun _ => pairs _ (by unfold fixedOf; rw [kind]; rfl)
  | pair _ _ _ owned =>
    obtain rfl : op = _ := by simpa [Begun.ops, Begun.op] using mem
    exact fun _ => pairs _ (card_token owned)
  | window => exact shown (tick := none) (by simpa [Begun.ops, Begun.op, windowOf] using mem) (by simp)
  | sack => exact shown (tick := none) (by simpa [Begun.ops, Begun.op, windowOf] using mem) (by simp)
  | paced kind _ _ _ _ steps leaves _ _ _ _ _ flight =>
    refine shown (by simpa [Begun.ops, Begun.op, windowOf, Function.comp_def] using mem) fun k is same => ?_
    have has := (BbrCall.start_tickers rfl kind flight steps).2 (TcpBurst.ticking host k) (by rw [leaves, is]; rfl)
    exact off (departs _ has same)

theorem Safe.launch (safe : Safe p host.val net.nodes.val.length t) (at' : t.senders[i]? = some g)
    (start : Launches net host now sel g s t.next t.port begun port') {pairs' : Option roce_selective.HostSelectiveRoceState} :
    Safe p host.val net.nodes.val.length ⟨t.senders.set i begun.sender, t.stages.set i (some (started s)), begun.next, port', pairs'⟩ where
  pairs g' mem token is := by
    rcases List.mem_or_eq_of_mem_set mem with was | rfl
    · exact safe.pairs g' was token is
    · exact safe.pairs g (List.mem_of_getElem? at') token ((launch_token start) ▸ is)
  departs k mem := safe.departs k (launch_tickers start ▸ mem)
  spent q above := safe.spent q (start.numbered.1.trans above)

/-- **One start of a list of starts.** -/
theorem Progress.launch {asks : List scalar.ChildEmission} (old : Progress p now.val κ u node b w₀ t.senders t.port.boards t.stages rows t.port.queue.2 asks)
    (safe : node = p.source → Safe p host.val net.nodes.val.length t)
    (cross : Crossing run m f u) (time : f.parent.key.timeNs = now.val) (named : node = p.source → host.val = p.source.id)
    (loc : Located p node t.senders) (first : StageSpec.First (Eligible t) (some i)) (at' : t.senders[i]? = some g)
    (stage : t.stages[i]? = some (some s)) (start : Launches net host now sel g s t.next t.port begun port')
    (ops : ∀ op ∈ begun.ops, Arises u op) :
    Progress p now.val κ u node b w₀ (t.senders.set i begun.sender) port'.boards (t.stages.set i (some (started s))) rows port'.queue.2 (asks ++ begun.ops) := by
  obtain ⟨eq, made⟩ := start.queued.1
  by_cases own : g.flow = p.flow
  swap
  · have ne : node = p.source → i ≠ p.place := by
      rintro home rfl
      obtain ⟨_, there, flow⟩ := loc.has home
      cases at'.symm.trans there
      exact own flow
    rw [eq]
    refine old.keeps (fun home => .set (ne home)) (fun _ => launch_aside start own) (fun home => ?_)
      (fun d mem => by rw [(made d mem).1]; exact own)
      fun home => launch_calm start ((safe home).pairs g (List.mem_of_getElem? at')) (safe home).departs (safe home).spent own
    unfold OnSpec.Dormant; rw [List.getElem?_set_ne (ne home)]
  obtain ⟨home, rfl, _⟩ := loc.unique at' own
  have gone : ¬OnSpec.Dormant (t.stages.set p.place (some (started s))) p.place := by
    rintro ⟨_, is, off⟩
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stage).1] at is
    cases is; cases off
  obtain ⟨b₁, out, rule, away, _, told⟩ := old
  by_cases on : b₁ = .over
  · subst on
    exact ⟨_, out, rule, away, fun _ is => (by cases is), fun no => absurd rfl no⟩
  obtain ⟨sends, queue, sent⟩ := told on
  have sends := sends home
  obtain ⟨g₀, t₀, k, r, there, flow, kind, board, row, token, mss, total, phase⟩ := sends
  cases there.symm.trans at'
  cases phase with
  | running started_ _ => exact (started_ ⟨_, stage, first_off first stage⟩).elim
  | asleep ready seed key rtt gate =>
  obtain ⟨rfl, rfl, rfl⟩ := rule.asleep
  have has : WithBbr t.port.boards g.flow := by rw [own]; exact rowOf.on row
  cases start with
  | timer is => rw [kind] at is; simp [StageProof.classify] at is
  | falcon h => cases kind.symm.trans h
  | pair starts =>
    cases starts with
    | goBackN is | selective is => cases kind.symm.trans is
    | hpcc is => cases kind.symm.trans is
  | window _ _ _ _ _ _ _ _ _ _ free => exact absurd has free
  | sack _ free => exact absurd has free
  | @paced q _ nodes next' g' step token' tick port' kind₁ kind' flow' _ _ steps departs queue' =>
  obtain ⟨a, w, gen, tcp⟩ := BbrCall.at_of_ran (gen := g) (g := q) (by rfl) rfl kind₁ steps
  subst gen tcp
  obtain ⟨own', row'⟩ := at_rows w
  simp only [TcpTimeout.lone, scores_scored, own] at own' row'
  obtain rfl := Option.some.inj (own'.symm.trans board)
  obtain rfl := Option.some.inj (row'.symm.trans row)
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (w.kind.symm.trans kind)
  have turn := starts (p := p) (.inl rfl) (first := []) (gens' := t.senders.set p.place g') (stages := t.stages.set p.place (some (started s)))
    (ready.same (a' := a) rfl rfl rfl) token mss total seed key rtt cross time own (named home) w steps
    (fun c mem => ops c (by
      rw [departs] at mem
      obtain ⟨e, is, rfl⟩ := Option.map_eq_some_iff.mp mem
      rw [is]
      simp [Begun.ops, Begun.op, windowOf])) .nil
    (fun o' is => by
      have is : some g' = some o'.gen := is
      rw [← is]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) gone
  rw [queue']
  have done := turn.progress (asks := asks ++ Begun.ops (windowOf host a.gen.flow now g' next' step.plan.packets.val step.plan.timer token' tick)) (b := .asleep) (node := node) (l := t.port.queue) (rows := rows) (w₀ := w₀) rfl home (fun _ => queue)
    (fun _ => sent home)
  simpa [TcpTimeout.lone, windowOf] using done

theorem Progress.launches {asks : List scalar.ChildEmission}
    (old : Progress p now.val κ u node b w₀ t.senders t.port.boards t.stages rows t.port.queue.2 asks) (safe : node = p.source → Safe p host.val net.nodes.val.length t)
    (cross : Crossing run m f u) (time : f.parent.key.timeNs = now.val) (named : node = p.source → host.val = p.source.id)
    (loc : Located p node t'.senders) (all : Launched net host now sel t ms t') (ops : ∀ op ∈ ms.flatMap (·.ops), Arises u op) :
    Progress p now.val κ u node b w₀ t'.senders t'.port.boards t'.stages rows t'.port.queue.2 (asks ++ ms.flatMap (·.ops)) := by
  induction all generalizing asks with
  | done => simpa using old
  | more first at' stage start _ rest ih =>
    have prev := (loc.launches rest).previous at' start
    simp only [List.flatMap_cons, List.mem_append] at ops
    have done := ih (old.launch safe cross time named prev first at' stage start fun op mem => ops op (.inl mem)) (fun home => (safe home).launch at' start) loc fun op mem => ops op (.inr mem)
    simpa only [List.flatMap_cons, List.append_assoc] using done

/-- **The counters of the stages and the starts after them.** -/
theorem Progress.fed {asks : List scalar.ChildEmission} {side flow action}
    (old : Progress p now.val κ u node b w₀ t.senders t.port.boards t.stages rows t.port.queue.2 asks) (safe : node = p.source → Safe p host.val net.nodes.val.length t)
    (cross : Crossing run m f u) (time : f.parent.key.timeNs = now.val) (named : node = p.source → host.val = p.source.id)
    (loc : Located p node t'.senders) (all : Feeds net host now sel side flow action t ms t') (ops : ∀ op ∈ ms.flatMap (·.ops), Arises u op) :
    Progress p now.val κ u node b w₀ t'.senders t'.port.boards t'.stages rows t'.port.queue.2 (asks ++ ms.flatMap (·.ops)) := by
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
  have mid : Progress p now.val κ u node b w₀ t.senders t.port.boards stages rows t.port.queue.2 asks :=
    List.append_nil asks ▸ old.keeps (more := []) (l := t.port.queue) (ds := []) (fun _ => .refl) (fun _ => .refl) (fun _ => gates) (by simp) (fun _ _ mem => by cases mem)
  rcases how with ⟨_, rfl, rfl⟩ | starts
  · simpa using mid
  · exact Progress.launches (t := {t with stages := stages}) mid (fun home => ⟨(safe home).pairs, (safe home).departs, (safe home).spent⟩) cross time named loc starts ops

end DispatchProof.OnSpec.Bbr
