import Proof.Dispatch.Serve

/-! # A timer of a sender

The timers of a queue pair, its pacing tick and its retransmission timeout, move no packet. Each rewrites its own
sender and sends the next timers of this sender. Then the host may send itself one ready event, the token for the card.
A stale timeout does nothing. `Alarms` states this for any protocol: `step` says what becomes of the private rest of the
LP, which timers go out, and which packet the token names. The protocol half of the arm and everything that it owes the
shared invariants are proved here, once for Go-back-N, selective repeat, HPCC and Swift. -/

namespace DispatchProof.Alarm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model

variable {R : NodeKind → Type}

/-- The timers that a sender asks for, in the order of `qp::timers`. -/
def timers (tick deadline : Option U64) : List (event.EventKind × U64) :=
  (tick.map (.PacingTimer, ·)).toList ++ (deadline.map (.RetransmissionTimeout, ·)).toList

/-- The timer events. Each names the token of the timeout that sends it. -/
def sends (a : Raw) (seq : Nat) (ops : List (event.EventKind × U64)) : List Event :=
  ops.mapIdx fun i op =>
    ⟨⟨op.2.val, eventPhase (kind op.1), a.target.val, seq + i⟩, a.target.val, kind op.1,
      a.payload.val, false⟩

/-- The token that the host sends itself, if there is one. It is due at once and names a packet. -/
def ready (a : Raw) (seq : Nat) (token : Option Nat) : List Event :=
  token.toList.map fun p => ⟨⟨a.key.time_ns.val, eventPhase .txReady, a.target.val, seq⟩, a.target.val, .txReady, p, false⟩

/-- `step input a rest ops token`: at the timer `a`, the rest of the LP becomes `rest`, the timers `ops` go out, and the
    host sends itself a token that names the packet `token`, if any. -/
abbrev Step (R : NodeKind → Type) :=
  ∀ k, RoleState (family R) k → Raw → R k → List (event.EventKind × U64) → Option Nat → Prop

/-- The LP after the timer. No packet moves. -/
def rung (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (seq : Nat) (input : RoleState (family R) n.kind)
    (rest : R n.kind) (ops : List (event.EventKind × U64)) (token : Option Nat) :
    TransitionResult (family R) n.kind where
  nextState := { input with privateState :=
    { input.privateState with rest := rest, wake := input.privateState.wake || token.isSome
                              cursor := seq + ops.length + token.toList.length } }
  children := sends a seq ops ++ ready a (seq + ops.length) token
  packetReferenceIncrements := []
  packetReferenceConsumptions := eventPacketReferences image (wire a false)
  summaryDelta := RunSummary.zero
  observedPackets := []
  arrivals := []
  departures := []
  decisions := []

/-- The timer token is fixed. A wake names a timer token or an entry
that is still waiting at the host. -/
structure TimerRows (image : SimulationImage (family R)) (a : Raw) (rows : List Recorded)
    (q : List Nat) (seq : Nat) (token : Option Nat) : Prop where
  plain : ∀ row ∈ rows, row.marked = false
  pinned : image.cut a.payload.val = none
  wakes : ∀ w ∈ ready a seq token, WakeOrder image q w

/-- **The body of a queue pair's timer.** -/
def Alarms (image : SimulationImage (family R)) (step : Step R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    n ∈ image.nodes ∧ n.id = a.target.val ∧ (a.kind = .PacingTimer ∨ a.kind = .RetransmissionTimeout) ∧
      handler h = (n.kind, kind a.kind) ∧ n.kind = .host ∧ mark = false ∧ req = none ∧
      LocalMarksValid image input ∧ input.wireCopies.Nodup ∧
      ∃ rest ops token last out, step n.kind input a rest ops token ∧
        (∀ op ∈ ops, op.1 = .PacingTimer ∨ op.1 = .RetransmissionTimeout) ∧
        Batch a seq noChildren rows last out ∧
        rows.map Recorded.wire = sends a seq.val ops ++ ready a (seq.val + ops.length) token ∧
        TimerRows image a rows input.serviceQueue (seq.val + ops.length) token ∧ r = rung image a seq.val input rest ops token

variable {image : SimulationImage (family R)} {step : Step R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

/-- A child is a timer that names the packet of this one, or the token, which is due at once. -/
theorem child_of {ops : List (event.EventKind × U64)} {seq next : Nat} {token : Option Nat}
    (kinds : ∀ op ∈ ops, op.1 = .PacingTimer ∨ op.1 = .RetransmissionTimeout) :
    ∀ c ∈ sends a seq ops ++ ready a next token,
      ((c.kind = .pacingTimer ∨ c.kind = .retransmissionTimeout) ∧ c.payload = a.payload.val ∨
        c.kind = .txReady ∧ c.key.timeNs = a.key.time_ns.val) ∧
      c.target = a.target.val ∧ c.ecnMarked = false ∧ c.key.phase = eventPhase c.kind := by
  intro c mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨i, fits, rfl⟩ := List.mem_mapIdx.mp mem
    refine ⟨.inl ⟨?_, rfl⟩, rfl, rfl, rfl⟩
    rcases kinds _ (List.getElem_mem fits) with eq | eq <;> simp [eq, kind]
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨.inr ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

theorem Alarms.children (call : Alarms image step h n a mark input seq rows req r) :
    ∀ c ∈ r.children, ((c.kind = .pacingTimer ∨ c.kind = .retransmissionTimeout) ∧ c.payload = a.payload.val ∨
        c.kind = .txReady ∧ c.key.timeNs = a.key.time_ns.val) ∧
      c.target = n.id ∧ c.ecnMarked = false ∧ c.key.phase = eventPhase c.kind := by
  obtain ⟨_, owner, _, _, _, _, _, _, _, rest, ops, token, _, _, _, kinds, _, _, _, rfl⟩ := call
  rw [owner]
  exact child_of kinds

/-- No child brings or completes a packet. -/
theorem Alarms.packetless (call : Alarms image step h n a mark input seq rows req r) :
    ∀ c ∈ r.children, ¬Arrives c ∧ c.kind ≠ .txComplete := by
  intro c mem
  rcases (call.children c mem).1 with ⟨eq | eq, _⟩ | ⟨eq, _⟩ <;> simp [Arrives, eq]

/-- The packets of the LP and their marks stay. -/
theorem Alarms.still (call : Alarms image step h n a mark input seq rows req r) :
    r.nextState.serviceQueue = input.serviceQueue ∧
      r.nextState.committedService = input.committedService ∧
      r.nextState.marked = input.marked ∧ r.nextState.wireCopies = input.wireCopies := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, _, _, _, _, _, rfl⟩ := call
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem sent_later {a : Raw} {seq last : U64} {rows : List Recorded} {out : Children}
    (batch : Batch a seq noChildren rows last out) (c : Event) (inside : c ∈ rows.map Recorded.wire) :
    key a.key < c.key := by
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp inside
  have keys : ∀ (rows : List Recorded) (start : Nat), Keys a start rows →
      ∀ row ∈ rows, key a.key < key row.event.key := by
    intro rows
    induction rows with
    | nil => intro _ _ _ mem; cases mem
    | cons r rs hyp =>
      intro start keys row mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keys.1.2.2.2
      · exact hyp _ keys.2 row mem
  exact keys rows seq.val (batch_result batch).1 row member

/-- Every child follows the timer in the event order. -/
theorem Alarms.later (call : Alarms image step h n a mark input seq rows req r) :
    ∀ c ∈ r.children, a.key.time_ns.val ≤ c.key.timeNs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, _, _, batch, wires, _, rfl⟩ := call
  intro c mem
  replace mem : c ∈ sends a seq.val ops ++ ready a (seq.val + ops.length) token := mem
  rw [← wires] at mem
  have less := sent_later batch c mem
  rcases less with less | ⟨same, _⟩
  · exact Nat.le_of_lt less
  · exact Nat.le_of_eq same

theorem Alarms.advances :
    ∀ {h n a mark input seq rows req r}, Alarms image step h n a mark input seq rows req r →
      origin r.nextState = seq.val + rows.length := by
  rintro h n a mark input seq rows req r
    ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, _, _, _, wires, _, rfl⟩
  have count := congrArg List.length wires
  simp only [List.length_map, sends, ready, List.length_append, List.length_mapIdx] at count
  simp only [origin, rung, count, Nat.add_assoc]

/-- The result is a function of the arm's inputs, if the step is. -/
theorem Alarms.determinate
    (once : ∀ {k input a rest1 rest2 ops1 ops2 token1 token2}, step k input a rest1 ops1 token1 →
      step k input a rest2 ops2 token2 → rest1 = rest2 ∧ ops1 = ops2 ∧ token1 = token2) :
    Determinate (Alarms image step) := by
  rintro h n a mark input seq rows rows' req req' r r'
    ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, one, _, _, _, _, rfl⟩
    ⟨_, _, _, _, _, _, _, _, _, rest', ops', token', _, _, two, _, _, _, _, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := once one two
  rfl

theorem Alarms.returned (call : Alarms image step h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Alarms image step) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨_, owner, _, branch, _, _, rfl, _, _, rest, ops, token, last, out, _, _, batch, wires, _,
    rfl⟩ := call
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, branch]
  exact ⟨noChildren, last, out, owner, resolved, keep, rfl, batch, wires.symm, trivial⟩

theorem Alarms.effects (call : Alarms image step h n a mark input seq rows req r)
    (machine : MachineState (family R)) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  have children := call.children
  have packetless := call.packetless
  obtain ⟨_, owner, due, _, _, rfl, rfl, marks, unique, rest, ops, token, _, _, _,
    kinds, _, _, copies, rfl⟩ := call
  have parent : (wire a false).kind = .pacingTimer ∨ (wire a false).kind = .retransmissionTimeout :=
    due.imp (congrArg kind) (congrArg kind)
  have same : ∀ xs : List OwnedPacketReference, listBagDifference xs xs = [] := by
    intro xs
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    have := List.count_pos_iff.mpr mem
    rw [count_listBagDifference] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (eventPacketReferences image (wire a false)).Perm (_ ++ listBagDifference _ _)
    rw [show ownedRoleStateReferences image n (rung image a seq.val input rest ops token).nextState =
      ownedRoleStateReferences image n input from rfl, same, List.append_nil]
  · change List.Perm [] (listBagDifference _ _)
    rw [show ownedRoleStateReferences image n (rung image a seq.val input rest ops token).nextState =
      ownedRoleStateReferences image n input from rfl, same]
  · change (ownedRoleStateReferences image n input).Nodup
    have parts := List.nodup_append.mp unique
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact parts.1.map fun p q eq => by cases congrArg OwnedPacketReference.owner eq; rfl
    · exact parts.2.1.map fun p q eq => by cases congrArg OwnedPacketReference.owner eq; rfl
    · intro x left y right eq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp left
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp right
      cases congrArg OwnedPacketReference.owner eq
  · rcases parent with k | k <;> simp [TimerUpdateValid, FeedbackTimerEffect, k, rung, cancelledTimer]
  · have noArr : (wire a false).kind ≠ .remoteArrival := by
      rcases parent with eq | eq <;> simp [eq]
    have noEnd : (wire a false).kind ≠ .txComplete := by
      rcases parent with eq | eq <;> simp [eq]
    have noStart : (wire a false).kind ≠ .txReady := by
      rcases parent with eq | eq <;> simp [eq]
    refine ⟨?_, no_arrival noArr rfl, fun eq => absurd eq noArr, ?_, ?_, ?_⟩
    · rw [snapshot_quiet noStart]
      refine ⟨by intro h; contradiction, fun done => absurd done noEnd, marks, marks, ?_, ?_, ?_,
        by simp [rung]⟩
      · intro p _ h; simpa [rung, incomingMark, wire] using h
      · intro p mem
        have mem : p ∈ input.marked := mem
        exact .inl (by simp [incomingMark, wire, mem])
      · intro c mem
        obtain ⟨timer, _, unmarked, _⟩ := children c mem
        rw [unmarked]
        rcases timer with ⟨eq | eq, _⟩ | ⟨eq, _⟩ <;> simp [emittedMark, eq]
    · exact ⟨fun eq => absurd eq noEnd, fun _ mem fresh => absurd mem fresh,
        fun _ mem fresh => absurd mem fresh⟩
    · intro _
      simp [EventCopyValid, wire, copies.pinned]
    · intro c mem real
      rcases List.mem_append.mp mem with timer | wake
      · obtain ⟨i, fits, rfl⟩ := List.mem_mapIdx.mp timer
        rcases kinds _ (List.getElem_mem fits) with eq | eq <;>
          simp [ChildCopyValid, SentCopyValid, EventCopyValid, Event.carriesWire, copies.pinned, eq, kind]
      · have order := copies.wakes c wake
        obtain ⟨p, named, rfl⟩ := List.mem_map.mp wake
        exact WakeOrder.child order rfl owner.symm owner.symm
  · intro c mem other
    exact absurd (children c mem).2.1 other

theorem Alarms.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Alarms image step) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ c mem
    refine ⟨n, returned.called.1, (returned.called.children c mem).2.1, ?_⟩
    rw [returned.called.2.2.2.2.1]
    trivial
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, _, _, _, _, _, eq⟩ := returned.called
    subst eq
    refine ⟨fun r mem => (nomatch mem), fun r mem => ?_, fun r mem => (nomatch mem)⟩
    replace mem : r ∈ eventPacketReferences image (wire a mark) := by
      rw [show mark = false by assumption]; exact mem
    unfold eventPacketReferences at mem
    split at mem
    · cases mem
    · rw [List.mem_singleton.mp mem]
      exact (congrArg image.packetIdentity (oracle _).1).symm

/-- **The protocol half of `Arm`** for a queue pair's timer. -/
theorem Alarms.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Alarms image step) where
  laws := Alarms.laws ids oracle
  emit := Alarms.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨_, _, due, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := ret.called
    exact (no_timer _ _ _ (by rcases due with k | k <;> simp [wire, k, kind]) (by rw [eq]; rfl) []).1
  effects tr s _ _ _ _ := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Alarms.effects ret.called s

/-! ## What the arm owes the machine -/

variable {s : MachineState (family R)}

theorem Alarms.travels {course : Course}
    (call : Alarms image step h n a mark (s.localState n) seq rows req r) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨queue, wire', _, copies⟩ := call.still
  refine ⟨fun p mem => .inl (queue ▸ mem), fun p mem => ?_,
    fun c mem came => absurd came (call.packetless c mem).1,
    fun c mem _ _ came => absurd came (call.packetless c mem).1⟩
  exact .inl (List.mem_append_right _ (wire' ▸ mem))

theorem Alarms.keeps (call : Alarms image step h n a mark (s.localState n) seq rows req r) :
    Keeps image s n (wire a mark) r := by
  obtain ⟨queue, wire', _, copies⟩ := call.still
  have packetless := call.packetless
  refine ⟨copies ▸ call.2.2.2.2.2.2.2.2.1, fun p mem _ => wire' ▸ mem,
    fun p mem => .inl (copies ▸ mem), fun c mem => (call.children c mem).2.2.2,
    fun c mem done => absurd done (packetless c mem).2,
    fun c mem came => absurd came (packetless c mem).1, fun c mem d _ peers => ?_⟩
  rcases peers with ⟨done, _⟩ | ⟨came, _⟩
  · exact absurd done (packetless c mem).2
  · exact absurd came (packetless c mem).1

/-- A timer issues no packet id. -/
theorem Alarms.issues {next : Counter (family R)} (issued : Issued image next s)
    (grows : next (s.localState n) ≤ next r.nextState)
    (call : Alarms image step h n a mark (s.localState n) seq rows req r) :
    Issues image next s n r := by
  refine ⟨grows, fun p used => .inl ?_⟩
  rcases used with held | ⟨c, mem, came, _⟩
  · exact issued.held n call.1 p (call.still.2.2.2 ▸ held)
  · exact absurd came (call.packetless c mem).1

end DispatchProof.Alarm
