import Proof.Dispatch.Serve

/-! # A retransmission timeout that sends timers only

A queue pair's timeout moves no packet. It rewrites its own sender, sends a
pacing tick if the pacer restarts, and arms the next timeout. A stale timeout
does nothing. `Alarms` states both for any protocol: `step` says what becomes
of the private rest of the LP and which timers go out. The protocol half of
the arm and everything that it owes the shared invariants are proved here, once
for Go-back-N, selective repeat, HPCC and Swift. -/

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

/-- `step rest a rest' ops`: at the timeout `a`, the rest of the LP becomes
    `rest'`, and the timers `ops` go out. -/
abbrev Step (R : NodeKind → Type) := ∀ k, R k → Raw → R k → List (event.EventKind × U64) → Prop

/-- The LP after the timeout. No packet moves. -/
def rung {n : NodeDescriptor} (a : Raw) (seq : Nat) (input : RoleState (family R) n.kind)
    (rest : R n.kind) (ops : List (event.EventKind × U64)) :
    TransitionResult (family R) n.kind where
  nextState := { input with privateState :=
    { input.privateState with rest := rest, cursor := seq + ops.length } }
  children := sends a seq ops
  packetReferenceIncrements := []
  packetReferenceConsumptions := []
  summaryDelta := RunSummary.zero
  observedPackets := []
  arrivals := []
  departures := []
  decisions := []

/-- **The body of a queue pair's retransmission timeout.** -/
def Alarms (image : SimulationImage (family R)) (step : Step R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    n ∈ image.nodes ∧ n.id = a.target.val ∧ a.kind = .RetransmissionTimeout ∧
      handler h = (n.kind, .retransmissionTimeout) ∧ n.kind = .host ∧ mark = false ∧ req = none ∧
      LocalMarksValid image input ∧ input.wireCopies.Nodup ∧
      ∃ rest ops last out, step n.kind input.privateState.rest a rest ops ∧
        (∀ op ∈ ops, op.1 = .PacingTimer ∨ op.1 = .RetransmissionTimeout) ∧
        Batch a seq Plain.blank rows last out ∧ rows.map Recorded.wire = sends a seq.val ops ∧
        (∀ row ∈ rows, row.marked = false) ∧ r = rung a seq.val input rest ops

variable {image : SimulationImage (family R)} {step : Step R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

/-- A child is a timer of this LP. -/
theorem child_of {ops : List (event.EventKind × U64)} {seq : Nat}
    (kinds : ∀ op ∈ ops, op.1 = .PacingTimer ∨ op.1 = .RetransmissionTimeout) :
    ∀ c ∈ sends a seq ops, (c.kind = .pacingTimer ∨ c.kind = .retransmissionTimeout) ∧
      c.target = a.target.val ∧ c.ecnMarked = false ∧ c.key.phase = eventPhase c.kind := by
  intro c mem
  obtain ⟨i, fits, rfl⟩ := List.mem_mapIdx.mp mem
  refine ⟨?_, rfl, rfl, rfl⟩
  rcases kinds _ (List.getElem_mem fits) with eq | eq <;> simp [eq, kind]

theorem Alarms.children (call : Alarms image step h n a mark input seq rows req r) :
    ∀ c ∈ r.children, (c.kind = .pacingTimer ∨ c.kind = .retransmissionTimeout) ∧
      c.target = n.id ∧ c.ecnMarked = false ∧ c.key.phase = eventPhase c.kind := by
  obtain ⟨_, owner, _, _, _, _, _, _, _, rest, ops, _, _, _, kinds, _, _, _, rfl⟩ := call
  rw [owner]
  exact child_of kinds

/-- No child brings or completes a packet. -/
theorem Alarms.packetless (call : Alarms image step h n a mark input seq rows req r) :
    ∀ c ∈ r.children, ¬Arrives c ∧ c.kind ≠ .txComplete := by
  intro c mem
  rcases (call.children c mem).1 with eq | eq <;> simp [Arrives, eq]

/-- The packets of the LP and their marks stay. -/
theorem Alarms.still (call : Alarms image step h n a mark input seq rows req r) :
    r.nextState.serviceQueue = input.serviceQueue ∧
      r.nextState.committedService = input.committedService ∧
      r.nextState.marked = input.marked ∧ r.nextState.wireCopies = input.wireCopies := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, _, _, _, _, rfl⟩ := call
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every timer follows the timeout in the event order. -/
theorem Alarms.later (call : Alarms image step h n a mark input seq rows req r) :
    ∀ c ∈ r.children, a.key.time_ns.val ≤ c.key.timeNs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, _, batch, wires, _, rfl⟩ := call
  intro c mem
  replace mem : c ∈ sends a seq.val ops := mem
  rw [← wires] at mem
  obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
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
  have less := keys rows seq.val (batch_result batch).1 row inside
  rcases less with less | ⟨same, _⟩
  · exact Nat.le_of_lt less
  · exact Nat.le_of_eq same

theorem Alarms.advances :
    ∀ {h n a mark input seq rows req r}, Alarms image step h n a mark input seq rows req r →
      origin r.nextState = seq.val + rows.length := by
  rintro h n a mark input seq rows req r
    ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, _, _, wires, _, rfl⟩
  have count := congrArg List.length wires
  simp only [List.length_map, sends, List.length_mapIdx] at count
  simp only [origin, rung, count]

/-- The result is a function of the arm's inputs, if the step is. -/
theorem Alarms.determinate
    (once : ∀ {k rest a rest1 rest2 ops1 ops2}, step k rest a rest1 ops1 →
      step k rest a rest2 ops2 → rest1 = rest2 ∧ ops1 = ops2) :
    Determinate (Alarms image step) := by
  rintro h n a mark input seq rows rows' req req' r r'
    ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, one, _, _, _, _, rfl⟩
    ⟨_, _, _, _, _, _, _, _, _, rest', ops', _, _, two, _, _, _, _, rfl⟩
  obtain ⟨rfl, rfl⟩ := once one two
  rfl

theorem Alarms.returned (call : Alarms image step h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Alarms image step) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨_, owner, ready, branch, _, _, rfl, _, _, rest, ops, last, out, _, _, batch, wires, _,
    rfl⟩ := call
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, branch, ready]; rfl
  exact ⟨Plain.blank, last, out, owner, resolved, keep, rfl, batch, wires.symm, trivial⟩

theorem Alarms.effects (call : Alarms image step h n a mark input seq rows req r)
    (machine : MachineState (family R)) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  have children := call.children
  have packetless := call.packetless
  obtain ⟨_, owner, ready, _, _, rfl, rfl, marks, unique, rest, ops, _, _, _, _, _, _, _, rfl⟩ := call
  have parent : (wire a false).kind = .retransmissionTimeout := congrArg kind ready
  have same : ∀ xs : List OwnedPacketReference, listBagDifference xs xs = [] := by
    intro xs
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    have := List.count_pos_iff.mpr mem
    rw [count_listBagDifference] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eventPacketReferences, parent, ite_true, List.nil_append]
    change List.Perm [] (listBagDifference _ _)
    rw [show ownedRoleStateReferences image n (rung a seq.val input rest ops).nextState =
      ownedRoleStateReferences image n input from rfl, same]
  · change List.Perm [] (listBagDifference _ _)
    rw [show ownedRoleStateReferences image n (rung a seq.val input rest ops).nextState =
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
  · simp [TimerUpdateValid, FeedbackTimerEffect, parent, rung, cancelledTimer]
  · refine ⟨by intro h; contradiction,
      fun done => absurd (parent.symm.trans done) (by decide), marks, marks, ?_, ?_, ?_,
      by simp [rung]⟩
    · intro p _ h; simpa [rung, incomingMark, wire] using h
    · intro p mem
      have mem : p ∈ input.marked := mem
      exact .inl (by simp [incomingMark, wire, mem])
    · intro c mem
      obtain ⟨timer, _, unmarked, _⟩ := children c mem
      rw [unmarked]
      rcases timer with eq | eq <;> simp [emittedMark, eq]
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
    obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, _, _, _, _, eq⟩ := returned.called
    subst eq
    simp [rung]

/-- **The protocol half of `Arm`** for a queue pair's timeout. -/
theorem Alarms.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Alarms image step) where
  laws := Alarms.laws ids oracle
  emit := Alarms.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨_, _, ready, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := ret.called
    exact (no_timer _ _ _ (by simp [wire, ready, kind]) (by rw [eq]; rfl) []).1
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

/-- The timeout issues no packet id. -/
theorem Alarms.issues {next : Counter (family R)} (issued : Issued image next s)
    (grows : next (s.localState n) ≤ next r.nextState)
    (call : Alarms image step h n a mark (s.localState n) seq rows req r) :
    Issues image next s n r := by
  refine ⟨grows, fun p used => .inl ?_⟩
  rcases used with held | ⟨c, mem, came, _⟩
  · exact issued.held n call.1 p (call.still.2.2.2 ▸ held)
  · exact absurd came (call.packetless c mem).1

end DispatchProof.Alarm
