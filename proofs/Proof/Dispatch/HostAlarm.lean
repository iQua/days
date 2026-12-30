import Proof.Dispatch.Alarm
import Proof.Dispatch.Facts
import Proof.Dispatch.CompletionArm
import Proof.Dispatch.HostState
import Proof.Dispatch.HostToken
import Proof.Dispatch.TokenKind

/-! # A sender's timer on the shipped state

`Rung` says in rows what one call does to the run: it rewrites the private rest of one host, sends timers, and may send
the host a token. `Rung.ask` adds the last step, the question to the card. `Rung.shown` is the rest of the argument at
D1g's interface, once for all queue pairs. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-! ## The timers that `qp::timers` sends -/

/-- One successful emission stamps its proposal and adds it. -/
private theorem emitted_one {a : Raw} {op : scalar.ChildEmission} {seq last : U64}
    {before out : Children}
    (run : scalar.switch.ChildEmission.emit op a.target seq a before = ok (.Ok (), last, out)) :
    ∃ phase : U16, phase.val = eventPhase (kind op.kind) ∧ last.val = seq.val + 1 ∧
      EventProof.Wrote a ⟨⟨op.time_ns, phase, a.target, seq⟩, op.target, op.kind, op.payload⟩ seq
        before last out := by
  let proposal : event.Event := ⟨{ a.key with time_ns := op.time_ns }, op.target, op.kind, op.payload⟩
  have send := PfcControl.Switch.emit_eq a proposal seq before
  change scalar.switch.ChildEmission.emit op a.target seq a before = _ at send
  rw [send] at run
  by_cases full : seq.val = U64.max
  · rw [EventProof.overflow _ _ _ _ full] at run; simp at run
  have room : seq.val < U64.max := by scalar_tac
  obtain ⟨n, phase, inc, _, named, step⟩ := EventProof.emit_exact a proposal seq before room
  dsimp only at step
  split at step
  · rename_i later
    split at step
    · obtain ⟨sent, ran, grown⟩ := step
      rw [ran] at run
      cases same run
      have fits : before.val.length < Usize.max := by assumption
      refine ⟨phase, named, inc, ?_⟩
      obtain ⟨last', out', wrote⟩ := (can_write a (stamped a proposal seq phase) seq before).mpr
        ⟨room, fits, rfl, rfl, named, later⟩
      obtain ⟨_, count', grown'⟩ := wrote_spec wrote
      obtain rfl : last' = last := UScalar.eq_of_val_eq (count'.trans inc.symm)
      obtain rfl : out' = out := alloc.vec.Vec.ext _ _ (grown'.trans grown.symm)
      exact wrote
    · rw [step] at run; simp at run
  · rw [step] at run; simp at run

theorem batch_append {a : Raw} {s m last : U64} {rs rs' : List Recorded} {before mid out : Children}
    (one : Batch a s before rs m mid) (two : Batch a m mid rs' last out) : Batch a s before (rs ++ rs') last out := by
  induction one with
  | nil => exact two
  | cons first _ more => exact .cons first (more two)

/-- What a call sends: a batch of timers, and then the token if there is one. -/
structure Posts (a : Raw) (seq : U64) (ops : List (event.EventKind × U64)) (token : Option Nat) (rows : List Recorded)
    (before : Children) (last : U64) (out : Children) : Prop where
  batch : Batch a seq before rows last out
  wires : rows.map Recorded.wire = sends a seq.val ops ++ ready a (seq.val + ops.length) token
  plain : ∀ row ∈ rows, row.marked = false
  kinds : ∀ op ∈ ops, op.1 = .PacingTimer ∨ op.1 = .RetransmissionTimeout

private theorem one {a : Raw} {k : event.EventKind} {t seq last : U64} {before out : Children}
    (run : scalar.switch.ChildEmission.emit { target := a.target, kind := k, payload := a.payload, time_ns := t }
      a.target seq a before = ok (.Ok (), last, out)) :
    ∃ row : Recorded, row.wire = ⟨⟨t.val, eventPhase (kind k), a.target.val, seq.val⟩, a.target.val, kind k,
        a.payload.val, false⟩ ∧ row.marked = false ∧ last.val = seq.val + 1 ∧
      EventProof.Wrote a row.event seq before last out := by
  obtain ⟨phase, named, inc, wrote⟩ := emitted_one run
  refine ⟨⟨_, none, false⟩, ?_, rfl, inc, wrote⟩
  simp only [Recorded.wire, EventProof.wire, EventProof.key]
  rw [named]

/-- **`qp::timers` on the shipped code.** -/
theorem timed {a : Raw} {tick deadline : Option U64} {seq last : U64} {before out : Children}
    (run : scalar.qp.timers a.target a a.payload tick deadline seq before = ok (.Ok (), last, out)) :
    ∃ rows, Posts a seq (Alarm.timers tick deadline) none rows before last out := by
  unfold scalar.qp.timers at run
  have finish : ∀ {seq last : U64} {before out : Children},
      (match deadline with
        | none => ok (.Ok (), seq, before)
        | some t => do
          let (r, i, v) ← scalar.switch.ChildEmission.emit
            { target := a.target, kind := .RetransmissionTimeout, payload := a.payload, time_ns := t }
            a.target seq a before
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (.Ok (), i, v)
          | .Break residual => do
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame scalar.ExecutionError) residual
            ok (r, i, v)) = ok (core.result.Result.Ok (), last, out) →
      ∃ rows, Posts a seq (deadline.map (event.EventKind.RetransmissionTimeout, ·)).toList none rows before last out := by
    intro seq last before out run
    cases deadline with
    | none => cases same run; exact ⟨[], .nil .., rfl, by simp, by simp⟩
    | some t =>
      obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases same run
      obtain ⟨row, shape, plain, _, wrote⟩ := one send
      exact ⟨[row], .cons wrote (.nil ..), by simp [sends, ready, shape], by simpa using plain, by simp⟩
  cases tick with
  | none =>
    obtain ⟨rows, sent⟩ := finish run
    exact ⟨rows, by simpa [Alarm.timers] using sent⟩
  | some t =>
    obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨row, shape, plain, inc, wrote⟩ := one send
    obtain ⟨rows, batch, wires, plains, kinds⟩ := finish run
    refine ⟨row :: rows, .cons wrote batch, ?_, ?_, ?_⟩
    · rw [List.map_cons, shape, wires, inc]
      simp only [Alarm.timers, sends, ready, Option.toList_none, List.map_nil, List.append_nil, Option.map_some,
        Option.toList_some, List.singleton_append, List.mapIdx_cons, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact plain
      · exact plains r mem
    · intro op mem
      simp only [Alarm.timers, Option.map_some, Option.toList_some, List.singleton_append,
        List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact .inl rfl
      · exact kinds op mem

/-! ## One timer, in rows -/

/-- **What a sender's timer does to the run.** The host at `slot` has row `R` before and `N` after. Only its private rest,
    its cursor and the flag of its token change. -/
structure Rung (sentBits : SentBits) (x y : Rust) (slot : Nat) (a : Raw) (R N : Row Kept)
    (ops : List (event.EventKind × U64)) (token : Option Nat) (seq : U64) (before out : Children) : Prop where
  old : ((hostStorage sentBits).rows x .host)[slot]? = some R
  own : (hostStorage sentBits).rows y .host = ((hostStorage sentBits).rows x .host).set slot N
  switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch
  same : N = { R with wake := R.wake || token.isSome, cursor := seq.val + ops.length + token.toList.length, rest := N.rest }
  ids : N.rest.payloads = R.rest.payloads
  start : R.cursor = seq.val
  sent : ∃ rows last, Posts a seq ops token rows before last out
  stored : y.packets = x.packets
  whole : y.local_node = x.local_node
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
  timers : y.superseded_timers = x.superseded_timers
  net : y.image = x.image
  choices : y.spray = x.spray
  calm : Calm x y
  records : ∀ n p, HostArm.held y n p = HostArm.held x n p
  /-- A timer moves no packet, so it records none. -/
  silent : ledger y = ledger x

variable {x y : Rust} {slot : Nat} {a : Raw} {R N : Row Kept} {ops : List (event.EventKind × U64)}
  {token : Option Nat} {seq : U64} {before out : Children}

theorem Rung.table (E : Rung sentBits x y slot a R N ops token seq before out) :
    (hostStorage sentBits).table y = (hostStorage sentBits).table x := by
  apply congrArg₂ Model.Table.mk
  · funext p
    simp only [packets, E.stored]
  · funext p
    exact active_same (by rw [E.stored])

/-- **`Real` survives the timer.** -/
theorem Rung.real (E : Rung sentBits x y slot a R N ops token seq before out) (real : Real (hostStorage sentBits) x) :
    Real (hostStorage sentBits) y := by
  have table : packets y = packets x := by funext p; simp only [packets, E.stored]
  have busy : N.busy = R.busy := by rw [E.same]
  have queue : N.queue = R.queue := by rw [E.same]
  refine ⟨E.whole.trans real.whole, E.single, E.stored ▸ real.store, ?_, ?_, fun p e stored => real.leaves p e (table ▸ stored)⟩
  · intro p e stored
    have count := countP_replaced (P := fun r : Row (Role Kept .host) => decide (r.busy = some p))
      (b := N) E.old
    have total : serving (hostStorage sentBits) y p = serving (hostStorage sentBits) x p := by
      simp only [serving, E.own, E.switches]
      rw [busy] at count
      omega
    rw [total]; exact real.counted p e (table ▸ stored)
  · intro p e stored gone k r mem
    rw [table] at stored
    cases k with
    | switch => exact real.idle p e stored gone .switch r (E.switches ▸ mem)
    | host =>
      rw [E.own] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact real.idle p e stored gone .host r old
      · rw [queue]; exact real.idle p e stored gone .host R (List.mem_of_getElem? E.old)

/-- The row of the host at `slot` with the state `s`. -/
abbrev lender (sentBits : SentBits) (x : Rust) (slot : Nat) (s : RustTime.image.HostState) : Row Kept :=
  row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s

/-- The packet that the next token of the host names, after a call that leaves the private rest `rest`. -/
def tokenAt (input : RoleState (family (Role Kept)) .host) (rest : Kept) : Option Nat :=
  tokenOf input.committedService.head? input.privateState.wake rest.net rest.state input.privateState.waiting
    input.serviceQueue

/-- The card names a waiting packet or the timer of a sender. -/
theorem tokenOf_from {busy : Option Nat} {wake : Bool} {net : RustTime.image.SimulationImage} {s : RustTime.image.HostState}
    {seen : List Seen} {queue : List Nat} {p : Nat} (named : tokenOf busy wake net s seen queue = some p) :
    p ∈ queue ∨ ∃ g ∈ s.generators.val, ∃ t, timerOf g = some t ∧ t.val = p := by
  unfold tokenOf at named
  split at named
  · obtain ⟨take, _, found⟩ := Option.bind_eq_some_iff.mp named
    cases take with
    | queue =>
      obtain ⟨i, _, there⟩ := Option.bind_eq_some_iff.mp found
      exact .inl (List.mem_of_getElem? there)
    | sender i =>
      obtain ⟨g, atG, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨t, timer, same⟩ := Option.map_eq_some_iff.mp found
      exact .inr ⟨g, List.mem_of_getElem? atG, t, timer, same⟩
  · cases named

/-- The timer of a sender is in the part that no call changes. -/
theorem timer_fixed (g : RustTime.image.FlowGeneratorState) : tokenIn (fixedOf g) = timerOf g := by
  cases kind : g.kind <;> simp [fixedOf, tokenIn, timerOf, kind]

/-- The card names either a packet still waiting at this host or a sender's
fixed pacing token. This also applies when a timer updates the sender first. -/
theorem Tokens.wake {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {input : RoleState (family (Role Kept)) .host} {after : Kept}
    (tokens : Tokens image net) (still : Still net x) (old : (hosts sentBits x)[slot]? = some R)
    (fixed : after.state.generators.val.map fixedOf = R.rest.state.generators.val.map fixedOf)
    (p : Nat) (named : tokenAt input after = some p) :
    p ∈ input.serviceQueue ∨ (image.packetIdentity p).kind = .rocePacingTimer := by
  rcases tokenOf_from named with waits | ⟨g, atG, t, timer, rfl⟩
  · exact .inl waits
  have inG := List.mem_map_of_mem (f := fixedOf) atG
  rw [fixed] at inG
  rw [hosts, List.getElem?_mapIdx] at old
  obtain ⟨h, here, rfl⟩ := Option.map_eq_some_iff.mp old
  obtain ⟨g', member, eq⟩ := List.mem_map.mp inG
  refine .inr (tokens.here still (List.mem_of_getElem? here) member ?_)
  rw [eq]
  exact (timer_fixed g).trans timer

/-- **The question to the card is the last step of a call.** Before it, the call rewrote its sender and sent timers. -/
theorem Rung.ask {z : Rust} {mid : Children} {node : RustTime.image.NodeDescriptor} {input : RoleState (family (Role Kept)) .host}
    (E : Rung sentBits x y node.state_slot.val a R N ops none seq before mid)
    (read : input = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R)
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : node.id = a.target)
    (attended : ∀ s, (states y.hosts)[node.state_slot.val]? = some s →
      Attended y.image s.generators.val (waitingOf s.pfc) ∧ turnsOf s.generators.val.length s.pfc = true)
    (run : scalar.host.TransitionState.ask_card y node a mid = ok (.Ok (), z, out)) :
    ∃ N', Rung sentBits x z node.state_slot.val a R N' ops (tokenAt input N.rest) seq before out ∧ N'.rest = N.rest := by
  obtain ⟨s, last, token, stored, told, F, send⟩ := ask_at (E.whole.trans whole) (E.stored ▸ store) owner attended run
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have at' := F.read
  have states' := F.states
  rw [slotted] at at' states'
  let s' : RustTime.image.HostState := { s with tx_ready_pending := s.tx_ready_pending || token.isSome, next_origin_seq := last }
  have index : indices z.hosts = indices y.hosts := layout_indices F.indices
  have hosts' : hosts sentBits z = (hosts sentBits y).set node.state_slot.val (lender sentBits y node.state_slot.val s') := by
    have := hosts_set (sentBits := sentBits) F.states F.indices F.segments F.net
    rwa [slotted] at this
  have now : (hosts sentBits y)[node.state_slot.val]? = some (lender sentBits y node.state_slot.val s) := by
    rw [hosts, List.getElem?_mapIdx, at']; rfl
  have after : N = lender sentBits y node.state_slot.val s := by
    have own : hosts sentBits y = (hosts sentBits x).set node.state_slot.val N := E.own
    have fits : node.state_slot.val < (hosts sentBits x).length := (List.getElem?_eq_some_iff.mp E.old).1
    rw [own, List.getElem?_set_self fits] at now
    exact Option.some.inj now
  have start : seq.val + ops.length = s.next_origin_seq.val := congrArg Row.cursor (E.same.symm.trans after)
  obtain ⟨rows, middle, posts⟩ := E.sent
  -- The token comes after the timers.
  have cursor : middle = s.next_origin_seq := by
    refine UScalar.eq_of_val_eq ((batch_result posts.batch).2.1.trans ?_)
    have count := congrArg List.length posts.wires
    simp only [List.length_map, sends, ready, List.length_append, List.length_mapIdx, Option.toList_none, List.length_nil,
      Nat.add_zero] at count
    rw [count]; exact start
  subst cursor
  obtain ⟨extra, batch, wires, plain⟩ : ∃ extra : List Recorded, Batch a s.next_origin_seq mid extra last out ∧
      extra.map Recorded.wire = ready a (seq.val + ops.length) (token.map (·.val)) ∧ ∀ row ∈ extra, row.marked = false := by
    cases token with
    | none =>
      cases Completion.same send
      exact ⟨[], .nil .., rfl, by simp⟩
    | some p =>
      obtain ⟨phase, named, inc, wrote⟩ := emitted_one (op := ⟨a.target, .TxReady, p, a.key.time_ns⟩) send
      refine ⟨[⟨_, none, false⟩], .cons wrote (.nil ..), ?_, by simp⟩
      simp only [List.map_cons, List.map_nil, Recorded.wire, EventProof.wire, EventProof.key, ready, Option.map_some,
        Option.toList_some]
      rw [named, ← start]; rfl
  have told : token.map (·.val) = tokenAt input N.rest := by
    have queue : R.queue = s.queue.contents.map (·.val) := congrArg Row.queue (E.same.symm.trans after)
    have busy : R.busy = s.in_service.map (·.val) := congrArg Row.busy (E.same.symm.trans after)
    have wake : (R.wake || false) = s.tx_ready_pending := congrArg Row.wake (E.same.symm.trans after)
    have seen : (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen) = seenOf y s.queue.contents := by
      rw [queue, ← E.table, List.map_map]; rfl
    rw [told, read, after, tokenAt]
    change _ = tokenOf (R.busy.toList.head?) R.wake y.image (erase s) _ R.queue
    rw [tokenOf_erase, show (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R).privateState.waiting = _ from seen, queue, busy, ← wake,
      Bool.or_false, Option.head?_toList]
  rw [← told]
  refine ⟨lender sentBits y node.state_slot.val s', ?_, ?_⟩
  · exact
      { old := E.old
        own := by
          have own : hosts sentBits y = (hosts sentBits x).set node.state_slot.val N := E.own
          change hosts sentBits z = _
          rw [hosts', own, List.set_set]; rfl
        switches := by
          refine Eq.trans ?_ E.switches
          change List.mapIdx _ z.switch_states.val = List.mapIdx _ y.switch_states.val
          rw [F.switches, F.bytes, F.orders, F.net]
        same := by
          have old : N = { R with wake := R.wake || false, cursor := seq.val + ops.length + 0, rest := N.rest } := E.same
          have count : last.val = seq.val + ops.length + (token.map (·.val)).toList.length := by
            have all := (batch_result batch).2.1
            have more := congrArg List.length wires
            simp only [List.length_map, ready] at more
            rw [all, more, start]
          have wake : (R.wake || false) = s.tx_ready_pending := congrArg Row.wake (E.same.symm.trans after)
          have made : lender sentBits y node.state_slot.val s' =
              { N with wake := s.tx_ready_pending || token.isSome, cursor := last.val } := by rw [after]; rfl
          rw [made, ← wake, count, Bool.or_false, Option.isSome_map]
          generalize N.rest = kept at old
          subst old
          rfl
        ids := by rw [← E.ids, after]; rfl
        start := E.start
        sent := ⟨rows ++ extra, last, batch_append posts.batch batch, by
          rw [List.map_append, posts.wires, wires]; simp [ready], by
          intro row inside
          exact (List.mem_append.mp inside).elim (posts.plain row) (plain row), posts.kinds⟩
        stored := stored.trans E.stored
        whole := F.whole.trans E.whole
        single := F.switches ▸ E.single
        timers := F.timers.trans E.timers
        net := F.net.trans E.net
        choices := F.choices.trans E.choices
        calm := ⟨F.calm.1.trans E.calm.1, F.calm.2.trans E.calm.2, F.calm.3.trans E.calm.3⟩
        records := fun n p => (held_host at' states' F.switches (fun _ _ => rfl) (fun _ _ => rfl)).trans (E.records n p)
        silent := F.silent.trans E.silent }
  · rw [after]; rfl

variable {image : SimulationImage (family (Role Kept))}

/-- **From `Rung` to D1g's interface.** A protocol adds only its own step.
    `quiet` and `stays` come from `InRun`. `carries` says that the timer names the packet of a sender's timers and no
    data packet, so the renewed pacing timer books nothing. -/
theorem Rung.shown {A Y : Type} {d : Driver A Rust Y} {step : Step (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {before : MachineState (family (Role Kept))} {h : model.TransitionHandler} {id : Nat} {place : Nat}
    {children blank : Children} {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (quiet : ∀ e : Raw, e.kind = .PacingTimer ∨ e.kind = .RetransmissionTimeout ∨ e.kind = .TxReady → marks e = false)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (role : handler h = (.host, kind a.kind)) (due : a.kind = .PacingTimer ∨ a.kind = .RetransmissionTimeout)
    (carries : (image.packetIdentity a.payload.val).kind = .rocePacingTimer)
    (read : before.localState ⟨id, .host, place⟩ =
      decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R)
    (empty : blank.val = [])
    (E : Rung sentBits x y place a R N ops token seq blank children)
    (does : step .host (before.localState ⟨id, .host, place⟩) a N.rest ops token) (renewed : Renewed R.rest N.rest)
    (still : (reads (H := Kept) SPRAY net fits payloads).still x)
    {source : Nat → Option CutSource} (map : CutMap image course source)
    (state : CutState image before (IsHeader x))
    (names : ∀ p ∈ token.toList, p ∈ (before.localState ⟨id, .host, place⟩).serviceQueue ∨
      (image.packetIdentity p).kind = .rocePacingTimer)
    (stays : ∀ {seq rows req r}, Alarms image step h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      seq.val = before.nextOriginSeq id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (hostStorage sentBits).timers y = req.toList →
      Stores image (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (project marks a) r →
      Moves image (counters payloads) course before ⟨id, .host, place⟩ (project marks a) r →
      reached y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) r before)) :
    ∃ seq rows req r, Shown buf image (Alarms image step) marks before x y ⟨id, .host, place⟩ h a children
      seq rows req r := by
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, ⟨lining, copies⟩, _⟩ := sync.valid
  let mid : NodeDescriptor := ⟨id, .host, place⟩
  obtain rfl : blank = noChildren := alloc.vec.Vec.ext _ _ empty
  obtain ⟨rows, last, batch, wires, plain, kinds⟩ := E.sent
  have silent : marks a = false := quiet a (due.imp_right .inl)
  have count : rows.length = ops.length + token.toList.length := by
    have := congrArg List.length wires
    simpa [sends, ready] using this
  have grown : children.val = rows.map Recorded.event := by
    have := (batch_result batch).2.2
    rw [this]; rfl
  let result := rung image (n := mid) a seq.val (before.localState mid) N.rest ops token
  have written : decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table y) N = result.nextState := by
    rw [E.table]
    simp only [result, rung]
    rw [read, E.same]
    rfl
  have pinned : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → image.cut p = none := by
    intro p timer
    by_contra cut
    exact absurd (timer.symm.trans (map.data cut)) (by decide)
  have posted : TimerRows image a rows (before.localState mid).serviceQueue (seq.val + ops.length) token := by
    refine ⟨plain, pinned _ carries, ?_⟩
    intro c inside
    have later : (project marks a).key < c.key :=
      sent_later batch c (by rw [wires]; exact List.mem_append_right _ inside)
    obtain ⟨p, named, rfl⟩ := List.mem_map.mp inside
    rcases names p named with waits | timer
    · exact queued_wake state mem live.1 later rfl owner.symm waits
    · apply WakeOrder.intact rfl
      change image.headerAt a.target.val p = false
      simp [SimulationImage.headerAt, pinned p timer]
  have body : Alarms image step h mid a (marks a) (before.localState mid) seq rows none result := by
    refine ⟨mem, owner, due, role, rfl, silent, rfl, sound.marks _ mem, sound.copies _ mem, N.rest, ops,
      token, last, children, does, kinds, batch, wires, posted, rfl⟩
  have stateN : Model.Wrote (hostStorage sentBits) x y mid N :=
    { own := E.own
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact E.switches
      others := fun _ _ _ _ _ => by rw [E.table]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩ }
  have declared := cursorAt_declared (S := hostStorage sentBits) ids range mem
  have start : seq.val = cursorAt (hostStorage sentBits) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 := E.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3, E.start]
  have marked' : ∀ row ∈ rows, marks row.event = row.marked := by
    intro row inside
    rw [plain row inside]
    refine quiet _ ?_
    have there : row.wire ∈ sends a seq.val ops ++ ready a (seq.val + ops.length) token := wires ▸ List.mem_map_of_mem inside
    have timer := (child_of kinds _ there).1
    change (kind row.event.kind = _ ∨ kind row.event.kind = _) ∧ _ ∨ kind row.event.kind = _ ∧ _ at timer
    cases k : row.event.kind <;> simp [k, kind] at timer ⊢
  have grows : payloads (before.localState mid) ≤ payloads result.nextState := by
    rw [← written, read]
    exact Nat.le_of_eq E.ids.symm
  refine ⟨seq, rows, none, result, ⟨body, start, grown, marked', ?_, ?_, ?_, ?_, fun sees => ?_, .none (.of E.net E.choices) rfl⟩⟩
  rotate_right
  · refine Reports.step sees wf (.of (es := []) rfl) (.silent E.silent) (fun p e' now => ?_) fun c inside is => ?_
    · have same := congrFun (congrArg Model.Table.current E.table) p
      change (packets y p).map resident = (packets x p).map resident at same
      rw [now] at same
      obtain ⟨e, was, eq⟩ := Option.map_eq_some_iff.mp same.symm
      exact .inr (.inr ⟨fun _ q mem => (by cases mem), .inl ⟨e, was, congrArg Resident.marked eq⟩⟩)
    · rcases (child_of kinds _ inside).1 with ⟨k | k, _⟩ | ⟨k, _⟩ <;> rw [k] at is <;> cases is
  · rw [held]
    change y.superseded_timers.val = x.superseded_timers.val ++ []
    rw [E.timers, List.append_nil]
  · change Model.arena (hostStorage sentBits) y = _
    rw [stateN.arena, written]; rfl
  · refine stateN.cursor owned ids range mem ?_
    rw [E.same, count, Nat.add_assoc]
  · have on' := on.step distinct wf.1 ids mem live.1 owner body.travels
    have issued' := issued.step (e := project marks a) wf.1 ids mem (body.issues issued grows)
    have packetless := body.packetless
    have unbooked : ∀ c ∈ result.children, ¬Books image c := fun c inside books => by
      rcases (body.children c inside).1 with ⟨_, eq⟩ | ⟨k, _⟩
      · exact absurd (eq ▸ books.2) (not_deferred carries)
      · exact absurd (k.symm.trans books.1) (by decide)
    have moves : Moves image (counters payloads) course before mid (project marks a) result := by
      refine ⟨body.travels, ?_, fun c inside came => absurd came (packetless c inside).1, ?_,
        fun c inside done => absurd done (packetless c inside).2,
        fun c inside => ⟨fun came => absurd (.inr came) (packetless c inside).1, fun timer => ?_⟩, grows, body.keeps.copies, on, issued, on', issued'⟩
      · exact fun p waits unused => absurd (List.mem_append_left _ (body.still.1 ▸ waits)) (unused.1 _ mem)
      · exact fun c inside books => absurd books (unbooked c inside)
      · rcases (body.children c inside).1 with ⟨_, eq⟩ | ⟨k, _⟩
        · rw [eq]; exact .inl carries
        · exact absurd (k.symm.trans timer) (by decide)
    have same : packets y = packets x := by simp only [packets, E.stored]
    have paths : KeepsPaths x y := .of E.net E.choices
    have shown : ∀ p, SwitchArm.content y p = SwitchArm.content x p := fun p => by simp only [SwitchArm.content, same]
    have parent : (project marks a).kind = .pacingTimer ∨ (project marks a).kind = .retransmissionTimeout :=
      due.imp (congrArg kind) (congrArg kind)
    have held' : ¬Books image (project marks a) := fun books => absurd books.2 (not_deferred carries)
    have stored : Stores image (reads SPRAY net fits payloads) x y before mid (project marks a) result :=
      { grows := grows
        kept := fun p t there => .inl (by
          change (packets y p).map _ = _ at there
          rw [same] at there; exact there)
        still := still.set E.net paths E.old E.own renewed (Nat.le_of_eq E.ids.symm) E.calm.flag E.calm.form (switches_kept (.inl E.switches))
          (E.calm.ledger ▸ still.sent)
        chosen := fun p w chose there => by
          obtain ⟨t, there⟩ := Option.ne_none_iff_exists'.mp there
          obtain ⟨e, there, _⟩ := Option.map_eq_some_iff.mp there
          exact (chosen_kept E.net still.choosing paths (E.real real).store (same ▸ there) there (.refl _)).trans chose
        noted := fun p now => .inl (noted_same paths still.choosing now)
        spent := spent_kept paths still.choosing
        queued := fun p waits => .inl (body.still.1 ▸ waits)
        records := fun m _ p => .inl (E.records m p)
        content := fun p => .inl (by simp only [reads, SwitchArm.content, same])
        sends := fun c inside came => absurd came (packetless c inside).1
        carries := fun c inside books => absurd books (unbooked c inside)
        flies := fun c inside kind => absurd (.inl kind) (packetless c inside).1
        unchanged := fun p was _ => by
          change IsHeader y p
          simpa only [IsHeader, same] using (show IsHeader x p from was)
        shortened := fun p now => .inl (by
          change IsHeader x p
          simpa only [IsHeader, same] using (show IsHeader y p from now))
        portUse := fun sw => by cases sw
        resides :=
          { waits := fun all p waits => by
              change SwitchArm.content y p ≠ none
              rw [shown p]; exact all p (body.still.1 ▸ waits)
            ends := fun p came now => by
              have now : SwitchArm.content y p ≠ none := now
              rw [shown p] at now
              rcases came with waits | ⟨kind' | books, _⟩ | gone
              · exact .inl (body.still.1.symm ▸ waits)
              · rcases parent with k | k <;> rcases kind' with kind' | kind' <;> rw [k] at kind' <;> cases kind'
              · exact absurd books held'
              · exact absurd gone now
            serves := fun p now => .inl ⟨body.still.2.1 ▸ now, fun done => by
              rcases parent with k | k <;> exact absurd (k.symm.trans done.1) (by decide)⟩
            pairs := fun c inside done => absurd done (packetless c inside).2
            wakes := fun c inside wake => by
              rcases (body.children c inside).1 with ⟨k | k, _⟩ | ⟨_, now⟩
              · rw [wake] at k; cases k
              · rw [wake] at k; cases k
              · exact now
            logs := logs_kept (r := result) (SPRAY := SPRAY) (net := net) (fits := fits) mem E.calm.ledger fun p t there => .inl (by
              change (packets y p).map _ = _ at there
              rw [same] at there; exact there) } }
    have idle : (project marks a).kind ≠ .txComplete := by
      rcases parent with k | k <;> rw [k] <;> decide
    rw [rest']
    refine ⟨stateN.range range, E.real real, ?_, ?_, on', ?_, issued',
      ⟨lining.step trivial, copies.idle wf.1 live.1 idle body.later (fun c mem => (packetless c mem).2) E.stored⟩,
      stays body (start.trans (congrFun sync.cursor id)) grown marked'
        ((congrArg (fun t => t.val) E.timers).trans sync.valid.1)
        stored moves⟩
    · intro r inside; exact fine r (E.switches ▸ inside)
    · exact sound.step wf.1 ids mem live.1 owner (body.effects before).wire body.keeps
    · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩

end DispatchProof.HostArm
