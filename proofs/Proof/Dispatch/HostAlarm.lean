import Proof.Dispatch.Alarm
import Proof.Dispatch.Facts
import Proof.Dispatch.CompletionArm
import Proof.Dispatch.HostState

/-! # A queue pair's timeout on the shipped state

`Rung` says in rows what one call does to the run: it rewrites the private rest
of one host and sends timers. `Rung.shown` is the rest of the argument at D1g's
interface, once for all queue pairs. -/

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

/-- What a call sends: a batch whose wire form is `sends`. -/
structure Posts (a : Raw) (seq : U64) (ops : List (event.EventKind × U64)) (rows : List Recorded)
    (before : Children) (last : U64) (out : Children) : Prop where
  batch : Batch a seq before rows last out
  wires : rows.map Recorded.wire = sends a seq.val ops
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
    ∃ rows, Posts a seq (Alarm.timers tick deadline) rows before last out := by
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
      ∃ rows, Posts a seq (deadline.map (event.EventKind.RetransmissionTimeout, ·)).toList rows before last out := by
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
      exact ⟨[row], .cons wrote (.nil ..), by simp [sends, shape], by simpa using plain, by simp⟩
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
      simp only [Alarm.timers, sends, Option.map_some, Option.toList_some, List.singleton_append,
        List.mapIdx_cons, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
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

/-! ## One timeout, in rows -/

/-- **What a queue pair's timeout does to the run.** The host at `slot` has row
    `R` before and `N` after. Only its private rest and its cursor change. -/
structure Rung (sentBits : SentBits) (x y : Rust) (slot : Nat) (a : Raw) (R N : Row Kept)
    (ops : List (event.EventKind × U64)) (seq : U64) (before out : Children) : Prop where
  old : ((hostStorage sentBits).rows x .host)[slot]? = some R
  own : (hostStorage sentBits).rows y .host = ((hostStorage sentBits).rows x .host).set slot N
  switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch
  same : N = { R with cursor := seq.val + ops.length, rest := N.rest }
  ids : N.rest.payloads = R.rest.payloads
  start : R.cursor = seq.val
  sent : ∃ rows last, Posts a seq ops rows before last out
  stored : y.packets = x.packets
  whole : y.local_node = x.local_node
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
  timers : y.superseded_timers = x.superseded_timers
  net : y.image = x.image
  choices : y.spray = x.spray
  calm : Calm x y
  records : ∀ n p, HostArm.held y n p = HostArm.held x n p
  /-- A timeout moves no packet, so it records none. -/
  silent : ledger y = ledger x

variable {x y : Rust} {slot : Nat} {a : Raw} {R N : Row Kept} {ops : List (event.EventKind × U64)}
  {seq : U64} {before out : Children}

theorem Rung.table (E : Rung sentBits x y slot a R N ops seq before out) :
    (hostStorage sentBits).table y = (hostStorage sentBits).table x := by
  funext p
  change (packets y p).map _ = (packets x p).map _
  simp only [packets, E.stored]

/-- **`Real` survives the timeout.** -/
theorem Rung.real (E : Rung sentBits x y slot a R N ops seq before out) (real : Real (hostStorage sentBits) x) :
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

variable {image : SimulationImage (family (Role Kept))}

/-- **From `Rung` to D1g's interface.** A protocol adds only its own step.
    `quiet` and `stays` come from `InRun`. `token` says that the timer carries a
    token and no data packet, so the renewed pacing timer books nothing. -/
theorem Rung.shown {A Y : Type} {d : Driver A Rust Y} {step : Step (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {before : MachineState (family (Role Kept))} {h : model.TransitionHandler} {id : Nat} {place : Nat}
    {children blank : Children} {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (quiet : ∀ e : Raw, e.kind = .PacingTimer ∨ e.kind = .RetransmissionTimeout → marks e = false)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (role : handler h = (.host, .retransmissionTimeout)) (due : a.kind = .RetransmissionTimeout)
    (token : (image.packetIdentity a.payload.val).kind = .rocePacingTimer)
    (read : before.localState ⟨id, .host, place⟩ =
      decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R)
    (empty : blank.val = [])
    (E : Rung sentBits x y place a R N ops seq blank children)
    (does : step .host R.rest a N.rest ops) (renewed : Renewed R.rest N.rest)
    (still : (reads (H := Kept) SPRAY net fits payloads).still x)
    (stays : ∀ {seq rows req r}, Alarms image step h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      seq.val = before.nextOriginSeq id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (hostStorage sentBits).timers y = req.toList →
      Stores image (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (project marks a) r →
      Moves image (counters payloads) course before ⟨id, .host, place⟩ (project marks a) r →
      reached y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) r before)) :
    ∃ seq rows req r, Shown buf image (Alarms image step) marks before x y ⟨id, .host, place⟩ h a children
      seq rows req r := by
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining, _⟩ := sync.valid
  let mid : NodeDescriptor := ⟨id, .host, place⟩
  obtain rfl : blank = Plain.blank := alloc.vec.Vec.ext _ _ empty
  obtain ⟨rows, last, batch, wires, plain, kinds⟩ := E.sent
  have silent : marks a = false := quiet a (.inr due)
  have count : rows.length = ops.length := by
    have := congrArg List.length wires
    simpa [sends] using this
  have grown : children.val = rows.map Recorded.event := by
    have := (batch_result batch).2.2
    rw [this]; rfl
  let result := rung (n := mid) a seq.val (before.localState mid) N.rest ops
  have written : decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table y) N = result.nextState := by
    rw [E.table]
    simp only [result, rung]
    rw [read, E.same]
    rfl
  have body : Alarms image step h mid a (marks a) (before.localState mid) seq rows none result := by
    refine ⟨mem, owner, due, role, rfl, silent, rfl, sound.marks _ mem, sound.copies _ mem, N.rest, ops,
      last, children, ?_, kinds, batch, wires, plain, rfl⟩
    rw [read]; exact does
  have stateN : Model.Wrote (hostStorage sentBits) x y mid N :=
    { own := E.own
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact E.switches
      others := fun _ _ _ _ _ => .of fun p _ => congrFun E.table p }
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
    have there : row.wire ∈ sends a seq.val ops := wires ▸ List.mem_map_of_mem inside
    have timer := (child_of kinds _ there).1
    change kind row.event.kind = _ ∨ kind row.event.kind = _ at timer
    cases k : row.event.kind <;> simp [k, kind] at timer ⊢
  have grows : payloads (before.localState mid) ≤ payloads result.nextState := by
    rw [← written, read]
    exact Nat.le_of_eq E.ids.symm
  refine ⟨seq, rows, none, result, ⟨body, start, grown, marked', ?_, ?_, ?_, ?_, fun sees => ?_, .none (.of E.net E.choices) rfl⟩⟩
  rotate_right
  · refine Reports.step sees wf (.of (es := []) rfl) (.silent E.silent) (fun p e' now => ?_) fun c inside is => ?_
    · have same := congrFun E.table p
      change (packets y p).map resident = (packets x p).map resident at same
      rw [now] at same
      obtain ⟨e, was, eq⟩ := Option.map_eq_some_iff.mp same.symm
      exact .inr (.inr ⟨fun _ q mem => (by cases mem), .inl ⟨e, was, congrArg Resident.marked eq⟩⟩)
    · rcases (child_of kinds _ inside).1 with k | k <;> rw [k] at is <;> cases is
  · rw [held]
    change y.superseded_timers.val = x.superseded_timers.val ++ []
    rw [E.timers, List.append_nil]
  · change Model.arena (hostStorage sentBits) y = _
    rw [stateN.arena, written]; rfl
  · refine stateN.cursor owned ids range mem ?_
    rw [E.same, count]
  · have on' := on.step distinct wf.1 ids mem live.1 owner body.travels
    have issued' := issued.step (e := project marks a) wf.1 ids mem (body.issues issued grows)
    have packetless := body.packetless
    have moves : Moves image (counters payloads) course before mid (project marks a) result := by
      refine ⟨body.travels, ?_, fun c inside came => absurd came (packetless c inside).1, ?_,
        fun c inside done => absurd done (packetless c inside).2,
        fun c inside => ⟨fun came => absurd (.inr came) (packetless c inside).1, fun _ => ?_⟩, grows, body.keeps.copies, on, issued, on', issued'⟩
      · exact fun p waits unused => absurd (List.mem_append_left _ (body.still.1 ▸ waits)) (unused.1 _ mem)
      · intro c inside books
        obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp inside
        exact absurd books.2 (not_deferred token)
      · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp inside
        exact .inl token
    have same : packets y = packets x := by simp only [packets, E.stored]
    have paths : KeepsPaths x y := .of E.net E.choices
    have shown : ∀ p, SwitchArm.content y p = SwitchArm.content x p := fun p => by simp only [SwitchArm.content, same]
    have silentKind : (project marks a).kind = .retransmissionTimeout := by change kind a.kind = _; rw [due]; rfl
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
        carries := fun c inside books => by
          obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp inside
          exact absurd books.2 (not_deferred token)
        flies := fun c inside kind => absurd (.inl kind) (packetless c inside).1
        resides :=
          { waits := fun all p waits => by
              change SwitchArm.content y p ≠ none
              rw [shown p]; exact all p (body.still.1 ▸ waits)
            ends := fun p came now => by
              have now : SwitchArm.content y p ≠ none := now
              rw [shown p] at now
              rcases came with waits | ⟨kind' | books, _⟩ | gone
              · exact .inl (body.still.1.symm ▸ waits)
              · have := silentKind
                rcases kind' with kind' | kind' <;> rw [this] at kind' <;> cases kind'
              · exact absurd (silentKind.symm.trans books.1) (by decide)
              · exact absurd gone now
            serves := fun p now => .inl ⟨body.still.2.1 ▸ now, fun done => absurd (silentKind.symm.trans done.1) (by decide)⟩
            pairs := fun c inside done => absurd done (packetless c inside).2
            wakes := fun c inside wake => by rcases (body.children c inside).1 with k | k <;> rw [wake] at k <;> cases k
            logs := logs_kept (r := result) (SPRAY := SPRAY) (net := net) (fits := fits) mem E.calm.ledger fun p t there => .inl (by
              change (packets y p).map _ = _ at there
              rw [same] at there; exact there) } }
    rw [rest']
    refine ⟨stateN.range range, E.real real, ?_, ?_, on', ?_, issued', lining.step trivial,
      stays body (start.trans (congrFun sync.cursor id)) grown marked'
        ((congrArg (fun t => t.val) E.timers).trans sync.valid.1)
        stored moves⟩
    · intro r inside; exact fine r (E.switches ▸ inside)
    · exact sound.step wf.1 ids mem live.1 owner (body.effects before).wire body.keeps
    · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩

end DispatchProof.HostArm
