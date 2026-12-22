import Proof.Dispatch.Alarm
import Proof.Dispatch.CompletionArm
import Proof.Dispatch.HostState

/-! # A queue pair's timeout on the shipped state

`Rung` says in rows what one call does to the run: it rewrites the private rest
of one host and sends timers. `Rung.shown` is the rest of the argument at D1g's
interface, once for all queue pairs. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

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
structure Rung (x y : Rust) (slot : Nat) (a : Raw) (R N : Row Kept)
    (ops : List (event.EventKind × U64)) (seq : U64) (before out : Children) : Prop where
  old : ((storage hosts).rows x .host)[slot]? = some R
  own : (storage hosts).rows y .host = ((storage hosts).rows x .host).set slot N
  switches : (storage hosts).rows y .switch = (storage hosts).rows x .switch
  same : N = { R with cursor := seq.val + ops.length, rest := N.rest }
  ids : N.rest.payloads = R.rest.payloads
  start : R.cursor = seq.val
  sent : ∃ rows last, Posts a seq ops rows before last out
  stored : y.packets = x.packets
  whole : y.local_node = x.local_node
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
  timers : y.superseded_timers = x.superseded_timers

variable {x y : Rust} {slot : Nat} {a : Raw} {R N : Row Kept} {ops : List (event.EventKind × U64)}
  {seq : U64} {before out : Children}

theorem Rung.table (E : Rung x y slot a R N ops seq before out) :
    (storage hosts).table y = (storage hosts).table x := by
  funext p
  change (packets y p).map _ = (packets x p).map _
  simp only [packets, E.stored]

/-- **`Real` survives the timeout.** -/
theorem Rung.real (E : Rung x y slot a R N ops seq before out) (real : Real (storage hosts) x) :
    Real (storage hosts) y := by
  have table : packets y = packets x := by funext p; simp only [packets, E.stored]
  have busy : N.busy = R.busy := by rw [E.same]
  have queue : N.queue = R.queue := by rw [E.same]
  refine ⟨E.whole.trans real.whole, E.single, E.stored ▸ real.store, ?_, ?_⟩
  · intro p e stored
    have count := countP_replaced (P := fun r : Row (Role Kept .host) => decide (r.busy = some p))
      (b := N) E.old
    have total : serving (storage hosts) y p = serving (storage hosts) x p := by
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

/-- **From `Rung` to D1g's interface.** A protocol adds only its own step. -/
theorem Rung.shown {A Y : Type} {d : Driver A Rust Y} {step : Step (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {before : MachineState (family (Role Kept))} {h : model.TransitionHandler} {id : Nat} {place : Nat}
    {children blank : Children}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (quiet : ∀ e : Raw, e.kind = .PacingTimer ∨ e.kind = .RetransmissionTimeout → marks e = false)
    (buf : TimerBuffer d (view (storage hosts) image (Inv image hosts good course payloads reached)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (Inv image hosts good course payloads reached))
    (sync : Synced image (view (storage hosts) image (Inv image hosts good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (role : handler h = (.host, .retransmissionTimeout)) (due : a.kind = .RetransmissionTimeout)
    (read : before.localState ⟨id, .host, place⟩ =
      decode (R := Role Kept) (k := .host) ((storage hosts).table x) R)
    (empty : blank.val = [])
    (E : Rung x y place a R N ops seq blank children)
    (does : step .host R.rest a N.rest ops)
    (stays : ∀ {seq rows req r}, Alarms image step h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      children.val = rows.map Recorded.event →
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
  have written : decode (R := Role Kept) (k := .host) ((storage hosts).table y) N = result.nextState := by
    rw [E.table]
    simp only [result, rung]
    rw [read, E.same]
    rfl
  have body : Alarms image step h mid a (marks a) (before.localState mid) seq rows none result := by
    refine ⟨mem, owner, due, role, rfl, silent, rfl, sound.marks _ mem, sound.copies _ mem, N.rest, ops,
      last, children, ?_, kinds, batch, wires, plain, rfl⟩
    rw [read]; exact does
  have stateN : Model.Wrote (storage hosts) x y mid N :=
    { own := E.own
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact E.switches
      others := fun _ _ _ _ _ p _ => congrFun E.table p }
  have declared := cursorAt_declared (S := storage hosts) ids range mem
  refine ⟨seq, rows, none, result, ⟨body, ?_, grown, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change seq.val = cursorAt (storage hosts) image x id
    refine Eq.trans ?_ declared.symm
    have at3 := E.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3, E.start]
  · intro row inside
    rw [plain row inside]
    refine quiet _ ?_
    have there : row.wire ∈ sends a seq.val ops := wires ▸ List.mem_map_of_mem inside
    have timer := (child_of kinds _ there).1
    change kind row.event.kind = _ ∨ kind row.event.kind = _ at timer
    cases k : row.event.kind <;> simp [k, kind] at timer ⊢
  · rw [held]
    change y.superseded_timers.val = x.superseded_timers.val ++ []
    rw [E.timers, List.append_nil]
  · change Model.arena (storage hosts) y = _
    rw [stateN.arena, written]; rfl
  · refine stateN.cursor owned ids range mem ?_
    rw [E.same, count]
  · rw [rest']
    refine ⟨stateN.range range, E.real real, ?_, ?_, ?_, ?_, ?_, lining.step trivial, stays body grown⟩
    · intro r inside; exact fine r (E.switches ▸ inside)
    · exact sound.step wf.1 ids mem live.1 owner (body.effects before).wire body.keeps
    · exact on.step distinct wf.1 ids mem live.1 owner body.travels
    · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩
    · refine issued.step wf.1 ids mem (body.issues issued ?_)
      change payloads (before.localState mid) ≤ payloads result.nextState
      rw [← written, read]
      exact Nat.le_of_eq E.ids.symm

end DispatchProof.HostArm
