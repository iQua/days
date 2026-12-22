import Proof.Pfc.Release

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.scalar
open EventProof (Children)
open LeanGuard.Days.Semantics

variable {port : pfc.Port} {parent : Event} {header : image.PfcHeader} {p : Port} {f : Frame}

private theorem claim (inp : Switch.Input port parent header p f)
    (last : released p f) {hit : Option (Usize × PayloadId)}
    (first : Switch.First (f.maskAfter p.mask) p.waiting 0 hit) :
    ∃ ready : Option PayloadId, ready.map UScalar.val = wake p f ∧
      (if core.option.Option.is_none port.in_service then
        if port.ready then ok (port.ready, none) else
          match hit with
          | none => ok (port.ready, none)
          | some pair => ok (true, some pair.2)
       else ok (port.ready, none)) = ok (p.ready || (wake p f).isSome, ready) := by
  have idle : core.option.Option.is_none port.in_service = p.busy.isNone := by
    rw [← inp.busy]
    simp [core.option.Option.is_none]
  have chosen : hit.map (fun x => x.2.val) =
      (eligible (f.maskAfter p.mask) p.waiting).map Waiting.payload := by
    have h := congrArg (Option.map Prod.snd) first
    simpa [eligible, Option.map_map, Function.comp_def] using h
  rw [idle, inp.ready]
  cases busy : p.busy.isNone with
  | false => exact ⟨none, by simp [wake, busy], by simp [wake, busy]⟩
  | true =>
    cases pending : p.ready with
    | true => exact ⟨none, by simp [wake, pending], rfl⟩
    | false =>
      have eq : wake p f = hit.map (fun x => x.2.val) := by
        rw [chosen]
        simp [eligible, wake, busy, pending, last]
      rw [eq]
      cases hit <;> exact ⟨_, rfl, rfl⟩

private theorem silent (inp : Switch.Input port parent header p f)
    (stop : Nat) (pairs : List Pair) (edit : pfc.Change)
    (record : Switch.RecordView edit.record (step .switch p f).record)
    (table : Generators) (children : Children) (still : released p f = false) :
    Output parent p f stop pairs table port.cursor children
      ⟨edit.record, parent.payload, port.ready, port.cursor, false,
        alloc.vec.Vec.new _, .Ok ()⟩ table children := by
  have clear : (proposal p f stop pairs).children = [] := by
    simp [proposal, step, restartPairs, wake, still, requests, issue]
  have none : effects p f stop pairs = [] := by simp [effects, affected, still]
  refine ⟨record, congrArg DaysExecutor.Event.payload inp.frame,
    by simp [proposal, step, wake, still, inp.ready], still.symm, ?_⟩
  have fits : port.cursor.val ≤ maxWord := U64.le_max _
  simp only [none, proposal_resumes, clear, List.map_nil, List.find?_nil, List.takeWhile_nil]
  exact ⟨[], .nil _, rfl, by simp [Issued, fits]⟩

/-- One physical PFC host event. The abstract input contains the complete
parked inventory. Only the addressed class's iterator is needed in Rust.
There is no assumption about release, eligibility, rate timer activity,
restart arithmetic, or the availability of origin numbers. -/
theorem receive_host_refines {C S T : Type} {lookup : Switch.ClassRead C}
    {c : C} {left right : Slice PayloadId} {next : Positions S} {it : S}
    {read : Priority T} {ctx : T} {pairs : List Pair} {table : Generators}
    (stop : U64) (children : Children) (inp : Switch.Input port parent header p f)
    (queue : Switch.Rows lookup c left right p.waiting)
    (enumerates : Enumerates next it (pairs.filter fun q => q.parked.priority == f.header.priority))
    (view : PairTable read ctx f.now table.items
      (pairs.filter fun q => q.parked.priority == f.header.priority))
    (room : 2 * (pairs.filter fun q => q.parked.priority == f.header.priority).length ≤ Usize.max)
    (space : children.val.length + (proposal p f stop.val pairs).children.length ≤ Usize.max) :
    ∃ actual final out,
      pfc.resume.Port.receive_host lookup next read port parent header stop (left, right)
        c table none it ctx children = ok (actual, final, out) ∧
      Output parent p f stop.val pairs table port.cursor children actual final out := by
  obtain ⟨edit, runEdit, record, release, gates⟩ := Switch.apply_refines inp
  have consumed : parent.payload.val = f.payload := congrArg DaysExecutor.Event.payload inp.frame
  simp only [pfc.resume.Port.receive_host, runEdit, bind_ok, release]
  cases last : released p f with
  | false =>
    exact ⟨_, _, _, rfl, silent inp stop.val pairs edit record table children last⟩
  | true =>
    obtain ⟨hit, reads, scan, first, _⟩ := Switch.scan_refines queue gates
    obtain ⟨ready, wakeup, decideReady⟩ := claim inp last first
    have time : parent.key.time_ns.val = f.now := congrArg (fun e => e.key.timeNs) inp.frame
    obtain ⟨status, final, rows, timers, run, batch⟩ :=
      restart_all_refines (parent := parent) table stop enumerates (time.symm ▸ view) room
    simp only [time] at batch
    have selected : affected p f pairs =
        pairs.filter fun q => q.parked.priority == f.header.priority := by
      simp [affected, last]
    rw [← selected] at batch
    obtain ⟨written, applied, order, done⟩ := batch
    simp only [↓reduceIte, scan, bind_ok, run, uncurry]
    conv =>
      pattern (if core.option.Option.is_none port.in_service then _ else _)
      tactic =>
        refine Eq.trans ?_ decideReady
        cases hit <;> rfl
    simp only [bind_ok, uncurry]
    let plan := proposal p f stop.val pairs
    have planned : plan.resumes = (effects p f stop.val pairs).map Effect.restart :=
      proposal_resumes p f stop.val pairs
    split at done
    · rename_i fits
      have ⟨ok, log⟩ := done
      have all := all_fit fits
      rw [all] at order
      have scheduledTimers : timers.deref.val.map timerRequest =
          (plan.resumes.filter Restart.armed).map fun r => Request.timer r.tick r.pair.token := by
        rw [← armed, planned]
        simpa [alloc.vec.Vec.deref, effects, Slice.from_val] using order
      have later : ∀ r ∈ plan.resumes, r.armed → f.now < r.tick := by
        rw [planned]
        simp only [effects, selected, List.map_map, Function.comp_def]
        exact fun r hr _ => view.later stop.val r hr
      have enough : children.val.length + (requests (wake p f) plan.resumes).length ≤ Usize.max := by
        rw [← issue_length f p.cursor]
        exact space
      obtain ⟨status', cursor, out, issueRun, issued⟩ := issue_refines parent f port.cursor ready
        timers.deref children (wake p f) plan.resumes inp.frame wakeup scheduledTimers later enough
      rw [inp.cursor] at issued
      simp only [ok, issueRun, bind_ok, uncurry]
      refine ⟨_, _, _, rfl, ?_⟩
      refine ⟨record, consumed, rfl, last.symm, ?_⟩
      refine ⟨written, applied, ?_⟩
      rw [proposal_resumes, effects, fits]
      exact ⟨log, issued⟩
    · rename_i bad failed
      obtain ⟨id, flow, error⟩ := done
      rw [error]
      refine ⟨_, _, _, rfl, ?_⟩
      refine ⟨record, consumed, rfl, last.symm, ?_⟩
      refine ⟨written, applied, ?_⟩
      rw [proposal_resumes, effects, failed]
      exact ⟨rfl, rfl, rfl, id, flow, rfl⟩

end PfcControl.Host
