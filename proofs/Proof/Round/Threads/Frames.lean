import Proof.Round.Code.Run
import Proof.Round.Threads.Histories

/-! # What a round and a merge leave alone

`run_round` and `merge_batch` change only some fields of the worker. This holds without `Holds`, so the loop of a worker can be read before anything is
known about its LPs: a round sends batches with its own number, replies once and goes to the next number, and a merge counts one batch. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof RoundProof RoundCode
open DispatchProof.Completion (bound same)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {w w' : cpu.rounds.Worker H M} {t t' : T}
  {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}

set_option hygiene false in
/-- The branch in which a call returned an error. -/
macro "fails" : tactic => `(tactic| (cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run))

/-! ## A merge -/

/-- The worker changed LPs, its index and its counters. -/
def Beside (w w' : cpu.rounds.Worker H M) : Prop := w' = { w with lps := w'.lps, index := w'.index, counters := w'.counters }

theorem Beside.trans {w₁ w₂ w₃ : cpu.rounds.Worker H M} (a : Beside w₁ w₂) (b : Beside w₂ w₃) : Beside w₁ w₃ := by
  unfold Beside at *; rw [b, a]

theorem beside_choice {e : event.NodeId × spray.SprayPacketChoice} (run : cpu.rounds.merge_choice c.store.heap c.store.map c.search.ops w e p = ok (.Ok (), w')) : Beside w w' := by
  obtain ⟨⟨r, back⟩, own, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err => cases same run
  | Ok lp =>
  obtain ⟨ts, install, run⟩ := bound run
  cases same run
  obtain ⟨_, _, _, back⟩ := owned_is own
  obtain ⟨v, is, _⟩ := back { lp with transitions := ts }
  rw [is]; rfl

theorem beside_record {e : scalar.hpcc.OutboundHpccInt} (run : cpu.rounds.merge_record c.store.heap c.store.map c.search.ops w e p = ok (.Ok (), w')) : Beside w w' := by
  obtain ⟨⟨r, back⟩, own, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err => cases same run
  | Ok lp =>
  obtain ⟨⟨r, ts⟩, install, run⟩ := bound run
  cases same run
  obtain ⟨_, _, _, back⟩ := owned_is own
  obtain ⟨v, is, _⟩ := back { lp with transitions := ts }
  rw [is]; rfl

theorem beside_sack_reply {e : event.NodeId × event.PayloadId × image.SackReply} (run : cpu.rounds.merge_sack_reply c.store.heap c.store.map c.search.ops w e p = ok (.Ok (), w')) : Beside w w' := by
  obtain ⟨_, _, _⟩ := e
  obtain ⟨⟨r, back⟩, own, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err => cases same run
  | Ok lp =>
  obtain ⟨⟨r, ts⟩, install, run⟩ := bound run
  cases same run
  obtain ⟨_, _, _, back⟩ := owned_is own
  obtain ⟨v, is, _⟩ := back { lp with transitions := ts }
  rw [is]; rfl

theorem beside_envelope {e : cpu.RemoteEnvelope} {past : U64} (run : cpu.rounds.merge_envelope c.store.heap c.store.map c.search.ops w e past p = ok (.Ok (), w')) : Beside w w' := by
  obtain ⟨r, own, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => fails
  | Ok v =>
  obtain ⟨o, s⟩ := v
  cases same branch
  dsimp only at run
  simp only [uncurry] at run
  split at run
  · cases same run
  split at run
  · obtain ⟨_, _, run⟩ := bound run; cases same run
  obtain ⟨⟨sl, deref⟩, d, run⟩ := bound run
  obtain ⟨⟨lo, get⟩, g, run⟩ := bound run
  cases lo with
  | none => cases same run
  | some lp =>
  obtain ⟨b, eq, run⟩ := bound run
  split at run
  swap
  · cases same run
  obtain ⟨⟨r, ts⟩, install, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => fails
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨⟨r, fe⟩, insert, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => fails
  | Ok u' =>
  cases same branch
  dsimp only at run
  obtain ⟨⟨r, index, probes⟩, lower, run⟩ := bound run
  cases same run
  rfl

theorem beside_choices : ∀ {v v' : alloc.vec.Vec (event.NodeId × spray.SprayPacketChoice)} {w : cpu.rounds.Worker H M},
    cpu.rounds.merge_choices_loop c.store.heap c.store.map c.search.ops v w p = ok (.Ok (), w', v') → Beside w w' := by
  intro v
  generalize size : v.val.length = k
  induction k generalizing v with
  | zero =>
    intro v' w run
    rw [cpu.rounds.merge_choices_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | some t => rw [popped pop] at size; simp at size
    | none => cases same run; rfl
  | succ k ih =>
    intro v' w run
    rw [cpu.rounds.merge_choices_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some e =>
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u' =>
    cases same branch
    exact (beside_choice one).trans (ih (by rw [popped pop] at size; simpa using size) run)

theorem beside_records : ∀ {v v' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt} {w : cpu.rounds.Worker H M},
    cpu.rounds.merge_telemetry_loop c.store.heap c.store.map c.search.ops v w p = ok (.Ok (), w', v') → Beside w w' := by
  intro v
  generalize size : v.val.length = k
  induction k generalizing v with
  | zero =>
    intro v' w run
    rw [cpu.rounds.merge_telemetry_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | some t => rw [popped pop] at size; simp at size
    | none => cases same run; rfl
  | succ k ih =>
    intro v' w run
    rw [cpu.rounds.merge_telemetry_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some e =>
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u' =>
    cases same branch
    exact (beside_record one).trans (ih (by rw [popped pop] at size; simpa using size) run)

theorem beside_sack : ∀ {v v' : alloc.vec.Vec (event.NodeId × event.PayloadId × image.SackReply)} {w : cpu.rounds.Worker H M},
    cpu.rounds.merge_sack_loop c.store.heap c.store.map c.search.ops v w p = ok (.Ok (), w', v') → Beside w w' := by
  intro v
  generalize size : v.val.length = k
  induction k generalizing v with
  | zero =>
    intro v' w run
    rw [cpu.rounds.merge_sack_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | some t => rw [popped pop] at size; simp at size
    | none => cases same run; rfl
  | succ k ih =>
    intro v' w run
    rw [cpu.rounds.merge_sack_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some e =>
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u' =>
    cases same branch
    exact (beside_sack_reply one).trans (ih (by rw [popped pop] at size; simpa using size) run)

theorem beside_envelopes {v : Slice cpu.RemoteEnvelope} {past : U64} : ∀ {w : cpu.rounds.Worker H M} {read : Usize},
    cpu.rounds.merge_envelopes_loop c.store.heap c.store.map c.search.ops w v past p read = ok (.Ok (), w') → Beside w w' := by
  intro w read
  generalize size : v.val.length - read.val = k
  induction k generalizing w read with
  | zero =>
    intro run
    rw [cpu.rounds.merge_envelopes_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run; rfl
  | succ k ih =>
    intro run
    rw [cpu.rounds.merge_envelopes_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨e, here, run⟩ := bound run
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u =>
    cases same branch
    dsimp only at run
    obtain ⟨next, inc, run⟩ := bound run
    exact (beside_envelope one).trans (ih (by have := step_is inc; omega) run)

/-- What a merge does to the rest of the worker: it counts one batch. -/
structure Counts (w w' : cpu.rounds.Worker H M) : Prop where
  worker : w'.worker = w.worker
  round : w'.round = w.round
  command : w'.command = w.command
  early : w'.early = w.early
  past : w'.past_ns = w.past_ns
  merged : w'.merged.val = w.merged.val + 1

theorem merge_counts (links : Links L out said) {b : cpu.rounds.Batch} {past : U64}
    (run : cpu.rounds.merge_batch HPCC S PORTS c.store.heap c.store.map c.search.ops L w b past p t = ok (.Ok (), w', t')) :
    Counts w w' ∧ out t' = out t ∧ said t' = said t := by
  obtain ⟨⟨n, t₁⟩, now, run⟩ := bound run
  obtain ⟨out₁, said₁⟩ := links.now now
  dsimp only at run
  have all {w₁ : cpu.rounds.Worker H M} {b' : cpu.rounds.Batch} (kin : Beside w w₁) (fin : finish L w₁ t₁ b' n = ok (.Ok (), w', t')) :
      Counts w w' ∧ out t' = out t ∧ said t' = said t := by
    obtain ⟨_, out₂, said₂, more, _, is⟩ := finished links fin
    refine ⟨?_, out₂.trans out₁, said₂.trans said₁⟩
    unfold Beside at kin
    have field {β : Type} (g : cpu.rounds.Worker H M → β) (h : g { w with lps := w₁.lps, index := w₁.index, counters := w₁.counters } = g w) : g w₁ = g w :=
      (congrArg g kin).trans h
    constructor
    · rw [is]; exact field (·.worker) rfl
    · rw [is]; exact field (·.round) rfl
    · rw [is]; exact field (·.command) rfl
    · rw [is]; exact field (·.early) rfl
    · rw [is]; exact field (·.past_ns) rfl
    · rw [more, field (·.merged) rfl]
  have envelopes {u : cpu.rounds.Worker H M} {side} (changed : Beside w u)
      (run : afterBlocks c p L t₁ past n b u side = ok (.Ok (), w', t')) :
      Counts w w' ∧ out t' = out t ∧ said t' = said t := by
    obtain ⟨⟨r, w₂⟩, envs, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u =>
    cases same branch
    exact all (changed.trans (beside_envelopes envs)) run
  have blocks {u : cpu.rounds.Worker H M} {sp f} (changed : Beside w u)
      (run : afterChoices c p L t₁ past n b u PORTS sp f = ok (.Ok (), w', t')) :
      Counts w w' ∧ out t' = out t ∧ said t' = said t := by
    cases PORTS with
    | false => exact envelopes changed run
    | true =>
    cases f with
    | Int _ => exact envelopes changed run
    | WithSack pair =>
      obtain ⟨rs, bs⟩ := pair
      obtain ⟨⟨r, w₂, bs'⟩, receive, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => fails
      | Ok u =>
      cases same branch
      exact envelopes (changed.trans (beside_sack receive)) run
  have choices {u : cpu.rounds.Worker H M} {sp f} (changed : Beside w u)
      (run : afterRecords c p L t₁ past n b u S PORTS sp f = ok (.Ok (), w', t')) :
      Counts w w' ∧ out t' = out t ∧ said t' = said t := by
    cases S with
    | false => exact blocks changed run
    | true =>
      obtain ⟨⟨r, w₂, sp'⟩, choose, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => fails
      | Ok u =>
      cases same branch
      exact blocks (changed.trans (beside_choices choose)) run
  obtain ⟨round, env, side⟩ := b
  cases side with
  | none => exact envelopes (u := w) (side := none) rfl run
  | some s =>
    cases HPCC with
    | false => exact choices (u := w) (sp := s.spray) (f := s.feedback) rfl run
    | true =>
      obtain ⟨⟨v, back⟩, hpcc, run⟩ := bound run
      obtain ⟨⟨r, w₁, v₁⟩, records, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => fails
      | Ok u =>
      cases same branch
      exact choices (sp := s.spray) (f := back v₁) (beside_records records) run

/-! ## A round -/

/-- The worker changed LPs, its index, its buffers, its batches and its counters. -/
def Inside (w w' : cpu.rounds.Worker H M) : Prop :=
  w' = { w with lps := w'.lps, index := w'.index, buffers := w'.buffers, outgoing := w'.outgoing, counters := w'.counters }

theorem Inside.trans {w₁ w₂ w₃ : cpu.rounds.Worker H M} (a : Inside w₁ w₂) (b : Inside w₂ w₃) : Inside w₁ w₃ := by
  unfold Inside at *; rw [b, a]

theorem inside_first (links : Links L out said) {slot : Usize} {horizon : U64}
    (run : cpu.rounds.run_first HPCC S PORTS c.store.heap c.store.map c.search.ops L w slot horizon p t = ok (.Ok (), w', t')) :
    Inside w w' ∧ out t' = out t ∧ said t' = said t := by
  obtain ⟨⟨lp, back⟩, read, run⟩ := bound run
  have all {W : Bool} (run : one HPCC S W PORTS c p L w slot horizon t lp back = ok (.Ok (), w', t')) : Inside w w' ∧ out t' = out t ∧ said t' = said t := by
    obtain ⟨⟨r, lp₁, b, o⟩, process, run⟩ := bound run
    dsimp only at run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok v =>
    cases same branch
    dsimp only at run
    obtain ⟨next, peek, run⟩ := bound run
    obtain ⟨⟨r, index, probes⟩, update, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u =>
    cases same branch
    dsimp only at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, t₁⟩, ran, run⟩ := bound run
    cases same run
    exact ⟨rfl, links.ran ran⟩
  cases HPCC with
  | true => exact all run
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b, has, run⟩ := bound run
    cases b <;> exact all run

section
open Lean.Order

theorem inside_processes (links : Links L out said) {horizon : U64} : ∀ (w : cpu.rounds.Worker H M) (t : T),
    Says (fun v => v.1 = .Ok () → Inside w v.2.1 ∧ out v.2.2 = out t ∧ said v.2.2 = said t)
      (cpu.rounds.run_processes_loop HPCC S PORTS c.store.heap c.store.map c.search.ops L horizon w p t) := by
  refine cpu.rounds.run_processes_loop.fixpoint_induct HPCC S PORTS c.store.heap c.store.map c.search.ops L horizon p
    (fun loop => ∀ (w : cpu.rounds.Worker H M) (t : T), Says (fun v => v.1 = .Ok () → Inside w v.2.1 ∧ out v.2.2 = out t ∧ said v.2.2 = said t) (loop w t)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_apply (fun _ => Says _) _ (limits _) | apply admissible_pi; intro)
  · intro loop ih w t v run fine
    obtain ⟨⟨o, w₁⟩, due, run⟩ := bound run
    obtain ⟨⟨first, index, pops, probes⟩, peek, due⟩ := bound due
    have inside : Inside w w₁ := by
      cases first with
      | none => cases same due; rfl
      | some f =>
        dsimp only at due
        simp only [uncurry] at due
        split at due <;> cases same due <;> rfl
    cases o with
    | none => cases same run; exact ⟨inside, rfl, rfl⟩
    | some slot =>
      obtain ⟨⟨r, w₂, t₂⟩, one, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
      | Ok u =>
      cases same branch
      obtain ⟨in₂, out₂, said₂⟩ := inside_first links one
      obtain ⟨in₃, out₃, said₃⟩ := ih w₂ t₂ v run fine
      exact ⟨(inside.trans in₂).trans in₃, out₃.trans out₂, said₃.trans said₂⟩
end

/-- What a round does to the rest of the worker, and what it sends: the batches `bs`, at most one for each owner, and the reply `r`. -/
structure Turned (w w' : cpu.rounds.Worker H M) (bs : List (Usize × cpu.rounds.Batch)) (r : cpu.rounds.RoundReply) : Prop where
  worker : w'.worker = w.worker
  round : w'.round.val = w.round.val + 1
  command : w'.command = none
  early : w'.early = w.early
  merged : w'.merged = 0#u64
  once : bs.Pairwise fun a b => a.1.val < b.1.val
  number : ∀ b ∈ bs, b.2.round = w.round
  reply : r.round = w.round ∧ r.worker.val = w.worker.val % 2 ^ 32 ∧ ∀ o, Has r.owners o ↔ ∃ b ∈ bs, b.1.val = o

theorem round_turned (links : Links L out said) {horizon : U64}
    (run : cpu.rounds.run_round HPCC S PORTS c.store.heap c.store.map c.search.ops L w horizon p t = ok (.Ok (), w', t')) :
    ∃ bs r, Turned w w' bs r ∧ out t' = out t ++ bs ∧ said t' = said t ++ [r] := by
  obtain ⟨first, _, run⟩ := bound run
  obtain ⟨t₁, start, run⟩ := bound run
  obtain ⟨⟨began, t₂⟩, now, run⟩ := bound run
  dsimp only at run
  obtain ⟨o₁, op, run⟩ := bound run
  obtain ⟨out₁, said₁⟩ := links.started start
  obtain ⟨out₂, said₂⟩ := links.now now
  obtain ⟨⟨r, w₁, t₃⟩, all, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => fails
  | Ok u =>
  cases same branch
  obtain ⟨inside, out₃, said₃⟩ := inside_processes links { w with outgoing := o₁ } t₂ _ all rfl
  obtain ⟨⟨o₂, w₂⟩, peek, run⟩ := bound run
  have w₂is := (pending_is peek).2
  obtain ⟨early, both, run⟩ := bound run
  obtain ⟨b, check, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨⟨r, w₃, t₄⟩, send, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => fails
  | Ok owners =>
  cases same branch
  obtain ⟨own₀, fresh, send⟩ := bound send
  obtain ⟨⟨r, v, k, t₅⟩, loop, send⟩ := bound send
  cases same send
  obtain ⟨bs, out₄, said₄, _, order, each, _, has, _⟩ := sent_batches links loop
  obtain ⟨⟨ended, t₆⟩, now', run⟩ := bound run
  obtain ⟨out₅, said₅⟩ := links.now now'
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨id, cast, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨next, inc, run⟩ := bound run
  obtain ⟨⟨yes, t₇⟩, reply, run⟩ := bound run
  simp only [uncurry] at run
  split at run
  swap
  · cases same run
  next is =>
  subst is
  obtain ⟨out₆, said₆⟩ := links.reply reply
  obtain ⟨r, said₆, isWorker, isRound, isOwners⟩ : ∃ r : cpu.rounds.RoundReply, said t₇ = said t₆ ++ [r] ∧ r.worker = id ∧ r.round = w₂.round ∧
    r.owners = owners := ⟨_, said₆, rfl, rfl, rfl⟩
  cases same run
  unfold Inside at inside
  have worker : w₂.worker = w.worker := by rw [w₂is]; exact congrArg (·.worker) inside
  have round : w₂.round = w.round := by rw [w₂is]; exact congrArg (·.round) inside
  have early' : w₂.early = w.early := by rw [w₂is]; exact congrArg (·.early) inside
  have more : next.val = w₂.round.val + 1 := by
    have := UScalar.add_equiv w₂.round 1#u64
    rw [inc] at this; simpa using this.2.1
  refine ⟨bs, r, ⟨worker, by rw [← round]; exact more, rfl, early', rfl, order, fun e mem => ?_, isRound.trans round, ?_, fun o => ?_⟩, ?_, ?_⟩
  · obtain ⟨_, b₀, _, _, is⟩ := each e mem
    rw [is]; exact round
  · rw [isWorker, ← same cast, worker]; simp [UScalar.cast_val_eq]
  · rw [isOwners, has]
    exact ⟨fun h => h.resolve_left (no_owner fresh o), .inr⟩
  · rw [out₆, out₅, out₄, out₃, out₂, out₁]
  · rw [said₆, said₅, said₄, said₃, said₂, said₁]

/-! ## What a worker hears

A round and a merge take nothing from the channels. `Links` does not say this, but it holds for every list that only `reply` extends, so also for the replies
with a mark in front if `heard` has changed. -/

/-- If `heard` has changed, one reply more. -/
theorem Hears.marked (hears : Hears L out said heard) (a : List cpu.rounds.Inbound) (r : cpu.rounds.RoundReply) :
    ∃ m : T → List cpu.rounds.RoundReply, (∀ s, m s = [] ↔ heard s = a) ∧ (∀ s, (m s).length ≤ 1) ∧ Links L out fun s => m s ++ said s := by
  classical
  refine ⟨fun s => if heard s = a then [] else [r], fun s => by by_cases h : heard s = a <;> simp [h], fun s => by dsimp only; split <;> simp, ?_⟩
  constructor
  · intro t n t' run; obtain ⟨one, two⟩ := hears.now run; exact ⟨one, by dsimp only; rw [hears.now' run, two]⟩
  · intro t e t' run; obtain ⟨one, two⟩ := hears.started run; exact ⟨one, by dsimp only; rw [hears.started' run, two]⟩
  · intro t n e k s r' t' run; obtain ⟨one, two⟩ := hears.ran run; exact ⟨one, by dsimp only; rw [hears.ran' run, two]⟩
  · intro t o b t' run; obtain ⟨one, two⟩ := hears.send run; exact ⟨one, by dsimp only; rw [hears.send' run, two]⟩
  · intro t r' t' run; obtain ⟨one, two⟩ := hears.reply run; exact ⟨one, by dsimp only; rw [hears.reply' run, two, List.append_assoc]⟩
  · intro t b b' t' run; obtain ⟨one, two, three, four⟩ := hears.emptied run; exact ⟨one, two, three, by dsimp only; rw [hears.emptied' run, four]⟩

/-- A call that adds a fixed number of replies, whatever the replies are, takes nothing. -/
theorem Hears.quiet (hears : Hears L out said heard) (r : cpu.rounds.RoundReply) {k : Nat}
    (adds : ∀ said' : T → List cpu.rounds.RoundReply, Links L out said' → (said' t').length = (said' t).length + k) : heard t' = heard t := by
  obtain ⟨m, is, _, links⟩ := Hears.marked hears (heard t) r
  have one := adds _ links
  have two := adds _ hears.toLinks
  simp only [List.length_append, (is t).mpr rfl, List.length_nil] at one
  exact (is t').mp (List.eq_nil_iff_length_eq_zero.mpr (by omega))

theorem merge_quiet (hears : Hears L out said heard) {b : cpu.rounds.Batch} {past : U64}
    (run : cpu.rounds.merge_batch HPCC S PORTS c.store.heap c.store.map c.search.ops L w b past p t = ok (.Ok (), w', t')) : heard t' = heard t :=
  Hears.quiet hears ⟨0#u32, 0#u32, 0#u64, none, .Inline 0#u64, 0#u64⟩ (k := 0) fun _ links => congrArg List.length (merge_counts links run).2.2

theorem round_quiet (hears : Hears L out said heard) {horizon : U64}
    (run : cpu.rounds.run_round HPCC S PORTS c.store.heap c.store.map c.search.ops L w horizon p t = ok (.Ok (), w', t')) : heard t' = heard t :=
  Hears.quiet hears ⟨0#u32, 0#u32, 0#u64, none, .Inline 0#u64, 0#u64⟩ (k := 1) fun _ links => by
    obtain ⟨_, _, _, _, is⟩ := round_turned links run
    rw [is, List.length_append]; rfl

end ThreadCode
