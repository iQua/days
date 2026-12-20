import Proof.Tcp.Bank

/-! The two passes of `seed_image` over packet and generator iterators. All
data is recorded before applying any ACK. A failure in either pass aborts
the import. The fast path with no TCP data need never consume a generator. -/

namespace TcpProof.Bank

open Aeneas Aeneas.Std Result RustTime Ledger

set_option maxHeartbeats 900000

abbrev Generator := image.FlowGeneratorState

def raw (b : Book) (p : D) : Option Book :=
  match p.kind with
  | .TcpData h =>
    (TcpHost.seed size unmarked (b p.flow) (some (h.sequence.val, p))).map (put b p.flow)
  | _ => some b

def retire (b : Book) (g : Generator) : Option Book :=
  match g.kind with
  | .Tcp s =>
    (TcpHost.normalize size cut s.highest_ack.val (b g.flow)).map (put b g.flow)
  | _ => some b

def pass {α : Type} (step : Book → α → Option Book) : Book → List α → Option Book
  | b, [] => some b
  | b, x :: xs => (step b x).bind (fun b' => pass step b' xs)

def seeded (ps : List D) (gs : List Generator) : Option Book :=
  (pass raw empty ps).bind (fun b => pass retire b gs)

def Keyed (b : Book) : Prop := ∀ f, Keys (b f)

theorem empty_keyed : Keyed empty := by simp [Keyed, Keys, empty]

theorem put_keyed {b : Book} {q : Queue} {f : Flow} (kb : Keyed b) (kq : Keys q) :
    Keyed (put b f q) := by
  intro g
  simp only [put]
  split
  · exact kq
  · exact kb g

theorem raw_keyed {b b' : Book} {p : D} (kb : Keyed b) (run : raw b p = some b') :
    Keyed b' := by
  unfold raw at run
  split at run
  · rename_i h kind
    simp only [TcpHost.seed] at run
    split at run
    · cases run
    · cases run
      exact put_keyed kb (record_keys (kb p.flow) kind)
  · cases run; exact kb

theorem retire_keyed {b b' : Book} {g : Generator} (kb : Keyed b) (run : retire b g = some b') :
    Keyed b' := by
  unfold retire at run
  split at run
  · rename_i s _
    obtain ⟨q, res, out⟩ := Option.map_eq_some_iff.mp run
    have cap : s.highest_ack.val < 2 ^ 64 := by have := s.highest_ack.hBounds; simpa using this
    rw [← out]
    exact put_keyed kb (normalize_keys cap (kb _) res).1
  · cases run; exact kb

theorem retire_empty (gs : List Generator) : pass retire empty gs = some empty := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have unchanged : retire empty g = some empty := by
      unfold retire
      split
      · exact congrArg some (put_self empty _)
      · rfl
    simp only [pass, unchanged, Option.bind_some, ih]

theorem conflict (q : Queue) (p : D) (k : ℕ) :
    q.any (fun e => e.1 == k && size e.2 != size p) = true ↔
      TcpStream.Conflicts size k (unmarked p) q := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, TcpStream.Conflicts]
  constructor
  · rintro ⟨⟨s, d⟩, mem, eq, lt⟩
    change s = k at eq
    subst s
    exact ⟨d, mem, lt⟩
  · rintro ⟨d, mem, lt⟩
    exact ⟨(k, d), mem, rfl, lt⟩

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue} {read : L → Flow → Option S}

theorem seed_segment (c : Contract ops view read) (l : L) (p : D) :
    ∃ r l', tcp_ledger.seed_segment ops l p = ok (r, l') ∧
      raw (content view read l) p = outcome r (content view read l') := by
  unfold tcp_ledger.seed_segment raw
  cases p.kind <;> try exact ⟨_, _, rfl, rfl⟩
  rename_i h
  obtain ⟨q, back, get, v, upd⟩ := c.create l p.flow
  obtain ⟨r, t, run, out, eq⟩ := record_refines c.inner q p h.sequence
  simp only [get, bind_ok, uncurry, run, TcpHost.seed]
  rewrite [← v]
  refine ⟨_, _, rfl, ?_⟩
  cases r with
  | Err e =>
    have bad : TcpStream.Conflicts size h.sequence.val (unmarked p) (view q) := by
      by_contra good
      cases eq.mpr good
    simp only [(conflict (view q) p h.sequence.val).mpr bad, ↓reduceIte, Option.map_none, outcome]
  | Ok u =>
    have good := mt (conflict (view q) p h.sequence.val).mp (eq.mp rfl)
    simp only [good, Bool.false_eq_true, ↓reduceIte, Option.map_some, outcome, updated (view := view) (upd t),
      Option.getD_some, out]

/-- A finite iterator, including the final call that returns `None`. -/
abbrev Next (T α : Type) := core.ops.function.FnMut T Unit (Option α)

inductive Reads {T α : Type} (n : Next T α) : T → List α → Prop
  | nil {t t'} : n.call_mut t () = ok (none, t') → Reads n t []
  | cons {t t' x xs} : n.call_mut t () = ok (some x, t') → Reads n t' xs → Reads n t (x :: xs)

variable {T P : Type} {n : Next T Generator} {pk : Next P D}

theorem normalize_loop (c : Contract ops view read) {t : T} {gs : List Generator}
    (it : Reads n t gs) (l : L) (keys : Keyed (content view read l)) :
    ∃ r l', tcp_ledger.normalize_image_loop ops n l t = ok (r, l') ∧
      pass retire (content view read l) gs = outcome r (content view read l') := by
  induction it generalizing l with
  | nil last =>
    rw [tcp_ledger.normalize_image_loop]
    simp only [last, bind_ok, uncurry]
    exact ⟨_, _, rfl, rfl⟩
  | @cons t t' g gs next tail ih =>
    rw [tcp_ledger.normalize_image_loop]
    simp only [next, bind_ok, uncurry, pass]
    have skip := ih l keys
    have again (b : Book) (h : retire (content view read l) g = some b) := retire_keyed keys h
    unfold retire at *
    cases kind : g.kind <;> try exact skip
    rename_i s
    obtain ⟨r, l', step, res⟩ := normalize_flow c l g.flow s.highest_ack (keys _)
    simp only [kind, step, bind_ok, uncurry] at again ⊢
    cases r with
    | Ok u =>
      have good := again _ res
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, res, outcome, Option.bind_some]
      exact ih l' good
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, res, outcome, Option.bind_none]
      exact ⟨_, _, rfl, rfl⟩

theorem normalize_image (c : Contract ops view read) {t : T} {gs : List Generator}
    (it : Reads n t gs) (l : L) (keys : Keyed (content view read l)) :
    ∃ r l', tcp_ledger.normalize_image ops n l t = ok (r, l') ∧
      pass retire (content view read l) gs = outcome r (content view read l') := by
  obtain ⟨b, test, iff⟩ := c.is_empty l
  simp only [tcp_ledger.normalize_image, test, bind_ok]
  split
  · rename_i h
    have eq : content view read l = empty := by
      funext f
      simp [content, iff.mp h, empty]
    exact ⟨_, _, rfl, by rw [eq, retire_empty]; rfl⟩
  · exact normalize_loop c it l keys

def imported (view : S → Queue) (read : L → Flow → Option S) :
    core.result.Result L Conflict → Option Book
  | .Ok l => some (content view read l)
  | .Err _ => none

theorem seed_loop (c : Contract ops view read) {t : T} {gs : List Generator}
    (it : Reads n t gs) {p : P} {ps : List D} (packets : Reads pk p ps)
    (l : L) (keys : Keyed (content view read l)) :
    ∃ r, tcp_ledger.seed_loop ops pk n p t l = ok r ∧
      (pass raw (content view read l) ps).bind (fun b => pass retire b gs) = imported view read r := by
  induction packets generalizing l with
  | nil last =>
    obtain ⟨r, l', run, res⟩ := normalize_image c it l keys
    rw [tcp_ledger.seed_loop]
    simp only [last, bind_ok, uncurry, run, pass, Option.bind_some, res]
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] <;> exact ⟨_, rfl, rfl⟩
  | @cons p p' d ds next tail ih =>
    obtain ⟨r, l', step, res⟩ := seed_segment c l d
    rw [tcp_ledger.seed_loop]
    simp only [next, bind_ok, uncurry, step, pass, res]
    cases r with
    | Ok u =>
      have good := raw_keyed keys (b' := content view read l') res
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, outcome, Option.bind_some]
      exact ih l' good
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, outcome, Option.bind_none]
      exact ⟨_, rfl, rfl⟩

theorem seed_image (c : Contract ops view read) {t : T} {gs : List Generator}
    (it : Reads n t gs) {p : P} {ps : List D} (packets : Reads pk p ps) :
    ∃ r, tcp_ledger.seed ops pk n p t = ok r ∧ seeded ps gs = imported view read r := by
  obtain ⟨l, init, start⟩ := c.new
  have eq : content view read l = empty := by funext f; simp [content, start, empty]
  obtain ⟨r, run, res⟩ := seed_loop c it packets l (by rw [eq]; exact empty_keyed)
  rw [eq] at res
  exact ⟨r, by simp only [tcp_ledger.seed, init, bind_ok, run], res⟩

end TcpProof.Bank
