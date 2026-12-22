import Proof.Tcp.Bank
import Proof.PacketStore.Basic

/-! The two passes of `seed_image` over the packet and host tables. All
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

theorem pass_append {α : Type} (step : Book → α → Option Book) (b : Book) (xs ys : List α) :
    pass step b (xs ++ ys) = (pass step b xs).bind fun b' => pass step b' ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, pass]
    cases step b x with
    | none => rfl
    | some b' => exact ih b'

theorem pass_keyed {b b' : Book} {gs : List Generator} (kb : Keyed b)
    (run : pass retire b gs = some b') : Keyed b' := by
  induction gs generalizing b with
  | nil => cases run; exact kb
  | cons g gs ih =>
    obtain ⟨m, one, rest⟩ := Option.bind_eq_some_iff.mp run
    exact ih (retire_keyed kb one) rest

private theorem cell {α : Type} (s : Slice α) (i : Usize) (more : i < Slice.len s) :
    Slice.index_usize s i = ok (s.val[i.val]'(by simpa using more)) ∧
      s.val.drop i.val = s.val[i.val]'(by simpa using more) :: s.val.drop (i.val + 1) ∧
      ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have inside : i.val < s.val.length := by simpa using more
  refine ⟨?_, List.drop_eq_getElem_cons inside, StoreProof.succ_usize i ?_⟩
  · simp [Slice.index_usize, inside]
  · have := s.property; omega

/-- One host's generators, from position `i`. -/
theorem host_loop (c : Contract ops view read) {gs : Slice Generator} (n : Nat) :
    ∀ (i : Usize) (l : L), gs.val.length - i.val = n → Keyed (content view read l) →
      ∃ r l', tcp_ledger.acknowledge_host_loop ops l gs i = ok (r, l') ∧
        pass retire (content view read l) (gs.val.drop i.val) =
          outcome r (content view read l') := by
  induction n with
  | zero =>
    intro i l left _
    have past : ¬ i < Slice.len gs := by simp; omega
    rw [tcp_ledger.acknowledge_host_loop]
    simp only [past, ite_false]
    exact ⟨_, _, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
  | succ n ih =>
    intro i l left keys
    have more : i < Slice.len gs := by simp; omega
    obtain ⟨at', cut, j, step, next⟩ := cell gs i more
    rw [tcp_ledger.acknowledge_host_loop, cut]
    simp only [more, ite_true, at', bind_ok, pass]
    generalize gs.val[i.val]'(by simpa using more) = g
    have skip := ih j l (by omega) keys
    rw [next] at skip
    have again (b : Book) (h : retire (content view read l) g = some b) := retire_keyed keys h
    unfold retire at *
    cases kind : g.kind <;> try (simp only [step, bind_ok]; exact skip)
    rename_i s
    obtain ⟨r, l', call, res⟩ := normalize_flow c l g.flow s.highest_ack (keys _)
    simp only [kind, call, bind_ok, uncurry] at again ⊢
    cases r with
    | Ok u =>
      have good := again _ res
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, step, res, outcome,
        Option.bind_some]
      have tail := ih j l' (by omega) good
      rw [next] at tail; exact tail
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, res, outcome, Option.bind_none]
      exact ⟨_, _, rfl, rfl⟩

/-- Every host's generators, in table order. -/
def owned (hosts : List image.HostState) : List Generator := hosts.flatMap (·.generators.val)

theorem normalize_loop (c : Contract ops view read) {hosts : Slice image.HostState} (n : Nat) :
    ∀ (i : Usize) (l : L), hosts.val.length - i.val = n → Keyed (content view read l) →
      ∃ r l', tcp_ledger.normalize_image_loop ops l hosts i = ok (r, l') ∧
        pass retire (content view read l) (owned (hosts.val.drop i.val)) =
          outcome r (content view read l') := by
  induction n with
  | zero =>
    intro i l left _
    have past : ¬ i < Slice.len hosts := by simp; omega
    rw [tcp_ledger.normalize_image_loop]
    simp only [past, ite_false]
    exact ⟨_, _, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
  | succ n ih =>
    intro i l left keys
    have more : i < Slice.len hosts := by simp; omega
    obtain ⟨at', cut, j, step, next⟩ := cell hosts i more
    rw [tcp_ledger.normalize_image_loop, cut]
    simp only [more, ite_true, at', bind_ok, owned, List.flatMap_cons, pass_append]
    generalize hosts.val[i.val]'(by simpa using more) = host
    obtain ⟨r, l', call, res⟩ := host_loop c (gs := alloc.vec.Vec.deref host.generators) _
      0#usize l rfl keys
    have res : pass retire (content view read l) host.generators.val =
        outcome r (content view read l') := by simpa [alloc.vec.Vec.deref] using res
    simp only [tcp_ledger.acknowledge_host, call, bind_ok, uncurry]
    cases r with
    | Ok u =>
      simp only [outcome] at res
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, step, res, Option.bind_some]
      have tail := ih j l' (by omega) (pass_keyed keys res)
      rw [next] at tail; exact tail
    | Err e =>
      simp only [outcome] at res
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, res, outcome, Option.bind_none]
      exact ⟨_, _, rfl, rfl⟩

theorem normalize_image (c : Contract ops view read) (hosts : Slice image.HostState) (l : L)
    (keys : Keyed (content view read l)) :
    ∃ r l', tcp_ledger.normalize_image ops l hosts = ok (r, l') ∧
      pass retire (content view read l) (owned hosts.val) = outcome r (content view read l') := by
  obtain ⟨b, test, iff⟩ := c.is_empty l
  simp only [tcp_ledger.normalize_image, test, bind_ok]
  split
  · rename_i h
    have eq : content view read l = empty := by
      funext f
      simp [content, iff.mp h, empty]
    exact ⟨_, _, rfl, by rw [eq, retire_empty]; rfl⟩
  · simpa using normalize_loop c (hosts := hosts) _ 0#usize l rfl keys

def imported (view : S → Queue) (read : L → Flow → Option S) :
    core.result.Result L Conflict → Option Book
  | .Ok l => some (content view read l)
  | .Err _ => none

theorem seed_loop (c : Contract ops view read) {packets : Slice D} {hosts : Slice image.HostState}
    (n : Nat) :
    ∀ (i : Usize) (l : L), packets.val.length - i.val = n → Keyed (content view read l) →
      ∃ r, tcp_ledger.seed_loop ops packets hosts l i = ok r ∧
        (pass raw (content view read l) (packets.val.drop i.val)).bind
          (fun b => pass retire b (owned hosts.val)) = imported view read r := by
  induction n with
  | zero =>
    intro i l left keys
    have past : ¬ i < Slice.len packets := by simp; omega
    obtain ⟨r, l', run, res⟩ := normalize_image c hosts l keys
    rw [tcp_ledger.seed_loop, List.drop_eq_nil_of_le (by omega)]
    simp only [past, ite_false, bind_ok, uncurry, run, pass, Option.bind_some, res]
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] <;> exact ⟨_, rfl, rfl⟩
  | succ n ih =>
    intro i l left keys
    have more : i < Slice.len packets := by simp; omega
    obtain ⟨at', cut, j, step, next⟩ := cell packets i more
    rw [tcp_ledger.seed_loop, cut]
    generalize packets.val[i.val]'(by simpa using more) = d at at' ⊢
    obtain ⟨r, l', call, res⟩ := seed_segment c l d
    simp only [more, ite_true, at', bind_ok, uncurry, call, pass, res]
    cases r with
    | Ok u =>
      have good := raw_keyed keys (b' := content view read l') res
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, step, outcome, Option.bind_some]
      have tail := ih j l' (by omega) good
      rw [next] at tail; exact tail
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, outcome, Option.bind_none]
      exact ⟨_, rfl, rfl⟩

theorem seed_image (c : Contract ops view read) (packets : Slice D) (hosts : Slice image.HostState) :
    ∃ r, tcp_ledger.seed ops packets hosts = ok r ∧
      seeded packets.val (owned hosts.val) = imported view read r := by
  obtain ⟨l, init, start⟩ := c.new
  have eq : content view read l = empty := by funext f; simp [content, start, empty]
  obtain ⟨r, run, res⟩ := seed_loop c (packets := packets) (hosts := hosts) _ 0#usize l rfl
    (by rw [eq]; exact empty_keyed)
  rw [eq] at res
  exact ⟨r, by simp only [tcp_ledger.seed, init, bind_ok, run], by simpa [seeded] using res⟩

end TcpProof.Bank
