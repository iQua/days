import Proof.Tcp.Normalize

/-! The outer map in `tcp_ledger.rs`. A map indexes independent queues.
This contract concerns only ordinary map operations, including the write
back from a mutable borrow. The branches that allocate and retire queues
and the logic for each packet and ACK are the extracted Rust functions. -/

namespace TcpProof.Bank

open Aeneas Aeneas.Std Result RustTime Ledger

set_option maxHeartbeats 800000

abbrev Flow := event.FlowId
abbrev Book := Flow → Queue

def put {α : Type} (b : Flow → α) (f : Flow) (v : α) : Flow → α :=
  fun g => if g = f then v else b g

def empty : Book := fun _ => []

variable {L S : Type}

def content (view : S → Queue) (read : L → Flow → Option S) (l : L) : Book :=
  fun f => ((read l f).map view).getD []

structure Contract (ops : tcp_ledger.Flows L S) (view : S → Queue)
    (read : L → Flow → Option S) : Prop where
  inner : MapContract ops.SegmentsInst view
  new : ∃ l, ops.new = ok l ∧ ∀ f, read l f = none
  is_empty : ∀ l, ∃ b, ops.is_empty l = ok b ∧ (b = true ↔ ∀ f, read l f = none)
  get : ∀ l f, ops.queue l f = ok (read l f)
  borrow : ∀ l f, ∃ back, ops.queue_mut l f = ok (read l f, back) ∧
    ∀ v, v.isSome = (read l f).isSome → read (back v) = put (read l) f v
  create : ∀ l f, ∃ q back, ops.queue_or_default l f = ok (q, back) ∧
    view q = content view read l f ∧ ∀ v, read (back v) = put (read l) f (some v)
  erase : ∀ l f, ∃ l', ops.remove_flow l f = ok l' ∧ read l' = put (read l) f none

variable {ops : tcp_ledger.Flows L S} {view : S → Queue} {read : L → Flow → Option S}

theorem put_self {α : Type} (a : Flow → α) (f : Flow) :
    put a f (a f) = a := by
  funext g
  by_cases e : g = f <;> simp [put, e]

theorem put_twice {α : Type} (a : Flow → α) (f : Flow) (x y : α) :
    put (put a f x) f y = put a f y := by
  funext g
  by_cases e : g = f <;> simp [put, e]

theorem updated {l l' : L} {f : Flow} {v : Option S} (h : read l' = put (read l) f v) :
    content view read l' = put (content view read l) f ((v.map view).getD []) := by
  funext g
  by_cases e : g = f <;> simp [content, h, put, e]

theorem ordered (c : Contract ops view read) (l : L) (f : Flow) :
    (content view read l f).Pairwise (fun a b => a.1 < b.1) := by
  unfold content
  cases read l f with
  | none => exact .nil
  | some q => exact c.inner.sorted q

/-- One instantiation is the imported, possibly overlapping queue. The
other is the admitted sender's cumulative ACK on a tiled queue. -/
theorem lift_ack (c : Contract ops view read) (l : L) (f : Flow) (k : U64)
    (step : Queue → Option Queue) (missing : step [] = some [])
    (inner : ∀ m, view m = content view read l f →
      ∃ r m', tcp_ledger.acknowledge ops.SegmentsInst m f k = ok (r, m') ∧
        step (view m) = outcome r (view m')) :
    ∃ r l', tcp_ledger.acknowledge_segments ops l f k = ok (r, l') ∧
      (step (content view read l f)).map (put (content view read l) f) =
        outcome r (content view read l') ∧
      (r = .Ok () → (content view read l' f = [] ↔ read l' f = none)) := by
  obtain ⟨back, br, upd⟩ := c.borrow l f
  unfold tcp_ledger.acknowledge_segments
  simp only [br, bind_ok, uncurry]
  cases has : read l f with
  | none =>
    have nil : content view read l f = [] := by simp [content, has]
    have same : read (back none) = read l := by rw [upd none (by simp [has]), ← has, put_self]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [nil, missing, Option.map_some]
      have eq : put (content view read l) f [] = content view read l := by rw [← nil, put_self]
      simp only [outcome, eq, Option.some.injEq]
      funext g
      simp only [content, same]
    · simp [same, has, content]
  | some q =>
    have back_some (v : S) := upd (some v) (by simp [has])
    have v : view q = content view read l f := by simp [content, has]
    obtain ⟨r, q', run, res⟩ := inner q v
    simp only [run, bind_ok, uncurry, ← v, res]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, _, rfl, rfl, by simp⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, c.inner.is_empty,
        outcome, Option.map_some]
      cases he : view q' with
      | nil =>
        obtain ⟨l', del, d⟩ := c.erase (back (some q')) f
        rw [back_some, put_twice] at d
        simp only [List.isEmpty_nil, ↓reduceIte, del, bind_ok]
        exact ⟨_, _, rfl, congrArg some (updated (view := view) d).symm, by simp [content, d, put]⟩
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, ?_, ?_⟩
        · simp only [updated (view := view) (back_some q'), Option.map_some, Option.getD_some, he]
        · simp [content, back_some, put, he]

theorem acknowledge_segments (c : Contract ops view read) (l : L) (f : Flow) (k : U64)
    {una nxt : ℕ} (adm : Admitted una nxt (content view read l f)) (lo : una ≤ k.val)
    (hi : k.val ≤ nxt) :
    ∃ l', tcp_ledger.acknowledge_segments ops l f k = ok (.Ok (), l') ∧
      content view read l' = put (content view read l) f
        (TcpStream.acknowledge size cut k.val (content view read l f)) ∧
      Admitted k.val nxt (content view read l' f) ∧ (content view read l' f = [] ↔ read l' f = none) := by
  obtain ⟨r, l', run, res, erased⟩ := lift_ack c l f k
    (fun q => some (TcpStream.acknowledge size cut k.val q)) rfl (by
      intro m v
      obtain ⟨m', step, out⟩ := acknowledge_refines c.inner m f k (v.symm ▸ adm) hi
      exact ⟨_, _, step, by simp only [outcome, out]⟩)
  cases r with
  | Err e => cases res
  | Ok u =>
    have eq := (Option.some.inj res).symm
    refine ⟨l', run, eq, ?_, erased rfl⟩
    rw [eq]
    simp only [put, ↓reduceIte]
    exact acknowledge_admitted adm (ordered c l f) lo hi (by have := k.hBounds; simpa using this)

/-- A normalization error is exactly an inconsistent overlapping suffix. -/
theorem normalize_flow (c : Contract ops view read) (l : L) (f : Flow) (k : U64)
    (keys : Keys (content view read l f)) :
    ∃ r l', tcp_ledger.acknowledge_segments ops l f k = ok (r, l') ∧
      (TcpHost.normalize size cut k.val (content view read l f)).map (put (content view read l) f) =
        outcome r (content view read l') := by
  obtain ⟨r, l', run, res, _⟩ := lift_ack c l f k (TcpHost.normalize size cut k.val) rfl
    (fun m v => normalize_refines c.inner m f k (v.symm ▸ keys))
  exact ⟨_, _, run, res⟩

end TcpProof.Bank
