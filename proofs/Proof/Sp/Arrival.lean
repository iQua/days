import Proof.Sp.Rank
import Proof.Queue.Role

/-! Bind the caller's ordered descriptor sequence to both live Q1 queue
steps. Admission acts on the byte count, capacity and the actual packet.
Every drop or error leaves the represented waiting bands unchanged. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open PfcControl.Switch PfcControl.SwitchRole PfcControl.Reception PfcControl.Switch.Storage
open QueueRole (Arrived Line placed decision verdict Admitted after)

variable {T Q K C : Type} {lookup : Lookup T} {ctx : T} {ops : scalar.queue.Waiting Q}
  {values : Q → List PayloadId} {lanes : pfc.order.Lane K} {ctrl : pfc.reception.Controllers C}
  {xs history : List Entry} {t : Slice U64} {left right : Slice PayloadId}
  {e : Event} {w : Q} {p : Entry} {b : pfc.egress.Buffer K}

def kept : core.result.Result pfc.egress.Admission ExecutionError → Bool
  | .Ok a => a.kept
  | .Err _ => false

/-- Both physical and canonical post-states, with the same packet occurrence. -/
def Enqueued (t : Slice U64) (xs history : List Entry) (p : Entry)
    (out : core.result.Result pfc.egress.Admission ExecutionError) (result : List PayloadId) : Prop :=
  let ys := if kept out then xs.insertIdx (SpSpec.rank (level t) xs p) p else xs
  result = ids ys ∧
    SpSpec.Represents (level t) ys (SpSpec.enqueue history p (kept out))

theorem ids_insert (xs : List Entry) (n : Nat) (p : Entry) :
    ids (xs.insertIdx n p) = (ids xs).insertIdx n p.2.id := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.insertIdx_succ_cons]
      change x.2.id :: ids (xs.insertIdx n p) = (x.2.id :: ids xs).insertIdx (n+1) p.2.id
      rw [List.insertIdx_succ_cons, ih]

/-- Credit may veto a grant or drop a frame before writing the queue.
Whenever it inserts, its VecDeque insert has this same ID sequence. -/
theorem insert_ids (node : NodeId) (valid : t.val ≠ []) (rows : Rows lookup ctx left right xs)
    (rep : SpSpec.Represents (level t) xs history) (p : Entry) :
    ∃ i, sp.rank lookup node t p.2.flow left right ctx = ok (.Ok i) ∧
      i.val ≤ xs.length ∧
      (ids xs).insertIdx i.val p.2.id = ids (xs.insertIdx (SpSpec.rank (level t) xs p) p) ∧
      SpSpec.Represents (level t) (xs.insertIdx i.val p) (history ++ [p]) := by
  obtain ⟨i, call, rank, fits, _⟩ := rank_refines node valid rows rep p
  exact ⟨i, call, fits, by rw [rank, ids_insert], by rw [rank]; exact rep.enqueue p true⟩

private theorem placed_agrees {i : Usize} {out : core.result.Result pfc.egress.Admission ExecutionError}
    {input result : List PayloadId} {id : PayloadId}
    (rep : SpSpec.Represents (level t) xs history) (queue : input = ids xs)
    (rank : i.val = SpSpec.rank (level t) xs p) (payload : id = p.2.id)
    (write : result = after (.At i) input id out) :
    Enqueued t xs history p out result := by
  refine ⟨?_, rep.enqueue p (kept out)⟩
  rw [write, queue, payload]
  cases out with
  | Err => rfl
  | Ok o => cases h : o.kept <;> simp [kept, h, after, placed, rank, ids_insert]

private theorem plain_write {pending attached pending' : Bool} {drops bytes drops' bytes' : U64}
    {size : Nat} {busy : Option PayloadId} {input result : List PayloadId}
    {i : Usize} {d : Option QueueSpec.Action}
    {out : core.result.Result pfc.egress.Admission ExecutionError}
    (step : Arrived e pending drops bytes size attached busy input (.At i) d
      (out, bytes', pending', drops', result)) :
    result = after (.At i) input e.payload out := by
  cases d with
  | none =>
    simp only [Arrived, Prod.mk.injEq] at step
    rw [step.1, step.2.2.2.2]; rfl
  | some a =>
    simp only [Arrived] at step
    by_cases keep : QueueSpec.kept a = true
    · rw [ite_eq_left keep] at step
      obtain ⟨_, _, eq⟩ := step
      simp only [Prod.mk.injEq] at eq
      rw [eq.1, eq.2.2.2.2]; rfl
    · rw [ite_eq_right keep] at step
      by_cases room : drops.val + 1 ≤ QueueSpec.maxWord
      · rw [ite_eq_left room] at step
        obtain ⟨_, _, eq⟩ := step
        simp only [Prod.mk.injEq] at eq
        rw [eq.1, eq.2.2.2.2]; rfl
      · rw [ite_eq_right room] at step
        simp only [Prod.mk.injEq] at step
        rw [step.1, step.2.2.2.2]; rfl

theorem arrive_plain (lanes : pfc.order.Lane K) (ctrl : pfc.reception.Controllers C)
    (line : Line ops values) (w : Q) (e : Event) (slot : U64) (p : Entry)
    (id : e.payload = p.2.id) (valid : t.val ≠ []) (rows : Rows lookup ctx left right xs)
    (rep : SpSpec.Represents (level t) xs history) (queue : values w = ids xs)
    (pol : model.DropMarkPolicy) (adm : Admitted pol) (cap seed : U64)
    (b : pfc.egress.Buffer K) (unordered : b.order = none)
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool) (drops : U64)
    (short : (values w).length ≤ U64.max) :
    ∃ i, sp.rank lookup e.target t p.2.flow left right ctx = ok (.Ok i) ∧
      i.val = SpSpec.rank (level t) xs p ∧
    ∃ count : U64, count.val = (values w).length ∧
    ∃ out b' pending' drops' w',
      scalar.queue.arrive lanes ctrl ops e slot p.2 p.1 none pol cap seed
        b ⟨none, link, busy⟩ pending drops w (.At i) none = ok (out, b', pending', drops', w') ∧
      b'.order = none ∧
      Arrived e pending drops b.bytes p.2.size_bytes.val link.isSome busy (values w) (.At i)
        (decision pol cap count b.bytes p.2 seed e slot)
        (out, b'.bytes, pending', drops', values w') ∧
      Enqueued t xs history p out (values w') := by
  obtain ⟨i, call, rank, bound, _⟩ := rank_refines e.target valid rows rep p
  have fits : QueueRole.Place.fits (.At i) (values w).length := by simpa [QueueRole.Place.fits, queue, ids] using bound
  obtain ⟨count, hc, out, b', pending', drops', w', run, noOrder, step⟩ :=
    QueueRole.arrive_plain (lanes := lanes) (ctrl := ctrl) line w e slot p.2 p.1 pol adm
      cap seed b unordered link busy pending drops (.At i) fits short
  exact ⟨i, call, rank, count, hc, out, b', pending', drops', w', run, noOrder, step,
    placed_agrees rep queue rank id (plain_write step)⟩

variable {contents : K → List U64} {sets : Sets C} {m : Pfc.PauseMask}
  {cursor : U64} {l : Option LinkId} {hop : PfcControl.Switch.Hop}

theorem arrive_monitored (line : Line ops values) (w : Q) (valid : t.val ≠ [])
    (rows : Rows lookup ctx left right xs) (rep : SpSpec.Represents (level t) xs history)
    (queue : values w = ids xs) (pol : model.DropMarkPolicy) (adm : Admitted pol)
    (cap seed : U64) (short : (values w).length ≤ U64.max)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (counts : Counts ctrl sets m) (rings : Rings lanes contents) (room : Space (xs.map (traffic hop)))
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool) (drops : U64)
    (phase : e.key.phase.val = 0) (id : e.payload = p.2.id) (positive : 0 < p.2.size_bytes.val)
    (classes : p.1.priority.val < 8 ∧ p.1.feedback_priority.val < 8)
    (resolved : l = hop p.1 p.2.kind) :
    ∃ i, sp.rank lookup e.target t p.2.flow left right ctx = ok (.Ok i) ∧
      i.val = SpSpec.rank (level t) xs p ∧
    ∃ count : U64, count.val = (values w).length ∧
    ∃ priority h out b' pending' drops' w', priority.val = (traffic hop p).priority ∧
      scalar.queue.arrive lanes ctrl ops e 0#u64 p.2 p.1 l pol cap seed b
        ⟨some sets, link, busy⟩ pending drops w (.At i) none = ok (out, b', pending', drops', w') ∧
      AdmissionView contents b cursor (xs.map (traffic hop)) m link busy pending drops e l
        priority h (traffic hop p) (verdict e.target (decision pol cap count b.bytes p.2 seed e 0#u64))
        (out, b', pending', drops') ∧
      Enqueued t xs history p out (values w') := by
  obtain ⟨i, call, rank, bound, _⟩ := rank_refines e.target valid rows rep p
  have fits : QueueRole.Place.fits (.At i) (values w).length := by simpa [QueueRole.Place.fits, queue, ids] using bound
  obtain ⟨count, hc, pr, h, out, b', pending', drops', w', eq, run, step, write⟩ :=
    QueueRole.arrive_monitored (v := p) line w pol adm cap seed (.At i) fits short pre counts
      rings room link busy pending drops phase id positive classes resolved
  exact ⟨i, call, rank, count, hc, pr, h, out, b', pending', drops', w', eq, run, step,
    placed_agrees rep queue rank id write⟩

/-- ECN writes are a packet-store update after the decision. Re-reading
the admitted packet with the written bit gives exactly the same IDs,
class and rank. Even the represented history can use that updated value. -/
theorem stored_packet {out : core.result.Result pfc.egress.Admission ExecutionError}
    {result : List PayloadId} (rep : SpSpec.Represents (level t) xs history)
    (actual : Enqueued t xs history p out result) (bit : Bool) :
    let q : Entry := (p.1, {p.2 with ecn_marked := bit})
    Enqueued t xs history q out result ∧ traffic hop q = traffic hop p := by
  refine ⟨⟨?_, rep.enqueue _ _⟩, rfl⟩
  have same := actual.1
  cases h : kept out <;> simp only [h, ite_true, Bool.false_eq_true, ite_false, ids_insert] at same ⊢
  all_goals exact same

/-- SP has no private FIFO class index. Its arbitrary-rank insertion
meets the monitored buffer's accounting obligation. -/
theorem sp_placement (t : Slice U64) (xs : List Entry) (p : Entry)
    (keep : Bool) (hop : PfcControl.Switch.Hop) :
    let ys := if keep then xs.insertIdx (SpSpec.rank (level t) xs p) p else xs
    Placement false keep (xs.map (traffic hop)) (ys.map (traffic hop)) (traffic hop p) := by
  cases keep with
  | false => rfl
  | true =>
    exact ⟨(List.perm_insertIdx p xs (SpSpec.rank_le (level t) xs p)).map (traffic hop),
      fun h => False.elim (by cases h)⟩

theorem monitored_buffer {priority : Usize} {h : priority.val < 8}
    {link : Option LinkId} {busy : Option PayloadId} {pending pending' : Bool}
    {drops drops' : U64} {b' : pfc.egress.Buffer K} {out : pfc.egress.Admission}
    {answer : PfcControl.Threshold.Decision}
    (plain : b.order = none)
    (step : AdmissionView contents b cursor (xs.map (traffic hop)) m link busy pending drops e l
      priority h (traffic hop p) answer (.Ok out, b', pending', drops')) (t : Slice U64) :
    let ys := if out.kept then xs.insertIdx (SpSpec.rank (level t) xs p) p else xs
    BufferView contents b' (ys.map (traffic hop)) cursor := by
  simp only [AdmissionView] at step
  split at step
  · cases step
  · obtain ⟨_, _, _, _, _, preserve⟩ := step
    exact preserve out rfl _ (by rw [plain]; exact sp_placement _ _ _ _ _)

end SpProof
