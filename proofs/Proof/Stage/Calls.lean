import Proof.Stage.Publication
import Proof.Stage.Recording

/-! Concrete effects seen through the four methods of `stage::Batch`.
The host owns the indexes, event payloads and buffers. It supplies the
input of each extracted operation and stores the returned value. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.scalar RustTime.event
open TcpProof.Host (tagged)

structure Host where
  generators : Table
  stages : Slots
  causes : Pending
  rows : Records
  queue : EventProof.Children
  cursor : U64

abbrev Release := StageSpec.Release Cause DaysExecutor.Event

def Took (x y : Pending) (flow : U64) (c : Cause) : Prop :=
  ∃ (S : Type) (read : Feed S CauseKey) (s : S) (xs : List CauseKey) (n : Usize),
    Reads read s xs ∧ (∀ k ∈ xs, IndexedCause x k) ∧ 1 + xs.length ≤ Usize.max ∧
    stage.take read x flow s = ok ((some c, n), y)

/-- The host supplies only its scan, actual accesses and write-backs.
No clause specifies the order of the calls, the chosen position, or
how the buffers or the other slots should look after a call. -/
structure Calls {S : Type} (spray : Bool) (ops : stage.Batch S) (host : S → stage.Work → Host)
    (p : Event) (full : Bool) : Prop where
  stop : ∀ x v y w, ops.ready x v = ok (.Ok none, y, w) →
    Scanned (host x v).generators (view (host x v).stages) none ∧ host y w = host x v
  ready : ∀ x v y w c, ops.ready x v = ok (.Ok (some c), y, w) →
    ∃ i : Usize, ∃ g stageBefore stageAfter slots causes,
      Scanned (host x v).generators (view (host x v).stages) (some i.val) ∧
      (host x v).generators.val[i.val]? = some g ∧
      view (host x v).stages i.val = some stageBefore ∧
      stage_index.mark_active (host x v).stages i = ok (some stageAfter, slots) ∧
      Took (host x v).causes causes g.flow c ∧
      host y w = { host x v with stages := slots, causes := causes }
  prepare : ∀ x v y w flow plan (i : Usize) g, ops.prepare x v flow = ok (.Ok plan, y, w) →
    (host x v).generators.val[i.val]? = some g → g.flow = flow →
    ∃ put updated, stage_index.slot_mut (host x v).generators i = ok (g, put) ∧
      host y w = { host x v with generators := put updated }
  record : ∀ x v y w c n active, ops.record x v c n active = ok (.Ok (), y, w) →
    ∃ rows, RecordedAt full (host x v).rows rows c n active ∧
      host y w = { host x v with rows := rows }
  publish : ∀ x v y w plan, ops.publish spray x v plan = ok (.Ok (), y, w) →
    ∃ head next out, Submitted p (host x v).cursor next (host x v).queue out head plan ∧
      host y w = { host x v with cursor := next, queue := out }

structure Move (p : Event) (x y : Host) (full : Bool) (n i : Nat) (r : Release) : Prop where
  scan : Scanned x.generators (view x.stages) (some i)
  retired : ∃ a, view y.stages i = some a ∧ a.activated = true
  frame : ∀ j, j ≠ i → y.stages.val[j]? = x.stages.val[j]? ∧
    y.generators.val[j]? = x.generators.val[j]?
  flow : ∃ g, x.generators.val[i]? = some g ∧ r.cause.flow = g.flow
  spent : StageSpec.Spent r.cause (pending x.causes) (pending y.causes)
  recorded : logRows y.rows = logRows x.rows ++ (if full then [((r.cause, true), n)] else [])
  submitted : ∃ head plan, Submitted p x.cursor y.cursor x.queue y.queue head plan ∧
    r.children = children p x.cursor head plan
  published : y.queue.val.map tagged = x.queue.val.map tagged ++ r.children
  cursor : y.cursor.val = x.cursor.val + r.children.length

theorem Took.spent {x y : Pending} {flow : U64} {c : Cause} (step : Took x y flow c) :
    c.flow = flow ∧ StageSpec.Spent c (pending x) (pending y) := by
  obtain ⟨S, read, s, xs, n, feed, index, room, run⟩ := step
  obtain ⟨o, count, after, eq, claim⟩ := take_cause read x flow s xs feed index room
  rw [run, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, _⟩, rfl⟩ := eq
  exact claim.2

/-- Derive one whole frame. In particular the other generator slots are
independent of which sender implementation was selected. -/
theorem activation_frame {S : Type} {spray : Bool} {ops : stage.Batch S}
    {host : S → stage.Work → Host} {p : Event} {full : Bool} (calls : Calls spray ops host p full)
    {x a b d y : S} {x' a' b' d' y' : stage.Work} {c : Cause} {plan : stage.Publication} {n : U64}
    (ready : ops.ready x x' = ok (.Ok (some c), a, a'))
    (prepare : ops.prepare a a' c.flow = ok (.Ok plan, b, b'))
    (record : ops.record b b' c n true = ok (.Ok (), d, d'))
    (publish : ops.publish spray d d' plan = ok (.Ok (), y, y')) :
    ∃ i head, Move p (host x x') (host y y') full n.val i
      ⟨c, children p (host x x').cursor head plan⟩ := by
  obtain ⟨i, g, s, t, slots, causes, scan, get, atSlot, marked, took, ha⟩ :=
    calls.ready x x' a a' c ready
  obtain ⟨flow, spent⟩ := took.spent
  obtain ⟨m, flag, retired, other⟩ := mark_active _ _ _ atSlot
  rw [marked, ok.injEq, Prod.mk.injEq] at flag
  obtain ⟨_, rfl⟩ := flag
  have getA : (host a a').generators.val[i.val]? = some g := by rw [ha]; exact get
  obtain ⟨put, update, borrow, hb⟩ := calls.prepare a a' b b' c.flow plan i g prepare getA flow.symm
  obtain ⟨_, back, read, _, frame⟩ :=
    generator_frame (host a a').generators i (List.getElem?_eq_some_iff.mp getA).1
  rw [borrow, ok.injEq, Prod.mk.injEq] at read
  obtain ⟨_, rfl⟩ := read
  obtain ⟨rows, wrote, hd⟩ := calls.record b b' d d' c n true record
  obtain ⟨head, next, out, issued, hy⟩ := calls.publish d d' y y' plan publish
  obtain ⟨append, inc⟩ := publication _ _ _ _ _ _ _ issued
  have row := logged wrote
  refine ⟨i.val, head, ?_⟩
  simp only [hy, hd, hb, ha] at issued append inc row frame ⊢
  exact ⟨scan, ⟨_, retired, rfl⟩, fun j ne => ⟨other j ne, (frame update).2 j ne⟩,
    ⟨g, get, flow⟩, spent, row, ⟨head, plan, issued, rfl⟩, append, inc⟩

end StageProof
