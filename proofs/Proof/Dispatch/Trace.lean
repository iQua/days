import Proof.Dispatch.Run
import Proof.Dispatch.Records
import DaysExecutor.ReplayAlgebra

/-! # Lifting Full recording through every call in a stopped prefix

The record log describes successful raw sink writes, keyed by the actual
parent, including multiple writes in the same handler. The handler must
supply its actual record sequence and an unchanged view of the four
observation fields between writes. No normalized result is assumed.
-/

namespace DispatchProof.Trace

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec QueueRecord

def Sorted (xs : List PacketDescriptor) : Prop := xs.Pairwise fun x y => x.id < y.id

private theorem lower (p : PacketDescriptor) (n : Nat) (new : n < p.id)
    (xs : List PacketDescriptor) (old : ∀ x ∈ xs, n < x.id) :
    ∀ x ∈ installDescriptor p xs, n < x.id := by
  induction xs with
  | nil => simpa [installDescriptor] using new
  | cons y ys ih =>
    have h := old y (by simp)
    have rest := fun x (mem : x ∈ ys) => old x (List.mem_cons_of_mem y mem)
    rw [installDescriptor]
    split
    · rename_i eq
      rw [List.forall_mem_cons, joinedObservation_id y p eq]
      exact ⟨h, rest⟩
    split
    · exact List.forall_mem_cons.mpr ⟨new, old⟩
    · exact List.forall_mem_cons.mpr ⟨h, ih rest⟩

theorem ordered {xs : List PacketDescriptor} (h : Sorted xs) (p : PacketDescriptor) :
    Sorted (installDescriptor p xs) := by
  unfold Sorted at *
  induction xs with
  | nil => simp [installDescriptor]
  | cons x xs ih =>
    obtain ⟨all, good⟩ := List.pairwise_cons.mp h
    rw [installDescriptor]
    split
    · rename_i eq
      rw [List.pairwise_cons, joinedObservation_id x p eq]
      exact ⟨all, good⟩
    rename_i ne
    split
    · rename_i le
      have lt := Nat.lt_of_le_of_ne (show p.id ≤ x.id from le) ne
      exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
        ⟨lt, fun y mem => Nat.lt_trans lt (all y mem)⟩, h⟩
    · rename_i gt
      exact List.pairwise_cons.mpr
        ⟨lower p _ (Nat.lt_of_not_ge gt) xs all, ih good⟩

variable {T B : Type} {ops : scalar.record.Sink T} {view : T → Records B}
         {sched : Moment → Records B → Status} {classify : Classify}

/-- The resident store, scheduler and other state may change between
    record calls. These are the fields visible under Full observation. -/
structure Stable (s t : Records B) : Prop where
  mode : t.full = s.full
  totals : t.totals = s.totals
  retained : t.retained = s.retained
  departures : t.departures = s.departures
  arrivals : t.arrivals = s.arrivals

inductive Writes (ops : scalar.record.Sink T) (view : T → Records B) (classify : Classify)
    (n : event.NodeId) (k : event.EventKey) :
    T → RunSummary → List PacketDescriptor → List RecordedDeparture → List RecordedArrival → T → Prop
  | nil (t) : Writes ops view classify n k t RunSummary.zero [] [] [] t
  | skip {t v u delta ps ds as'} (same : Stable (view t) (view v))
      (tail : Writes ops view classify n k v delta ps ds as' u) :
      Writes ops view classify n k t delta ps ds as' u
  | source {t v u p delta ps ds as'}
      (call : scalar.record.sourced ops t n p = ok (.Ok (), v))
      (tail : Writes ops view classify n k v delta ps ds as' u) :
      Writes ops view classify n k t ((sourced p.size_bytes.val).add delta)
        (descriptor classify p :: ps) ds as' u
  | depart {t v u p delta ps ds as'}
      (call : scalar.record.departure ops t n p k = ok (.Ok (), v))
      (tail : Writes ops view classify n k v delta ps ds as' u) :
      Writes ops view classify n k t ((departed p.size_bytes.val).add delta)
        (descriptor classify p :: ps) (⟨EventProof.key k, p.id.val, k.time_ns.val⟩ :: ds) as' u
  | arrive {t v u p d delta ps ds as'}
      (call : scalar.record.arrival ops t n p k d = ok (.Ok (), v))
      (tail : Writes ops view classify n k v delta ps ds as' u) :
      Writes ops view classify n k t ((received d p.size_bytes.val).add delta)
        (descriptor classify p :: ps) ds
        (⟨EventProof.key k, p.id.val, k.time_ns.val, disposition d⟩ :: as') u
  | trim {t v u p size delta ps ds as'}
      (call : scalar.record.trimmed ops t n p k size = ok (.Ok (), v))
      (tail : Writes ops view classify n k v delta ps ds as' u) :
      Writes ops view classify n k t ((received .Admitted size.val).add delta)
        (descriptor classify p :: ps) ds
        (⟨EventProof.key k, p.id.val, k.time_ns.val, .trimmed⟩ :: as') u

variable {t u : T} {o : Observations}

private theorem transport {s v : Records B} (h : Mirrors classify s o) (same : Stable s v) :
    Mirrors classify v o :=
  ⟨same.mode.trans h.full, by rw [same.totals]; exact h.counts,
    by rw [same.retained]; exact h.packets,
    by rw [same.departures]; exact h.departures,
    by rw [same.arrivals]; exact h.arrivals, h.forms⟩

theorem writes {n k delta ps ds as'}
    (lib : SinkOps ops view sched) (steps : Writes ops view classify n k t delta ps ds as' u)
    (mirror : Mirrors classify (view t) o) (sorted : Sorted o.packets) :
    let after : Observations :=
      ⟨o.summary.add delta, ps.foldl (fun xs p => installDescriptor p xs) o.packets,
       ds.foldl (fun xs d => insertDeparture d xs) o.departures,
       as'.foldl (fun xs a => insertArrival a xs) o.arrivals⟩
    Mirrors classify (view u) after ∧ Sorted after.packets := by
  induction steps generalizing o with
  | nil => exact ⟨mirror, sorted⟩
  | skip same _ ih => exact ih (transport mirror same) sorted
  | source call _ ih =>
    rw [← RunSummary.add_assoc]
    exact ih (source lib mirror sorted call) (ordered sorted _)
  | depart call _ ih =>
    rw [← RunSummary.add_assoc]
    exact ih (departure lib mirror sorted call).1 (ordered sorted _)
  | arrive call _ ih =>
    rw [← RunSummary.add_assoc]
    exact ih (arrival lib mirror sorted call).1 (ordered sorted _)
  | trim call _ ih =>
    rw [← RunSummary.add_assoc]
    exact ih (trimmed lib mirror sorted call).1 (ordered sorted _)

variable {S : StateFamily}

/-- All raw append operations receive the dispatched key, including
    records after a source release earlier in the same call. -/
theorem keys {n k delta ps ds as'}
    (steps : Writes ops view classify n k t delta ps ds as' u) :
    (∀ d ∈ ds, d.eventKey = EventProof.key k) ∧
    (∀ a ∈ as', a.eventKey = EventProof.key k) := by
  induction steps with
  | nil => simp
  | skip _ _ ih | source _ _ ih => exact ih
  | depart _ _ ih => exact ⟨List.forall_mem_cons.mpr ⟨rfl, ih.1⟩, ih.2⟩
  | arrive _ _ ih | trim _ _ ih => exact ⟨ih.1, List.forall_mem_cons.mpr ⟨rfl, ih.2⟩⟩

/-- Discharge the observation-key premise in the scheduling theorems
    from a body that supplies the raw record calls of each branch. -/
theorem provenance {body : Body S}
    (records : ∀ h n a mark input seq rows req r, body h n a mark input seq rows req r →
      ∃ start finish, Writes ops view classify a.target a.key start r.summaryDelta
        r.observedPackets r.departures r.arrivals finish) :
    TransitionObservationsUseEventKey (graph body) := by
  rintro n _ input r ⟨a, mark, b, rfl, ret⟩
  obtain ⟨_, _, steps⟩ := records _ _ _ _ _ _ _ _ _ ret.called
  exact keys steps

inductive Log (ops : scalar.record.Sink T) (view : T → Records B) (classify : Classify) :
    T → List (Frame S) → T → Prop
  | nil (t : T) : Log ops view classify t [] t
  | cons {t v u : T} {n : event.NodeId} {k : event.EventKey} {f : Frame S} {fs}
      (node : n.val = f.node.id) (key : EventProof.key k = f.parent.key)
      (step : Writes ops view classify n k t f.result.summaryDelta f.result.observedPackets
        f.result.departures f.result.arrivals v)
      (tail : Log ops view classify v fs u) : Log ops view classify t (f :: fs) u

theorem recorded {fs : List (Frame S)} (lib : SinkOps ops view sched)
    (steps : Log ops view classify t fs u)
    (mirror : Mirrors classify (view t) o) (sorted : Sorted o.packets) :
    Mirrors classify (view u) (fs.foldl record o) := by
  induction steps generalizing o with
  | nil => exact mirror
  | cons _ _ step _ ih =>
    obtain ⟨mid, good⟩ := writes lib step mirror sorted
    exact ih mid good

/-- The complete raw record sequence for this dispatch log, normalized
    from the actual sink. Includes the stop/cut guard and pending suffix. -/
theorem observed {H M A : Type} {c : Containers H M A} {s last : FelProof.Live.Queue H M}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {fs : List (Frame S)} {cut : Option Nat}
    (laws : Laws image body) (initial : Represents c image s before)
    (loop : Loop c image body cut s before fs last after)
    (lib : SinkOps ops view sched) (steps : Log ops view classify t fs u)
    (mirror : Mirrors classify (view t) (observe before)) :
    Run image (graph body) cut before fs after ∧ Represents c image last after ∧
      Mirrors classify (view u) (observe after) := by
  obtain ⟨result, final⟩ := run laws initial loop
  refine ⟨result, final, ?_⟩
  rw [result.2.2.2.2]
  exact recorded lib steps mirror ((observedListCoherent_iff ..).mp initial.machine.2.2.2.2.2.2).1

end DispatchProof.Trace
