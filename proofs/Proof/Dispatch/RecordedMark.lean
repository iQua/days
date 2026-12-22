import Proof.Dispatch.Trace

/-! # The mark of a completed packet in the records of a run

On a link without propagation delay, the next switch can mark a packet before the sender's
completion runs, at the same instant. Scalar has one packet table, so the completion then
records the packet with the new mark. The model's completion has the mark with which the
packet left the queue.

Both give the same records. The switch that marked the packet has recorded the new mark
already (`marking_recorded`), no later record removes it (`Marked.install`), and a second record of the
packet adds only its mark (`Marked.same`). `observed_late` is `observed` with completions that
see a newer mark. It asks each body to state what its event records. -/

namespace DispatchProof.Trace

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec QueueRecord

private theorem absent {k : Nat} {xs : List PacketDescriptor} (above : ∀ x ∈ xs, k < x.id) : lookup k xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (Nat.ne_of_lt (above x (by simp)))]
    exact ih fun y mem => above y (List.mem_cons_of_mem x mem)

/-- The records have the packet `k`, with a mark. -/
def Marked (xs : List PacketDescriptor) (k : Nat) : Prop :=
  ∃ q, lookup k xs = some q ∧ q.ecnMarked = true

/-- No record of a packet removes a mark. -/
theorem Marked.install {xs : List PacketDescriptor} {k : Nat} (h : Marked xs k) (sorted : Sorted xs)
    (p : PacketDescriptor) : Marked (installDescriptor p xs) k := by
  obtain ⟨q, found, mark⟩ := h
  rw [Marked, Trace.install sorted, found]
  split
  · exact ⟨_, rfl, by simp [retain, mark]⟩
  · exact ⟨q, rfl, mark⟩

/-- A record of a marked packet leaves the mark. -/
theorem Marked.new {xs : List PacketDescriptor} (sorted : Sorted xs) {p : PacketDescriptor}
    (mark : p.ecnMarked = true) : Marked (installDescriptor p xs) p.id := by
  rw [Marked, Trace.install sorted, if_pos rfl]
  exact ⟨_, rfl, by cases lookup p.id xs <;> simp [retain, mark]⟩

theorem Marked.fold {k : Nat} (ps : List PacketDescriptor) {xs : List PacketDescriptor} (h : Marked xs k)
    (sorted : Sorted xs) : Marked (ps.foldl (fun xs p => installDescriptor p xs) xs) k := by
  induction ps generalizing xs with
  | nil => exact h
  | cons p ps ih => exact ih (h.install sorted p) (ordered sorted p)

/-- **Once the mark is recorded, a record of the packet is the same with and without it.** -/
theorem Marked.same {xs : List PacketDescriptor} {p : PacketDescriptor} (h : Marked xs p.id)
    (sorted : Sorted xs) (bit : Bool) : installDescriptor { p with ecnMarked := bit } xs = installDescriptor p xs := by
  induction xs with
  | nil => obtain ⟨_, bad, _⟩ := h; cases bad
  | cons x xs ih =>
    obtain ⟨q, found, mark⟩ := h
    rw [lookup] at found
    rw [installDescriptor, installDescriptor]
    by_cases hit : p.id = x.id
    · rw [if_pos hit] at found
      cases found
      simp [hit, mark]
    · rw [if_neg hit] at found
      have order := List.pairwise_cons.mp sorted
      by_cases first : descriptorLE p x
      · exfalso
        have strict : p.id < x.id := Nat.lt_of_le_of_ne first hit
        have none := absent fun y mem => Nat.lt_trans strict (order.1 y mem)
        rw [none] at found
        cases found
      · have first' : ¬ descriptorLE { p with ecnMarked := bit } x := first
        simp only [if_neg hit, if_neg first, if_neg first', ih ⟨q, found, mark⟩ order.2]

variable {S : StateFamily} {T B : Type} {ops : scalar.record.Sink T} {view : T → Records B}
         {sched : Moment → Records B → Status} {classify : Classify} {t u : T}

/-- **The shipped record of a marking arrival has the new mark.** `decided` sets the bit of the
packet in the table and then records the arrival with it, whether the switch keeps the packet or
not. -/
theorem marking_recorded (lib : SinkOps ops view sched) {n : event.NodeId} {e : event.Event} {p : image.PacketDescriptor}
    {kept : Bool} (named : ∀ x, (view t).residents e.payload = some x → x.descriptor.id = e.payload)
    (call : scalar.record.decided ops t n e p kept true = ok (.Ok (), u)) :
    Writes ops view classify n e.key t ((received (dispOfKept kept) p.size_bytes.val).add RunSummary.zero)
      [{ descriptor classify p with ecnMarked := true }] []
      [⟨EventProof.key e.key, p.id.val, e.key.time_ns.val, disposition (dispOfKept kept)⟩] u := by
  cases found : (view t).residents e.payload with
  | none =>
    obtain ⟨_, bad, _⟩ := decided_missing lib t n e p kept found
    cases ok_injective (call.symm.trans bad)
  | some x =>
    obtain ⟨v, marked, run⟩ := decided_marked lib t n e p kept x found (named x found)
    refine .skip (v := v) ?_ (.arrive (p := { p with ecn_marked := true }) (run.symm.trans call) (.nil u))
    rw [marked]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `q` is what Rust records for the model's packet `p`: the same, or with a newer mark that an
earlier event of the run has recorded. -/
def Newer (past : List (Frame S)) (p q : PacketDescriptor) : Prop :=
  q = p ∨ q = { p with ecnMarked := true } ∧
    ∃ f ∈ past, ∃ r ∈ f.result.observedPackets, r.id = p.id ∧ r.ecnMarked = true

/-- The record calls of a run, as `Log`. Rust may record a packet with a newer mark. `past` has the
events before `t`. -/
inductive LateLog (ops : scalar.record.Sink T) (view : T → Records B) (classify : Classify) :
    List (Frame S) → T → List (Frame S) → T → Prop
  | nil (past) (t : T) : LateLog ops view classify past t [] t
  | cons {past} {t v u : T} {n : event.NodeId} {k : event.EventKey} {f : Frame S} {fs} {raw : List PacketDescriptor}
      (node : n.val = f.node.id) (key : EventProof.key k = f.parent.key)
      (step : Writes ops view classify n k t f.result.summaryDelta raw f.result.departures f.result.arrivals v)
      (newer : List.Forall₂ (Newer past) f.result.observedPackets raw)
      (tail : LateLog ops view classify (past ++ [f]) v fs u) : LateLog ops view classify past t (f :: fs) u

/-- The records have every mark that an event of `past` recorded. -/
def AllMarked (past : List (Frame S)) (xs : List PacketDescriptor) : Prop :=
  ∀ f ∈ past, ∀ r ∈ f.result.observedPackets, r.ecnMarked = true → Marked xs r.id

private theorem sorted_fold (ps : List PacketDescriptor) {xs : List PacketDescriptor} (sorted : Sorted xs) :
    Sorted (ps.foldl (fun xs p => installDescriptor p xs) xs) := by
  induction ps generalizing xs with
  | nil => exact sorted
  | cons p ps ih => exact ih (ordered sorted p)

private theorem folded {ps : List PacketDescriptor} {r : PacketDescriptor} (mem : r ∈ ps) (mark : r.ecnMarked = true)
    {xs : List PacketDescriptor} (sorted : Sorted xs) :
    Marked (ps.foldl (fun xs p => installDescriptor p xs) xs) r.id := by
  induction ps generalizing xs with
  | nil => cases mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (Marked.new sorted mark).fold ps (ordered sorted r)
    · exact ih mem (ordered sorted p)

/-- The newer marks change nothing in the records. -/
private theorem unchanged {past : List (Frame S)} {ps raw : List PacketDescriptor} (newer : List.Forall₂ (Newer past) ps raw)
    {xs : List PacketDescriptor} (sorted : Sorted xs) (holds : AllMarked past xs) :
    raw.foldl (fun xs p => installDescriptor p xs) xs = ps.foldl (fun xs p => installDescriptor p xs) xs := by
  induction newer generalizing xs with
  | nil => rfl
  | @cons p q ps raw one _ ih =>
    have equal : installDescriptor q xs = installDescriptor p xs := by
      rcases one with rfl | ⟨rfl, f, mem, r, seen, same, mark⟩
      · rfl
      · exact Marked.same (same ▸ holds f mem r seen mark) sorted true
    simp only [List.foldl_cons, equal]
    exact ih (ordered sorted p) fun f mem r seen mark => (holds f mem r seen mark).install sorted p

theorem recorded_late {past fs : List (Frame S)} {o : Observations} (lib : SinkOps ops view sched)
    (steps : LateLog ops view classify past t fs u) (mirror : Mirrors classify (view t) o) (sorted : Sorted o.packets)
    (holds : AllMarked past o.packets) : Mirrors classify (view u) (fs.foldl record o) := by
  induction steps generalizing o with
  | nil => exact mirror
  | @cons past _ _ _ _ _ f _ _ _ _ step newer _ ih =>
    obtain ⟨mid, _⟩ := writes lib step mirror sorted
    simp only [unchanged newer sorted holds] at mid
    refine ih mid (sorted_fold _ sorted) fun g mem r seen mark => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact (holds g mem r seen mark).fold _ sorted
    · obtain rfl := List.mem_singleton.mp mem
      exact folded seen mark sorted

/-- **The packets that a run records are those of the model, with their marks**, also where a
completion records a newer mark. It is `observed` without the premise that both record the same
bit. `steps` is the premise about the bodies: each states what its event records. -/
theorem observed_late {H M A : Type} {c : Containers H M A} {s last : FelProof.Live.Queue H M}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {fs : List (Frame S)} {cut : Option Nat}
    (laws : Laws image body) (initial : Represents c image s before)
    (loop : Loop c image body cut s before fs last after)
    (lib : SinkOps ops view sched) (steps : LateLog ops view classify [] t fs u)
    (mirror : Mirrors classify (view t) (observe before)) :
    Run image (graph body) cut before fs after ∧ Represents c image last after ∧
      Mirrors classify (view u) (observe after) := by
  obtain ⟨result, final⟩ := run laws initial loop
  refine ⟨result, final, ?_⟩
  rw [result.2.2.2.2]
  exact recorded_late lib steps mirror initial.machine.2.2.2.2.2.2.1 (by simp [AllMarked])

end DispatchProof.Trace
