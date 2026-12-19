import Proof.Pfc.Storage

/-! Class-front removal and cursor accounting for a successful FIFO service. -/

namespace PfcControl.Switch.Storage

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

private theorem bind_result {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (do let a ← x; f a) = ok y) : ∃ a, f a = ok y := by
  cases x with
  | ret a => exact ⟨a, by simpa using run⟩
  | vis | div => simp at run

private theorem step {e : ChildEmission} {parent : Event} {before after : U64}
    {xs ys : alloc.vec.Vec Event}
    (run : switch.ChildEmission.emit e parent.target before parent xs = ok (.Ok (), after, ys)) :
    after.val = before.val + 1 := by
  have checked := U64.checked_add_bv_spec before 1#u64
  cases add : U64.checked_add before 1#u64 with
  | none =>
    simp [switch.ChildEmission.emit, add, lift, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | some next =>
    rw [add] at checked
    simp only [switch.ChildEmission.emit, add, lift, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨_, wrote⟩ := bind_result run
    obtain ⟨⟨_, _⟩, done⟩ := bind_result wrote
    simp only [uncurry, Result.ok.injEq] at done
    cases done
    exact checked.2.1

/-- The switch issues both children after every successful FIFO removal.
An optional reverse frame may already have advanced the first cursor. -/
theorem service_cost {parent : Event} {first middle last : U64}
    {xs ys zs : alloc.vec.Vec Event} {payload : PayloadId} {target : NodeId}
    {departure arrival : U64}
    (tx : switch.ChildEmission.emit ⟨parent.target, .TxComplete, payload, departure⟩
      parent.target first parent xs = ok (.Ok (), middle, ys))
    (remote : switch.ChildEmission.emit ⟨target, .RemoteArrival, payload, arrival⟩
      parent.target middle parent ys = ok (.Ok (), last, zs)) :
    last.val = first.val + 2 := by
  rw [step remote, step tx]

private theorem first_split {m : Pfc.PauseMask} {w : Waiting} (es : List Entry)
    (hit : ((es.map Prod.snd).find? fun x => Pfc.eligible m x.priority) = some w) :
    ∃ pre k post, es = pre ++ (k, w) :: post ∧
      pre.length = ((es.map Prod.snd).takeWhile fun x => !Pfc.eligible m x.priority).length ∧
      Pfc.eligible m w.priority ∧ classKeys pre w.priority = [] := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    cases free : Pfc.eligible m e.2.priority with
    | true =>
      have eq : e.2 = w := by simpa [free] using hit
      subst w
      exact ⟨[], e.1, es, rfl, by simp [free], free, rfl⟩
    | false =>
      obtain ⟨pre, k, post, eq, pos, eligible, empty⟩ := ih (by simpa [free] using hit)
      have diff : e.2.priority ≠ w.priority := by
        intro same
        rw [same, eligible] at free
        contradiction
      refine ⟨e :: pre, k, post, by rw [eq]; rfl, by simp [free, pos], eligible, ?_⟩
      simpa [classKeys, diff] using empty

variable {es : List Entry} {next cursor after : U64}

private theorem Inv.removed (inv : Inv es next cursor) {pos : Nat} (valid : pos < es.length)
    (spent : cursor.val + 2 ≤ after.val) : Inv (es.eraseIdx pos) next after := by
  constructor
  · exact fun e he => inv.priority _ (List.mem_of_mem_eraseIdx he)
  · exact inv.strict.sublist ((List.eraseIdx_sublist es pos).map _)
  · exact fun k hk => inv.below _ (((List.eraseIdx_sublist es pos).map _).subset hk)
  · have := inv.budget
    rw [List.length_eraseIdx_of_lt valid]
    omega

/-- Joint view of `queue.remove(pos)` and `classes[priority].pop_front()`. -/
def Removed (es : List Entry) (next after : U64) (pos : Usize) (id : PayloadId) : Prop :=
  ∃ k w, es[pos.val]? = some (k, w) ∧ w.payload = id.val ∧
    (classKeys es w.priority).head? = some k ∧
    Inv (es.eraseIdx pos.val) next after ∧
    (es.eraseIdx pos.val).map Prod.snd = (es.map Prod.snd).eraseIdx pos.val ∧
    ∀ p, classKeys (es.eraseIdx pos.val) p =
      if w.priority = p then (classKeys es p).tail else classKeys es p

/-- Remove the physical position selected by `Waiting.first`. Even with
earlier blocked waiters, the served key is at the front of its class.
Deleting this key leaves each other class untouched. -/
theorem Inv.pop (inv : Inv es next cursor) {m : Pfc.PauseMask} {pos : Usize} {id : PayloadId}
    (hit : First m (es.map Prod.snd) 0 (some (pos, id)))
    (spent : cursor.val + 2 ≤ after.val) : Removed es next after pos id := by
  unfold First at hit
  cases found : (es.map Prod.snd).find? (fun w => Pfc.eligible m w.priority) with
  | none => simp [found] at hit
  | some w =>
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at hit
    obtain ⟨pre, k, post, eq, length, _, empty⟩ := first_split es found
    have atPos := hit.1.trans length.symm
    have valid : pos.val < es.length := by simp [eq, atPos]
    refine ⟨k, w, ?_, hit.2.symm, ?_, inv.removed valid spent,
      (List.eraseIdx_map _ _ _).symm, ?_⟩
    · rw [eq, atPos, List.getElem?_append_right le_rfl]
      simp
    · unfold classKeys at empty ⊢
      simp [eq, List.filter_append, empty]
    · intro p
      rw [eq, atPos, List.eraseIdx_append_of_length_le le_rfl]
      by_cases same : w.priority = p
      · subst p
        unfold classKeys at empty ⊢
        simp [List.filter_append, empty]
      · simp [classKeys, List.filter_append, same]

/-- The unpaused fast path directly reads the head. -/
theorem Inv.pop_head {k : U64} {w : Waiting} {id : PayloadId}
    (inv : Inv ((k, w) :: es) next cursor) (payload : id.val = w.payload)
    (spent : cursor.val + 2 ≤ after.val) : Removed ((k, w) :: es) next after 0#usize id := by
  apply inv.pop (m := ∅) _ spent
  simp [First, Pfc.eligible, payload]

/-- The extracted selector supplies exactly the position and payload needed
for `pop`, with no packet reads. Both the physical queue and all eight
classes may wrap independently. A miss leaves the order unchanged. -/
theorem Inv.service (inv : Inv es next cursor)
    {T : Type} {read : ClassRead T} {ctx : T} {q : pfc.Waiting}
    {lanes : Aeneas.Std.Array pfc.Keys 8#usize}
    {bits : Aeneas.Std.Array Bool 8#usize} {m : Pfc.PauseMask}
    (rows : Rows read ctx q.payloads.1 q.payloads.2 (es.map Prod.snd))
    (present : q.order = some lanes) (split : Split lanes es) (mask : Mask bits m) (node : NodeId) :
    ∃ hit reads, pfc.Waiting.first read q node bits ctx = ok (.Ok (hit, reads)) ∧
      First m (es.map Prod.snd) 0 hit ∧ reads.val = 0 ∧
      ∀ pos id, hit = some (pos, id) →
        ∀ last : U64, cursor.val + 2 ≤ last.val → Removed es next last pos id := by
  have view := inv.queueView (q := q) rows fun other eq => by
    rw [present, Option.some.injEq] at eq
    exact eq ▸ split
  obtain ⟨hit, reads, run, first, count⟩ := waiting_refines view mask node
  refine ⟨hit, reads, run, first, count (by simp [present]), ?_⟩
  intro pos id chosen last cost
  subst hit
  exact inv.pop first cost

end PfcControl.Switch.Storage
