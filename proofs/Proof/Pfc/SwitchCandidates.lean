import Proof.Pfc.SwitchChoice

/-! A round-robin discipline receives exactly the eligible descriptors
in physical order. The inverse map from scheduler rank to queue position
is preserved separately, including for repeated classes. The caller reads
the incoming link of the winner alone. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception PortQueue SwitchRole
open alloc.vec (Vec)

def offered (m : Pfc.PauseMask) (xs : Packets) : List PacketDescriptor :=
  (xs.filter fun x => Pfc.eligible m (waiter x).priority).map Prod.snd

/-- The eligible entries with their physical positions. -/
def entries (m : Pfc.PauseMask) (xs : Packets) : List (Packet × Nat) :=
  xs.zipIdx.filter fun x => Pfc.eligible m (waiter x.1).priority

structure Aligned (m : Pfc.PauseMask) (xs : Packets)
    (slots : Vec (Usize × Usize)) (packets : Vec PacketDescriptor) : Prop where
  input : packets.val = offered m xs
  slots_ok : slots.val.map (fun s => (s.1.val, s.2.val)) =
    (entries m xs).map fun x => (x.2, (waiter x.1).priority)

variable {m : Pfc.PauseMask} {hop : Hop} {xs : Packets}
  {slots : Vec (Usize × Usize)} {packets : Vec PacketDescriptor}

theorem offered_entries (m : Pfc.PauseMask) (xs : Packets) :
    offered m xs = (entries m xs).map fun x => x.1.2 := by
  unfold offered entries
  generalize 0 = i
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases h : Pfc.eligible m (waiter x).priority <;>
      simp only [List.zipIdx_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, ih (i + 1)]

theorem contenders_entries (m : Pfc.PauseMask) (hop : Hop) (xs : Packets) :
    contenders m (xs.map (traffic hop)) = (entries m xs).map fun x => (traffic hop x.1, x.2) := by
  unfold contenders entries
  generalize 0 = i
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have same : (traffic hop x).priority = (waiter x).priority := rfl
    cases h : Pfc.eligible m (waiter x).priority <;>
      simp only [List.map_cons, List.zipIdx_cons, List.filter_cons, same, h, Bool.false_eq_true,
        ↓reduceIte, ih (i + 1)]

theorem entries_append (m : Pfc.PauseMask) (xs : Packets) (x : Packet) :
    entries m (xs ++ [x]) = entries m xs ++
      if Pfc.eligible m (waiter x).priority then [(x, xs.length)] else [] := by
  unfold entries
  rw [List.zipIdx_append, List.filter_append]
  cases h : Pfc.eligible m (waiter x).priority <;> simp [h]

theorem Aligned.size (h : Aligned m xs slots packets) :
    slots.val.length = packets.val.length := by
  have := congrArg List.length h.slots_ok
  rw [h.input, offered_entries, List.length_map]
  simpa using this

theorem Aligned.length (h : Aligned m xs slots packets) :
    packets.val.length ≤ xs.length := by
  rw [h.input, offered, List.length_map]
  exact List.length_filter_le _ _

theorem Aligned.skip (h : Aligned m xs slots packets) (x : Packet)
    (blocked : Pfc.eligible m (waiter x).priority = false) :
    Aligned m (xs ++ [x]) slots packets := by
  refine ⟨?_, ?_⟩
  · simp [offered, List.filter_append, blocked, h.input]
  · rw [h.slots_ok, entries_append]; simp [blocked]

theorem Aligned.append (h : Aligned m xs slots packets) (x : Packet)
    (free : Pfc.eligible m (waiter x).priority)
    {i priority : Usize} {s : Vec (Usize × Usize)} {p : Vec PacketDescriptor}
    (index : i.val = xs.length) (class_eq : priority.val = (waiter x).priority)
    (add_s : s.val = slots.val ++ [(i, priority)])
    (add_p : p.val = packets.val ++ [x.2]) :
    Aligned m (xs ++ [x]) s p := by
  refine ⟨?_, ?_⟩
  · simp [add_p, h.input, offered, List.filter_append, free]
  · rw [add_s, List.map_append, h.slots_ok, entries_append]
    simp [free, class_eq, index]

/-- The rank is the ordinary scheduler's answer on `offered`. The actual
table lookups recover the full descriptor and the original position. The
incoming link is the winner's own. -/
theorem Aligned.winner {e : pfc.order.Eligible} (h : Aligned m xs e.slots e.packets)
    (rank : Usize) (valid : rank.val < (offered m xs).length) :
    ∃ v ∈ xs, (offered m xs)[rank.val] = v.2 ∧ ∀ incoming, incoming = hop v.1 v.2.kind →
      ∃ pick, pfc.order.Eligible.winner e rank incoming = ok pick ∧
        pick.packet = (offered m xs)[rank.val] ∧
        (contenders m (xs.map (traffic hop)))[rank.val]? = some (Switch.winner pick) := by
  have hp : rank.val < e.packets.val.length := by rw [h.input]; exact valid
  have hs : rank.val < e.slots.val.length := by rw [h.size]; exact hp
  have he : rank.val < (entries m xs).length := by
    rw [offered_entries, List.length_map] at valid; exact valid
  obtain ⟨slot, sget, eqs⟩ := Protocols.success (Vec.index_usize_spec e.slots rank hs)
  obtain ⟨d, dget, eqd⟩ := Protocols.success (Vec.index_usize_spec e.packets rank hp)
  obtain ⟨i, p⟩ := slot
  let entry := (entries m xs)[rank.val]
  have named : (offered m xs)[rank.val] = entry.1.2 := by
    simp only [offered_entries, List.getElem_map, entry]
  have mem : entry.1 ∈ xs :=
    List.fst_mem_of_mem_zipIdx (List.mem_filter.mp (List.getElem_mem he)).1
  have fields : i.val = entry.2 ∧ p.val = (waiter entry.1).priority := by
    have := congrArg (fun ys => ys[rank.val]?) h.slots_ok
    simp only [List.getElem?_map, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem he,
      Option.map_some, Option.some.injEq, ← eqs, Prod.mk.injEq] at this
    exact this
  refine ⟨entry.1, mem, named, ?_⟩
  rintro incoming rfl
  have packet : d = (offered m xs)[rank.val] := by simpa only [h.input] using eqd
  simp only [pfc.order.Eligible.winner, Vec.index_slice_index, sget, dget, bind_ok, uncurry]
  refine ⟨_, rfl, packet, ?_⟩
  rw [contenders_entries, List.getElem?_map, List.getElem?_eq_getElem he]
  simp only [Option.map_some, Switch.winner, chosen, packet, named, fields.1, fields.2, traffic,
    waiter]
  rfl

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {ctrl : pfc.reception.Controllers C}
  {read : PacketRead P} {flows : FlowRead F} {classes : KindRead F}
  {store : P} {image : F} {sets : Sets C}
  {values : Q → List PayloadId} {q : Q}

private theorem collect (queue : Deque ops values q)
    (ds : Descriptors read flows store image (values q) xs)
    (labels : Classified classes image xs)
    {controllers : Option (Sets C)}
    (gateAt : ∀ p : Usize, p.val < 8 →
      pfc.order.open ctrl controllers p = ok (Pfc.eligible m p.val))
    {l r : Slice PayloadId} (pieces : l.val ++ r.val = values q)
    {slots : Vec (Usize × Usize)} {packets : Vec PacketDescriptor}
    (i : Usize) (bound : i.val ≤ xs.length)
    (done : Aligned m (xs.take i.val) slots packets) :
    ∃ e, pfc.order.candidates_loop ctrl read classes controllers store image
      l r slots packets i = ok (.Ok e) ∧ Aligned m xs e.slots e.packets := by
  rw [pfc.order.candidates_loop.eq_def]
  have len : l.len.val + r.len.val = xs.length := by
    rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length, ← List.length_append,
      pieces, ds.ids_match, List.length_map]
  have fits : xs.length ≤ Usize.max := by simpa [ds.ids_match] using queue.fits
  obtain ⟨n, sum, eq⟩ :=
    Protocols.success (Usize.add_spec (x := l.len) (y := r.len) (len ▸ fits))
  rw [len] at eq
  simp only [sum, bind_ok, UScalar.lt_equiv, eq]
  split
  case isFalse =>
    exact ⟨_, rfl, by simpa [show i.val = xs.length by omega] using done⟩
  case isTrue =>
    rename_i hi
    have k : i.val < (l.val ++ r.val).length := by
      rw [pieces, ds.ids_match, List.length_map]
      exact hi
    have get := at_refines PayloadId.Insts.CoreMarkerCopy l r i k
    let x := xs[i.val]
    have mem : x ∈ xs := List.getElem_mem hi
    have id : (l.val ++ r.val)[i.val] = x.2.id := by
      simp only [pieces, ds.ids_match, List.getElem_map, x]
    rw [id] at get
    obtain ⟨c, call, cls, _⟩ := Admission.packet_priority_refines x.1 x.2.kind
    let p := core.convert.num.FromUsizeU8.from c
    have label : classes.call image (x.2.flow, x.2.kind) = ok (.Ok p) := by
      rw [labels x mem, call, bind_ok]
    have same : p.val = (waiter x).priority := (core.convert.num.FromUsizeU8.from_val_eq c).trans cls
    have gate := gateAt p (by rw [same]; exact priority_lt x (ds.classes x mem))
    rw [same] at gate
    obtain ⟨j, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    have extend : xs.take j.val = xs.take i.val ++ [x] := by
      rw [step, List.take_succ_eq_append_getElem hi]
    simp only [get, ds.packet x mem, label, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, gate, add]
    cases free : Pfc.eligible m (waiter x).priority with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact collect queue ds labels gateAt pieces j (by omega) (extend.symm ▸ done.skip x free)
    | true =>
      have length : i.val = (xs.take i.val).length := by
        rw [List.length_take, Nat.min_eq_left bound]
      have room : packets.val.length < Usize.max :=
        lt_of_le_of_lt done.length (by omega)
      obtain ⟨s, put_s, s_ok⟩ := Protocols.success
        (Vec.push_spec slots (i, p) (by rw [done.size]; exact room))
      obtain ⟨a, put_a, a_ok⟩ := Protocols.success (Vec.push_spec packets x.2 room)
      have aligned : Aligned m (xs.take j.val) s a := by
        rw [extend]
        exact done.append x free length same s_ok a_ok
      simp only [↓reduceIte, put_s, put_a, bind_ok]
      exact collect queue ds labels gateAt pieces j (by omega) aligned
termination_by xs.length - i.val
decreasing_by all_goals omega

theorem candidates_refines (queue : Deque ops values q)
    (ds : Descriptors read flows store image (values q) xs)
    (labels : Classified classes image xs) (counts : Counts ctrl sets m) :
    ∃ e, pfc.order.candidates ops ctrl read classes q (some sets) store image =
      ok (.Ok e) ∧ Aligned m xs e.slots e.packets := by
  obtain ⟨l, r, run, ids⟩ := queue.slices
  simp only [pfc.order.candidates, run, bind_ok, uncurry]
  exact collect queue ds labels (open_refines counts) ids 0#usize (by simp) ⟨rfl, rfl⟩

/-- The same physical scan with no PFC controller table passes every
descriptor. -/
theorem candidates_unmonitored (ctrl : pfc.reception.Controllers C)
    (queue : Deque ops values q) (ds : Descriptors read flows store image (values q) xs)
    (labels : Classified classes image xs) :
    ∃ e, pfc.order.candidates ops ctrl read classes q none store image =
      ok (.Ok e) ∧ Aligned {} xs e.slots e.packets := by
  obtain ⟨l, r, run, ids⟩ := queue.slices
  simp only [pfc.order.candidates, run, bind_ok, uncurry]
  have gate (p : Usize) (_ : p.val < 8) :
      pfc.order.open ctrl none p = ok (Pfc.eligible {} p.val) := by
    simp [pfc.order.open, Pfc.eligible]
  exact collect queue ds labels gate ids 0#usize (by simp) ⟨rfl, rfl⟩

end PfcControl.Switch
