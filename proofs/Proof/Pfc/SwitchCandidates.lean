import Proof.Pfc.SwitchChoice

/-! A round-robin discipline receives exactly the eligible descriptors
in physical order. The inverse map from scheduler rank to queue position
is preserved separately, including for repeated classes. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception HostRole SwitchRole
open alloc.vec (Vec)

def offered (m : Pfc.PauseMask) (xs : Packets) : List PacketDescriptor :=
  (xs.filter fun x => Pfc.eligible m (waiter x).priority).map Prod.snd

structure Aligned (m : Pfc.PauseMask) (hop : Hop) (xs : Packets)
    (slots : Vec Slot) (packets : Vec PacketDescriptor) : Prop where
  input : packets.val = offered m xs
  size : slots.val.length = packets.val.length
  slots_ok : List.zipWith chosen slots.val packets.val = contenders m (xs.map (traffic hop))

variable {m : Pfc.PauseMask} {hop : Hop} {xs : Packets}
  {slots : Vec Slot} {packets : Vec PacketDescriptor}

theorem Aligned.length (h : Aligned m hop xs slots packets) :
    packets.val.length ≤ xs.length := by
  rw [h.input, offered, List.length_map]
  exact List.length_filter_le _ _

theorem Aligned.skip (h : Aligned m hop xs slots packets) (x : Packet)
    (blocked : Pfc.eligible m (waiter x).priority = false) :
    Aligned m hop (xs ++ [x]) slots packets := by
  refine ⟨?_, h.size, ?_⟩
  · simp [offered, List.filter_append, blocked, h.input]
  · have same : (traffic hop x).priority = (waiter x).priority := rfl
    simp [h.slots_ok, contenders, List.zipIdx_append, List.filter_append, same, blocked]

theorem Aligned.append (h : Aligned m hop xs slots packets) (x : Packet)
    (free : Pfc.eligible m (waiter x).priority)
    {i priority : Usize} {s : Vec Slot} {p : Vec PacketDescriptor}
    (index : i.val = xs.length) (class_eq : priority.val = (waiter x).priority)
    (add_s : s.val = slots.val ++ [(i, priority, hop x.1 x.2.kind)])
    (add_p : p.val = packets.val ++ [x.2]) :
    Aligned m hop (xs ++ [x]) s p := by
  refine ⟨?_, ?_, ?_⟩
  · simp [add_p, h.input, offered, List.filter_append, free]
  · simp [add_s, add_p, h.size]
  · have same : (traffic hop x).priority = (waiter x).priority := rfl
    rw [add_s, add_p, List.zipWith_append h.size, h.slots_ok]
    simp [contenders, List.zipIdx_append, List.filter_append, same, free, chosen, class_eq, index]
    rfl

/-- The rank is the ordinary scheduler's answer on `offered`. The actual
table lookups recover the full descriptor and the original position. -/
theorem Aligned.winner {e : pfc.order.Eligible} (h : Aligned m hop xs e.slots e.packets)
    (rank : Usize) (valid : rank.val < (offered m xs).length) :
    ∃ pick, pfc.order.Eligible.winner e rank = ok pick ∧
      pick.packet = (offered m xs)[rank.val] ∧
      (contenders m (xs.map (traffic hop)))[rank.val]? = some (Switch.winner pick) := by
  have hp : rank.val < e.packets.val.length := by rw [h.input]; exact valid
  have hs : rank.val < e.slots.val.length := by rw [h.size]; exact hp
  have hz : rank.val < (List.zipWith chosen e.slots.val e.packets.val).length := by
    simp [hs, hp]
  obtain ⟨slot, sget, eqs⟩ := Protocols.success (Vec.index_usize_spec e.slots rank hs)
  obtain ⟨d, dget, eqd⟩ := Protocols.success (Vec.index_usize_spec e.packets rank hp)
  obtain ⟨i, p, link⟩ := slot
  simp only [pfc.order.Eligible.winner, Vec.index_slice_index, sget, dget, bind_ok, uncurry]
  refine ⟨_, rfl, ?_, ?_⟩
  · simpa only [h.input] using eqd
  · rw [← h.slots_ok, List.getElem?_eq_getElem hz, List.getElem_zipWith, ← eqs, ← eqd]
    rfl

abbrev Incoming (H : Type) := core.ops.function.Fn H (FlowDescriptor × PacketKind)
  (core.result.Result (Option LinkId) ExecutionError)

variable {Q C P F H : Type} {ops : pfc.host.Queue Q} {ctrl : pfc.reception.Controllers C}
  {read : PacketRead P} {flows : FlowRead F} {incoming : Incoming H}
  {store : P} {image : F} {links : H} {sets : Sets C}
  {values : Q → List PayloadId} {q : Q}

private theorem collect (queue : Deque ops values q)
    (ds : Descriptors read flows store image (values q) xs)
    {controllers : Option (Sets C)}
    (gateAt : ∀ p : Usize, p.val < 8 →
      pfc.order.open ctrl controllers p = ok (Pfc.eligible m p.val))
    (routes : ∀ x ∈ xs, incoming.call links (x.1, x.2.kind) = ok (.Ok (hop x.1 x.2.kind)))
    {l r : Slice PayloadId} (pieces : l.val ++ r.val = values q)
    {slots : Vec Slot} {packets : Vec PacketDescriptor}
    (i : Usize) (bound : i.val ≤ xs.length)
    (done : Aligned m hop (xs.take i.val) slots packets) :
    ∃ e, pfc.order.candidates_loop ctrl read flows incoming controllers store image links
      l r slots packets i = ok (.Ok e) ∧ Aligned m hop xs e.slots e.packets := by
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
    have same : p.val = (waiter x).priority := (core.convert.num.FromUsizeU8.from_val_eq c).trans cls
    have gate := gateAt p (by rw [same]; exact priority_lt x (ds.classes x mem))
    rw [same] at gate
    dsimp only [p] at gate
    obtain ⟨j, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    have extend : xs.take j.val = xs.take i.val ++ [x] := by
      rw [step, List.take_succ_eq_append_getElem hi]
    simp only [get, ds.packet x mem, ds.flow x mem, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, call, lift, gate, add, routes x mem]
    cases free : Pfc.eligible m (waiter x).priority with
    | false =>
      exact collect queue ds gateAt routes pieces j (by omega) (extend.symm ▸ done.skip x free)
    | true =>
      have length : i.val = (xs.take i.val).length := by
        rw [List.length_take, Nat.min_eq_left bound]
      have room : packets.val.length < Usize.max :=
        lt_of_le_of_lt done.length (by omega)
      obtain ⟨s, put_s, s_ok⟩ := Protocols.success
        (Vec.push_spec slots (i, p, hop x.1 x.2.kind) (by rw [done.size]; exact room))
      obtain ⟨a, put_a, a_ok⟩ := Protocols.success (Vec.push_spec packets x.2 room)
      have aligned : Aligned m hop (xs.take j.val) s a := by
        rw [extend]
        exact done.append x free length same s_ok a_ok
      dsimp only [p] at put_s
      simp only [↓reduceIte, put_s, put_a, bind_ok]
      exact collect queue ds gateAt routes pieces j (by omega) aligned
termination_by xs.length - i.val
decreasing_by all_goals omega

theorem candidates_refines (queue : Deque ops values q)
    (ds : Descriptors read flows store image (values q) xs)
    (counts : Counts ctrl sets m)
    (routes : ∀ x ∈ xs, incoming.call links (x.1, x.2.kind) = ok (.Ok (hop x.1 x.2.kind))) :
    ∃ e, pfc.order.candidates ops ctrl read flows incoming q (some sets) store image links =
      ok (.Ok e) ∧ Aligned m hop xs e.slots e.packets := by
  obtain ⟨l, r, run, ids⟩ := queue.slices
  simp only [pfc.order.candidates, run, bind_ok, uncurry]
  exact collect queue ds (open_refines counts) routes ids 0#usize (by simp) ⟨rfl, rfl, rfl⟩

/-- The same physical scan with no PFC controller table passes every
descriptor. It still resolves the ingress of each selected candidate. -/
theorem candidates_unmonitored (ctrl : pfc.reception.Controllers C)
    (queue : Deque ops values q) (ds : Descriptors read flows store image (values q) xs)
    (routes : ∀ x ∈ xs, incoming.call links (x.1, x.2.kind) = ok (.Ok (hop x.1 x.2.kind))) :
    ∃ e, pfc.order.candidates ops ctrl read flows incoming q none store image links =
      ok (.Ok e) ∧ Aligned {} hop xs e.slots e.packets := by
  obtain ⟨l, r, run, ids⟩ := queue.slices
  simp only [pfc.order.candidates, run, bind_ok, uncurry]
  have gate (p : Usize) (_ : p.val < 8) :
      pfc.order.open ctrl none p = ok (Pfc.eligible {} p.val) := by
    simp [pfc.order.open, Pfc.eligible]
  exact collect queue ds gate routes ids 0#usize (by simp) ⟨rfl, rfl, rfl⟩

end PfcControl.Switch
