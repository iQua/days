import Proof.Accept.AcceptedOptions

/-! # A switch cannot have an unsolicited SACK table

The validator adds a reverse-route switch to the set of expected tables only while
checking SACK or Falcon. With no such host the set starts empty. Each switch in
the scan must remove its id to use a SACK port, even if its live table is empty. -/

namespace DispatchProof.Accept
open Aeneas Aeneas.Std Result RustTime
open Completion (bound same)
open Start (Image slice_val)
open SwitchArm (tuningOf)

namespace Options

private theorem seated {queues : Slice image.SwitchQueueState} {node : event.NodeId} (left : Nat) :
    ∀ {ports} {i : Usize}, queues.val.length - i.val = left →
    validate.sack.seated_loop queues node ⟨[]⟩ i = ok (.Ok (), ports) →
    ports = ⟨[]⟩ ∧ ∀ k q, i.val ≤ k → queues.val[k]? = some q → (tuningOf q).sacks = false := by
  induction left with
  | zero =>
    intro ports i gap run
    rw [validate.sack.seated_loop] at run
    have stop : ¬ i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨rfl, fun k q le at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro ports i gap run
    rw [validate.sack.seated_loop] at run
    have here : i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨q, read, run⟩ := bound run
    have next (plain : (tuningOf q).sacks = false)
        (step : (do let j ← i + 1#usize; validate.sack.seated_loop queues node ⟨[]⟩ j) = ok (.Ok (), ports)) :
        ports = ⟨[]⟩ ∧ ∀ k v, i.val ≤ k → queues.val[k]? = some v → (tuningOf v).sacks = false := by
      obtain ⟨j, add, rest⟩ := bound step
      have := Route.next_step add
      obtain ⟨empty, all⟩ := ih (by omega) rest
      refine ⟨empty, fun k v le at' => ?_⟩
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · cases Option.some.inj ((Route.slice_at read).symm.trans at'); exact plain
      · exact all k v (by omega) at'
    rcases control : q.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> rw [control] at run
    case some.Sack =>
      have miss : alloc.collections.btree.set.BTreeSet.remove alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket event.NodeId) event.NodeId.Insts.CoreCmpOrd event.NodeId.Insts.CoreCmpOrd
          ⟨[]⟩ node = ok (false, ⟨[]⟩) := by
        simp [alloc.collections.btree.set.BTreeSet.remove, alloc.collections.btree.set.BTreeSet.units,
          Entries.remove, Entries.find, Entries.others]
      simp only at run
      split at run <;> simp [miss] at run
    all_goals exact next (by simp [tuningOf, control]) run

private def Plain (switches : Slice image.SwitchState) (n : image.NodeDescriptor) : Prop :=
  n.kind = .Switch → ∀ s, switches.val[(UScalar.cast .Usize n.state_slot).val]? = some s →
    ∀ q ∈ s.queues.val, (tuningOf q).sacks = false

private theorem collect {hosts : Slice image.HostState} {switches : Slice image.SwitchState}
    {n : image.NodeDescriptor} {ports live live'}
    (run : validate.sack.collect n hosts switches ⟨[]⟩ live = ok (.Ok (), ports, live')) :
    ports = ⟨[]⟩ ∧ Plain switches n := by
  unfold validate.sack.collect at run
  simp only [lift, bind_ok] at run
  cases kind : n.kind with
  | Host =>
    simp only [kind] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨ends, _, run⟩ := bound run
    cases ends
    case' some =>
      simp only at run
      obtain ⟨⟨good, mid⟩, _, run⟩ := bound run
      cases good
      · simp at run
    all_goals
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨⟨_, _⟩, _, run⟩ := bound run
      cases same run
      exact ⟨rfl, fun h => nomatch kind.symm.trans h⟩
  | Switch =>
    simp only [kind] at run
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨⟨r, next⟩, seat, run⟩ := bound run
    cases r with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
      cases u
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨⟨_, _⟩, _, run⟩ := bound run
      cases same run
      obtain ⟨empty, all⟩ := seated _ rfl seat
      refine ⟨empty, fun _ v at' q mem => ?_⟩
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp mem
      exact all k q (Nat.zero_le _) (by rw [slice_val]; exact there)

private theorem gather {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} (left : Nat) : ∀ {ports live live'} {i : Usize},
    nodes.val.length - i.val = left →
    validate.sack.gather_loop nodes hosts switches ⟨[]⟩ live i = ok (.Ok (), ports, live') →
    ∀ k n, i.val ≤ k → nodes.val[k]? = some n → Plain switches n := by
  induction left with
  | zero =>
    intro ports live live' i gap run k n le at'
    have := (List.getElem?_eq_some_iff.mp at').1
    omega
  | succ left ih =>
    intro ports live live' i gap run k n le at'
    rw [validate.sack.gather_loop] at run
    have here : i < nodes.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    obtain ⟨⟨r, next, mid⟩, step, run⟩ := bound run
    cases r with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
      cases u
      obtain ⟨rfl, plain⟩ := collect step
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · cases Option.some.inj ((Route.slice_at read).symm.trans at'); exact plain
      · simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨j, add, rest⟩ := bound run
        have := Route.next_step add
        exact ih (by omega) rest k n (by omega) at'

end Options

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- When the driver disables port options, a switch cannot have a SACK table. -/
theorem Accepted.sack_ports (a : Accepted HPCC SPRAY SWIFT TRIM im last)
    (off : scalar.port_options im = ok false) :
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, (tuningOf q).sacks = false := by
  obtain ⟨_, t⟩ := a.trimmed
  obtain ⟨_, _, _, run⟩ := a.sacked.scan (PortRows.plain off).2.2.2 (PortRows.flag t.read t.alike off).2
  have all := Options.gather _ rfl run
  have slots := (Slots.state_slots a.slots).2
  intro s ms q mq
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp ms
  obtain ⟨n, mem, own⟩ := List.mem_filterMap.mp ((slots.2 k).mpr (by simpa using (List.getElem?_eq_some_iff.mp at').1))
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
  cases kind : n.kind <;> simp [kind, EventProof.role] at own
  have slot : (UScalar.cast .Usize n.state_slot).val = k := by simpa using own
  exact all i n (Nat.zero_le _) here kind s (by rw [slice_val, slot]; exact at') q mq

/-- The form for the fourth flag of the selected handlers. -/
theorem Accepted.untuned_sacks (a : Accepted HPCC SPRAY SWIFT false im last) :
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, (tuningOf q).sacks = false :=
  a.sack_ports ((flags_of a.driven a.unmixed).plain rfl)

end DispatchProof.Accept
