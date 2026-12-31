import Proof.Accept.SackLive

/-! # Both reply tables of each host and the shared table of each switch -/

namespace DispatchProof.Accept.Options

open Aeneas Aeneas.Std Result RustTime Completion SwitchArm
open DispatchProof.Route (next_step)

/-- Only the first queue of a switch has a table, and its port does not mix trimming with PFC or telemetry. -/
private theorem seated_run {queues : Slice image.SwitchQueueState} {node : event.NodeId} (left : ℕ) : ∀ {ports ports'} {i : Usize},
    queues.val.length - i.val = left → validate.sack.seated_loop queues node ports i = ok (.Ok (), ports') →
    ∀ k u port, i.val ≤ k → queues.val[k]? = some u → u.pfc = some (.Sack port) → k = 0 ∧ Compatible u.pfc := by
  induction left with
  | zero =>
    intro ports ports' i gap run k u port le at'
    have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ left ih =>
    intro ports ports' i gap run k u port le at' is
    rw [validate.sack.seated_loop] at run
    have here : i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    have onward {ports ports'} (run : (do let j ← i + 1#usize; validate.sack.seated_loop queues node ports j) = ok (.Ok (), ports')) (less : i.val < k) : k = 0 ∧ Compatible u.pfc := by
      obtain ⟨j, add, run⟩ := bound run
      have := next_step add
      exact ih (by omega) run k u port (by omega) at' is
    rcases Nat.lt_or_ge i.val k with less | less
    · cases kind : v.pfc with
      | none => rw [kind] at run; exact onward run less
      | some control =>
        rw [kind] at run
        cases control with
        | Sack port' =>
          simp only at run
          split at run
          · simp at run
          · obtain ⟨⟨b, ports1⟩, _, run⟩ := bound run
            rw [uncurry] at run
            repeat' split at run
            all_goals first | (simp at run) | exact onward run less
        | _ => exact onward run less
    · obtain rfl : i.val = k := by omega
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      rw [is] at run
      simp only at run
      split at run
      · simp at run
      · rename_i zero
        refine ⟨by by_contra some'; exact zero (by simpa using fun e => some' (by rw [e])), ?_⟩
        obtain ⟨⟨b, ports1⟩, _, run⟩ := bound run
        rw [uncurry] at run
        rw [is]
        intro trims
        cases b with
        | false => simp at run
        | true =>
          simp only [↓reduceIte] at run
          split at run
          · split at run
            · simp at run
            · rename_i int
              split at run
              · simp at run
              · rename_i pfc
                exact ⟨by simpa using pfc, by simpa using int⟩
          · rename_i plain
            exact absurd (by simpa using plain) trims

private theorem port_table_run {queues : Slice image.SwitchQueueState} {o : Option ReplyTable} (run : validate.sack.port_table queues = ok o)
    {u : image.SwitchQueueState} {port : image.SackPort} (at' : queues.val[0]? = some u) (is : u.pfc = some (.Sack port)) : o = some port.live := by
  unfold validate.sack.port_table at run
  obtain ⟨b, empty, run⟩ := bound run
  have some' : 0 < queues.val.length := (List.getElem?_eq_some_iff.mp at').1
  cases b with
  | true =>
    simp only [core.slice.Slice.is_empty] at empty
    have := same empty
    simp only [Slice.length, decide_eq_true_eq] at this
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    cases Option.some.inj ((Route.slice_at read).symm.trans at')
    rw [is] at run
    exact (same run).symm

private theorem whole {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]

/-- What one node adds. -/
def Covered (hosts : Slice image.HostState) (switches : Slice image.SwitchState) (n : image.NodeDescriptor) (live : Live) : Prop :=
  match n.kind with
  | .Host => ∀ s, hosts.val[(UScalar.cast .Usize n.state_slot).val]? = some s → (∀ j, Has (HostArm.optionsOf s.tcp_receivers) j → Present live j false) ∧
      (∀ j, Has (HostArm.bitmapsOf s.swift_receivers) j → Present live j true) ∧
      (HostArm.bitmapsOf s.swift_receivers).entries.Pairwise (·.1.val < ·.1.val) ∧
      (HostArm.optionsOf s.tcp_receivers).entries.Pairwise (·.1.val < ·.1.val)
  | .Switch => ∀ s, switches.val[(UScalar.cast .Usize n.state_slot).val]? = some s → ∀ u ∈ s.queues.val, Compatible u.pfc ∧
      (∀ j, Has (SwitchArm.optionsOf u.pfc) j → Present live j false) ∧ (SwitchArm.optionsOf u.pfc).entries.Pairwise (·.1.val < ·.1.val)

private theorem Covered.more {hosts : Slice image.HostState} {switches : Slice image.SwitchState} {n : image.NodeDescriptor} {live live' : Live}
    (c : Covered hosts switches n live) (keeps : Keeps live live') : Covered hosts switches n live' := by
  unfold Covered at c ⊢
  cases h : n.kind with
  | Host => rw [h] at c; exact fun s a => ⟨fun j b => keeps j _ ((c s a).1 j b), fun j b => keeps j _ ((c s a).2.1 j b), (c s a).2.2⟩
  | Switch => rw [h] at c; exact fun s a u m => ⟨(c s a u m).1, fun j b => keeps j _ ((c s a u m).2.1 j b), (c s a u m).2.2⟩

private theorem none_of {V : Type} {k : ℕ} : ¬ Has (V := V) ⟨[]⟩ k := by simp [Has]

private theorem collect_run {hosts : Slice image.HostState} {switches : Slice image.SwitchState} {n : image.NodeDescriptor} {ports ports' live live'}
    (run : validate.sack.collect n hosts switches ports live = ok (.Ok (), ports', live')) :
    (Keeps live live') ∧ Covered hosts switches n live' := by
  unfold validate.sack.collect at run
  simp only [lift, bind_ok] at run
  unfold Covered
  cases kind : n.kind with
  | Host =>
    rw [kind] at run
    simp only at run ⊢
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨ends, at_host, run⟩ := bound run
    have bitmap : HostArm.bitmapsOf s.swift_receivers = (ends.map (·.live)).getD ⟨[]⟩ := by
      unfold image.HostState.falcon at at_host
      cases swift : s.swift_receivers with
      | none => rw [swift] at at_host; cases same at_host; rfl
      | some table =>
        rw [swift] at at_host
        obtain ⟨_, fal⟩ := table
        cases fal <;> simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref] at at_host <;>
          cases at_host <;> rfl
    have rest {mid : Live} (tail : (do
          let o ← validate.sack.host_table s
          let (r, after) ← validate.sack.add o n.id mid
          ok (r, ports, after)) = ok (.Ok (), ports', live')) :
        Keeps mid live' ∧ (∀ j, Has (HostArm.optionsOf s.tcp_receivers) j → Present live' j false) ∧
          (HostArm.optionsOf s.tcp_receivers).entries.Pairwise (·.1.val < ·.1.val) := by
      obtain ⟨o, table, tail⟩ := bound tail
      obtain ⟨⟨r, after⟩, add, tail⟩ := bound tail
      cases same tail
      obtain ⟨keeps, all⟩ := add_run add
      refine ⟨keeps, ?_⟩
      unfold validate.sack.host_table image.TcpReceivers.sack at table
      cases rows : s.tcp_receivers with
      | Plain _ => exact ⟨fun j has => absurd has none_of, .nil⟩
      | WithSack t =>
        rw [rows] at table
        rw [bind_ok] at table
        exact all _ (same table).symm
    cases ends with
    | none =>
      obtain ⟨keeps, sacks, sorted⟩ := rest (mid := live) run
      refine ⟨keeps, fun s' at' => ?_⟩
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      exact ⟨sacks, fun j has => absurd (bitmap ▸ has) none_of, by rw [bitmap]; exact .nil, sorted⟩
    | some e =>
      simp only at run
      obtain ⟨⟨good, mid⟩, take, run⟩ := bound run
      cases good with
      | false => simp at run
      | true =>
        obtain ⟨before, bits, order⟩ := taken take
        obtain ⟨after, sacks, sorted⟩ := rest (mid := mid) run
        refine ⟨before.trans after, fun s' at' => ?_⟩
        cases Option.some.inj ((Route.slice_at read).symm.trans at')
        exact ⟨sacks, fun j has => after j true (bits j (by rw [bitmap] at has; exact has)),
          by rw [bitmap]; exact order, sorted⟩
  | Switch =>
    rw [kind] at run
    simp only at run ⊢
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨⟨r, ports1⟩, seat, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      rw [uncurry] at run
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨o, table, run⟩ := bound run
      obtain ⟨⟨r1, after⟩, add, run⟩ := bound run
      cases same run
      obtain ⟨keeps, all⟩ := add_run add
      refine ⟨keeps, fun s' at' u mem => ?_⟩
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      cases pfc : u.pfc with
      | none => exact ⟨trivial, fun j has => absurd has none_of, .nil⟩
      | some control =>
        cases control with
        | Sack port =>
          obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp mem
          obtain ⟨rfl, mix⟩ := seated_run _ rfl seat k u port (Nat.zero_le _) (whole _ ▸ look) pfc
          exact ⟨pfc ▸ mix, all _ (port_table_run table (whole _ ▸ look) pfc)⟩
        | _ => exact ⟨trivial, fun j has => absurd has none_of, .nil⟩

theorem gather_run {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState} {switches : Slice image.SwitchState} (left : ℕ) :
    ∀ {ports ports' live live'} {i : Usize}, nodes.val.length - i.val = left →
    validate.sack.gather_loop nodes hosts switches ports live i = ok (.Ok (), ports', live') →
    (Keeps live live') ∧ ∀ k, i.val ≤ k → ∀ n, nodes.val[k]? = some n → Covered hosts switches n live' := by
  induction left with
  | zero =>
    intro ports ports' live live' i gap run
    rw [validate.sack.gather_loop] at run
    have stop : ¬ i < nodes.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨fun _ _ h => h, fun k le n at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro ports ports' live live' i gap run
    rw [validate.sack.gather_loop] at run
    have here : i < nodes.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨n, read, run⟩ := bound run
    obtain ⟨⟨r, ports1, live1⟩, one, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      rw [uncurry, uncurry] at run
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨j, add, run⟩ := bound run
      have value := next_step add
      obtain ⟨before, first⟩ := collect_run one
      obtain ⟨after, rest⟩ := ih (by omega) run
      refine ⟨before.trans after, fun k le m at' => ?_⟩
      rcases Nat.lt_or_ge i.val k with less | less
      · exact rest k (by omega) m at'
      · obtain rfl : i.val = k := by omega
        cases Option.some.inj ((Route.slice_at read).symm.trans at')
        exact first.more after

end DispatchProof.Accept.Options
