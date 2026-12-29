import Proof.Dispatch.SwitchReady

/-! # The link over which a packet came to its switch

A credited port returns credits to the LP that sent the packet. The shipped
code walks the packet's route to the first link that leads to this LP. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf forward decodes flow_found forward_of)

/-- The first link of a route that leads to `node`. A link leads to the source of the
    next one, and the last link to `terminal`. -/
def ledOver (net : image.SimulationImage) (terminal node : event.NodeId) :
    List event.LinkId → Option event.LinkId
  | [] => none
  | [l] => if terminal = node then some l else none
  | l :: next :: rest =>
    if (linkOf net next).map (·.source) = some node then some l else ledOver net terminal node (next :: rest)

/-- **The link over which a packet came to LP `node`**, on its flow's route or on the
    path `via` that it was sprayed on. -/
def cameOver (net : image.SimulationImage) (via : Option spray.DecodedPath) (node : event.NodeId)
    (packet : image.PacketDescriptor) : Option (Option event.LinkId) :=
  (flowOf net packet.flow).map fun f => match via with
    | some path => ledOver net (if forward packet.kind then f.target else f.source) node (path.links.val.take path.len.val)
    | none => if forward packet.kind then ledOver net f.target node f.route.val
        else ledOver net f.source node f.reverse_route.val

private theorem nodes_eq {a b : event.NodeId} {t : Bool}
    (run : event.NodeId.Insts.CoreCmpPartialEqNodeId.eq a b = ok t) : t = decide (a = b) := by
  simp [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at run
  by_cases h : a = b <;> simp_all

/-- The shipped walk stops at that link. -/
theorem led_from {net : image.SimulationImage} {route : Slice event.LinkId} {terminal node : event.NodeId} (left : Nat) :
    ∀ {i j : Usize}, left = route.val.length - i.val → i.val ≤ route.val.length →
      scalar.arrival_position_loop (alloc.vec.Vec.deref net.links) route terminal node i = ok (none, j) →
      ledOver net terminal node (route.val.drop i.val) = route.val[j.val]? ∧ j.val ≤ route.val.length := by
  induction left with
  | zero =>
    intro i j size within run
    rw [scalar.arrival_position_loop.eq_def] at run
    have over : ¬i < Slice.len route := by simp [UScalar.lt_equiv]; omega
    simp only [over, ite_false] at run
    cases same run
    rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]
    exact ⟨rfl, within⟩
  | succ left ih =>
    intro i j size within run
    rw [scalar.arrival_position_loop.eq_def] at run
    have inside : i.val < route.val.length := by omega
    have under : i < Slice.len route := by simpa [UScalar.lt_equiv] using inside
    simp only [under, ite_true] at run
    obtain ⟨k, add, run⟩ := bound run
    have step : k.val = i.val + 1 := by
      obtain ⟨z, ran, val⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      cases same (add.symm.trans ran); simpa using val
    have here := List.getElem?_eq_getElem inside
    split at run
    · rename_i more
      have more : k.val < route.val.length := by simpa [UScalar.lt_equiv] using more
      obtain ⟨next, read, run⟩ := bound run
      have read := DispatchProof.Route.slice_at read
      obtain ⟨o, look, run⟩ := bound run
      cases o with
      | none => cases same run
      | some l =>
      have found : linkOf net next = some l := by
        have look : scalar.indexed_lookup
          scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
          (alloc.vec.Vec.deref net.links) next next = ok (some l) := look
        simp only [linkOf, look, Result.match.ok]
      dsimp only at run
      obtain ⟨b, test, run⟩ := bound run
      have test := nodes_eq test
      rw [List.drop_eq_getElem_cons inside, List.drop_eq_getElem_cons (by omega : i.val + 1 < route.val.length)]
      have next' : route.val[i.val + 1] = next := by
        rw [step, List.getElem?_eq_getElem (by omega)] at read; exact Option.some.inj read
      simp only [ledOver, next', found, Option.map_some, Option.some.injEq]
      cases b with
      | true =>
        have eq : l.source = node := by simpa using test.symm
        cases same run
        rw [ite_eq_left eq]; exact ⟨here.symm, within⟩
      | false =>
        have ne : l.source ≠ node := by simpa using test.symm
        rw [ite_eq_right ne]
        have := ih (i := k) (by omega) (by omega) (by simpa using run)
        rwa [step, List.drop_eq_getElem_cons (by omega : i.val + 1 < route.val.length), next'] at this
    · rename_i last
      have last : ¬k.val < route.val.length := by simpa [UScalar.lt_equiv] using last
      obtain ⟨b, test, run⟩ := bound run
      have test := nodes_eq test
      rw [List.drop_eq_getElem_cons inside, List.drop_eq_nil_of_le (by omega)]
      simp only [ledOver]
      cases b with
      | true =>
        have eq : terminal = node := by simpa using test.symm
        cases same run
        rw [ite_eq_left eq]; exact ⟨here.symm, within⟩
      | false =>
        have ne : terminal ≠ node := by simpa using test.symm
        rw [ite_eq_right ne]
        have := ih (i := k) (by omega) (by omega) (by simpa using run)
        rw [List.drop_eq_nil_of_le (by omega)] at this
        exact this

/-- What `packet_ingress` does with a route when the caller names no egress link. -/
def seek (x : Rust) (route : Slice event.LinkId) (terminal node : event.NodeId) :
    Result (core.result.Result (Option event.LinkId) scalar.ExecutionError) := do
  let r ← scalar.arrival_position (alloc.vec.Vec.deref x.image.links) route terminal node
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let position1 ← 1#usize + val
    let i := Slice.len route
    if position1 <= i
    then
      let i1 ← position1 - 1#usize
      let li ← Slice.index_usize route i1
      ok (core.result.Result.Ok (some li))
    else ok (core.result.Result.Ok none)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option event.LinkId) (core.convert.FromSame scalar.ExecutionError) residual

theorem sought {x : Rust} {route : Slice event.LinkId} {terminal node : event.NodeId}
    {incoming : Option event.LinkId} (run : seek x route terminal node = ok (.Ok incoming)) :
    ledOver x.image terminal node route.val = incoming := by
  unfold seek at run
  obtain ⟨r, find, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨j, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  unfold scalar.arrival_position at find
  obtain ⟨⟨unknown, j'⟩, walk, find⟩ := bound find
  cases unknown with
  | some _ => cases same find
  | none =>
  cases same find
  obtain ⟨led, within⟩ := led_from _ rfl (Nat.zero_le _) walk
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at led
  rw [led]
  dsimp only at run
  obtain ⟨k, add, run⟩ := bound run
  have step : k.val = 1 + j.val := by
    have := UScalar.add_equiv 1#usize j
    rw [add] at this; simpa using this.2.1
  split at run
  · obtain ⟨m, sub, run⟩ := bound run
    obtain ⟨l, read, run⟩ := bound run
    cases same run
    have back : m.val = j.val := by
      obtain ⟨z, ran, val⟩ := Protocols.success (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
      cases same (sub.symm.trans ran); scalar_tac
    have := DispatchProof.Route.slice_at read
    rwa [back] at this
  · rename_i over
    cases same run
    have over : ¬k.val ≤ route.val.length := by simpa [UScalar.le_equiv] using over
    exact List.getElem?_eq_none (by omega)

/-- The links of a sprayed path, as the engine cuts them from the array. -/
theorem cut_links {path : spray.DecodedPath} {route : Slice event.LinkId}
    (cut : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice event.LinkId))
      path.links { «end» := UScalar.cast .Usize path.len } = ok route) :
    route.val = path.links.val.take path.len.val := by
  change (if (UScalar.cast .Usize path.len).val ≤ path.links.to_slice.length then
    ok (Slice.from (path.links.to_slice.val.slice 0 (UScalar.cast .Usize path.len).val) _) else fail .panic) =
      ok route at cut
  split at cut
  · cases same cut; simp [List.slice, Array.to_slice, Slice.from_val]
  · simp at cut

/-- **The shipped walk finds the link over which the packet came.** -/
theorem came {SPRAY : Bool} {x : Rust} {packet : image.PacketDescriptor} {node : event.NodeId}
    {incoming : Option event.LinkId} (moded : x.spray.isSome = SPRAY)
    (run : scalar.TransitionState.packet_incoming_link x packet node = ok (.Ok incoming)) :
    ∃ way, decodes SPRAY x packet = ok way ∧ cameOver x.image way node packet = some incoming := by
  unfold scalar.TransitionState.packet_incoming_link at run
  obtain ⟨r, look, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨f, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  dsimp only at run
  obtain ⟨b, has, run⟩ := bound run
  have mode : b = SPRAY := by
    rw [← moded]; exact (same has).symm
  subst mode
  simp only [cameOver, flow_found look, Option.map_some, Option.some.injEq]
  have either : ∀ {route : Slice event.LinkId} {terminal : event.NodeId},
      (if Slice.len route = 0#usize then seek x route terminal node else seek x route terminal node) =
        ok (.Ok incoming) → ledOver x.image terminal node route.val = incoming := by
    intro route terminal run
    split at run <;> exact sought run
  have whole : ∀ {path : alloc.vec.Vec event.LinkId} {route : Slice event.LinkId},
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice event.LinkId) path () = ok route →
      route.val = path.val := by
    intro path route read
    simp [alloc.vec.Vec.index] at read
    rw [← read]; rfl
  cases b with
  | false =>
    refine ⟨none, by simp [decodes], ?_⟩
    have run : scalar.TransitionState.packet_ingress false x f packet node none = ok (.Ok incoming) := by simpa using run
    unfold scalar.TransitionState.packet_ingress at run
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨d, data, run⟩ := bound run
    cases d with
    | true =>
      simp only [ite_true] at run
      obtain ⟨route, read, run⟩ := bound run
      rw [forward_of data, ite_eq_left rfl, ← whole read]; exact either run
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨route, read, run⟩ := bound run
      rw [forward_of data, ite_eq_right (by simp), ← whole read]; exact either run
  | true =>
    have run : scalar.TransitionState.packet_ingress true x f packet node none = ok (.Ok incoming) := by simpa using run
    unfold scalar.TransitionState.packet_ingress at run
    simp only [ite_true] at run
    obtain ⟨way', look', run⟩ := bound run
    refine ⟨way', by simpa only [decodes, ite_true] using look', ?_⟩
    cases way' with
    | none =>
      obtain ⟨d, data, run⟩ := bound run
      cases d with
      | true =>
        simp only [ite_true] at run
        obtain ⟨route, read, run⟩ := bound run
        rw [forward_of data]; dsimp only
        rw [ite_eq_left rfl, ← whole read]; exact either run
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨route, read, run⟩ := bound run
        rw [forward_of data]; dsimp only
        rw [ite_eq_right (by simp), ← whole read]; exact either run
    | some path =>
      obtain ⟨d, data, run⟩ := bound run
      rw [forward_of data]
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at run ⊢
      all_goals
        obtain ⟨n, cut', run⟩ := bound run
        cases same cut'
        obtain ⟨route, cut, run⟩ := bound run
        have cut := cut_links cut
        rw [← cut]; exact either run

end DispatchProof.SwitchReady
