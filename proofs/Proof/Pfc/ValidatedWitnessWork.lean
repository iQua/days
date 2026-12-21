import Proof.Pfc.ValidatedCapture

/-! The actual two work calls for switch 14 at the checkpoint. -/

namespace PfcControl.Validated.Witness

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc RustTime.validate.pfc.forecast

private def motion : Forecast.Motion := ⟨counts, group, position⟩
private def flows : Forecast.Flows Unit := reader fun _ => counts
private def groups : Forecast.Groups Unit (List PacketDescriptor) := reader fun _ => group
private def locations : Forecast.Positions Unit := reader fun _ => position

private theorem input : Forecast.Reads items flows groups locations () () () motion := by
  constructor
  · intro i row read
    exact (ok.injEq.mp read).symm
  · intro f it read
    rw [← ok.injEq.mp read]
    exact enumeration _
  · intro _
    rfl

private def scan (xs : List PacketDescriptor) (left total : U64) (on : Bool) :=
  reachable_loop items locations ingress.xoff_threshold_bytes (flags on) flowA.id flowA.source
    flowA.target flowA.priority flowA.feedback_priority flowA.dctcp flowA.route flowA.reverse_route
    true xs () 1#usize left total

private theorem third : core.convert.num.FromUsizeU8.from flowA.priority = 3#usize := by
  simp [UScalar.eq_equiv, flowA]

private theorem past (id : PayloadId) (xs : List PacketDescriptor) (n k : U64)
    (decrease : n - 1#u64 = ok k)
    (crossing : (position id).can_cross 1#usize = ok false) :
    scan (data flowA id :: xs) n 0#u64 false = scan xs k 0#u64 false := by
  rw [scan, reachable_loop]
  simp only [items, List.head?_cons, List.tail_cons, bind_ok, uncurry, decrease, lift]
  repeat erw [bind_ok]
  simp only [third, show ingress.xoff_threshold_bytes.index_usize 3#usize = ok 3000#u64 from rfl,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, data, crossing]
  rfl

private theorem beyond (id : PayloadId) (lt : 1 < (position id).first_crossing.val)
    (_small : (position id).first_crossing.val < 8) :
    (position id).can_cross 1#usize = ok false := by
  have ne : (position id).first_crossing ≠ core.num.Usize.MAX := by
    simp [UScalar.eq_equiv]
    scalar_tac
  simp [PacketPosition.can_cross, ne, UScalar.le_equiv, Nat.not_le.mpr lt]

private theorem remaining :
    scan (group flowA.id) 5#u64 0#u64 false = ok (flags true, 0#u64, 1#u64) := by
  change scan [data flowA 18#u64, data flowA 36#u64, data flowA 54#u64, data flowA 72#u64,
    data flowA 90#u64] 5#u64 0#u64 false = _
  rw [past _ _ _ 4#u64 rfl (beyond _ (by decide) (by decide)),
    past _ _ _ 3#u64 rfl (beyond _ (by decide) (by decide)),
    past _ _ _ 2#u64 rfl (beyond _ (by decide) (by decide)),
    past _ _ _ 1#u64 rfl (beyond _ (by decide) (by decide))]
  have here : (position 90#u64).can_cross 1#usize = ok true := by
    simp [PacketPosition.can_cross, position]
  rw [scan, reachable_loop]
  simp only [items, List.head?_cons, List.tail_cons, bind_ok, uncurry, lift,
    show 1#u64 - 1#u64 = ok 0#u64 from rfl]
  repeat erw [bind_ok]
  simp only [third, show ingress.xoff_threshold_bytes.index_usize 3#usize = ok 3000#u64 from rfl,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, data, here,
    show (flags false).update 3#usize true = ok (flags true) from rfl,
    show 0#u64 + 1#u64 = ok 1#u64 from rfl]
  change scan [] 0#u64 1#u64 true = _
  rw [scan, reachable_loop]
  simp [items, uncurry]

private theorem first_hop :
    crossing flowA.route.deref ingress.controlled_link = ok 1#usize := by
  rw [crossing, crossing_loop]
  simp only [show flowA.route.deref.index_usize 0#usize = ok 0#u64 from rfl,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    LinkId.Insts.CoreCmpPartialEqLinkId.eq, bind_tc_ok, bind_ok, inc 0#usize 1#usize (by decide) rfl]
  change crossing_loop flowA.route.deref ingress.controlled_link 1#usize = _
  rw [crossing_loop]
  simp only [show flowA.route.deref.index_usize 1#usize = ok 5#u64 from rfl,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    LinkId.Insts.CoreCmpPartialEqLinkId.eq, bind_tc_ok, bind_ok]
  rfl

private theorem crossed :
    reachable items locations ingress (flags false) flowA true 5#u64 (group flowA.id) () =
      ok (1#u64, flags true) := by
  have enabled : relevant ingress flowA.priority flowA.priority = ok true := by
    simp only [relevant, third, lift, bind_ok,
      show ingress.xoff_threshold_bytes.index_usize 3#usize = ok 3000#u64 from rfl]
    rfl
  have read := remaining
  unfold scan at read
  simp only [reachable, ↓reduceIte, uncurry, bind_ok, enabled, first_hop, read, lift, third,
    show ingress.xoff_threshold_bytes.index_usize 3#usize = ok 3000#u64 from rfl]
  rfl

private theorem bypassed :
    reachable items locations other (flags false) flowB true 16#u64 (group flowB.id) () =
      ok (0#u64, flags false) := by
  have enabled : relevant other flowB.priority flowB.priority = ok false := by
    have zero : core.convert.num.FromUsizeU8.from flowB.priority = 0#usize := by
      simp [UScalar.eq_equiv, flowB]
    simp only [relevant, zero, lift, bind_ok,
      show other.xoff_threshold_bytes.index_usize 0#usize = ok 0#u64 from rfl]
    rfl
  simp only [reachable, ↓reduceIte, uncurry, bind_ok, enabled, Bool.false_eq_true]

private theorem amounts :
    contribution items groups locations ingress (flags false) (flowA, 5#u64, 0#u64)
      (true, false) () () = ok (.Ok 2#u64, flags true) ∧
    contribution items groups locations other (flags false) (flowB, 16#u64, 0#u64)
      (true, false) () () = ok (.Ok 0#u64, flags false) := by
  constructor <;>
    simp only [contribution, uncurry, ↓reduceIte, Bool.false_eq_true,
      groups, reader, bind_ok, crossed, bypassed, lift] <;> erw [bind_ok] <;> rfl

private theorem disabled (i j : Usize) (lt : i.val < 8) (eq : i.val + 1 = j.val)
    {m : PfcIngressState} {a : Forecast.Flags} {n : U64}
    (off : m.xoff_threshold_bytes.index_usize i = ok 0#u64) :
    assertions_loop m a n i = assertions_loop m a n j := by
  rw [assertions_loop]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl, lt, ↓reduceIte, off, bind_ok,
    bne_self_eq_false, Bool.false_eq_true, inc i j (by omega) eq]

private theorem carried :
    assertions ingress (flags true) 2#u64 = ok (.Ok (), flags true, 3#u64) ∧
    assertions other (flags false) 0#u64 = ok (.Ok (), flags false, 0#u64) := by
  have count : add_packet_count 2#u64 1#u64 = ok (.Ok (), 3#u64) := by
    rw [add_packet_count]
    repeat erw [bind_ok]
    rfl
  constructor <;>
    rw [assertions, disabled 0#usize 1#usize (by decide) rfl rfl,
      disabled 1#usize 2#usize (by decide) rfl rfl,
      disabled 2#usize 3#usize (by decide) rfl rfl, assertions_loop] <;>
    simp only [inc 3#usize 4#usize (by decide) rfl, Aeneas.Std.Array.index_mut_usize, uncurry,
      count, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;>
    repeat erw [bind_ok]
  · simp only [show (flags true).index_usize 3#usize = ok true from rfl, bind_tc_ok, bind_ok, uncurry]
    change assertions_loop ingress (flags true) 3#u64 4#usize = _
    rw [disabled 4#usize 5#usize (by decide) rfl rfl,
      disabled 5#usize 6#usize (by decide) rfl rfl,
      disabled 6#usize 7#usize (by decide) rfl rfl,
      disabled 7#usize 8#usize (by decide) rfl rfl, assertions_loop]
    rfl
  · change assertions_loop other (flags false) 0#u64 4#usize = _
    rw [disabled 4#usize 5#usize (by decide) rfl rfl,
      disabled 5#usize 6#usize (by decide) rfl rfl,
      disabled 6#usize 7#usize (by decide) rfl rfl,
      disabled 7#usize 8#usize (by decide) rfl rfl, assertions_loop]
    rfl

private def one (i : Usize) := (alloc.vec.Vec.from [i] (by scalar_tac)).slice
def blank : ControlWork := ⟨0#u64, flags false⟩
def output : ControlWork := ⟨3#u64, flags true⟩

private theorem add (x y z : U64) (sum : U64.checked_add x y = some z) :
    add_packet_count x y = ok (.Ok (), z) := by
  simp [add_packet_count, lift, sum, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

private theorem work_one (i : Usize) (m : PfcIngressState) (f : FlowDescriptor)
    (n increment total first last : U64) (active : Forecast.Flags)
    (indexed : counts i = (f, n, 0#u64))
    (charge : contribution items groups locations m (flags false) (f, n, 0#u64)
      (true, false) () () = ok (.Ok increment, active))
    (carry : assertions m active increment = ok (.Ok (), active, total))
    (inc0 : U64.checked_add 0#u64 increment = some increment)
    (owner : U64.checked_add first total = some last)
    (lane : U64.checked_add 0#u64 total = some total) :
    work items flows groups locations m first blank (one i, Slice.new _) () () () =
      ok (.Ok (), last, ⟨total, active⟩) := by
  have len : (one i).len = 1#usize := (UScalar.eq_equiv _ _).mpr (by rw [Slice.len_val]; rfl)
  have none : (Slice.new Usize).len = 0#usize :=
    (UScalar.eq_equiv _ _).mpr (by rw [Slice.len_val]; rfl)
  have entry : entering (one i) (Slice.new _) 0#usize 0#usize = ok (some (i, true, false)) := by
    simp only [entering, len, none, ↓reduceIte,
      ite_eq_right (show 0#usize ≠ 1#usize by decide),
      show (one i).index_usize 0#usize = ok i from rfl, bind_ok]
  have endAt : entering (one i) (Slice.new _) 1#usize 0#usize = ok Option.none := by
    simp [entering, len, none]
  simp only [work, uncurry]
  rw [work_loop]
  simp only [entry, bind_ok, uncurry, ↓reduceIte, Bool.false_eq_true,
    show flows.call () i = ok (f, n, 0#u64) from congrArg ok indexed,
    blank, charge, core.result.Result.Insts.CoreOpsTry.branch,
    add _ _ _ inc0, inc 0#usize 1#usize (by decide) rfl]
  rw [work_loop]
  simp only [endAt, bind_ok, uncurry, carry, core.result.Result.Insts.CoreOpsTry.branch,
    add _ _ _ owner, add _ _ _ lane]

/-- The owner accumulates three frames in its first lane and none in
the second, despite sixteen remaining packets there in class zero. -/
def WorkRun : Prop :=
  Forecast.Reads items flows groups locations () () () motion ∧
  work items flows groups locations ingress 0#u64 blank (one 0#usize, Slice.new _) () () () =
    ok (.Ok (), 3#u64, output) ∧
  work items flows groups locations other 3#u64 blank (one 1#usize, Slice.new _) () () () =
    ok (.Ok (), 3#u64, blank) ∧
  output.active.val[3]? = some true

theorem work_run : WorkRun :=
  ⟨input, work_one 0#usize ingress flowA 5#u64 2#u64 3#u64 0#u64 3#u64 _ rfl
      amounts.1 carried.1 rfl rfl rfl,
    work_one 1#usize other flowB 16#u64 0#u64 0#u64 3#u64 3#u64 _ rfl
      amounts.2 carried.2 rfl rfl rfl, rfl⟩

end PfcControl.Validated.Witness
