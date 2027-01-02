import Proof.Pfc.ForecastDelivery
import Proof.Pfc.ForecastIssue
import Proof.Pfc.ForecastWitness
import Proof.Pfc.ValidatedWitnessOrder
import Proof.Pfc.ValidatedCommand

/-! Pending commands and capacity checks from the same FIFO run. -/

namespace PfcControl.Validated.Witness

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc RustTime.validate.pfc.forecast

/-- Every link in this fixture has its own source node as its ID. -/
private def table (k : Address) : Option PfcIngressState :=
  (monitors.find? fun x =>
    k == (x.1, x.2.controlled_link, x.2.controlled_link)).map Prod.snd

private def empty : Map := fun _ => none
private def actions : Actions Map where
  entry := fun t l p => ok ((t (l, p)).getD ⟨⟨Slice.new _⟩, 0#u64⟩,
    fun updated k => if k = (l, p) then some updated else t k)

private def find : Index Unit := reader fun _ => table
private def held : Held Unit := reader fun _ _ => false
private def history : History Map :=
  reader fun t k => ((t k).map fun entry => entry.assignments.slice).getD (Slice.new _)

private theorem recorded :
    record find actions pending header () empty = ok (.Ok (), saved) := by
  rw [record]
  have lookup : find.call () (pending.key.origin_node, pending.target, header.controlled_link) =
      ok (some ingress) := by rfl
  have pos : core.convert.num.FromUsizeU8.from header.priority = 3#usize := by
    simp [UScalar.eq_equiv, header]
  have on : ingress.xoff_threshold_bytes.index_usize 3#usize = ok 3000#u64 := by
    rw [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq]
    rfl
  simp only [lookup, bind_ok, lift, pos, on, ite_eq_right (show 3000#u64 ≠ 0#u64 by decide),
    actions, empty, Option.getD_none, uncurry, alloc.vec.Vec.push]
  split
  · rw [bind_ok]
    rfl
  · rename_i bad
    exfalso
    apply bad
    exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (by change 1 ≤ U32.max; scalar_tac)))

private theorem skipped {qs : Slice SwitchQueueState} (i j : Usize) (lt : i.val < 8) (eq : i.val + 1 = j.val)
    (off : ingress.xoff_threshold_bytes.index_usize i = ok 0#u64) :
    mismatch_loop held history node.id qs ingress () saved i =
      mismatch_loop held history node.id qs ingress () saved j := by
  rw [mismatch_loop]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl, lt, ↓reduceIte, off, bind_ok,
    bne_self_eq_false, Bool.false_eq_true, inc i j (by omega) eq]

private theorem compared (qs : Slice SwitchQueueState) : mismatch held history node.id qs ingress () saved = ok none := by
  rw [mismatch, skipped 0#usize 1#usize (by decide) rfl rfl,
    skipped 1#usize 2#usize (by decide) rfl rfl,
    skipped 2#usize 3#usize (by decide) rfl rfl, mismatch_loop]
  let single := (alloc.vec.Vec.from [true] (by scalar_tac)).slice
  have cast : UScalar.cast .U8 3#usize = 3#u8 :=
    (UScalar.eq_equiv _ _).mpr (narrow _ (by decide))
  have historyRead : history.call saved (ingress.control_channel_index, 3#u8) = ok single := rfl
  have one : single.len = 1#usize := (UScalar.eq_equiv _ _).mpr (by rw [Slice.len_val]; rfl)
  obtain ⟨j, diff, val, _⟩ :=
    Protocols.success (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have zero : j = 0#usize := (UScalar.eq_equiv _ _).mpr val
  rw [zero] at diff
  simp only [inc 3#usize 4#usize (by decide) rfl, bind_ok, lift, cast, historyRead, one, diff]
  repeat erw [bind_ok]
  change mismatch_loop held history node.id qs ingress () saved 4#usize = ok none
  rw [skipped 4#usize 5#usize (by decide) rfl rfl,
    skipped 5#usize 6#usize (by decide) rfl rfl,
    skipped 6#usize 7#usize (by decide) rfl rfl,
    skipped 7#usize 8#usize (by decide) rfl rfl, mismatch_loop]
  rfl

private def owned : Slice U64 := (alloc.vec.Vec.from [12#u64] (by scalar_tac)).slice
private def reserved := reserve.origin node 18#u64 16#u64 (some 15#u64) owned
  (21#u128, 0#u128) 3#u64

private theorem space : reserved = ok (.Ok ()) := by
  have check : reserve.prior 16#u64 owned = ok (.Ok ()) := by
    rw [reserve.prior, reserve.prior_loop]
    simp only [inc 0#usize 1#usize (by decide) rfl, bind_ok]
    erw [bind_ok]
    change reserve.prior_loop 16#u64 owned 1#usize = ok (.Ok ())
    rw [reserve.prior_loop]
    rfl
  rw [reserved, reserve.origin]
  simp only [check, bind_ok]
  repeat erw [bind_ok]
  change reserve.reserve_events node.id 18#u64 16#u64 (21#u128, 0#u128) 3#u64 = ok (.Ok ())
  have service : reserve.generated 21#u128 3#u128 = ok (.Ok 66#u64) := by
    rw [reserve.generated]
    have product : U64.checked_mul 21#u64 3#u64 = some 63#u64 := by rfl
    have plus : U64.checked_add 63#u64 3#u64 = some 66#u64 := by rfl
    simp [RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, gt_iff_lt,
      UScalar.lt_equiv, show UScalar.cast .U64 21#u128 = 21#u64 from rfl,
      show UScalar.cast .U64 3#u128 = 3#u64 from rfl, product, plus]
  have add : 0#u128 + core.convert.num.FromU128U64.from 3#u64 = ok 3#u128 := by rfl
  have payload := EventProof.from_node_sequence_refines node.id 18#u64 81#u64
  rw [ite_eq_left (by rw [U64.max_eq]; decide)] at payload
  obtain ⟨id, alloc, _⟩ := payload
  rw [reserve.reserve_events]
  simp only [uncurry, lift, bind_ok, add, service, core.result.Result.Insts.CoreOpsTry.branch,
    show 66#u64 - 1#u64 = ok 65#u64 from rfl, show U64.checked_add 16#u64 65#u64 =
      some 81#u64 from rfl, core.option.Option.ok_or, alloc]
  rfl

private def commands := events.filterMap (Forecast.command routes)

private def journal : Log actions where
  atKey s k := s k
  entry := by
    intro s l p row back call
    simp [actions] at call
    obtain ⟨rfl, rfl⟩ := call
    refine ⟨?_, fun _ _ => rfl⟩
    cases s (l, p) <;> rfl

private def owners : OriginLookup Unit :=
  reader fun _ id => if id = controlPacket.id then .Single node.id else .Absent

def PendingRun : Prop :=
  frame controlPacket = ok (.Ok true) ∧
  notes (deliveries events controlPacket.id) .Absent = ok (.Single node.id) ∧
  reserve.owner owners controlPacket flowA 18#u64 () = ok (.Ok (14#u64, 12#u64)) ∧
  Journal journal find () table empty saved commands ∧
  (∀ qs, mismatch held history node.id qs ingress () saved = ok none) ∧
  reconciled false (Admission.monitors ingress 3).asserted
    (assignments table commands (ingress.control_channel_index, header.priority))

theorem pending_run : PendingRun := by
  have single : commands = [(pending, header)] := by rfl
  have trace : Journal journal find () table empty saved commands := by
    rw [single]
    exact ⟨fun _ => rfl, fun _ _ => rfl, .cons recorded (.nil _)⟩
  refine ⟨?_, ?_, ?_, trace, compared, ?_⟩
  · rfl
  · have once : deliveries events controlPacket.id = [pending] := by rfl
    simp [once, notes, Origin.note, pending, node]
  · simp only [reserve.owner, show controlPacket.id % 18#u64 = ok 14#u64 from rfl,
      show controlPacket.id / 18#u64 = ok 12#u64 from rfl,
      show controlPacket.kind.is_control_frame = ok true from rfl,
      show owners.call () controlPacket.id = ok (.Single node.id) from rfl,
      node, Origin.unique, ↓reduceIte, bind_ok, uncurry]
  · have cast : UScalar.cast .U8 3#usize = header.priority :=
      (UScalar.eq_equiv _ _).mpr (narrow _ (by decide))
    have result := trace.replayed 3#usize (by decide) (paused := false)
      (row := (alloc.vec.Vec.from [true] (by scalar_tac)).slice) rfl
      (by rw [cast]; rfl) (by rw [cast]; rfl) (by decide) (compared (Slice.new _))
    rw [cast] at result
    exact result.elim id fun h => by cases h.2.2

private def finite (g : FlowGeneratorState) (remaining : Nat) : Prop :=
  match g.kind with
  | .Constant ⟨_, _, bytes, .Bytes total⟩ =>
    g.bytes_emitted.val + remaining * bytes.val = total.val
  | _ => False

def CursorRun : Prop :=
  finite genA 6 ∧ finite genB 16 ∧ finite genC 6 ∧
  finite endA 0 ∧ finite endB 9 ∧ finite endC 0 ∧
  (counts 0#usize).2.1.val = (group flowA.id).length ∧
  (counts 1#usize).2.1.val = (group flowB.id).length + 9 ∧
  (counts 0#usize).2.1.val + (counts 1#usize).2.1.val = 21 ∧
  (Forecast.sequences events node.id).max? = some 15 ∧
  owned.val.map UScalar.val = Forecast.bucket packets node.id.val 18 ∧
  reserved = ok (.Ok ()) ∧ fits node.id.val 18 16 21 output.frames.val true

theorem cursor_run : CursorRun :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, space, (origin_valid space).2.2⟩

def Realized (c : Capture) : Prop :=
  c = captured ∧ monitors.map (fun x => x.2.controlled_link) = tracked ∧ residents.all located ∧
  links.all (fun l => l.id == l.source) ∧
  events.all (fun e => (routes.packet e.payload).id == e.payload) ∧
  packets.all (fun d => (routes.flow d.flow).id == d.flow) ∧
  SourceRun ∧ WorkRun ∧ PendingRun ∧ CursorRun ∧ OrderRun

theorem applies : Realized captured :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, source_run, work_run, pending_run, cursor_run, order_run⟩

end PfcControl.Validated.Witness
