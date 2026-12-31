import Proof.Accept.Evaluate
import Proof.Accept.SackRows
import Proof.Accept.SackHosts
import Proof.Accept.SackOptions
import Proof.Accept.PortRows
import Proof.Accept.Images.Sack

/-! # The checks of TCP with SACK accept a compiled image

The image is that of `configs/tcp_sack.toml`: three senders with a scoreboard, one host with three receivers, and eight ports on the
paths of the acknowledgments. The theorems run the extracted checks on it. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Sack

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- The TCP state of a sender of the image. -/
def tcpOf (g : image.FlowGeneratorState) : Option image.TcpGenerator := match g.kind with | .Tcp t => some t | _ => none

/-- `usize` is a word of 32 or 64 bits, so the bound of the validator is not a literal. Both widths leave room for 100000 bytes. -/
private theorem room (f : U64 → Result Bool) (small : ∀ h : U64, 100000 ≤ h.val → f h = ok true) :
    (do let a ← (UScalar.cast .U64 core.num.Usize.MAX : U64) - 3#u64; let h ← a / 2#u64; f h) = ok true := by
  have large : 2 ^ 32 - 1 ≤ (UScalar.cast .U64 core.num.Usize.MAX : U64).val := by
    rw [UScalar.cast_val_eq, show core.num.Usize.MAX.val = Usize.max from rfl, Nat.mod_eq_of_lt (by simp only [Usize.max, Usize.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h, UScalarTy.numBits])]; scalar_tac
  obtain ⟨a, sub, av⟩ := Protocols.success (UScalar.sub_spec (x := (UScalar.cast .U64 core.num.Usize.MAX : U64)) (y := 3#u64) (by simp at large ⊢; omega))
  obtain ⟨h, div, hv⟩ := UScalar.div_spec a (y := 2#u64) (by simp)
  rw [sub, bind_ok, div, bind_ok]
  exact small h (by simp at av hv large; omega)

/-- **The validator accepts each scoreboard.** -/
theorem senders : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ∀ t, tcpOf g = some t →
    validate.sack.sender freshSender t g.next_emission.status = ok true := by
  each []
  all_goals
    intro t is
    simp only [tcpOf, Option.some.injEq] at is
    subst is
    compute [freshSender, emptyRanges]
    exact room (fun h => if h.val < 100000 then ok false else ok true) fun h le => ite_eq_right (by omega)

private theorem nothing (s : Slice sack.Range) (none' : s.val = []) : core.slice.Slice.sort_unstable_by_key
    validate.sack.receiver.closure.Insts.CoreOpsFunctionFnMutTupleShared1RangeU64 core.cmp.OrdU64 s () = ok (lit []) := by
  obtain ⟨t, run, perm, _⟩ := EndCode.by_key (key := validate.sack.receiver.closure.Insts.CoreOpsFunctionFnMutTupleShared1RangeU64) (ord := core.cmp.OrdU64)
    (f := ()) (k := fun r : sack.Range => r.start) (le := fun _ _ => True) (fun _ => rfl) (fun a b => ⟨_, rfl, fun _ => trivial, fun _ => trivial⟩) (fun _ _ => trivial) s
  rw [run]
  congr 1
  exact Slice.ext _ _ (by rw [lit_val [] rfl]; exact List.perm_nil.mp (none' ▸ perm))

/-- **The validator accepts each row of a receiver.** -/
theorem receivers : validate.sack.receiver freshReceiver 0#u64 100000#u64 = ok true := by
  have sorted := nothing (alloc.vec.Vec.with_capacity sack.Range 0#usize).slice rfl
  compute [freshReceiver, emptyRanges]
  erw [sorted]
  compute

/-- Each table of scoreboards has its flows once, and each scoreboard is new. -/
theorem rows : ∀ s ∈ compiled.host_states.val, ∀ table, s.tcp_receivers = .WithSack table →
    (table.senders.entries.map Prod.fst).Nodup ∧ ∀ e ∈ table.senders.entries, e.2 = freshSender := by
  each []
  all_goals
    intro table is
    cases is
    simp

/-- **So each host of the image has scoreboards that agree with its senders**, if its TCP senders are in the state that each TCP image has. -/
theorem boards (good : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, TcpProof.Host.Good g) :
    ∀ s ∈ compiled.host_states.val, DispatchProof.TcpTimeout.Boards s := by
  intro s mem
  exact SackHosts.boards (fun table is g mg t b kind row => by
      rw [show b = freshSender from (rows s mem table is).2 _ row]
      exact senders s mem g mg t (by simp [tcpOf, kind])) (good s mem)
    fun table is => (rows s mem table is).1

/-- The switches on the paths of the acknowledgments. -/
def replies : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global := ⟨[4#u64, 6#u64, 8#u64, 10#u64, 11#u64, 12#u64, 15#u64]⟩

/-- **Each switch on these paths has a SACK table, and no other one has.** -/
theorem gathers : validate.sack.gather compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref replies ⟨[]⟩ =
    ok (.Ok (), ⟨[]⟩, ⟨[]⟩) := by
  compute [replies, alloc.collections.btree.set.BTreeSet.remove, Entries.remove, Entries.others, alloc.collections.btree.set.BTreeSet.units]

/-- A closure that finds nothing wrong. -/
def fine (T : Type) : core.ops.function.Fn Unit T (core.result.Result Unit Str) := ⟨⟨⟨fun _ _ => ok (.Ok ())⟩, fun s _ => ok (.Ok (), s)⟩, fun _ _ => ok (.Ok ())⟩

theorem settles : validate.sack.settle (fine _) (fine _) (fine _) compiled.initial_packets.deref ⟨[]⟩ () () () = ok (.Ok ()) := by
  compute [fine, alloc.collections.btree.map.BTreeMap.is_empty]

theorem checked : Options.Checked (fine _) (fine _) compiled () () :=
  ⟨by look [Options.AckSize], Unit, fine _, (), _, _, _, _, gathers, settles⟩

/-- The ports that carry options are not those of an image with trimming, but the driver sets the same flag. -/
theorem raises_flag : scalar.port_options compiled = ok true := by compute [core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.as_deref]

end DispatchProof.Accept.Sack
