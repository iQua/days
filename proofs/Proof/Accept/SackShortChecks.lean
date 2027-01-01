import Proof.Accept.SackChecks
import Proof.Accept.Images.SackShort

/-! # A single SACK sender and receiver, with two option ports

The endpoints have the same initial window and transfer length as the
three senders of the longer case. Both ports on the return route carry
the option table. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Sack (tcpOf room fine)

namespace DispatchProof.Accept.SackShort

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- **The validator accepts each scoreboard.** -/
theorem senders : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ∀ t, tcpOf g = some t →
    validate.sack.sender freshSender t g.next_emission.status = ok true := by
  each []
  intro t is
  simp only [tcpOf, Option.some.injEq] at is
  subst is
  compute [freshSender, emptyRanges]
  exact room (fun h => if h.val < 100000 then ok false else ok true) fun h le => ite_eq_right (by omega)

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
def replies : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global := ⟨[2#u64, 5#u64]⟩

/-- **Each switch on these paths has a SACK table, and no other one has.** -/
theorem gathers : validate.sack.gather compiled.nodes.deref compiled.host_states.deref compiled.switch_states.deref replies ⟨[]⟩ =
    ok (.Ok (), ⟨[]⟩, ⟨[]⟩) := by
  compute [replies, alloc.collections.btree.set.BTreeSet.remove, Entries.remove, Entries.others, alloc.collections.btree.set.BTreeSet.units]

theorem settles : validate.sack.settle (fine _) (fine _) (fine _) compiled.initial_packets.deref ⟨[]⟩ () () () = ok (.Ok ()) := by
  compute [fine, alloc.collections.btree.map.BTreeMap.is_empty]

theorem checked : Options.Checked (fine _) (fine _) compiled () () :=
  ⟨Unit, fine _, (), _, _, _, _, gathers, settles⟩

/-- The SACK option tables set the shared port flag of the driver. -/
theorem raises_flag : scalar.port_options compiled = ok true := by compute [core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.as_deref]

end DispatchProof.Accept.SackShort
