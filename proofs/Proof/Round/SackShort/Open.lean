import Proof.Round.SackShort.Host
import Proof.Round.RenoRounds

/-! # A SACK sender keeps its initial segment out of the TCP ledger -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (Handed seated waitsAt sendsAt seeds)
open LocalProof (home owns fits lined)

namespace DispatchProof.Accept.SackShort

/-! ## The workers at the start -/

/-- The resident packet starts at the source. -/
def given (n : image.NodeDescriptor) : List image.PacketDescriptor := if n.id.val = 0 then packets else []

/-- What `new_local` returns for each LP. -/
noncomputable def locals (n : image.NodeDescriptor) : Start.State := match n.id.val with
  | 0 => local0 | 1 => local1 | 2 => local2 | 3 => local3 | 4 => local4 | _ => local5

/-- No worker pins a packet. -/
abbrev none' : image.NodeDescriptor → Nat → Prop := fun _ _ => False

theorem starts : ∀ n ∈ compiled.nodes.val, TcpProof.Bank.Reads (TcpProof.Bank.Model.iterator image.PacketDescriptor) (given n) (given n) ∧
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n (given n) (lit []) .Summary = ok (.Ok (locals n)) := by
  intro n mem
  refine ⟨TcpProof.Bank.Model.reads _, ?_⟩
  rw [nodes_is, vec_val] at mem
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact opened_ok local0_eq
  · exact opened_ok local1_eq
  · exact opened_ok local2_eq
  · exact opened_ok local3_eq
  · exact opened_ok local4_eq
  · exact opened_ok local5_eq

/-- The extracted lookup finds the initial scoreboard for flow zero. -/
theorem source_sacked : compiled.sack_sender 0#u64 = ok (some freshSender) := by
  compute [core.slice.Slice.get, core.slice.index.Usize.get]

theorem handed {left : Nat → Prop} : Handed compiled left given none' fun _ => lit [] where
  known n _ p here := by
    have : imported compiled = packets := by look [imported, Start.placed, arriving, hostWire, switchWire, isTcpData, port]
    rw [this]; unfold given at here; split at here <;> [exact here; cases here]
  waits := by
    have : ∀ n ∈ compiled.nodes.val, waitsAt compiled n = [] := by look [waitsAt, lined, Completion.waitingPackets, Completion.high, home]
    intro n mem q here
    rw [this n mem] at here; cases here
  reason n _ p here := by
    unfold given at here
    split at here <;> [skip; cases here]
    next at' =>
    refine .inr (.inr (.inl ⟨one.event, by rw [events_is, vec_val]; exact List.mem_singleton.mpr rfl, UScalar.eq_of_val_eq at'.symm, .inr (.inl rfl), ?_⟩))
    simp only [packets, List.mem_singleton] at here
    rw [here]; rfl
  brings n _ e listed target _ := by
    rw [events_is, vec_val] at listed
    cases List.mem_singleton.mp listed
    have at' : n.id.val = 0 := (congrArg UScalar.val target).symm
    exact ⟨_, by unfold given; rw [ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
  pins _ _ _ no := no.elim
  tokens n _ _ h _ v _ p mem kind := by
    rw [packets_is, vec_val] at mem
    simp only [packets, List.mem_singleton] at mem
    simp [RoundProof.Paces, mem] at kind
  hosts on := by rw [spray_is] at on; cases on
  segments := by
    have seen : Start.sacked compiled 0#u64 = true := by
      exact Start.sacked_read source_sacked
    intro n _ _
    rw [lit_val _ rfl]
    simp only [seeds, packets_is, vec_val, packets, seeding, seen, Bool.not_true, Bool.and_false,
      Bool.false_and, List.filter_cons_of_neg, List.filter_nil, Bool.false_eq_true, not_false_eq_true]


end DispatchProof.Accept.SackShort
