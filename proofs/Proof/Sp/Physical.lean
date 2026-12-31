import Proof.Sp.Admission

/-! SP rows have no kind. This file relates the writer's directed-link
lookup to the kind-aware physical class used by service. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.mechanism_trace
open alloc.vec (Vec)
open PfcControl.Admission (packetClass)

private theorem physical_from (data feedback : U8) (route : alloc.vec.Vec LinkId)
    (link : LinkId) (i : Usize) :
    sp_physical_loop data feedback route link i =
      ok (if link ∈ route.val.drop i.val then feedback else data) := by
  rw [sp_physical_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val, alloc.vec.Vec.length]
  split
  case isFalse done => simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]
  case isTrue inside =>
    obtain ⟨l, get, eq⟩ := Protocols.success (Vec.index_usize_spec route i inside)
    obtain ⟨next, inc, pos⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := route.len_ineq
        scalar_tac))
    change next.val = i.val + 1 at pos
    have tail := physical_from data feedback route link next
    rw [pos] at tail
    simp only [Vec.index_slice_index, get, eq, bind_ok, inc, tail,
      List.drop_eq_getElem_cons inside, List.mem_cons]
    split
    · rename_i same; simp [same]
    · rename_i ne; simp [Ne.symm ne]
termination_by route.val.length - i.val
decreasing_by omega

theorem physical_lookup (f : FlowDescriptor) (link : LinkId) :
    sp_physical f link =
      ok (if link ∈ f.reverse_route.val then f.feedback_priority else f.priority) := by
  simp only [sp_physical]
  split
  · rename_i eq; simp [eq]
  · simpa using physical_from f.priority f.feedback_priority f.reverse_route link 0#usize

/-- Location facts supplied by route and transport validation. A generic
packet either still needs a selection at this reverse hop, or is already
in service at the checkpoint. No intended class is supplied. -/
def TrafficAt (f : FlowDescriptor) (slots : Slots) (starts : List Nat) (d : PacketDescriptor)
    (link : LinkId) : Prop :=
  match d.kind with
  | .Data | .RoceData _ | .SwiftData _ | .TcpData _ | .HpccData _ | .RoceTrimmed _ | .FalconData _ => link ∈ f.route.val
  | .RoceAck _ | .RoceNack _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .RoceNsccAck _
  | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _
  | .HpccAck _ | .HpccNack _ | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ =>
    link ∈ f.reverse_route.val
  | .TcpAck _ | .TcpSackAck _ => f.feedback_priority = f.priority
  | .Feedback =>
    (∃ j, 1 ≤ j ∧ f.reverse_route.val[j]? = some link ∧ ∃ k ∈ starts, k ≤ j) ∨
      (link ∈ f.reverse_route.val ∧ slots link = some (some d))
  | .StageNotify | .Pfc _ | .CreditReturn _ | .RocePacingTimer | .SwiftPacingTimer
  | .SwiftDrainTimer | .HpccPacingTimer | .FalconPacingTimer | .FalconAckTimer | .TcpPacingTimer => False

variable {f : FlowDescriptor} {slots : Slots} {starts : List Nat} {link : LinkId}
  {d : PacketDescriptor}

/-- A link sourced at a switch cannot be the first (host) hop. -/
def SwitchLink (f : FlowDescriptor) (link : LinkId) : Prop :=
  link ∈ f.reverse_route.val → ∃ j, 1 ≤ j ∧ f.reverse_route.val[j]? = some link

private theorem Safe.at_link (safe : ReservedFrom f slots starts 1)
    {j : Nat} (pos : 1 ≤ j) (here : f.reverse_route.val[j]? = some link) :
    Safe f slots starts j link := by
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp here
  rw [← eq]
  exact safe j pos h

/-- Under M4 no data-class packet can be misreported on a monitored
reverse egress. This includes checkpoint service begun before the cut. -/
theorem physical_refines (safe : ReservedFrom f slots starts 1)
    (source : SwitchLink f link) (monitored : ∃ busy, slots link = some busy)
    (flow : d.flow = f.id) (admitted : TrafficAt f slots starts d link) :
    ∃ c, sp_physical f link = ok c ∧ f.packet_priority d.kind = ok c ∧
      c.val = packetClass f d.kind := by
  obtain ⟨c, run, value, _, which⟩ := PfcControl.Admission.packet_priority_refines f d.kind
  refine ⟨c, ?_, run, value⟩
  rw [physical_lookup]
  by_cases eq : f.feedback_priority = f.priority
  · rcases which with rfl | rfl <;> simp [eq]
  have different : f.priority.val ≠ f.feedback_priority.val :=
    fun h => eq (UScalar.eq_of_val_eq h.symm)
  have data (forward : link ∈ f.route.val) : link ∉ f.reverse_route.val := by
    intro rev
    obtain ⟨j, pos, here⟩ := source rev
    obtain ⟨busy, hit⟩ := monitored
    have checks := Safe.at_link safe pos here busy hit
    exact (checks.resolve_left different).1 (List.mem_map_of_mem forward)
  have feedback (generic : (∃ j, 1 ≤ j ∧ f.reverse_route.val[j]? = some link ∧
        ∃ k ∈ starts, k ≤ j) ∨ (link ∈ f.reverse_route.val ∧ slots link = some (some d))) :
      link ∈ f.reverse_route.val ∧ c = f.feedback_priority := by
    rcases generic with ⟨j, pos, here, k, hk, first⟩ | ⟨rev, serving⟩
    · obtain ⟨busy, hit⟩ := monitored
      have checks := Safe.at_link safe pos here busy hit
      exact False.elim (Nat.not_lt.mpr first ((checks.resolve_left different).2.1 k hk))
    · obtain ⟨j, pos, here⟩ := source rev
      have checks := Safe.at_link safe pos here _ serving
      refine ⟨rev, UScalar.eq_of_val_eq (value.trans ?_)⟩
      exact (checks.resolve_left different).2.2 _ (by simp [SpProof.serving, flow])
  cases tag : d.kind <;> simp only [TrafficAt, tag] at admitted
  case Feedback =>
    obtain ⟨rev, hc⟩ := feedback admitted
    simp [rev, hc]
  case TcpAck | TcpSackAck => exact False.elim (eq admitted)
  all_goals first
    | rw [ite_eq_right (data admitted)]; simpa [tag, FlowDescriptor.packet_priority] using run
    | rw [ite_eq_left admitted]; simpa [tag, FlowDescriptor.packet_priority] using run

end SpProof
