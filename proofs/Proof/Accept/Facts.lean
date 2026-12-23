import Proof.Accept.Evaluate
import Proof.Dispatch.SwiftComplete

/-! # The premises that need the same proof for every image

`shared_premises` states and proves, for the image `compiled` of the open namespace, the premises of
`whole_run` that are facts about its lists, and the returns of the checks that read the whole image. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime HostArm

/-- Two lists that are read at one place are read at a place of their pairs. -/
theorem paired {α β : Type} {l : List α} {m : List β} {i : Nat} {a : α} {b : β} (one : l[i]? = some a) (two : m[i]? = some b) :
    (a, b) ∈ l.zip m := by
  rw [List.mem_iff_getElem?]; exact ⟨i, by simp [List.getElem?_zip_eq_some, one, two]⟩

theorem unreleased_of {l : List image.FlowGeneratorState} {stages : List (Option image.CollectiveStage)}
    (each : ∀ p ∈ l.zip stages, ∀ s, p.2 = some s → s.activated = false → ∀ t, p.1.kind = .Tcp t →
      p.1.next_emission.status = .Blocked ∧ t.next_sequence.val = 0) : Unreleased l stages :=
  fun _ _ s t one two off kind => each _ (paired one two) s rfl off t kind

set_option hygiene false in
/-- One goal for each sender of the image with its stage. -/
macro "pairs" : tactic => `(tactic| (
  simp only [compiled, vec_val, hosts, List.forall_mem_cons, List.forall_mem_nil, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left]))

set_option hygiene false in
/-- The premises that are facts about the lists. -/
macro "list_premises" : command => `(
theorem one_queue : OneQueue compiled := by unfold OneQueue; look []
theorem claims : Claims compiled := by unfold Claims; look [kindOf]
theorem made : ∀ q ∈ compiled.initial_packets.val, ∀ d ∈ compiled.nodes.val, d.id.val = q.id.val % compiled.nodes.val.length →
    q.id.val / compiled.nodes.val.length < nextId compiled d := by look [nextId]
theorem unreleased : ∀ s ∈ compiled.host_states.val, HostArm.Unreleased s.generators.val s.stages.val := by
  intro s ms
  refine unreleased_of ?_
  revert s
  pairs; look []
theorem issued : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued compiled.nodes.val.length s.next_payload_seq.val g := by
  unfold HostArm.IdsIssued; look []
theorem marking : Marking compiled := by constructor <;> look [kindOf]
theorem few : ∀ plan, compiled.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30 := by look []
theorem tokens : Start.Tokens compiled := by unfold Start.Tokens; look [Start.tokenOf, kindOf]
theorem named : ∀ e ∈ compiled.initial_events.val, e.kind ≠ .RetransmissionTimeout →
    ∃ q ∈ compiled.initial_packets.val, q.id = e.payload := by look []
theorem ranked : Ranked compiled := by look [Ranked]
theorem separate : Edges.Separate compiled := by
  constructor <;> look [kindOf, edgeOf, HostArm.receiversOf, Edges.Cumulative, Edges.Unrecorded, HostArm.recorded]
theorem segments : ∀ q ∈ compiled.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ compiled.host_states.val,
    ∀ g ∈ s.generators.val, g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d := by look [kindOf]
theorem late : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, ∀ d, g.kind = .Dcqcn d →
    compiled.stop_time_ns.val < g.next_emission.departure_time_ns.val →
      d.rate.credit_quanta.val + d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val ≤ 2 ^ 128 - 1 := by look []
theorem away : ∀ n ∈ compiled.nodes.val, n.kind = .Switch → ∀ s, compiled.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, ∀ l, compiled.links.val[m.2.val]? = some l → l.source ≠ n.id := by
  look [watches, pfcOf, creditOf])

end DispatchProof.Accept
