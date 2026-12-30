import Proof.Local.HostSeat
import Proof.Dispatch.HostReply
import Proof.Dispatch.PlainArrival
import Proof.Dispatch.FeedbackArrival
import Proof.Dispatch.Inbound

/-! # A host without selective RoCE

The serial engine sets `has_selective_roce` if any host uses selective repeat, and a worker only for its own
host. So for a host without selective repeat, the serial engine can run the selective variant of a handler, and the
worker the plain one. The selective variant looks for the state of selective repeat at this host, finds none, and
calls the plain handler. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open HostArm (states)
open StoreProof (StoreInv payloadOf)

variable {n : Node} {A : Owned} {o : State × State} {g l g' : State} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Host `n` has no state of selective repeat. -/
def Bare (n : Node) (g : State) : Prop := ∀ s, (states g.hosts)[n.state_slot.val]? = some s → s.roce_selective = none

/-- Storing the sender that was read changes nothing. -/
theorem sender_same {flow p v back} (whole : g.local_node = none) (run : scalar.TransitionState.flow_source_mut g n flow = ok (.Ok (some (p, v)), back)) :
    back (.Ok (some (p, v))) = g ∧ ∃ s, (states g.hosts)[n.state_slot.val]? = some s ∧ v.selective = s.roce_selective := by
  unfold scalar.TransitionState.flow_source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  cases same slot
  obtain ⟨⟨_ | ⟨s, i⟩, b⟩, lent, run⟩ := bound run
  · cases same run
  obtain ⟨⟨parts, _⟩, open', run⟩ := bound run
  cases same open'
  obtain ⟨⟨_ | position, j⟩, first, run⟩ := bound run
  · cases same run
  obtain ⟨_, _, first⟩ := bound first
  obtain ⟨_, _, first⟩ := bound first
  obtain ⟨⟨w, back'⟩, view, run⟩ := bound run
  cases same first
  cases same run
  unfold scalar.source_view at view
  obtain ⟨⟨s', put⟩, at', view⟩ := bound view
  cases same view
  obtain ⟨here, write⟩ := SwitchArm.taken at'
  have same' : put s' = s.generators := by
    apply alloc.vec.Vec.ext
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp here
    rw [write, ← eq, List.set_getElem_self]
  have E := HostArm.entered lent
  refine ⟨?_, s, by simpa using E.state, rfl⟩
  show { g with hosts := b (some ({ s with generators := put s' }, i)) } = g
  rw [same', entry_same lent]

/-- The selective timeout of a host without selective repeat is the plain one. -/
theorem bare_timeout (whole : g.local_node = none) (bare : Bare n g)
    (run : scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective g n parent children = ok (.Ok (), g', c)) :
    scalar.host.timeout.TransitionState.host_roce_timeout g n parent children = ok (.Ok (), g', c) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective at run
  obtain ⟨_ | e, read, run⟩ := bound run
  swap
  · simp at run
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound (by simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run)
  rcases r with (_ | ⟨p, v⟩) | e
  · cases same run
  · obtain ⟨eq, s, here, has⟩ := sender_same whole borrow
    simp only [uncurry, has, bare s here, scalar.selective.find_sender, bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, eq] at run
    exact run
  · cases same run

/-! ## Packets that arrive -/

variable {z y : State} {p : Packet}

/-- A host without selective repeat has no use for selective feedback. -/
theorem bare_feedback {a} (whole : z.local_node = none) (bare : Bare n z) : scalar.host.TransitionState.selective_feedback z n parent p children ≠ ok (.Ok a, y, c) := by
  intro run
  unfold scalar.host.TransitionState.selective_feedback at run
  obtain ⟨_ | _, _, run⟩ := bound run
  swap
  · simp at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r, back⟩, lent, run⟩ := bound run
  rcases r with (_ | ⟨at', v⟩) | e
  · cases same run
  · obtain ⟨-, s, here, has⟩ := sender_same whole lent
    simp only [uncurry, has, bare s here] at run
    split at run <;> try cases same run
    simp [scalar.selective.find_sender_mut] at run
  · cases same run

/-- A host without selective repeat has no rule for the NACK of a cut packet. -/
theorem bare_blame {flow header b} (whole : z.local_node = none) (bare : Bare n z) : scalar.host.TransitionState.trim_blame z n flow header ≠ ok (.Ok b, y) := by
  intro run
  unfold scalar.host.TransitionState.trim_blame at run
  obtain ⟨⟨r, back⟩, lent, run⟩ := bound run
  rcases r with (_ | ⟨at', v⟩) | e
  · cases same run
  · obtain ⟨-, s, here, has⟩ := sender_same whole lent
    simp only [uncurry, has, bare s here] at run
    split at run <;> try cases same run
    simp [scalar.selective.find_sender, core.option.Option.ok_or] at run
  · cases same run

/-- A host without selective repeat has no answer to a cut packet. -/
theorem bare_trimmed {SPRAY : Bool} {header} (whole : z.local_node = none) (bare : Bare n z) :
    scalar.host.TransitionState.host_trimmed SPRAY z n parent p header children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold scalar.host.TransitionState.host_trimmed at run
  obtain ⟨_ | _, _, run⟩ := bound run
  swap
  · simp at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_ | _, _, run⟩ := bound run
  swap
  · simp at run
  simp only [bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_ | _, back⟩, lent, run⟩ := bound run
  swap
  · cases same run
  obtain ⟨here, -⟩ := HostArm.state_lent whole lent
  simp [scalar.selective.trimmed_reply, bare _ here] at run

/-- A host without selective repeat gives each packet to its usual handler. -/
theorem bare_arrival {SPRAY : Bool} {b} (inv : StoreInv payloadOf g.packets) (whole : g.local_node = none) (bare : Bare n g)
    (run : scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY g n parent p children = ok (.Ok b, y, c)) : b = false ∧ y = g ∧ c = children := by
  have none' : ∀ {echo y c}, scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY g n parent p echo children ≠ ok (.Ok (), y, c) := by
    intro echo y c run
    unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
    cases echo
    all_goals
      simp only [Bool.false_eq_true, ite_false, ite_true, uncurry, core.result.Result.Insts.CoreOpsTry.branch] at run
    · obtain ⟨⟨_ | _, z⟩, ends, run⟩ := bound run
      swap
      · simp at run
      obtain ⟨⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, -⟩ := HostReply.delivered (.inr rfl) inv ends
      simp only [uncurry, bind_ok] at run
      obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
      · refine bare_feedback ?_ ?_ dead; exact whole; exact bare
      · simp at run
    · obtain ⟨⟨_ | _, z⟩, note, run⟩ := bound run
      swap
      · simp at run
      obtain ⟨⟨_, rfl⟩, -⟩ := HostArm.path_noted note
      simp only [uncurry, bind_ok] at run
      obtain ⟨⟨_ | _, z⟩, ends, run⟩ := bound run
      swap
      · simp at run
      obtain ⟨⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, -⟩ := HostReply.delivered (.inr rfl) (by exact inv) ends
      simp only [uncurry, bind_ok] at run
      obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
      · refine bare_feedback ?_ ?_ dead; exact whole; exact bare
      · simp at run
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at run
  cases kind
  case RoceData =>
    obtain ⟨_ | _, _, run⟩ := bound run
    swap
    · simp at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := bound run
    split at run
    · cases same run
    obtain ⟨_ | _, look, run⟩ := bound run
    swap
    · simp at run
    unfold scalar.host.TransitionState.has_selective_receiver at look
    obtain ⟨_ | s, read, look⟩ := bound look
    swap
    · simp at look
    simp [bare _ (HostArm.state_read whole read)] at look
    subst look
    simp at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨rfl, rfl, rfl⟩
  case RoceNsccAck =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
    · exact absurd dead none'
    · simp at run
  case RoceSelectiveAck =>
    obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
    · exact absurd dead none'
    · simp at run
  case RoceSelectiveNack =>
    replace run := show (if SPRAY = true then _ else _) = _ from run
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      dsimp only at run
      split at run
      · obtain ⟨⟨_ | _, _⟩, dead, run⟩ := bound run
        · exact absurd dead (bare_blame whole bare)
        · simp at run
      · obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
        · exact absurd dead none'
        · simp at run
    · obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
      · exact absurd dead none'
      · simp at run
  case RoceTrimmed =>
    obtain ⟨⟨_ | _, _, _⟩, dead, run⟩ := bound run
    · exact absurd dead (bare_trimmed whole bare)
    · simp at run
  all_goals cases same run; exact ⟨rfl, rfl, rfl⟩

end LocalProof
