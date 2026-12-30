import Proof.Dispatch.Build
import Proof.Dispatch.InRun

/-! # What a call that builds a packet leaves for a later run

The packet is stored, it goes over a link, and its completion is not after its arrival. The call changes no
other packet. So `Built` proves `Resides`, as `Serves` does for a packet that waited (`ServeResides.lean`). -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live ServiceProof

variable {R : NodeKind → Type} {image : SimulationImage (family R)} {drafts : Drafts R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {s : MachineState (family R)} {r : TransitionResult (family R) n.kind} {p : Private (R n.kind)} {q marks : List Nat}
  {from' to' : Nat} {d : Draft (R n.kind)} {timers : List Recorded} {mid due dest next : U64} {X T V W : Type}

/-- **`Resides` for a packet that is sent at once.** -/
theorem Built.resides {reads : Reads (family R) X T V W} {x y : X}
    (call : Built image drafts h n a mark (s.localState n) seq rows req r p q marks from' to' d timers mid due dest next)
    (same : ∀ u, u ≠ d.packet.id.val → reads.content y u = reads.content x u)
    (logs : reads.once x → (∀ u, reads.listed x u → Below image reads.counter s u) →
      reads.once y ∧ ∀ u, reads.listed y u → reads.listed x u ∨ u ∈ r.nextState.serviceQueue ∧ n.kind = .host) :
    Resides image reads x y s n (wire a mark) r := by
  obtain ⟨queue, idle, serves, arrival, done⟩ := call.goes
  obtain ⟨_, _, _, _, sent⟩ := call.sent
  obtain ⟨_, land, _⟩ := sent_result sent
  have early : due.val ≤ dest.val := by omega
  have ready : (wire a mark).kind = .txReady := by change kind a.kind = _; rw [call.ready]; rfl
  have waits : ∀ u ∈ (s.localState n).serviceQueue, u ≠ d.packet.id.val := by
    rintro u mem rfl
    exact call.new (by rw [call.read] at mem; exact mem)
  have kinds : ∀ c ∈ r.children, c.kind = .txComplete ∧ c = ((d.service a mid).done due).wire ∨
      c.kind ≠ .txComplete ∧ c.kind ≠ .txReady := by
    intro c mem
    rcases call.child mem with ⟨_, _, _, _, _, ⟨k, _⟩ | k⟩ | rfl | rfl
    · exact .inr (by simp [k])
    · exact .inr (by simp [k])
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨by simp [Recorded.wire, wire, kind, Service.arrival], by simp [Recorded.wire, wire, kind, Service.arrival]⟩
  refine
    { waits := fun all u held => ?_, ends := fun u came now => ?_, serves := fun u now => ?_
      pairs := fun c mem is => ?_, wakes := fun c mem is => ?_, logs := logs }
  · rw [queue] at held
    rw [same u (waits u held)]; exact all u held
  · by_cases own : u = d.packet.id.val
    · subst own; exact .inr ⟨_, arrival, .inl (.inl rfl), rfl⟩
    · rcases came with held | ⟨(is | is) | books, _⟩ | gone
      · exact .inl (queue ▸ held)
      · rw [ready] at is; cases is
      · rw [ready] at is; cases is
      · have := books.1; rw [ready] at this; cases this
      · exact absurd ((same u own).trans gone) now
  · rw [serves, List.mem_singleton] at now
    exact .inr ⟨_, done, rfl, call.owner.symm, now.symm⟩
  · obtain ⟨_, rfl⟩ := (kinds c mem).resolve_right fun other => other.1 is
    exact ⟨_, arrival, rfl, rfl, early⟩
  · rcases kinds c mem with ⟨k, _⟩ | ⟨_, other⟩
    · rw [is] at k; cases k
    · exact absurd is other

end DispatchProof.Model
