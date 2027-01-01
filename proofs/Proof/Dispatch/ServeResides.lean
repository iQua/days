import Proof.Dispatch.Serve
import Proof.Dispatch.InRun

/-! # What a `tx_ready` arm leaves for a later run

The packet that a service takes from the queue goes over a link, and its completion is
not after its arrival. So `Serves` proves `Resides`, for a host and for a switch. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live ServiceProof

variable {R : NodeKind → Type} {image : SimulationImage (family R)} {port : Port R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {s : MachineState (family R)} {r : TransitionResult (family R) n.kind} {X T V W : Type}

/-- The children are the recorded events. -/
theorem Serves.wires (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    r.children = rows.map Recorded.wire := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := call
  split at call
  · obtain ⟨rfl, rfl⟩ := call; rfl
  · obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := call; rfl

/-- **The children of a service.** Each is a completion here or an arrival, and the packet of
    the completion arrives with a time that is not earlier. -/
theorem Serves.pairs (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    (∀ c ∈ r.children, c.kind = .remoteArrival ∨ c.kind = .txComplete) ∧
    (∀ p ∈ r.nextState.committedService, p ∈ (s.localState n).committedService ∨
      ∃ c ∈ r.children, c.kind = .txComplete ∧ c.target = n.id ∧ c.payload = p) ∧
    ∀ c ∈ r.children, c.kind = .txComplete →
      ∃ b ∈ r.children, b.kind = .remoteArrival ∧ b.payload = c.payload ∧ c.key.timeNs ≤ b.key.timeNs := by
  have owner : n.id = a.target.val := by obtain ⟨_, _, _, _, owner, _⟩ := call; exact owner
  obtain ⟨_, _, _, ⟨none, _, free⟩ |
    ⟨i, v, d, arr, next, f, rfl, _, _, held, children, _, control, _, last, out, _, sent⟩⟩ := call.shape
  · rw [none, free]; simp
  · obtain ⟨due, dest, _⟩ := sent_result sent
    have here : (v.arrival arr next).wire ∈ r.children := by rw [children]; simp [servicePair]
    have early : d.val ≤ arr.val := by omega
    refine ⟨fun c mem => ?_, fun p mem => ?_, fun c mem done => ?_⟩
    · rw [children] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        exact .inl (control x (Option.mem_toList.mp inside)).kind
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr rfl
        · obtain rfl := List.mem_singleton.mp mem; exact .inl rfl
    · rcases List.mem_cons.mp (held.mem_iff.mp mem) with rfl | old
      swap
      · exact .inl old
      exact .inr ⟨(({ v.done d with marked := v.marked } : Recorded)).wire, by rw [children]; simp [servicePair], rfl, owner.symm, rfl⟩
    · rw [children] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        rw [(control x (Option.mem_toList.mp inside)).kind] at done; cases done
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, here, rfl, rfl, early⟩
        · obtain rfl := List.mem_singleton.mp mem; cases done

/-- A service can introduce a control frame ahead of its data.
Only the selected queue entry can name a data event. -/
theorem Serves.portUse (call : Serves image port h n a mark (s.localState n) seq rows req r) :
    CutHistory.PortUse image n (wire a mark) (s.localState n) r := by
  intro _ b mem _ data
  obtain ⟨_, _, _, ⟨none, _⟩ |
    ⟨i, v, d, arr, next, f, _, at', _, _, children, _, control, _⟩⟩ := call.shape
  · rw [none] at mem; cases mem
  rw [children] at mem
  rcases List.mem_append.mp mem with ahead | pair
  · obtain ⟨x, here, rfl⟩ := List.mem_map.mp ahead
    exact absurd (by rw [data]; rfl) (control x (Option.mem_toList.mp here)).lane
  · simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at pair
    rcases pair with rfl | rfl <;> exact .inl (List.mem_of_getElem? at')

/-- **`Resides` for a `tx_ready` arm.** The call changes the content of no packet except those that
    it sends (`same`), and these have not ended (`alive`). -/
theorem Serves.resides {reads : Reads (family R) X T V W} {x y : X}
    (call : Serves image port h n a mark (s.localState n) seq rows req r)
    (same : ∀ p, (∀ c ∈ r.children, c.payload ≠ p) → reads.content y p = reads.content x p)
    (alive : ∀ c ∈ r.children, Arrives c → reads.content y c.payload ≠ none)
    (logs : reads.once x → (∀ p, reads.listed x p → Below image reads.counter s p) →
      reads.once y ∧ ∀ p, reads.listed y p → reads.listed x p ∨ p ∈ r.nextState.serviceQueue ∧ n.kind = .host) :
    Resides image reads x y s n (wire a mark) r := by
  obtain ⟨kinds, serves, pairs⟩ := call.pairs
  -- Each packet that the call sends arrives at the next LP.
  have goes : ∀ c ∈ r.children, ∃ b ∈ r.children, b.kind = .remoteArrival ∧ b.payload = c.payload := by
    intro c mem
    rcases kinds c mem with is | is
    · exact ⟨c, mem, is, rfl⟩
    · obtain ⟨b, inside, kind', eq, _⟩ := pairs c mem is
      exact ⟨b, inside, kind', eq⟩
  have split : ∀ p, (∃ c ∈ r.children, (Arrives c ∨ Books image c) ∧ c.payload = p) ∧ reads.content y p ≠ none ∨
      reads.content y p = reads.content x p := by
    intro p
    by_cases sent : ∃ c ∈ r.children, c.payload = p
    · obtain ⟨c, mem, rfl⟩ := sent
      obtain ⟨b, inside, is, eq⟩ := goes c mem
      exact .inl ⟨⟨b, inside, .inl (.inl is), eq⟩, eq ▸ alive b inside (.inl is)⟩
    · exact .inr (same p fun c mem eq => sent ⟨c, mem, eq⟩)
  have ready : (wire a mark).kind = .txReady := by
    obtain ⟨_, _, _, _, _, ready, _⟩ := call
    change kind a.kind = _; rw [ready]; rfl
  obtain ⟨_, _, _, queue⟩ := call.shape
  refine
    { waits := fun all p waits => ?_, ends := fun p came now => ?_, serves := fun p now => (serves p now).imp_left fun old => ⟨old, by simp [ready]⟩, pairs := pairs
      wakes := fun c mem is => ?_, logs := logs }
  · rcases split p with ⟨_, stored⟩ | eq
    · exact stored
    · rw [eq]
      refine all p ?_
      rcases queue with ⟨_, eq, _⟩ | ⟨_, _, _, _, _, _, _, _, eq, _⟩
      · exact eq ▸ waits
      · exact List.mem_of_mem_eraseIdx (eq ▸ waits)
  · rcases split p with ⟨sent, _⟩ | eq
    · exact .inr sent
    · rcases came with waits | ⟨(is | is) | books, _⟩ | gone
      · rcases queue with ⟨_, eq, _⟩ | ⟨i, v, d, arr, next, c, _, at', eq, _, children, _⟩
        · exact .inl (eq ▸ waits)
        · by_cases own : v.payload.val = p
          · exact .inr ⟨(v.arrival arr next).wire, by rw [children]; simp [servicePair], .inl (.inl rfl), own⟩
          · refine .inl ?_
            rw [eq]
            obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp waits
            refine List.mem_eraseIdx_iff_getElem?.mpr ⟨j, fun same => ?_, there⟩
            rw [same, at'] at there
            exact own (Option.some.inj there)
      · rw [ready] at is; cases is
      · rw [ready] at is; cases is
      · have := books.1; rw [ready] at this; cases this
      · exact absurd (eq.trans gone) now
  · rcases kinds c mem with k | k <;> rw [is] at k <;> cases k

end DispatchProof.Model
