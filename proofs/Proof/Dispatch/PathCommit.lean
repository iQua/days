import Proof.Dispatch.RouteChoice
import Proof.Dispatch.CutHistory
import Proof.Dispatch.CutSource

/-! # The links a run has committed to

A queue commits the path through the outgoing hop of its LP. An event
in flight commits the path only up to its destination. This distinction
also applies to the first state, including previously saved copies.

The order lemmas about the completed part of a run suffice to prove
that an arrival can still change its outgoing link. A retained choice
must continue to satisfy every preceding commitment. -/

namespace DispatchProof.Trip

open DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {S : StateFamily} {H M X W : Type}

/-- A host uses the first hop. A switch may choose its own outgoing
    hop when the packet arrives, before admitting the packet. -/
inductive Scope
  | origin
  | incoming (target : Nat)
  | outgoing (source : Nat)

def waiting (n : NodeDescriptor) : Scope :=
  if n.kind = .host then .origin else .outgoing n.id

def Earlier (route : List Nat) (target : Nat) : Scope → Prop
  | .origin => True
  | .incoming j => route.idxOf j ≤ route.idxOf target
  | .outgoing j => route.idxOf j < route.idxOf target

abbrev Agreement (W : Type) := Scope → W → W → Prop

def Matches (agrees : Agreement W) (k : Scope) (x y : W) : Prop :=
  x = y ∨ agrees k x y

/-- An observation from the raw run. Its scope does not depend on
    future calls or even on the full path selected for the run. -/
structure Checkpoint (X : Type) where
  state : X
  asks : Nat → Scope → Prop

def sent (events : List Raw) (p : Nat) (k : Scope) : Prop :=
  ∃ b ∈ events, b.kind = .RemoteArrival ∧ b.payload.val = p ∧ k = .incoming b.target.val

def initial (image : SimulationImage S) (x : X) (events : List Raw) : Checkpoint X where
  state := x
  asks p k := k = .origin ∨ sent events p k ∨ ∃ m ∈ image.nodes, ∃ st, stateAt? image m = some st ∧
    p ∈ st.wireCopies ∧ k = .outgoing m.id

def visit (v : Visit H M X) : Checkpoint X where
  state := v.shown
  asks p k := k = .origin ∨ sent v.children.val p k ∨
    v.parent.kind = .RemoteArrival ∧ v.parent.payload.val = p ∧ k = .outgoing v.parent.target.val

def trace (image : SimulationImage S) (x : X) (events : List Raw) (log : List (Visit H M X)) :=
  initial image x events :: log.map visit

variable {image : SimulationImage S} {x : X} {events : List Raw} {done rest : List (Visit H M X)}
  {c : Checkpoint X} {p : Nat} {k : Scope}

theorem recorded (mem : c ∈ trace image x events done) :
    c.state ∈ x :: done.map Visit.shown := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact List.mem_cons_self
  obtain ⟨v, own, rfl⟩ := List.mem_map.mp mem
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem own)

theorem earlier {counter : Counter S} {course : Course} {s : MachineState S} {marks : Mark}
    (history : CutHistory image counter course s (parentsOf marks done) (emittedBy marks done))
    (gone : ∀ e, (e ∈ events ∨ ∃ v ∈ done, e ∈ v.children.val) →
      Gone image counter course s (wire e false))
    {e : Event} (live : e ∈ s.pending) (arrival : e.kind = .remoteArrival)
    (mem : c ∈ trace image x events done) (asks : c.asks e.payload k) :
    Earlier (course e.payload) e.target k := by
  have incoming {l : List Raw} (from' : ∀ b ∈ l, b ∈ events ∨ ∃ v ∈ done, b ∈ v.children.val)
      (h : sent l e.payload k) : Earlier (course e.payload) e.target k := by
    obtain ⟨b, inside, kind, same, rfl⟩ := h
    have arrived : Arrives (wire b false) := .inl (congrArg EventProof.kind kind)
    have ahead := (gone b (from' b inside)).came arrived
    have eq : (wire b false).payload = e.payload := same
    rw [eq] at ahead
    exact ahead.comes e live (.inl arrival) rfl
  rcases List.mem_cons.mp mem with rfl | member
  · rcases asks with rfl | ship | ⟨m, own, st, slot, copy, rfl⟩
    · trivial
    · exact incoming (fun b h => .inl h) ship
    · exact (history.held m own st slot _ copy).later e live (.inl arrival) rfl
  obtain ⟨v, here, rfl⟩ := List.mem_map.mp member
  rcases asks with rfl | ship | ⟨kind, same, rfl⟩
  · trivial
  · exact incoming (fun b h => .inr ⟨v, here, h⟩) ship
  · have was : project marks v.parent ∈ parentsOf marks done := List.mem_map_of_mem here
    have past := (history.called _ was).2 (congrArg EventProof.kind kind)
    have eq : (project marks v.parent).payload = e.payload := same
    rw [eq] at past
    exact past.later e live (.inl arrival) rfl

/-- All calls either leave the choice alone or refine it at arrival.
    A refinement preserves commitments up to the incoming edge. -/
def Update (agrees : Agreement W) (course : Course) (e : Event) (p : Nat) (old : W)
    (next : Option W) : Prop :=
  next = some old ∨ e.kind = .remoteArrival ∧ e.payload = p ∧
    ∃ now, next = some now ∧ ∀ k, Earlier (course p) e.target k →
      ∀ z, Matches agrees k z old → Matches agrees k z now

theorem Update.present {agrees : Agreement W} {course : Course} {e : Event} {old : W}
    {next : Option W} (step : Update agrees course e p old next) : next ≠ none := by
  rcases step with h | ⟨_, _, now, h, _⟩ <;> simp [h]

theorem Update.other {agrees : Agreement W} {course : Course} {e : Event} {old : W}
    {next : Option W} (step : Update agrees course e p old next)
    (other : e.kind = .remoteArrival → e.payload ≠ p) : next = some old :=
  step.resolve_right fun h => other h.1 h.2.1

variable {chosen valid : X → Nat → Option W} {agrees : Agreement W}

def honors (chosen : X → Nat → Option W) (agrees : Agreement W) (p : Nat)
    (c : Checkpoint X) (value : W) : Prop :=
  ∀ w, chosen c.state p = some w → ∀ k, c.asks p k → Matches agrees k w value

/-- The selected route always comes from a stored copy with the
    packet's identity, even for a partial run. -/
noncomputable def resolve (image : SimulationImage S) (chosen valid : X → Nat → Option W)
    (agrees : Agreement W) (x : X) (events : List Raw) (log : List (Visit H M X)) (p : Nat) : Option W :=
  settle ((trace image x events log).map (honors chosen agrees p))
    ((x :: log.map Visit.shown).filterMap (valid · p))

theorem source {value : W}
    (is : resolve image chosen valid agrees x events done p = some value) :
    ∃ z ∈ x :: done.map Visit.shown, valid z p = some value :=
  List.mem_filterMap.mp (settle_seen is)

/-- The last observation is itself a candidate, and it agrees with
    the earlier ones. Therefore its own commitments bind the route. -/
theorem resolve_now {w : W}
    (mem : c ∈ trace image x events done) (ok : valid c.state p = some w)
    (actual : chosen c.state p = some w)
    (prior : ∀ z ∈ trace image x events done, honors chosen agrees p z w) :
    ∃ u, resolve image chosen valid agrees x events (done ++ rest) p = some u ∧
      ∀ k, c.asks p k → Matches agrees k w u := by
  let l := x :: (done ++ rest).map Visit.shown
  have seen : w ∈ l.filterMap (valid · p) := by
    apply List.mem_filterMap.mpr
    refine ⟨c.state, ?_, ok⟩
    simpa [l] using List.mem_append_left (rest.map Visit.shown) (recorded mem)
  have fits : ∀ f ∈ (trace image x events done).map (honors chosen agrees p), f w := by
    intro f inside
    obtain ⟨z, own, rfl⟩ := List.mem_map.mp inside
    exact prior z own
  obtain ⟨u, eq, all⟩ := settle_agrees (rest := (rest.map visit).map (honors chosen agrees p)) seen fits
  refine ⟨u, ?_, all _ (List.mem_map_of_mem mem) w actual⟩
  simpa only [l, resolve, trace, List.map_append, List.map_cons, List.cons_append] using eq


/-- The link already observed at a queue or in flight still occurs on
    the current path, provided the packet itself is still stored. -/
def Prior {T : Type} (chosen : X → Nat → Option W) (agrees : Agreement W)
    (log : List (Checkpoint X)) (ids : Nat → Option T) (now : Nat → Option W) : Prop :=
  ∀ z ∈ log, ∀ p w, chosen z.state p = some w → ids p ≠ none →
    ∃ u, now p = some u ∧ ∀ k, z.asks p k → Matches agrees k w u

variable {T : Type} {ids ids' : Nat → Option T} {now : Nat → Option W}

theorem Prior.start : Prior chosen agrees [initial image x events] ids (chosen x) := by
  intro z inside p w was _
  obtain rfl := List.mem_singleton.mp inside
  exact ⟨w, was, fun _ _ => .inl rfl⟩

theorem Prior.step {counter : Counter S} {course : Course} {s : MachineState S}
    {marks : Mark} {v : Visit H M X}
    (prior : Prior chosen agrees (trace image x events done) ids now)
    (history : CutHistory image counter course s (parentsOf marks done) (emittedBy marks done))
    (gone : ∀ e, (e ∈ events ∨ ∃ v ∈ done, e ∈ v.children.val) →
      Gone image counter course s (wire e false))
    (live : project marks v.parent ∈ s.pending)
    (old : ∀ z ∈ x :: done.map Visit.shown, ∀ p w, chosen z p = some w → ids' p ≠ none → ids p ≠ none)
    (update : ∀ p w, now p = some w → ids' p ≠ none →
      Update agrees course (project marks v.parent) p w (chosen v.shown p)) :
    Prior chosen agrees (trace image x events (done ++ [v])) ids' (chosen v.shown) := by
  intro z inside p w was held
  have split : trace image x events (done ++ [v]) = trace image x events done ++ [visit v] := by
    simp [trace]
  rw [split] at inside
  rcases List.mem_append.mp inside with earlier' | last
  · obtain ⟨u, eq, matches'⟩ := prior _ earlier' p w was (old _ (recorded earlier') p w was held)
    rcases update p u eq held with same | ⟨arrives, rfl, u', next, keep⟩
    · exact ⟨u, same, matches'⟩
    · exact ⟨u', next, fun k ask => keep k (earlier history gone live arrives earlier' ask) w (matches' k ask)⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨w, was, fun _ _ => .inl rfl⟩

theorem Prior.resolve {v : Visit H M X} {w : W}
    (prior : Prior chosen agrees (trace image x events (done ++ [v])) ids (chosen v.shown))
    (ok : valid v.shown p = some w) (actual : chosen v.shown p = some w) (held : ids p ≠ none) :
    ∃ u, resolve image chosen valid agrees x events (done ++ v :: rest) p = some u ∧
      ∀ k, (visit v).asks p k → Matches agrees k w u := by
  rw [show done ++ v :: rest = (done ++ [v]) ++ rest by simp]
  refine resolve_now (c := visit v) (by simp [trace]) ok actual ?_
  intro z inside a was
  obtain ⟨u, now, keep⟩ := prior z inside p a was held
  cases Option.some.inj (now.symm.trans actual)
  exact keep

theorem resolve_new {v : Visit H M X} {w : W}
    (fresh : ∀ z ∈ x :: done.map Visit.shown, ∀ u, chosen z p ≠ some u)
    (ok : valid v.shown p = some w) (actual : chosen v.shown p = some w) :
    ∃ u, resolve image chosen valid agrees x events (done ++ v :: rest) p = some u ∧
      Matches agrees .origin w u := by
  have mem : visit v ∈ trace image x events (done ++ [v]) := by simp [trace]
  have holds : ∀ z ∈ trace image x events (done ++ [v]), honors chosen agrees p z w := by
    intro z inside a was
    rw [show trace image x events (done ++ [v]) = trace image x events done ++ [visit v] by simp [trace]] at inside
    rcases List.mem_append.mp inside with earlier' | last
    · exact absurd was (fresh _ (recorded earlier') a)
    obtain rfl := List.mem_singleton.mp last
    cases Option.some.inj (was.symm.trans actual)
    exact fun _ _ => .inl rfl
  obtain ⟨u, eq, agreement⟩ := resolve_now (rest := rest) mem ok actual holds
  exact ⟨u, by simpa using eq, agreement _ (.inl rfl)⟩

theorem resolve_initial {w : W} (ok : valid x p = some w) (actual : chosen x p = some w) :
    ∃ u, resolve image chosen valid agrees x events rest p = some u ∧
      ∀ k, (initial image x events).asks p k → Matches agrees k w u := by
  refine resolve_now (done := []) (rest := rest) (c := initial image x events) List.mem_cons_self ok actual ?_
  intro z inside a was
  obtain rfl := List.mem_singleton.mp inside
  cases Option.some.inj (was.symm.trans actual)
  exact fun _ _ => .inl rfl

def Follows (agrees : Agreement W) (k : Scope) (now selected : Option W) : Prop :=
  ∃ w u, now = some w ∧ selected = some u ∧ Matches agrees k w u

theorem Follows.present {old final : Option W} (h : Follows agrees k old final) : old ≠ none := by
  obtain ⟨_, _, eq, _⟩ := h
  simp [eq]

end DispatchProof.Trip
