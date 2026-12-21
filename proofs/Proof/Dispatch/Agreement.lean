import Proof.Dispatch.Run

/-! # Uniqueness of a completed Scalar replay

The scheduler constructs some canonical replay. To identify it with the
observed hot-loop run we need uniqueness through the stopping guard.
Outside the image the role arena and packet store functions need not
agree. Inside it this argument retains even the exact owner tags.
-/

namespace DispatchProof

open DaysExecutor

variable {S : StateFamily} {image : SimulationImage S} {step : TransitionRelation S}

/-- Equality on the machine's declared domain, including proof ghosts. -/
structure Agree (image : SimulationImage S) (x y : MachineState S) : Prop where
  roles : ∀ n ∈ image.nodes, x.localState n = y.localState n
  stores : ∀ n ∈ image.nodes, x.packetStore n = y.packetStore n
  pending : x.pending = y.pending
  summary : x.summary = y.summary
  packets : x.observedPackets = y.observedPackets
  departures : x.departures = y.departures
  arrivals : x.arrivals = y.arrivals
  cursor : x.nextOriginSeq = y.nextOriginSeq
  allocated : x.allocatedKeys = y.allocatedKeys
  edges : x.emissions = y.emissions

variable {x y u v : MachineState S} {e : Event}

theorem Agree.result (h : Agree image x y) : SameMachineResult image x y := by
  apply strongMachineReplay_implies_result
  refine ⟨h.roles, ?_, h.summary, h.packets, h.departures, h.arrivals, h.pending,
    h.cursor, h.allocated ▸ List.Perm.refl _, h.edges ▸ List.Perm.refl _⟩
  intro n mem
  rw [h.stores n mem]
  exact ownedStoresEquivalent_refl _

theorem Agree.next (h : Agree image x y) (ids : UniqueNodeIds image)
    (det : TransitionDeterministic step)
    (left : AvailableEventStep image step e x u) (right : AvailableEventStep image step e y v) :
    Agree image u v := by
  obtain ⟨_, n, hn, r, tn, tr, _, ax, lx, _, _, px, ex⟩ := left
  obtain ⟨_, m, hm, s, tm, ts, _, ay, ly, _, _, py, ey⟩ := right
  have eq := node_eq_of_unique_ids ids hn hm (tn.symm.trans tm)
  subst m
  rw [← h.roles n hn] at ts
  have eq := det _ _ _ _ _ tr ts
  subst s
  obtain ⟨_, _, _, kx, cx, ox⟩ := ax
  obtain ⟨_, _, _, ky, cy, oy⟩ := ay
  obtain ⟨sx, ux, rx, ⟨sumx, packetsx, depx, arrx⟩, _⟩ := lx
  obtain ⟨sy, uy, ry, ⟨sumy, packetsy, depy, arry⟩, _⟩ := ly
  have pair (other : NodeDescriptor) (mem : other ∈ image.nodes) :
      u.localState other = v.localState other ∧ u.packetStore other = v.packetStore other := by
    by_cases id : other.id = n.id
    · have eq := node_eq_of_unique_ids ids mem hn id
      subst other
      rw [sx, sy, ux, uy, h.stores n hn]
      exact ⟨rfl, rfl⟩
    obtain ⟨a, b⟩ := rx other mem id
    obtain ⟨c, d⟩ := ry other mem id
    rw [a, b, c, d, h.roles other mem, h.stores other mem]
    exact ⟨rfl, rfl⟩
  exact ⟨fun n mem => (pair n mem).1, fun n mem => (pair n mem).2,
    by rw [px, py, h.pending], by rw [sumx, sumy, h.summary],
    by rw [packetsx, packetsy, h.packets], by rw [depx, depy, h.departures],
    by rw [arrx, arry, h.arrivals], by
      funext id
      by_cases same : id = n.id
      · rw [same, cx, cy, h.cursor]
      · rw [ox id same, oy id same, h.cursor],
    by rw [kx, ky, h.allocated], by rw [ex, ey, h.edges]⟩

theorem canonical_agree (safety : ReplayAssumptions image step) (eligible : Event → Prop)
    {xs ys : List Event} (wf : MachineWellFormed image x) (agree : Agree image x y)
    (left : CanonicalSerialRestricted image step eligible x xs u)
    (right : CanonicalSerialRestricted image step eligible y ys v) :
    xs = ys ∧ Agree image u v := by
  obtain ⟨ids, oracle, det, targets, _, descriptors, _⟩ := safety
  induction xs generalizing x y ys with
  | nil =>
    obtain ⟨steps, stop⟩ := left
    cases steps
    obtain ⟨steps, _⟩ := right
    cases steps with
    | refl => exact ⟨rfl, agree⟩
    | step first =>
      rw [agree.pending] at stop
      exact (stop _ first.1.1 first.1.2.1).elim
  | cons e es ih =>
    obtain ⟨steps, final⟩ := left
    cases steps with
    | step first rest =>
      obtain ⟨other, done⟩ := right
      cases other with
      | refl =>
        rw [← agree.pending] at done
        exact (done _ first.1.1 first.1.2.1).elim
      | step head tail =>
        have least := head.1
        rw [← agree.pending] at least
        have same := event_eq_of_canonical_key_eq _ wf.1 first.1.1 least.1
          (EventKey.le_antisymm (first.1.2.2 _ least.1 least.2.1)
            (least.2.2 _ first.1.1 first.1.2.1))
        cases same
        have next := availableEventStep_preserves_machineWellFormed image step ids oracle
          targets descriptors _ _ _ wf first.2
        obtain ⟨order, endState⟩ := ih next (agree.next ids det first.2 head.2)
          ⟨rest, final⟩ ⟨tail, done⟩
        exact ⟨congrArg (e :: ·) order, endState⟩

theorem canonical_result (safety : ReplayAssumptions image step) (eligible : Event → Prop)
    {xs ys : List Event} (wf : MachineWellFormed image x)
    (left : CanonicalSerialRestricted image step eligible x xs u)
    (right : CanonicalSerialRestricted image step eligible x ys v)
    (other : MachineState S) (same : SameMachineResult image v other) :
    xs = ys ∧ SameMachineResult image u other := by
  have self : Agree image x x := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨order, finish⟩ := canonical_agree safety eligible wf self left right
  have eq := finish.result
  exact ⟨order, fun n m => (eq.1 n m).trans (same.1 n m),
    fun n m => (eq.2.1 n m).trans (same.2.1 n m), eq.2.2.trans same.2.2⟩

end DispatchProof
