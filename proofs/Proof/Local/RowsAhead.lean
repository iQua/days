import Proof.Local.Rows

/-! # Rows of SACK blocks and records of telemetry on their way at the same time

A run may use HPCC for one flow and TCP with SACK for another. Then two things are on their way within a round, and they are in different fields of a host and of a
port. So the order in which one takes them out of the serial state does not matter. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (states layout indices tabled swiftTables)
open DispatchProof.SwitchArm (ReplyTable replyIn)

/-- A store with the hosts changed one by one. -/
theorem remap (f : Nat → image.HostState → image.HostState) (hs : scalar.HostStore) : ∃ hs', states hs' = (states hs).mapIdx f ∧ layout hs' = layout hs := by
  cases hs with
  | Empty => exact ⟨.Empty, rfl, rfl⟩
  | Local e => exact ⟨.Local { e with state := f 0 e.state }, rfl, rfl⟩
  | Table t => exact ⟨.Table { t with states := alloc.vec.Vec.from (t.states.val.mapIdx f) (by simp) }, from_val, rfl⟩
  | LocalSwift s => exact ⟨.LocalSwift { s with entry := { s.entry with state := f 0 s.entry.state } }, rfl, rfl⟩
  | TableSwift s => exact ⟨.TableSwift { s with tables := { s.tables with states := alloc.vec.Vec.from (s.tables.states.val.mapIdx f) (by simp) } }, from_val, rfl⟩

/-- A list with the rows changed one by one. -/
theorem revec {α : Type} (f : Nat → α → α) (v : alloc.vec.Vec α) : ∃ v' : alloc.vec.Vec α, v'.val = v.val.mapIdx f := ⟨alloc.vec.Vec.from (v.val.mapIdx f) (by simp), from_val⟩

/-- Both changes of a port are in different fields. -/
theorem less_thin (F : Rows) (V : Moving) (c : Option image.SwitchLinkControl) : lessControl F (thinControl V c) = thinControl V (lessControl F c) := by
  rcases c with _ | c
  · rfl
  · cases c <;> rfl

theorem less_records (F : Rows) (c : Option image.SwitchLinkControl) : portRecords (lessControl F c) = portRecords c := by
  rcases c with _ | c
  · rfl
  · cases c <;> rfl

theorem thin_rows (V : Moving) (c : Option image.SwitchLinkControl) : SwitchArm.optionsOf (thinControl V c) = SwitchArm.optionsOf c := by
  rcases c with _ | c
  · rfl
  · cases c <;> rfl

variable {R : Owed} {V : Way} {g k m : State}

/-- What stays of a queue when the rows of the first port leave. -/
abbrev lessQueue (F : Rows) (c : Nat) (q : image.SwitchQueueState) : image.SwitchQueueState := { q with pfc := if c = 0 then lessControl F q.pfc else q.pfc }

theorem less_queue_thin (F : Rows) (V : Nat → Moving) (c : Nat) (q : image.SwitchQueueState) :
    lessQueue F c { q with pfc := thinControl (V c) q.pfc } = { lessQueue F c q with pfc := thinControl (V c) (lessQueue F c q).pfc } := by
  unfold lessQueue
  dsimp only
  split
  · rw [less_thin]
  · rfl

/-- **First the records, then the rows: also first the rows, then the records.** -/
theorem Owing.first (A : Ahead V g m) (O : Owing R m k) : ∃ k₁, Owing R g k₁ ∧ Ahead V k₁ k := by
  obtain ⟨hs, states', laid⟩ := remap (fun i s => lessHost (R.host i) s) g.hosts
  obtain ⟨ss, rows⟩ := revec (fun i (s : image.SwitchState) => { s with queues := (revec (lessQueue (R.port i)) s.queues).choose }) g.switch_states
  have queues (i) (s : image.SwitchState) : (revec (lessQueue (R.port i)) s.queues).choose.val = s.queues.val.mapIdx (lessQueue (R.port i)) := (revec (lessQueue (R.port i)) s.queues).choose_spec
  have hostAt (i) : (states m.hosts)[i]? = ((states g.hosts)[i]?).map fun (s : image.HostState) => { s with pfc := thinLink (V.host i) s.pfc } := by rw [A.hosts.rows, List.getElem?_mapIdx]
  refine ⟨{ g with hosts := hs, switch_states := ss }, ⟨by have h := O.whole; rwa [A.rest] at h, rfl, states', laid, by simp [rows], fun i s s' here there => ?_, fun i s here => ?_, fun i s q here head => ?_⟩,
    ⟨⟨?_, fun i s here => ?_, ?_, ?_⟩, ⟨?_, fun i s s' here there => ?_⟩, ?_⟩⟩
  · dsimp only at there
    rw [rows, List.getElem?_mapIdx, here] at there
    cases Option.some.inj there
    exact ⟨_, rfl, queues i s⟩
  · exact O.hostHas i { s with pfc := thinLink (V.host i) s.pfc } (by rw [hostAt, here]; rfl)
  · obtain ⟨u, there, Q⟩ := A.switches.at' here
    have := O.portHas i _ _ there (by dsimp only; rw [Q.rows, List.getElem?_mapIdx, head]; rfl)
    unfold portRows at this ⊢
    rwa [thin_rows] at this
  · dsimp only
    rw [O.hosts, A.hosts.rows, states', List.mapIdx_mapIdx, List.mapIdx_mapIdx]; rfl
  · dsimp only at here
    rw [states', List.getElem?_mapIdx] at here
    obtain ⟨s₀, was, rfl⟩ := Option.map_eq_some_iff.mp here
    exact A.hosts.full i s₀ was
  · exact (HostArm.layout_indices O.laid).trans (A.hosts.indices.trans (HostArm.layout_indices laid).symm)
  · exact (congrArg Prod.snd O.laid).trans (A.hosts.tabled.trans (congrArg Prod.snd laid).symm)
  · rw [O.size, A.switches.size]; simp [rows]
  · dsimp only at here
    rw [rows, List.getElem?_mapIdx] at here
    obtain ⟨s₀, was, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨u, mid, Q⟩ := A.switches.at' was
    obtain ⟨v, rfl, eq⟩ := O.ports i _ _ mid there
    refine ⟨v, rfl, ⟨?_, ?_, fun c q at' => ?_⟩⟩
    · dsimp only at eq ⊢
      rw [eq, Q.rows, queues, List.mapIdx_mapIdx, List.mapIdx_mapIdx]
      exact congrArg (List.mapIdx · _) (funext fun c => funext fun q => less_queue_thin _ _ c q)
    · dsimp only
      rw [queues, List.mapIdx_eq_zipIdx_map, List.map_map, ← Q.links]
      conv_rhs => rw [← List.zipIdx_map_fst 0 s₀.queues.val, List.map_map]
      rfl
    · dsimp only at at'
      rw [queues, List.getElem?_mapIdx] at at'
      obtain ⟨q₀, was', rfl⟩ := Option.map_eq_some_iff.mp at'
      have := Q.full c q₀ was'
      unfold lessQueue
      dsimp only
      split
      · rwa [less_records]
      · exact this
  · rw [O.rest, A.rest]

/-- The other order. -/
theorem Owing.last (O : Owing R g m) (A : Ahead V m k) : ∃ k₁, Ahead V g k₁ ∧ Owing R k₁ k := by
  obtain ⟨hs, states', laid⟩ := remap (fun i s => { s with pfc := thinLink (V.host i) s.pfc }) g.hosts
  obtain ⟨ss, rows⟩ := revec (fun i (s : image.SwitchState) => { s with queues := (revec (fun c (q : image.SwitchQueueState) => { q with pfc := thinControl (V.port i c) q.pfc }) s.queues).choose }) g.switch_states
  have queues (i) (s : image.SwitchState) : (revec (fun c (q : image.SwitchQueueState) => { q with pfc := thinControl (V.port i c) q.pfc }) s.queues).choose.val = _ := (revec _ s.queues).choose_spec
  refine ⟨{ g with hosts := hs, switch_states := ss }, ⟨⟨states', fun i s here => ?_, HostArm.layout_indices laid, congrArg Prod.snd laid⟩, ⟨by simp [rows], fun i s s' here there => ?_⟩, rfl⟩,
    ⟨O.whole, ?_, ?_, ?_, ?_, fun i s s' here there => ?_, fun i s here => ?_, fun i s q here head => ?_⟩⟩
  · exact A.hosts.full i (lessHost (R.host i) s) (O.hostAt here)
  · dsimp only at there
    rw [rows, List.getElem?_mapIdx, here] at there
    cases Option.some.inj there
    obtain ⟨v, mid, eq⟩ := O.switchAt here
    obtain ⟨u, _, Q⟩ := A.switches.at' mid
    refine ⟨_, rfl, queues i s, ?_, fun c q at' => ?_⟩
    · rw [← Q.links, eq, List.mapIdx_eq_zipIdx_map, List.map_map]
      conv_lhs => rw [← List.zipIdx_map_fst 0 s.queues.val, List.map_map]
      rfl
    · have := Q.full c (lessQueue (R.port i) c q) (by dsimp only; rw [eq, List.getElem?_mapIdx, at']; rfl)
      unfold lessQueue at this
      dsimp only at this
      split at this
      · rwa [less_records] at this
      · exact this
  · rw [A.rest, O.rest]
  · dsimp only
    rw [A.hosts.rows, O.hosts, states', List.mapIdx_mapIdx, List.mapIdx_mapIdx]; rfl
  · exact Prod.ext (A.hosts.indices.trans ((HostArm.layout_indices O.laid).trans (HostArm.layout_indices laid).symm)) (A.hosts.tabled.trans ((congrArg Prod.snd O.laid).trans (congrArg Prod.snd laid).symm))
  · rw [A.switches.size, O.size]; simp [rows]
  · dsimp only at here
    rw [rows, List.getElem?_mapIdx] at here
    obtain ⟨s₀, was, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨v, mid, eq⟩ := O.switchAt was
    obtain ⟨u, last, Q⟩ := A.switches.at' mid
    cases there.symm.trans last
    refine ⟨u, rfl, ?_⟩
    dsimp only
    rw [Q.rows, eq, queues, List.mapIdx_mapIdx, List.mapIdx_mapIdx]
    exact congrArg (List.mapIdx · _) (funext fun c => funext fun q => (less_queue_thin _ _ c q).symm)
  · dsimp only at here
    rw [states', List.getElem?_mapIdx] at here
    obtain ⟨s₀, was, rfl⟩ := Option.map_eq_some_iff.mp here
    exact O.hostHas i s₀ was
  · dsimp only at here
    rw [rows, List.getElem?_mapIdx] at here
    obtain ⟨s₀, was, rfl⟩ := Option.map_eq_some_iff.mp here
    dsimp only at head
    rw [queues, List.getElem?_mapIdx] at head
    obtain ⟨q₀, was', rfl⟩ := Option.map_eq_some_iff.mp head
    have := O.portHas i s₀ q₀ was was'
    unfold portRows at this ⊢
    rwa [thin_rows]

end LocalProof
