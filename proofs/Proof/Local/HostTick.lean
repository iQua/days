import Proof.Local.HostSource
import Proof.Dispatch.PairMade

/-! # A host sends a packet when a pacing timer expires

Two steps of a tick are in an order that needs a relation of its own. The host first puts the packet into its queue.
Only then does the packet get its source time, or enter the packet table. Between the two steps the packet waits, but
the two engines do not have the same entry for it. `Due` describes this moment. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l g' x y : State} {S : Bool} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

/-- Both engines stored the host with packet `id` in its queue. The packet gets its source time after that, or
    enters the packet table. -/
def Due (n : Node) (A : Owned) (o : State × State) (id : event.PayloadId) (x y : State) : Prop :=
  ∃ (g l : State) (R : Type) (q : Library.Ids) (like : R → R → Prop) (queue : R → Library.Ids) (h h' : R → scalar.HostStore) (r r' : R) (t t' : _),
    Twin n A o g l ∧ Borrow n g.hosts l.hosts q like queue h h' ∧ like r r' ∧ Joined q id (queue r) ∧
      x = { g with hosts := h r, mechanism_transitions := t } ∧ y = { l with hosts := h' r', mechanism_transitions := t' }

theorem Due.of {R : Type} {q : Library.Ids} {like : R → R → Prop} {queue : R → Library.Ids} {h h' : R → scalar.HostStore} {r r' : R} {id t t'}
    (T : Twin n A o g l) (B : Borrow n g.hosts l.hosts q like queue h h') (alike : like r r') (join : Joined q id (queue r)) :
    Due n A o id { g with hosts := h r, mechanism_transitions := t } { l with hosts := h' r', mechanism_transitions := t' } :=
  ⟨g, l, R, q, like, queue, h, h', r, r', t, t', T, B, alike, join, rfl, rfl⟩

@[write] theorem Due.rows {id v w} (D : Due n A o id x y) : Due n A o id { x with mechanism_transitions := v } { y with mechanism_transitions := w } := by
  obtain ⟨g, l, R, q, like, queue, h, h', r, r', t, t', T, B, alike, join, rfl, rfl⟩ := D
  exact ⟨g, l, R, q, like, queue, h, h', r, r', v, w, T, B, alike, join, rfl, rfl⟩

/-- What two such states share, as definitional equations. -/
@[shape] theorem Due.shape {id} (D : Due n A o id x y) :
    ∃ x' y' : State, x = { x' with local_node := none } ∧ y = { y' with local_node := some n, image := x'.image, observation_mode := x'.observation_mode } := by
  obtain ⟨g, l, R, q, like, queue, h, h', r, r', t, t', T, B, alike, join, rfl, rfl⟩ := D
  obtain ⟨g', l', rfl, rfl⟩ := T.shape
  exact ⟨{ g' with hosts := h r, mechanism_transitions := t }, { l' with hosts := h' r', mechanism_transitions := t' }, rfl, rfl⟩

/-- The packet that waits enters both packet tables. -/
theorem insert_due {packet : Packet} {time} (D : Due n A o packet.id x y) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ New x.packets y.packets packet.id ∧ Fresh A o packet.id.val) (scalar.TransitionState.insert_packet x packet time) (scalar.TransitionState.insert_packet y packet time) := by
  obtain ⟨g, l, R, q, like, queue, h, h', r, r', t, t', T, B, alike, join, rfl, rfl⟩ := D
  unfold scalar.TransitionState.insert_packet
  refine Agree.call (enter_agree T rfl rfl (.inl host)) ?_
  rintro ⟨_, ps⟩ ⟨_, ps'⟩ both
  refine .ret ?_
  rintro _ _ rfl rfl
  have ⟨T, new, fresh⟩ := both _ _ rfl rfl
  exact ⟨Twin.join (g := { g with packets := ps }) (l := { l with packets := ps' }) (h := h) (h' := h') T B alike join new, new, fresh⟩

/-- The packet that waits gets the same source time in both engines. -/
theorem date_due {id : event.PayloadId} {time} (D : Due n A o id x y) (mine : A id.val) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ New x.packets y.packets id) (scalar.TransitionState.set_source_time x id time) (scalar.TransitionState.set_source_time y id time) := by
  obtain ⟨g, l, R, q, like, queue, h, h', r, r', t, t', T, B, alike, join, rfl, rfl⟩ := D
  rintro ⟨_, x⟩ ⟨_, y⟩ one two _ _ rfl rfl
  obtain ⟨e, hereG, ⟨ps, rfl⟩, inv, x'⟩ := SourceTick.dated (x := { g with hosts := h r, mechanism_transitions := t }) T.store one
  obtain ⟨f, hereL, ⟨ps', rfl⟩, inv', y'⟩ := SourceTick.dated (x := { l with hosts := h' r', mechanism_transitions := t' }) T.lstore two
  have ⟨T, new⟩ := dated_twin T mine hereG hereL inv inv' x' y'
  exact ⟨Twin.join (g := { g with packets := ps }) (l := { l with packets := ps' }) (h := h) (h' := h') T B alike join new, new⟩

/-- What a tick leaves behind: a packet that waits for its source time or its entry, or none. -/
def After (n : Node) (A : Owned) (o : State × State) (l : State) (id : event.PayloadId) (sent : Bool) (x y : State) : Prop :=
  if sent = true then Due n A o id x y else Twin n A o x y ∧ (id.val ∉ waiting l → id.val ∉ waiting y)

theorem store_tick_agree {node} {packet : Packet} {emitted terminal : Bool} {fresh} (H : After n A o l packet.id emitted x y) (mine : A packet.id.val) (out : packet.id.val ∉ waiting l)
    (host : n.kind = .Host) (first : A.first packet.id.val) (own : owns o.1.image n packet.flow = true) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x y)
      (scalar.host.TransitionState.store_tick S x node parent packet emitted terminal fresh) (scalar.host.TransitionState.store_tick S y node parent packet emitted terminal fresh) := by
  unfold scalar.host.TransitionState.store_tick
  have fresh : Fresh A o packet.id.val := .inl first
  cases emitted
  · obtain ⟨T, stay⟩ := H
    have out := stay out
    have := fun (g l : State) S p (T : Twin n A o g l) mine out => host_terminal_agree (S := S) (p := p) T mine out host
    walk
  · refine Agree.call (date_due H mine) ?_
    rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ both
    · obtain ⟨T, new⟩ := both _ _ rfl rfl
      walk
    all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]; walk

/-- `depart` with or without a packet that leaves now. -/
theorem pass_agree {q ps ps' serv pend seq next node packet} {sent : Bool} {R : Type} {like queue} {h h' : R → scalar.HostStore} (T : Twin n A o g l)
    (e : g.packets = ps) (e' : l.packets = ps') (B : Borrow n g.hosts l.hosts q like queue h h') :
    Agree (Step fun _ _ x y => y.1 = { x.1 with packets := ps' } ∧ (if sent = true then Joined q packet.id x.1.queue else x.1.queue = q) ∧ x.2 = y.2)
      (scalar.host.depart ⟨q, ps, serv, pend, seq⟩ node parent packet sent next children)
      (scalar.host.depart ⟨q, ps', serv, pend, seq⟩ node parent packet sent next children) := by
  cases sent
  · unfold scalar.host.depart
    walk <;> simp
  · exact depart_agree T e e' B

theorem Borrow.gone {R : Type} {q : Library.Ids} {like : R → R → Prop} {queue : R → Library.Ids} {h h' : R → scalar.HostStore} {r r' : R} {p : Nat} {l' : State} {gh}
    (B : Borrow n gh l.hosts q like queue h h') (out : p ∉ waiting l) (put : l'.hosts = h' r') (alike : like r r') (kept : queue r = q) : p ∉ waiting l' := by
  obtain ⟨s, i, b, b', E, F, rfl, back⟩ := B
  obtain ⟨v, j, e, e', keep, now⟩ := back r r' alike
  rw [waiting_entered F] at out
  unfold waiting
  rw [put, e', (seat_stored F v j 0).trans (ite_eq_left rfl)]
  show p ∉ v.queue.contents.map (·.val)
  rw [now, kept]; exact out

theorem After.of {R : Type} {q : Library.Ids} {like : R → R → Prop} {queue : R → Library.Ids} {h h' : R → scalar.HostStore} {r r' : R} {id t t'} {sent : Bool}
    (T : Twin n A o g l) (B : Borrow n g.hosts l.hosts q like queue h h') (alike : like r r') (join : if sent = true then Joined q id (queue r) else queue r = q) :
    After n A o l id sent { g with hosts := h r, mechanism_transitions := t } { l with hosts := h' r', mechanism_transitions := t' } := by
  unfold After
  cases sent
  · exact ⟨T.give B alike (by simpa using join), fun out => B.gone out rfl alike (by simpa using join)⟩
  · exact Due.of T B alike (by simpa using join)

theorem dcqcn_tick_agree {packet : Packet} {position record} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ After n A o l packet.id a.emitted x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.dcqcn_tick g n parent packet position record children) (scalar.host.TransitionState.dcqcn_tick l n parent packet position record children) := by
  unfold scalar.host.TransitionState.dcqcn_tick
  have := @pass_agree n A o
  walk
  refine After.of T ‹_› ?_ ‹_›; exact ⟨_, rfl⟩

theorem rate_tick_agree {packet : Packet} {position} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ After n A o l packet.id a.emitted x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.rate_tick g n parent packet position children) (scalar.host.TransitionState.rate_tick l n parent packet position children) := by
  unfold scalar.host.TransitionState.rate_tick
  have := @pass_agree n A o
  walk
  refine After.of T ‹_› ?_ ‹_›; exact ⟨_, rfl⟩

/-- What a tick of a queue pair leaves behind: its new packet waits for its entry, or there is none. -/
def Made (n : Node) (A : Owned) (o : State × State) (data : Option Packet) (x y : State) : Prop := match data with
  | none => Twin n A o x y
  | some p => Due n A o p.id x y

/-- A tick of a queue pair makes a packet of its own flow. -/
theorem pair_flow {K : U8} {H : Bool} {packet p : Packet} {rows r} (run : scalar.host.pair.TransitionState.pair_tick K H g n parent packet rows children = ok (.Ok (some p), g', r, c)) :
    p.flow = packet.flow := by
  unfold scalar.host.pair.TransitionState.pair_tick at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨(_ | ⟨_, _⟩) | _, _⟩, _, run⟩ := bound run
  · cases same run
  swap
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨⟨_, _, data⟩ | _, _⟩, ticked, run⟩ := bound run <;> simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  swap
  · simp at run
  obtain ⟨⟨_ | _, _⟩, _, run⟩ := bound run <;> simp only [uncurry, bind_ok] at run
  swap
  · simp at run
  cases data with
  | none => cases same run
  | some d =>
    obtain ⟨⟨_ | _, _⟩, _, run⟩ := bound run <;> simp only [uncurry, bind_ok] at run
    · cases same run; exact ((PairTick.ticked ticked).packet _ rfl).1
    · simp at run

theorem pair_tick_agree {K : U8} {H : Bool} {packet : Packet} {rows} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ owns o.1.image n packet.flow = true ∧ Made n A o a x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.pair.TransitionState.pair_tick K H g n parent packet rows children) (scalar.host.pair.TransitionState.pair_tick K H l n parent packet rows children) := by
  unfold scalar.host.pair.TransitionState.pair_tick
  walk
  · refine Twin.give T ‹_› ?_ ?_; exact ⟨_, rfl⟩; rfl
  · refine Due.of T ‹_› ?_ ‹_›; exact ⟨_, rfl⟩

/-- The pacing timer of a queue pair. -/
@[agree] theorem pair_timer_agree {K : U8} {H : Bool} {packet : Packet} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.pair.TransitionState.host_pair_timer K H S g n parent packet children) (scalar.host.pair.TransitionState.host_pair_timer K H S l n parent packet children) := by
  unfold scalar.host.pair.TransitionState.host_pair_timer
  have made : Agree (Step fun a b x y => a = b ∧ (∀ p, a = some p → owns o.1.image n p.flow = true) ∧ Made n A o a x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.pair.TransitionState.pair_tick K H g n parent packet { controller := none, sender := none } children)
      (scalar.host.pair.TransitionState.pair_tick K H l n parent packet { controller := none, sender := none } children) := by
    rintro ⟨_, _, _, _⟩ _ one two _ _ e f
    obtain ⟨rfl, own, rest⟩ := pair_tick_agree T _ _ one two _ _ e f
    cases e
    exact ⟨rfl, fun p h => by subst h; exact pair_flow one ▸ own, rest⟩
  refine Agree.call made ?_
  rintro ⟨data | _, x, _⟩ ⟨_ | _, y, _⟩ both
  · obtain ⟨rfl, own, made, alike⟩ := both _ _ rfl rfl
    cases alike
    clear both
    cases data with
    | none => have T : Twin n A o x y := made; walk
    | some p =>
      have D : Due n A o p.id x y := made
      have own := own p rfl
      have := @insert_due n A o
      walk
  all_goals walk

@[write] theorem After.rows {id v w} {sent : Bool} (H : After n A o l id sent x y) : After n A o l id sent { x with mechanism_transitions := v } { y with mechanism_transitions := w } := by
  unfold After at *
  cases sent
  · exact ⟨H.1.mechanism v w, H.2⟩
  · exact Due.rows H

@[shape] theorem After.shape {id} {sent : Bool} (H : After n A o l id sent x y) :
    ∃ x' y' : State, x = { x' with local_node := none } ∧ y = { y' with local_node := some n, image := x'.image, observation_mode := x'.observation_mode } := by
  unfold After at H
  cases sent
  · exact H.1.shape
  · exact Due.shape H

@[agree] theorem dcqcn_timer_agree {packet : Packet} {position} (T : Twin n A o g l) (mine : A packet.id.val) (out : packet.id.val ∉ waiting l)
    (host : n.kind = .Host) (first : A.first packet.id.val) (own : owns o.1.image n packet.flow = true) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_dcqcn_pacing_timer S g n parent packet position children) (scalar.host.TransitionState.host_dcqcn_pacing_timer S l n parent packet position children) := by
  unfold scalar.host.TransitionState.host_dcqcn_pacing_timer
  have := @dcqcn_tick_agree n A o
  have := @store_tick_agree n A o
  walk

@[agree] theorem rate_timer_agree {packet : Packet} {position} (T : Twin n A o g l) (mine : A packet.id.val) (out : packet.id.val ∉ waiting l)
    (host : n.kind = .Host) (first : A.first packet.id.val) (own : owns o.1.image n packet.flow = true) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_rate_pacing_timer S g n parent packet position children) (scalar.host.TransitionState.host_rate_pacing_timer S l n parent packet position children) := by
  unfold scalar.host.TransitionState.host_rate_pacing_timer
  have := @rate_tick_agree n A o
  have := @store_tick_agree n A o
  walk

end LocalProof
