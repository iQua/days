import Proof.Local.HostLedger
import Proof.Local.Settled

/-! # The frame that a host builds when its card is free

If the card of a host chooses a sender, the host builds the next packet of this sender and sends it at once. It first puts the packet
at the front of its queue, and only then does the packet enter the packet table. Between the two steps the packet waits, but
no table has an entry for it. `Due` describes this moment. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (sprays)
open DispatchProof.Completion (bound same)
open StoreProof (specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State} {S : Bool} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

/-- Both engines stored the host with packet `id` in its queue. The packet enters the packet table afterwards. -/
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

theorem Due.entered {s v : image.HostState} {i j : stage_index.HostStageSlot} {b b' : Option Host → scalar.HostStore} {id} (T : Twin n A o g l) (E : HostArm.Entered g.hosts (home n) s i b) (F : HostArm.Entered l.hosts 0#usize s i b')
    (keep : j.index.generators_by_flow = i.index.generators_by_flow) (join : Joined s.queue id v.queue) :
    Due n A o id { g with hosts := b (some (v, j)) } { l with hosts := b' (some (v, j)) } :=
  .of (like := fun a b => a = v ∧ b = v) (queue := fun a : image.HostState => a.queue) (h := fun a => b (some (a, j))) (h' := fun a => b' (some (a, j))) (r := v) (r' := v)
    (t := g.mechanism_transitions) (t' := l.mechanism_transitions) T
    ⟨s, i, b, b', E, F, rfl, fun r r' h => ⟨v, j, by rw [h.1], by rw [h.2], keep, by rw [h.1]⟩⟩ ⟨rfl, rfl⟩ join

/-! ## The frame -/

/-- The packet of a frame belongs to the flow of its sender. -/
theorem frame_flow {context sender selective next sourced link rows f rest} (run : scalar.host.pair.frame context sender selective next sourced link rows = ok (.Ok f, rest))
    (own : sender.flow = context.flow) :
    f.data.flow = context.flow := by
  have : Agree (fun x _ => ∀ f, x.1 = .Ok f → f.data.flow = context.flow) (scalar.host.pair.frame context sender selective next sourced link rows)
      (scalar.host.pair.frame context sender selective next sourced link rows) := by
    unfold scalar.host.pair.frame scalar.host.pair.go_back_n_frame scalar.host.pair.selective_frame scalar.swift.frame scalar.hpcc.data_packet scalar.qp.data scalar.swift.data_packet scalar.host.falcon.frame
    walk <;> (rename_i is; cases is <;> first | rfl | exact own)
  exact this _ _ run run f rfl

/-- The flow of each sender of the host starts there. -/
def Roots (net : image.SimulationImage) (n : Node) (h : scalar.HostStore) : Prop := ∀ s i, seats h 0 = some (s, i) → ∀ v ∈ s.generators.val, owns net n v.flow = true

/-- The host stored the packet `p` at the front of its queue. The packet tables did not change. -/
structure Built (n : Node) (A : Owned) (o : State × State) (g l : State) (p : Packet) (x y : State) : Prop where
  due : Due n A o p.id x y
  own : owns o.1.image n p.flow = true
  line : waiting y = p.id.val :: waiting l
  table : x.packets = g.packets ∧ y.packets = l.packets
  still : (x.image = g.image ∧ x.spray = g.spray) ∧ y.image = l.image ∧ y.spray = l.spray

/-- The host has one more packet at the front of its queue. -/
theorem waiting_front {s v : image.HostState} {i j : stage_index.HostStageSlot} {b' : Option Host → scalar.HostStore} {l' : State} {id : event.PayloadId} (F : HostArm.Entered l.hosts 0#usize s i b')
    (put : l'.hosts = b' (some (v, j))) (front : v.queue.contents = id :: s.queue.contents) : waiting l' = id.val :: waiting l := by
  rw [waiting_entered F]
  unfold waiting
  rw [put, (seat_stored F v j 0).trans (ite_eq_left rfl)]
  show v.queue.contents.map (·.val) = _
  rw [front]; rfl

/-- A frame can retire the previous deadline before the packet is stored. -/
theorem Twin.retire {t t' : alloc.vec.Vec scalar.SupersededTimer} (T : Twin n A o g l)
    (S : Grew g.superseded_timers.val l.superseded_timers.val t.val t'.val) :
    Twin n A o { g with superseded_timers := t } { l with superseded_timers := t' } :=
  T.commit (r := g.tcp_transitions) (r' := l.tcp_transitions) (Logged.refl T) S

@[agree] theorem build_frame_agree {place k rows} (T : Twin n A o g l) (roots : Roots o.1.image n l.hosts) :
    Agree (Step fun a b x y => a = b ∧ Built n A o g l b x.1 y.1 ∧ x.2 = y.2) (scalar.host.pair.TransitionState.build_frame g n parent place k rows children)
      (scalar.host.pair.TransitionState.build_frame l n parent place k rows children) := by
  unfold scalar.host.pair.TransitionState.build_frame
  have := @grew scalar.SupersededTimer
  walk <;> first
    | exact Due.entered T ‹_› ‹_› rfl fun _ mem => (List.mem_cons.mp mem).symm
    | exact frame_flow ‹_› rfl ▸ roots _ _ (seat_entered ‹_›) _ (List.mem_of_getElem? (SwitchArm.taken ‹_›).1)
    | exact waiting_front ‹_› rfl rfl
    | exact Due.entered (T.retire ‹_›)
        ‹_› ‹_› rfl fun _ mem => (List.mem_cons.mp mem).symm

@[shape] theorem Built.shape {p} (B : Built n A o g l p x y) :
    ∃ x' y' : State, x = { x' with local_node := none } ∧ y = { y' with local_node := some n, image := x'.image, observation_mode := x'.observation_mode } := B.due.shape

@[write] theorem Built.rows {p v w} (B : Built n A o g l p x y) : Built n A o g l p { x with mechanism_transitions := v } { y with mechanism_transitions := w } := ⟨B.due.rows, B.own, B.line, B.table, B.still⟩

theorem publish_built_agree {p rows} (B : Built n A o g l p x y) :
    Agree (fun a b => Built n A o g l p a b) (scalar.host.pair.TransitionState.publish_rows x rows) (scalar.host.pair.TransitionState.publish_rows y rows) := by
  unfold scalar.host.pair.TransitionState.publish_rows
  walk

/-- Both engines record the same rows. -/
@[agree] theorem publish_rows_agree {rows} (T : Twin n A o g l) :
    Agree (fun a b => Twin n A o a b) (scalar.host.pair.TransitionState.publish_rows g rows) (scalar.host.pair.TransitionState.publish_rows l rows) := by
  unfold scalar.host.pair.TransitionState.publish_rows
  walk

/-- A packet that enters the table was not there, and nothing else changes. -/
theorem absent {ps ps' : Packets} {packet : Packet} {time} (at' : event.NodeId) (inv : StoreProof.StoreInv StoreProof.payloadOf ps)
    (run : scalar.residency.enter StoreProof.shippedStore ps packet time = ok (.Ok (), ps')) :
    specOf storeView ps packet.id.val = none ∧ ∃ e, e.descriptor = packet ∧ specOf storeView ps' = (specOf storeView ps).put packet.id.val e := by
  obtain ⟨_, _, _, one⟩ := stepped (StoreProof.shipped_enter_returned _ inv packet time at' run) run
  unfold StoreSpec.enter at one
  cases e : specOf storeView ps packet.id.val with
  | none => rw [e] at one; exact ⟨rfl, _, rfl, (congrArg Prod.snd (Except.ok.inj one)).symm⟩
  | some => rw [e] at one; cases one

/-- No packet waits twice at the host in `y`, and each packet that waits there waited in `l` too, or is new. Then neither `g` nor `l` has it. -/
def InLine (g l y : State) : Prop := (waiting y).Nodup ∧ ∀ p ∈ waiting y, p ∈ waiting l ∨ packets g p = none ∧ packets l p = none

theorem InLine.refl (once : (waiting l).Nodup) : InLine g l l := ⟨once, fun _ => .inl⟩
theorem InLine.trans {z : State} (a : InLine g l y) (b : InLine x y z) (e : packets x = packets g) (e' : packets y = packets l) : InLine g l z :=
  ⟨b.1, fun p mem => (b.2 p mem).elim (a.2 p) fun h => .inr ⟨e ▸ h.1, e' ▸ h.2⟩⟩

/-- The packet `p` entered the tables of `g` and `l`, and it waits at the front of the queue. -/
structure Entered (g l x y : State) (p : Packet) : Prop where
  line : InLine g l y
  front : waiting y = p.id.val :: waiting l
  still : (x.image = g.image ∧ x.spray = g.spray) ∧ y.image = l.image ∧ y.spray = l.spray
  put : ∃ e, e.descriptor = p ∧ packets y = (packets l).put p.id.val e

theorem insert_built {packet : Packet} {time} (B : Built n A o g l packet x y) (T : Twin n A o g l) (host : n.kind = .Host) (once : (waiting l).Nodup) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ New x.packets y.packets packet.id ∧ Fresh A o packet.id.val ∧ Entered g l x y packet)
      (scalar.TransitionState.insert_packet x packet time) (scalar.TransitionState.insert_packet y packet time) := by
  rintro ⟨_, x'⟩ ⟨_, y'⟩ one two _ _ rfl rfl
  have ⟨T', new, fresh⟩ := insert_due B.due host _ _ one two _ _ rfl rfl
  refine ⟨T', new, fresh, ?_⟩
  obtain ⟨⟨_, _⟩, enter', one⟩ := bound one
  cases same one
  obtain ⟨⟨_, ps⟩, enter, two⟩ := bound two
  cases same two
  rw [B.table.1] at enter'
  rw [B.table.2] at enter
  have ⟨gone', _⟩ := absent n.id T.store enter'
  have ⟨gone, put⟩ := absent n.id T.lstore enter
  have out : packet.id.val ∉ waiting l := fun mem => by obtain ⟨_, _, _, here, _⟩ := (T.held _).waits mem; cases gone.symm.trans here
  have front : waiting { y with packets := ps } = packet.id.val :: waiting l := B.line
  refine ⟨?_, front, B.still, put⟩
  unfold InLine
  rw [front]
  exact ⟨List.nodup_cons.mpr ⟨out, once⟩, fun p mem => (List.mem_cons.mp mem).elim (fun h => .inr (h ▸ ⟨gone', gone⟩)) .inl⟩

/-- The path choice of the new packet, on the state of the worker. -/
theorem inject_picks {packet : Packet} {now} (T : Twin n A o g l) (own : owns o.1.image n packet.flow = true) (new : New g.packets l.packets packet.id) (fresh : Fresh A o packet.id.val) :
    Agree (Step fun _ _ x y => Sprayed n A o g l x y ∧ y.spray.isSome = l.spray.isSome ∧ (DispatchProof.Completion.Steered g → sprays l.image packet = true → l.spray.isSome = true → picked y.spray packet.id.val ≠ none))
      (scalar.TransitionState.spray_commit_injection g packet.flow packet.id now) (scalar.TransitionState.spray_commit_injection l packet.flow packet.id now) := by
  intro x y one two a b ea eb
  have both := inject_agree T own new fresh x y one two a b ea eb
  have there := both
  obtain ⟨_, x⟩ := x
  obtain ⟨s, t, ex, ey, T'⟩ := there
  refine ⟨both, ?_, fun steered needs on => ?_⟩
  · rw [ey]; exact T'.sprays.both.trans (T'.steered.on.trans (T.steered.on.symm.trans T.sprays.both.symm))
  cases ea; dsimp only at ex ey; subst ex
  have here : packets { l with spray := t } packet.id.val ≠ none := by
    obtain ⟨_, _, _, here, _⟩ := new.waits trivial
    rw [show packets { l with spray := t } packet.id.val = _ from here]; nofun
  rw [ey]
  have idle : sent (packets { l with spray := t } packet.id.val) = 0 := by
    obtain ⟨_, _, _, placed, zero, _⟩ := new.waits trivial
    rw [show packets { l with spray := t } packet.id.val = _ from placed]; exact zero
  exact T'.pick here idle ▸ commit_picks T.sprays.store steered one rfl (T.net ▸ needs) (T.sprays.both ▸ on)

/-- Each packet that waits at the host in `y` waited in `l` too, with the same entry in the packet table, or it has its path choice. -/
def Ripens (S : Bool) (g l y : State) : Prop := S = true → DispatchProof.Completion.Steered g → ∀ p ∈ waiting y, p ∈ waiting l ∧ packets y p = packets l p ∨
  ∀ z, packets y p = some z → sprays y.image z.descriptor = true → y.spray.isSome = true → picked y.spray p ≠ none

theorem Entered.ripens {S : Bool} {p : Packet} {s : State} (E : Entered g l x y p) (hosts : waiting s = waiting y) (table : packets s = packets y) (net : s.image = y.image)
    (on : S = true → s.spray.isSome = y.spray.isSome) (picks : S = true → DispatchProof.Completion.Steered x → sprays y.image p = true → y.spray.isSome = true → picked s.spray p.id.val ≠ none) :
    Ripens S g l s := fun yes steered q mem => by
  rw [hosts, E.front] at mem
  obtain ⟨e, its, put⟩ := E.put
  by_cases h : q = p.id.val
  · subst h
    refine .inr fun z at' needs on' => ?_
    rw [table, put] at at'
    simp only [StoreSpec.Map.put, ite_true, Option.some.injEq] at at'
    subst at'
    exact picks yes (steered.of E.still.1.1 E.still.1.2) (its ▸ net ▸ needs) (on yes ▸ on')
  · refine .inl ⟨(List.mem_cons.mp mem).resolve_left h, ?_⟩
    rw [table, put]; simp only [StoreSpec.Map.put, h, ite_false]

/-- **A host builds the next frame of a sender.** The packet waits at the front of its queue. -/
@[agree] theorem host_frame_agree {place k} (T : Twin n A o g l) (host : n.kind = .Host) (roots : Roots o.1.image n l.hosts) (once : (waiting l).Nodup) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ InLine g l y.1 ∧ Ripens S g l y.1 ∧ x.2 = y.2) (scalar.host.pair.TransitionState.host_frame S g n parent place k children)
      (scalar.host.pair.TransitionState.host_frame S l n parent place k children) := by
  unfold scalar.host.pair.TransitionState.host_frame
  have := fun (g l : State) packet now (T : Twin n A o g l) => inject_picks (packet := packet) (now := now) T
  have := @publish_built_agree n A o
  have := @insert_built n A o
  walk
  all_goals first | exact fun h => (Bool.false_ne_true h).elim | have E := ‹Entered _ _ _ _ _›
  all_goals first | exact E.line | exact E.ripens rfl rfl rfl (fun _ => ‹_›) fun _ => ‹_›

end LocalProof
