import Proof.Local.HostTimeout
import Proof.Local.HostTick

/-! # A pacing timer expires at a host

The packet of the timer tells what it is for: the next packet of a queue pair, of a DCQCN sender or of a sender with a
rate, the end of a stage that computes, or the end of a stage that sends a notice. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l g' x y : State} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

/-! ## The other timers -/

@[agree] theorem finish_notify_agree {flow causes} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.finish_notify g n parent flow causes) (scalar.host.TransitionState.finish_notify l n parent flow causes) := by
  unfold scalar.host.TransitionState.finish_notify
  walk; listed

/-- The end of a stage that sends a notice. -/
@[agree] theorem notify_timer_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_notify_timer false g n parent flow children) (scalar.host.TransitionState.host_notify_timer false l n parent flow children) := by
  unfold scalar.host.TransitionState.host_notify_timer
  walk

@[agree] theorem finish_compute_agree {flow causes} (T : Twin n A o g l) (out : parent.payload.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2 ∧ parent.payload.val ∉ waiting y.1)
      (scalar.host.TransitionState.finish_compute g n parent flow causes) (scalar.host.TransitionState.finish_compute l n parent flow causes) := by
  unfold scalar.host.TransitionState.finish_compute
  walk
  · listed
  · stays

/-- The end of a stage that computes. -/
@[agree] theorem compute_timer_agree {flow} (T : Twin n A o g l) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_compute_timer false g n parent flow children) (scalar.host.TransitionState.host_compute_timer false l n parent flow children) := by
  unfold scalar.host.TransitionState.host_compute_timer
  have := @terminal_agree n A o
  walk

/-- The same packets wait after a host with the same queue is stored. -/
theorem waiting_stored {s v : image.HostState} {i j b} (F : HostArm.Entered l.hosts 0#usize s i b) (put : y.hosts = b (some (v, j))) (kept : v.queue = s.queue) :
    waiting y = waiting l := by
  rw [waiting_entered F]
  unfold waiting
  rw [put, (seat_stored F v j 0).trans (ite_eq_left rfl)]
  exact congrArg (fun q : Library.Ids => q.contents.map (·.val)) kept

@[agree] theorem tick_owner_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ waiting y = waiting l)
      (scalar.TransitionState.tick_owner g n flow) (scalar.TransitionState.tick_owner l n flow) := by
  unfold scalar.TransitionState.tick_owner
  walk
  · listed
  · exact waiting_stored ‹_› rfl rfl

@[agree] theorem selective_sender_agree {flow} (T : Twin n A o g l) :
    Agree (Both Eq) (scalar.host.TransitionState.has_selective_sender g n flow) (scalar.host.TransitionState.has_selective_sender l n flow) := by
  unfold scalar.host.TransitionState.has_selective_sender
  walk

/-! ## The handler -/

/-- A token of a queue pair. -/
def token (k : image.PacketKind) : Bool := match k with | .RocePacingTimer => true | _ => false
/-- A notice of a stage. -/
def notice (k : image.PacketKind) : Bool := match k with | .StageNotify => true | _ => false

/-- The handler for each kind of timer, without the repetition for each kind of packet. -/
def tick (SELECTIVE : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out :=
  if token p.kind then
    if SELECTIVE then scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective false x n parent p children
    else scalar.host.TransitionState.host_roce_pacing_timer false x n parent p children
  else if notice p.kind then scalar.host.TransitionState.host_notify_timer false x n parent p.flow children
  else do
    let (r, y) ← scalar.TransitionState.tick_owner x n p.flow
    match r with
    | .Err e => ok (.Err e, y, children)
    | .Ok (kind, position) => match kind with
      | .Compute => scalar.host.TransitionState.host_compute_timer false y n parent p.flow children
      | .Dcqcn => scalar.host.TransitionState.host_dcqcn_pacing_timer false y n parent p position children
      | .Rate => scalar.host.TransitionState.host_rate_pacing_timer false y n parent p position children

theorem pacing_eq {SELECTIVE : Bool} (x : State) :
    scalar.host.TransitionState.host_pacing_timer false false SELECTIVE x n parent children = (do
      let r ← scalar.TransitionState.packet x parent.payload
      match r with
      | .Err e => ok (.Err e, x, children)
      | .Ok p => tick SELECTIVE x n parent p children) := by
  unfold scalar.host.TransitionState.host_pacing_timer
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨id, flow, size, ecn, kind⟩ | e := r
  · forms
    cases kind <;> simp only [tick, token, notice] <;> forms <;> peel
  · forms

/-- For a host without selective repeat, the selective variant is the plain one. -/
theorem bare_tick {p : Packet} (whole : g.local_node = none) (bare : Bare n g) (run : tick true g n parent p children = ok (.Ok (), g', c)) :
    tick false g n parent p children = ok (.Ok (), g', c) := by
  unfold tick at *
  cases h : token p.kind <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at run ⊢
  · exact run
  · exact bare_pacing whole bare run

theorem chosen_pacing_agree {p : Packet} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective false g n parent p children)
      (scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective false l n parent p children) := by
  unfold scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective scalar.host.TransitionState.host_roce_selective_pacing_timer
    scalar.host.TransitionState.host_roce_pacing_timer
  walk

@[agree] theorem tick_agree {SELECTIVE : Bool} {p p' : Packet} (T : Twin n A o g l) (near : Near p p') (alike : token p.kind = false → p = p' ∧ p.id = parent.payload ∧ A parent.payload.val)
    (out : parent.payload.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (tick SELECTIVE g n parent p children) (tick SELECTIVE l n parent p' children) := by
  have kind : p'.kind = p.kind := by obtain ⟨_, rfl, _⟩ := near; rfl
  unfold tick
  cases h : token p.kind <;> simp only [kind, h, Bool.false_eq_true, ite_false, ite_true]
  · obtain ⟨rfl, key, mine⟩ := alike h
    have mine' : A p.id.val := key ▸ mine
    have out' : p.id.val ∉ waiting l := key ▸ out
    walk <;> exact ‹waiting _ = waiting _› ▸ ‹_›
  · obtain ⟨e, rfl, _⟩ := near
    split
    · exact chosen_pacing_agree T
    · exact pair_timer_agree T

/-- **A pacing timer expires at a host.** The call owns the packet of the timer, unless it is the token of a queue pair. -/
@[agree] theorem pacing_agree (T : Twin n A o g l) (which : Chosen n g) (out : parent.payload.val ∉ waiting l)
    (mine : ∀ x, packets g parent.payload.val = some x → token x.descriptor.kind = false → A parent.payload.val) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.dispatch_host_pacing_timer false false g n parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer false false l n parent children) := by
  have both : ∀ S, Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_pacing_timer false false S g n parent children) (scalar.host.TransitionState.host_pacing_timer false false S l n parent children) := fun S => by
    rw [pacing_eq, pacing_eq]
    rintro ⟨_, _⟩ ⟨_, _⟩ one two
    obtain ⟨p | _, readG, one⟩ := bound one
    swap
    · cases same one; exact .left
    obtain ⟨p' | _, readL, two⟩ := bound two
    swap
    · cases same two; exact .right
    refine tick_agree T (token_agree T _ _ readG readL _ _ rfl rfl) (fun plain => ?_) out _ _ one two
    obtain ⟨_, here, rfl⟩ := read T.store readG
    have own := mine _ here plain
    have ⟨eq, key⟩ := arrived_agree T own _ _ readG readL _ _ rfl rfl
    exact ⟨eq, key, own⟩
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer scalar.host.TransitionState.host_pacing_timer_selective
  have flag := T.selective
  cases here : selects g.image n <;> rw [here] at flag
  · rw [flag]
    split
    · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ one two _ _ rfl rfl
      refine both false _ _ ?_ two _ _ rfl rfl
      rw [pacing_eq] at one ⊢
      obtain ⟨p | _, read, one⟩ := bound one
      · rw [read, bind_ok]
        exact bare_tick T.whole (which.bare here) one
      · cases same one
    · exact both false
  · rw [flag, which.flag here]
    exact both true

/-- The packet of a pacing timer, if it is not the token of a queue pair. The token stays with its sender. -/
def Carried (g : State) (id : event.PayloadId) (p : Nat) : Prop := p = id.val ∧ ∃ x, packets g p = some x ∧ token x.descriptor.kind = false

/-- **A pacing timer that expires at host `n` does the same on the state of its worker**: the same events, the same
    records, and the worker's state is still the part of the serial state. `fresh` and `out`: the packet of the timer is
    not under way and does not wait. -/
theorem host_pacing_same {c' : alloc.vec.Vec event.Event} {l' : State} (P : Part n g l) (free : g.spray = none) (which : Chosen n g)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (serial : scalar.host.TransitionState.dispatch_host_pacing_timer false false g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.dispatch_host_pacing_timer false false l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (Carried g parent.payload) (g, l) g' l' :=
  (pacing_agree (P.twin free (Carried g parent.payload) fun _ h => h.1 ▸ fresh) which out (fun x here plain => ⟨rfl, x, here, plain⟩) _ _ serial local' _ _ rfl rfl).symm

/-- **A pacing timer at another host keeps the part of `n`.** -/
theorem host_pacing_elsewhere {m : Node} {k k' : State} {c' : alloc.vec.Vec event.Event} (P : Part n g l) (Q : Part m g k) (free : g.spray = none)
    (which : Chosen m g) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (serial : scalar.host.TransitionState.dispatch_host_pacing_timer false false g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.dispatch_host_pacing_timer false false k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (host_pacing_same Q free which fresh out serial local').2.keeps P free apart share fun _ h => h.1 ▸ away

end LocalProof
