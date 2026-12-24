import Proof.Local.HostTimeout
import Proof.Local.HostTick
import Proof.Dispatch.TickOwner

/-! # A pacing timer expires at a host

The packet of the timer tells what it is for: the next packet of a queue pair, of a DCQCN sender or of a sender with a
rate, the end of a stage that computes, or the end of a stage that sends a notice. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l g' x y : State} {S : Bool} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

/-! ## The other timers -/

@[agree] theorem finish_notify_agree {flow causes} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.finish_notify g n parent flow causes) (scalar.host.TransitionState.finish_notify l n parent flow causes) := by
  unfold scalar.host.TransitionState.finish_notify
  walk; listed

/-- The end of a stage that sends a notice. -/
@[agree] theorem notify_timer_agree {flow} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_notify_timer S g n parent flow children) (scalar.host.TransitionState.host_notify_timer S l n parent flow children) := by
  unfold scalar.host.TransitionState.host_notify_timer
  walk

@[agree] theorem finish_compute_agree {flow causes s} (T : Twin n A o g l) (now : g.spray = s) (out : parent.payload.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2 ∧ x.1.spray = s ∧ parent.payload.val ∉ waiting y.1)
      (scalar.host.TransitionState.finish_compute g n parent flow causes) (scalar.host.TransitionState.finish_compute l n parent flow causes) := by
  unfold scalar.host.TransitionState.finish_compute
  walk
  · listed
  · stays

/-- The end of a stage that computes. -/
@[agree] theorem compute_timer_agree {flow s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_compute_timer S g n parent flow children) (scalar.host.TransitionState.host_compute_timer S l n parent flow children) := by
  unfold scalar.host.TransitionState.host_compute_timer
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk

/-- The same packets wait after a host with the same queue is stored. -/
theorem waiting_stored {s v : image.HostState} {i j b} (F : HostArm.Entered l.hosts 0#usize s i b) (put : y.hosts = b (some (v, j))) (kept : v.queue = s.queue) :
    waiting y = waiting l := by
  rw [waiting_entered F]
  unfold waiting
  rw [put, (seat_stored F v j 0).trans (ite_eq_left rfl)]
  exact congrArg (fun q : Library.Ids => q.contents.map (·.val)) kept

/-- A flow with a sender at this host starts here. -/
theorem owner_owned {s i b j flow} {owners : Slice (event.FlowId × Usize)} (T : Twin n A o g l) (F : HostArm.Entered l.hosts 0#usize s i b)
    (run : stage_index.HostStageIndex.generators_of i.index flow = ok (owners, j)) (some' : ¬decide (owners.length = 0) = true) : owns o.1.image n flow = true := by
  obtain rfl : j = i.index := by
    unfold stage_index.HostStageIndex.generators_of at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    simp only [stage_index.StageScanProbe.note, bind_ok] at run
    cases same run; rfl
  cases list : owners.val with
  | nil => exact absurd (by simp [Slice.length, list]) some'
  | cons e _ => exact owned T F (HostArm.owner_first (f := e.1) (position := e.2) run (by rw [list]; rfl))

@[agree] theorem tick_owner_agree {flow s} (T : Twin n A o g l) (now : g.spray = s) :
    Agree (Step fun a b x y => a = b ∧ owns o.1.image n flow = true ∧ Twin n A o x y ∧ x.spray = s ∧ waiting y = waiting l)
      (scalar.TransitionState.tick_owner g n flow) (scalar.TransitionState.tick_owner l n flow) := by
  unfold scalar.TransitionState.tick_owner
  walk
  · exact owner_owned T ‹_› ‹_› ‹_›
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
def tick (SPRAY SELECTIVE : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out :=
  if token p.kind then
    if SELECTIVE then scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective SPRAY x n parent p children
    else scalar.host.TransitionState.host_roce_pacing_timer false x n parent p children
  else if notice p.kind then scalar.host.TransitionState.host_notify_timer SPRAY x n parent p.flow children
  else do
    let (r, y) ← scalar.TransitionState.tick_owner x n p.flow
    match r with
    | .Err e => ok (.Err e, y, children)
    | .Ok (kind, position) => match kind with
      | .Compute => scalar.host.TransitionState.host_compute_timer SPRAY y n parent p.flow children
      | .Dcqcn => scalar.host.TransitionState.host_dcqcn_pacing_timer SPRAY y n parent p position children
      | .Rate => scalar.host.TransitionState.host_rate_pacing_timer SPRAY y n parent p position children

theorem pacing_eq {SELECTIVE : Bool} (x : State) :
    scalar.host.TransitionState.host_pacing_timer false S SELECTIVE x n parent children = (do
      let r ← scalar.TransitionState.packet x parent.payload
      match r with
      | .Err e => ok (.Err e, x, children)
      | .Ok p => tick S SELECTIVE x n parent p children) := by
  unfold scalar.host.TransitionState.host_pacing_timer
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨id, flow, size, ecn, kind⟩ | e := r
  · forms
    cases kind <;> simp only [tick, token, notice] <;> forms <;> peel
  · forms

/-- For a host without selective repeat, the selective variant is the plain one. -/
theorem bare_tick {p : Packet} (whole : g.local_node = none) (bare : Bare n g) (run : tick S true g n parent p children = ok (.Ok (), g', c)) :
    tick S false g n parent p children = ok (.Ok (), g', c) := by
  unfold tick at *
  cases h : token p.kind <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at run ⊢
  · exact run
  · exact bare_pacing whole bare run

theorem chosen_pacing_agree {p : Packet} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective S g n parent p children)
      (scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective S l n parent p children) := by
  unfold scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective scalar.host.TransitionState.host_roce_selective_pacing_timer
    scalar.host.TransitionState.host_roce_pacing_timer
  walk

@[agree] theorem tick_agree {SELECTIVE : Bool} {p p' : Packet} (T : Twin n A o g l) (host : n.kind = .Host) (near : Near p p')
    (alike : token p.kind = false → p = p' ∧ p.id = parent.payload ∧ A parent.payload.val ∧ A.first parent.payload.val ∧ picked g.spray parent.payload.val = none)
    (out : parent.payload.val ∉ waiting l) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (tick S SELECTIVE g n parent p children) (tick S SELECTIVE l n parent p' children) := by
  have kind : p'.kind = p.kind := by obtain ⟨_, rfl, _⟩ := near; rfl
  unfold tick
  cases h : token p.kind <;> simp only [kind, h, Bool.false_eq_true, ite_false, ite_true]
  · obtain ⟨rfl, key, mine, first, bare⟩ := alike h
    have mine' : A p.id.val := key ▸ mine
    have first' : A.first p.id.val := key ▸ first
    have out' : p.id.val ∉ waiting l := key ▸ out
    walk <;> exact ‹waiting _ = waiting _› ▸ ‹_›
  · obtain ⟨e, rfl, _⟩ := near
    split
    · exact chosen_pacing_agree T host
    · exact pair_timer_agree T host

/-- **A pacing timer expires at a host.** The call owns the packet of the timer, unless it is the token of a queue pair. -/
@[agree] theorem pacing_agree (T : Twin n A o g l) (host : n.kind = .Host) (which : Chosen n g) (out : parent.payload.val ∉ waiting l) (on : S = o.1.spray.isSome)
    (mine : ∀ x, packets g parent.payload.val = some x → token x.descriptor.kind = false → A parent.payload.val ∧ A.first parent.payload.val ∧ picked g.spray parent.payload.val = none) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.dispatch_host_pacing_timer false S g n parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer false S l n parent children) := by
  have both : ∀ SELECTIVE, Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_pacing_timer false S SELECTIVE g n parent children) (scalar.host.TransitionState.host_pacing_timer false S SELECTIVE l n parent children) := fun SELECTIVE => by
    rw [pacing_eq, pacing_eq]
    rintro ⟨_, _⟩ ⟨_, _⟩ one two
    obtain ⟨p | _, readG, one⟩ := bound one
    swap
    · cases same one; exact .left
    obtain ⟨p' | _, readL, two⟩ := bound two
    swap
    · cases same two; exact .right
    refine tick_agree T host (token_agree T _ _ readG readL _ _ rfl rfl) (fun plain => ?_) out on _ _ one two
    obtain ⟨_, here, rfl⟩ := read T.store readG
    have ⟨own, first, bare⟩ := mine _ here plain
    have ⟨eq, key⟩ := arrived_agree T own _ _ readG readL _ _ rfl rfl
    exact ⟨eq, key, own, first, bare⟩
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
    not under way and does not wait. `bare`: it has not been sent, so it has no path choice. -/
theorem host_pacing_same {c' : alloc.vec.Vec event.Event} {l' : State} (P : Part n g l) (host : n.kind = .Host) (on : S = g.spray.isSome) (which : Chosen n g)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (bare : Carried g parent.payload parent.payload.val → picked g.spray parent.payload.val = none)
    (serial : scalar.host.TransitionState.dispatch_host_pacing_timer false S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.dispatch_host_pacing_timer false S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (starting (Carried g parent.payload)) (g, l) g' l' :=
  (pacing_agree (P.twin (starting (Carried g parent.payload)) fun _ h => h.1 ▸ fresh) host which out on
    (fun x here plain => have own := ⟨rfl, x, here, plain⟩; ⟨own, own, bare own⟩) _ _ serial local' _ _ rfl rfl).symm

/-- **A pacing timer at another host keeps the part of `n`.** `absent`: only the worker of its host has the packet, unless it is a token. -/
theorem host_pacing_elsewhere {m : Node} {k k' : State} {c' : alloc.vec.Vec event.Event} (P : Part n g l) (Q : Part m g k) (host : m.kind = .Host) (on : S = g.spray.isSome)
    (which : Chosen m g) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (absent : Carried g parent.payload parent.payload.val → packets l parent.payload.val = none)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (bare : Carried g parent.payload parent.payload.val → picked g.spray parent.payload.val = none)
    (serial : scalar.host.TransitionState.dispatch_host_pacing_timer false S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.dispatch_host_pacing_timer false S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l := by
  have gone : ∀ p, Carried g parent.payload p → packets l p = none := fun p h => by have eq := h.1; subst eq; exact absent h
  exact (host_pacing_same Q host on which fresh out bare serial local').2.keeps P apart share (fun p h y at' => nomatch (gone p h).symm.trans at') gone

end LocalProof
