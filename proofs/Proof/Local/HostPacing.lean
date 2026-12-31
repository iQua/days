import Proof.Local.HostTimeout
import Proof.Local.HostFrame

/-! # A pacing timer expires at a host

The packet identifies a queue pair, the end of a compute stage, or the end of a stage that sends a notice. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l g' : State} {S : Bool} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

/-- The pacing timer of a queue pair: the sender may join the card, and the host asks its card. -/
@[agree] theorem pair_tick_agree {flow} (T : Twin n A o g l) (_host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.pair.TransitionState.host_pair_tick g n parent flow children) (scalar.host.pair.TransitionState.host_pair_tick l n parent flow children) := by
  unfold scalar.host.pair.TransitionState.host_pair_tick
  walk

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

/-! ## The handler -/

/-- A notice of a stage. -/
def notice (k : image.PacketKind) : Bool := match k with | .StageNotify => true | _ => false

/-- The packet of the departure events of a sender with BBR. -/
def ownDeparture (k : image.PacketKind) : Bool := match k with | .TcpPacingTimer => true | _ => false

/-- A packet of a timer that stays with its sender: the token of a queue pair, or of a sender with BBR. -/
def held (k : image.PacketKind) : Bool := token k || ownDeparture k

/-- The handler for each kind of timer, without the repetition for each kind of packet. -/
def tick (SPRAY : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out :=
  if token p.kind then scalar.host.pair.TransitionState.host_pair_tick x n parent p.flow children
  else if ownDeparture p.kind then scalar.host.bbr.TransitionState.host_bbr SPRAY x n parent p.flow .Tick children
  else if notice p.kind then scalar.host.TransitionState.host_notify_timer SPRAY x n parent p.flow children
  else scalar.host.TransitionState.host_compute_timer SPRAY x n parent p.flow children

theorem pacing_eq (x : State) :
    scalar.host.TransitionState.dispatch_host_pacing_timer S x n parent children = (do
      let r ← scalar.TransitionState.packet x parent.payload
      match r with
      | .Err e => ok (.Err e, x, children)
      | .Ok p => tick S x n parent p children) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨id, flow, size, ecn, kind⟩ | e := r
  · forms
    cases kind <;> simp only [tick, token, ownDeparture, notice] <;> forms
  · forms

@[agree] theorem tick_agree {p p' : Packet} (T : Twin n A o g l) (host : n.kind = .Host) (near : Near p p')
    (mine : held p.kind = false → A parent.payload.val ∧ picked g.spray parent.payload.val = none)
    (out : parent.payload.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (tick S g n parent p children) (tick S l n parent p' children) := by
  obtain ⟨_, rfl, _⟩ := near
  simp only [tick]
  cases h : token p.kind
  · cases c : ownDeparture p.kind
    swap
    · exact host_bbr_agree T host
    obtain ⟨own, bare⟩ := mine (by rw [held, h, c]; rfl)
    cases notice p.kind
    · exact compute_timer_agree T host own out bare rfl
    · exact notify_timer_agree T host
  · exact pair_tick_agree T host

/-- **A pacing timer expires at a host.** The call owns the packet of the timer, unless it is the token of a queue pair. -/
@[agree] theorem pacing_agree (T : Twin n A o g l) (host : n.kind = .Host) (out : parent.payload.val ∉ waiting l) (_on : S = o.1.spray.isSome)
    (mine : ∀ x, packets g parent.payload.val = some x → held x.descriptor.kind = false → A parent.payload.val ∧ A.first parent.payload.val ∧ picked g.spray parent.payload.val = none) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.dispatch_host_pacing_timer S g n parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer S l n parent children) := by
  rw [pacing_eq, pacing_eq]
  rintro ⟨_, _⟩ ⟨_, _⟩ one two
  obtain ⟨p | _, readG, one⟩ := bound one
  swap
  · cases same one; exact .left
  obtain ⟨p' | _, readL, two⟩ := bound two
  swap
  · cases same two; exact .right
  obtain ⟨a, here, rfl⟩ := read T.store readG
  obtain ⟨b, there, rfl⟩ := read T.lstore readL
  obtain ⟨_, h, C⟩ := (T.held parent.payload.val).copy b there
  cases here.symm.trans h
  refine tick_agree T host ?_ (fun plain => have m := mine _ here plain; ⟨m.1, m.2.2⟩) out _ _ one two
  by_cases idle : b.resident.transmitters = 0
  · exact C.idle idle
  cases kind : token a.descriptor.kind
  · cases c : ownDeparture a.descriptor.kind
    · exact absurd ((T.moved _).idle (mine _ here (by rw [held, kind, c]; rfl)).1 b there) idle
    · exact uncut_plain (fun h cut => by rw [cut] at c; cases c) ▸ C.sends idle
  · exact uncut_plain (token_plain kind) ▸ C.sends idle

/-- The packet of a pacing timer, if it is not the token of a queue pair or of a sender with BBR. The token stays with its sender. -/
def Carried (g : State) (id : event.PayloadId) (p : Nat) : Prop := p = id.val ∧ ∃ x, packets g p = some x ∧ held x.descriptor.kind = false

/-- **A pacing timer that expires at host `n` does the same on the state of its worker**: the same events, the same
    records, and the worker's state is still the part of the serial state. `fresh` and `out`: the packet of the timer is
    not under way and does not wait. `bare`: it has not been sent, so it has no path choice. -/
theorem host_pacing_same {c' : alloc.vec.Vec event.Event} {l' : State} (P : Part n g l) (host : n.kind = .Host) (on : S = g.spray.isSome)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (bare : Carried g parent.payload parent.payload.val → picked g.spray parent.payload.val = none)
    (serial : scalar.host.TransitionState.dispatch_host_pacing_timer S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.dispatch_host_pacing_timer S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (starting (Carried g parent.payload)) (g, l) g' l' :=
  (pacing_agree (P.twin (starting (Carried g parent.payload)) fun _ h => h.1 ▸ fresh) host out on
    (fun x here plain => have own := ⟨rfl, x, here, plain⟩; ⟨own, own, bare own⟩) _ _ serial local' _ _ rfl rfl).symm

/-- **A pacing timer at another host keeps the part of `n`.** `absent`: only the worker of its host has the packet, unless it is a token. -/
theorem host_pacing_elsewhere {m : Node} {k k' : State} {c' : alloc.vec.Vec event.Event} (P : Part n g l) (Q : Part m g k) (host : m.kind = .Host) (on : S = g.spray.isSome)
    (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (absent : Carried g parent.payload parent.payload.val → packets l parent.payload.val = none)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (bare : Carried g parent.payload parent.payload.val → picked g.spray parent.payload.val = none)
    (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1)
    (serial : scalar.host.TransitionState.dispatch_host_pacing_timer S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.dispatch_host_pacing_timer S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l := by
  have gone : ∀ p, Carried g parent.payload p → packets l p = none := fun p h => by have eq := h.1; subst eq; exact absent h
  exact (host_pacing_same Q host on fresh out bare serial local').2.keeps P apart share (fun p h y at' => nomatch (gone p h).symm.trans at') gone single

end LocalProof
