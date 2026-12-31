import Proof.Local.TcpArrival
import Proof.Local.HostArrival
import Proof.Local.HostSack
import Proof.Local.Selective

/-! # Packets with SACK, and packets that a switch cut, arrive at a host

The blocks of an acknowledgment with SACK are in the table of the host when it arrives. The serial engine has put them there with
the last start of its transmission, and a worker when it took the event from the message. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)
open StoreProof (StoreInv payloadOf)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {parent : event.Event} {children : alloc.vec.Vec event.Event} {p : Packet} {S DCTCP SACK : Bool}

/-- A data packet of TCP arrives at a host. `SACK`: its receiver uses SACK. -/
@[agree] theorem tcp_data_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.tcp_data_with S DCTCP SACK g n parent p header children)
      (scalar.host.TransitionState.tcp_data_with S DCTCP SACK l n parent p header children) := by
  unfold scalar.host.TransitionState.tcp_data_with
  walk
  all_goals try listed
  all_goals first
    | refine ‹∀ q, q ∉ waiting _ → q ∉ waiting _› _ ?_
    | skip
  all_goals
    have B := ‹Borrow n _ _ _ (likeView _) _ _ _›
    refine B.out ?_ rfl ⟨rfl, by listed⟩ rfl
    first | exact out | exact ‹∀ q, q ∉ waiting _ → q ∉ waiting _› _ out

/-- An acknowledgment arrives at a sender with SACK. -/
@[agree] theorem sack_ack_agree (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_sack_ack S g n parent p children) (scalar.host.TransitionState.host_sack_ack S l n parent p children) := by
  unfold scalar.host.TransitionState.host_sack_ack
  have push := @grew scalar.SupersededTimer
  walk <;> (have same' := (Logged.refl ‹Twin n A o _ _›).cut; exact same')

/-- An acknowledgment arrives at a sender with BBR. -/
@[agree] theorem bbr_ack_agree (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.bbr.TransitionState.host_bbr_ack S g n parent p children) (scalar.host.bbr.TransitionState.host_bbr_ack S l n parent p children) := by
  unfold scalar.host.bbr.TransitionState.host_bbr_ack
  walk

/-! ## The dispatcher of a host with SACK -/

/-- An error passes `?` as it is. -/
theorem passed {α : Type} {e : scalar.ExecutionError} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame scalar.ExecutionError) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The forms of one Rust program: `?` on a value, and an error on its way out. -/
macro "forms" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp (maxSteps := 2000000) only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, passed, bind_ok, Bool.false_eq_true, ite_false, ite_true, true_and, false_and] $(l)?)

abbrev Out := (core.result.Result Unit scalar.ExecutionError) × State × (alloc.vec.Vec event.Event)

/-- The step of the sender that hears an acknowledgment, with BBR or without. -/
def heard (SPRAY : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out := do
  let r ← scalar.host.bbr.TransitionState.bbr_endpoint x n p.flow
  match r with
  | .Err e => ok (.Err e, x, children)
  | .Ok paces =>
    if paces = true then scalar.host.bbr.TransitionState.host_bbr_ack SPRAY x n parent p children
    else scalar.host.TransitionState.host_sack_ack SPRAY x n parent p children

/-- The sender of a flow with SACK takes an acknowledgment. -/
def answered (SPRAY : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out := do
  let (r, y) ← if p.ecn_marked = true then scalar.host.TransitionState.note_marked_choice SPRAY x p parent else ok ((.Ok (), x) : core.result.Result Unit scalar.ExecutionError × State)
  match r with
  | .Err e => ok (.Err e, y, children)
  | .Ok _ =>
    let (r, z) ← scalar.host.TransitionState.deliver SPRAY y n.id parent p .Feedback
    match r with
    | .Err e => ok (.Err e, z, children)
    | .Ok _ => heard SPRAY z n parent p children

/-- An acknowledgment at a host with SACK. -/
def back (SPRAY : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) :
    Result ((core.result.Result Bool scalar.ExecutionError) × State × (alloc.vec.Vec event.Event)) := do
  let r ← scalar.sack.TransitionState.sack_endpoint x n p.flow true
  match r with
  | .Err e => ok (.Err e, x, children)
  | .Ok false => ok (.Ok false, x, children)
  | .Ok true =>
    let (r, y, c) ← answered SPRAY x n parent p children
    match r with
    | .Err e => ok (.Err e, y, c)
    | .Ok _ => ok (.Ok true, y, c)

theorem back_eq {x : State} (ack : (∃ h, p.kind = .TcpAck h) ∨ ∃ h, p.kind = .TcpSackAck h) :
    scalar.host.TransitionState.try_sack_arrival S x n parent p children = back S x n parent p children := by
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  dsimp only at ack
  unfold scalar.host.TransitionState.try_sack_arrival back answered heard
  rcases ack with ⟨h, rfl⟩ | ⟨h, rfl⟩
  all_goals
    refine congrArg (Std.bind _) (funext fun r => ?_)
    rcases r with (_ | _) | e
    · forms
    · forms
      cases ecn
      · forms; simp only [Std.bind_assoc]
        refine congrArg (Std.bind _) (funext fun r => ?_)
        obtain ⟨_ | _, _⟩ := r <;> forms
        simp only [Std.bind_assoc]
        refine congrArg (Std.bind _) (funext fun r => ?_)
        rcases r with (_ | _) | _ <;> forms <;> try rfl
        all_goals
          refine congrArg (Std.bind _) (funext fun r => ?_)
          obtain ⟨_ | _, _⟩ := r <;> forms
      · forms; simp only [Std.bind_assoc]
        refine congrArg (Std.bind _) (funext fun r => ?_)
        obtain ⟨_ | _, _⟩ := r <;> forms
        simp only [Std.bind_assoc]
        refine congrArg (Std.bind _) (funext fun r => ?_)
        obtain ⟨_ | _, _⟩ := r <;> forms
        simp only [Std.bind_assoc]
        refine congrArg (Std.bind _) (funext fun r => ?_)
        rcases r with (_ | _) | _ <;> forms <;> try rfl
        all_goals
          refine congrArg (Std.bind _) (funext fun r => ?_)
          obtain ⟨_ | _, _⟩ := r <;> forms
    · forms

/-- A host finds a sender only for a flow that starts there. -/
theorem position_owned {x z : State} {flow i} (T : Twin n A o g l) (same' : x.hosts = l.hosts) (mine : x.local_node = some n)
    (find : scalar.TransitionState.source_position x n flow = ok (.Ok (some i), z)) : owns o.1.image n flow = true := by
  unfold scalar.TransitionState.source_position at find
  obtain ⟨r, slot, find⟩ := bound find
  rw [show scalar.TransitionState.local_state_slot x n = ok (.Ok 0#usize) by unfold scalar.TransitionState.local_state_slot; rw [mine, local_slot_self]] at slot
  cases same slot
  forms at find
  obtain ⟨⟨_ | ⟨s, i⟩, b⟩, lent, find⟩ := bound find
  · cases same find
  obtain ⟨⟨parts, _⟩, open', find⟩ := bound find
  cases same open'
  obtain ⟨⟨o', j⟩, first, find⟩ := bound find
  cases same find
  exact owned T (HostArm.entered (same' ▸ lent)) first

/-- A step of a sender with SACK succeeds only at the host where the flow starts. -/
theorem step_owned {x y : State} {flow now input a} (T : Twin n A o g l) (same' : x.hosts = l.hosts) (mine : x.local_node = some n)
    (run : scalar.sack.TransitionState.sack_step x n flow now input = ok (.Ok a, y)) : owns o.1.image n flow = true := by
  unfold scalar.sack.TransitionState.sack_step at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r, z⟩, find, run⟩ := bound run
  rcases r with v | e <;> forms at run
  swap
  · cases same run
  cases v with
  | none =>
    simp only [core.option.Option.ok_or, bind_ok] at run; forms at run
    cases same run
  | some p => exact position_owned T same' mine find

/-- So does a step of a sender with BBR. -/
theorem bbr_step_owned {x y : State} {flow now input a} (T : Twin n A o g l) (same' : x.hosts = l.hosts) (mine : x.local_node = some n)
    (run : scalar.host.bbr.TransitionState.bbr_step x n flow now input = ok (.Ok a, y)) : owns o.1.image n flow = true := by
  unfold scalar.host.bbr.TransitionState.bbr_step at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r, z⟩, find, run⟩ := bound run
  rcases r with v | e <;> forms at run
  swap
  · cases same run
  cases v with
  | none => cases same run
  | some p => exact position_owned T same' mine find

@[agree] theorem answered_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (answered S g n parent p children) (answered S l n parent p children) := by
  have main : (S = false ∨ owns o.1.image n p.flow = true) → Agree (Step fun _ _ x y => Alongside n A o x y) (answered S g n parent p children) (answered S l n parent p children) := fun own => by
    unfold answered heard
    walk
    exact out
  cases S with
  | false => exact main (.inl rfl)
  | true =>
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ one two _ _ e f
    cases e; cases f
    refine main (.inr ?_) _ _ one two _ _ rfl rfl
    clear main one
    unfold answered at two
    obtain ⟨⟨_ | _, z⟩, note, two⟩ := bound two <;> forms at two
    swap
    · cases same two
    have kept : z.hosts = l.hosts ∧ z.local_node = l.local_node ∧ z.packets = l.packets := by
      split at note
      · obtain ⟨⟨_, rfl⟩, -⟩ := HostArm.path_noted note; exact ⟨rfl, rfl, rfl⟩
      · cases same note; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨⟨_ | _, u⟩, ends, two⟩ := bound two <;> forms at two
    swap
    · cases same two
    obtain ⟨⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, -⟩ := HostReply.delivered (.inr rfl) (kept.2.2 ▸ T.lstore) ends
    unfold heard at two
    obtain ⟨(_ | _) | _, _, two⟩ := bound two <;> forms at two
    · unfold scalar.host.TransitionState.host_sack_ack at two
      obtain ⟨⟨_ | _, w⟩, step, two⟩ := bound two <;> forms at two
      · exact step_owned T (by exact kept.1) (by exact kept.2.1.trans T.mine) step
      · cases same two
    · unfold scalar.host.bbr.TransitionState.host_bbr_ack at two
      obtain ⟨⟨_ | _, w⟩, step, two⟩ := bound two <;> forms at two
      · exact bbr_step_owned T (by exact kept.1) (by exact kept.2.1.trans T.mine) step
      · cases same two
    · cases same two

/-- A host with SACK handles the packets of its flows with SACK, and leaves the others. -/
@[agree] theorem try_sack_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun a b x y => a = b ∧ (a = true ∧ Alongside n A o x y ∨ a = false ∧ x = (g, children) ∧ y = (l, children)))
      (scalar.host.TransitionState.try_sack_arrival S g n parent p children) (scalar.host.TransitionState.try_sack_arrival S l n parent p children) := by
  by_cases ack : (∃ h, p.kind = .TcpAck h) ∨ ∃ h, p.kind = .TcpSackAck h
  · rw [back_eq ack, back_eq ack]
    unfold back
    walk
    rename_i b
    cases b <;> walk
  · obtain ⟨id, flow, size, ecn, kind⟩ := p
    unfold scalar.host.TransitionState.try_sack_arrival
    cases kind <;> first | exact (ack (.inl ⟨_, rfl⟩)).elim | exact (ack (.inr ⟨_, rfl⟩)).elim | walk

/-! ## Packets that a switch cut -/

/-- The answer to the header changes no queue. -/
theorem trimmed_queue {s s' : image.HostState} {at' count header a} (run : scalar.selective.trimmed_reply s at' count p header = ok (a, s')) : s'.queue = s.queue := by
  unfold scalar.selective.trimmed_reply at run
  cases has : s.roce_selective with
  | none => rw [has] at run; cases same run; rfl
  | some sel =>
  rw [has] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => cases same run; rfl
  | some position =>
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨a, _, run⟩ := bound run
  cases a with
  | Invalid => cases same run; rfl
  | Silent => cases same run; rfl
  | Nack h =>
  obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
  dsimp only [uncurry] at run
  cases r with
  | Err e => obtain ⟨_, branch, run⟩ := bound run; cases same branch; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl
  | Ok v =>
  obtain ⟨_, branch, run⟩ := bound run
  cases same branch
  dsimp only at run
  obtain ⟨b, _, run⟩ := bound run
  split at run <;> (cases same run; rfl)

/-- The header of a packet that a switch cut arrives at a host. -/
@[agree] theorem cut_arrival_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_trimmed S g n parent p header children) (scalar.host.TransitionState.host_trimmed S l n parent p header children) := by
  unfold scalar.host.TransitionState.host_trimmed
  walk
  · exact trimmed_queue ‹_›
  · apply Borrow.out (out := out)
    · assumption
    · rfl
    · rfl
    · exact trimmed_queue ‹_›

/-- Whether a refusal blames the path. -/
@[agree] theorem blame_agree {flow header} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ (∀ q, q ∉ waiting l → q ∉ waiting y) ∧ y.packets = l.packets)
      (scalar.host.TransitionState.trim_blame g n flow header) (scalar.host.TransitionState.trim_blame l n flow header) := by
  unfold scalar.host.TransitionState.trim_blame
  walk
  dsimp only
  apply Borrow.out (out := by assumption)
  · assumption
  · rfl
  · exact ⟨_, rfl⟩
  · rfl

end LocalProof
