import Proof.Local.Ahead
import Proof.Dispatch.SackHostSend

/-! # A reply's option row moves to the next LP last

The start of a transmission of a TCP SACK or Falcon extended ACK moves its row to the next LP. The serial engine does this in the
call that starts the transmission, before the call takes its sequence numbers. A worker sends the blocks with the event, after the
call. This file shows that the serial engine could also move the blocks last: the rest of the call neither reads nor writes them. So
a serial start is a start that keeps the blocks, and then a handover of the blocks.

`Later h w ps os x y`: `y` is the state `x` after a change that writes no table of blocks. It changes each host with `h`, each switch
with `w`, and stores the packets `ps`. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.HostArm (states indices tabled layout Entered entered swiftTables)
open DispatchProof.HostArm.SackTable (carries Pass)

theorem store_same {a b : scalar.HostStore} (lay : layout a = layout b) (held : states a = states b) : a = b := by
  have one := congrArg Prod.fst lay
  have form := congrArg Prod.snd lay
  clear lay
  dsimp only [layout, tabled] at one form
  cases a <;> cases b <;> simp only [states, indices, swiftTables, Prod.mk.injEq, reduceCtorEq, and_true, and_false, false_and, List.cons.injEq,
    Option.some.injEq, List.nil_eq, List.cons_ne_nil, List.ne_cons_self, true_and] at one form held <;> try trivial
  · rename_i e e'; cases e; cases e'; simp_all
  · rename_i t t'; cases t; cases t'
    simp only [scalar.HostStore.Table.injEq, scalar.HostTables.mk.injEq]
    exact ⟨alloc.vec.Vec.ext _ _ held, alloc.vec.Vec.ext _ _ one⟩
  · rename_i e e'; obtain ⟨⟨_, _⟩, _⟩ := e; obtain ⟨⟨_, _⟩, _⟩ := e'; simp_all
  · rename_i t t'; obtain ⟨⟨_, _⟩, _⟩ := t; obtain ⟨⟨_, _⟩, _⟩ := t'
    simp only [scalar.HostStore.TableSwift.injEq, scalar.SwiftHostTables.mk.injEq, scalar.HostTables.mk.injEq]
    exact ⟨⟨alloc.vec.Vec.ext _ _ held, alloc.vec.Vec.ext _ _ one⟩, alloc.vec.Vec.ext _ _ form⟩

abbrev Observed := alloc.collections.btree.map.BTreeMap event.PayloadId Packet alloc.alloc.Global

structure Later (h : Nat → image.HostState → image.HostState) (w : Nat → image.SwitchState → image.SwitchState) (ps : Packets) (os : Observed) (x y : State) : Prop where
  rest : y = { x with hosts := y.hosts, switch_states := y.switch_states, packets := ps, observed_packets := os }
  rows : states y.hosts = (states x.hosts).mapIdx h
  laid : layout y.hosts = layout x.hosts
  ports : y.switch_states.val = x.switch_states.val.mapIdx w

/-- The change writes no table of blocks at a host. -/
def HostQuiet (h : Nat → image.HostState → image.HostState) : Prop :=
  ∀ i s, (h i s).tcp_receivers = s.tcp_receivers ∧
    (∀ t, h i { s with tcp_receivers := t } = { h i s with tcp_receivers := t }) ∧
    (h i s).swift_receivers = s.swift_receivers ∧
    ∀ t, h i { s with swift_receivers := t } = { h i s with swift_receivers := t }

/-- The change writes no table of blocks at a switch. The first port of a switch has the table. -/
def PortQuiet (w : Nat → image.SwitchState → image.SwitchState) : Prop :=
  ∀ i s q b p, alloc.vec.Vec.index_mut one s.queues 0#usize = ok (q, b) → q.pfc = some (.Sack p) →
    ∃ q' b' p', alloc.vec.Vec.index_mut one (w i s).queues 0#usize = ok (q', b') ∧ q'.pfc = some (.Sack p') ∧ p'.live = p.live ∧
      ∀ t, w i { s with queues := b { q with pfc := some (.Sack { p with live := t }) } } =
        { w i s with queues := b' { q' with pfc := some (.Sack { p' with live := t }) } }

/-- Carries out the matches whose value is known, in `run` and in the goal. -/
macro "opens" " at " h:ident : tactic => `(tactic| ((try dsimp only [uncurry] at $h:ident); try dsimp only [uncurry]))

variable {bit : Bool} {h : Nat → image.HostState → image.HostState} {w : Nat → image.SwitchState → image.SwitchState} {ps : Packets} {os : Observed} {x y y' z : State} {n m : Node}

theorem Later.unique (a : Later h w ps os x y) (b : Later h w ps os x y') : y = y' := by
  have hosts := store_same (a.laid.trans b.laid.symm) (a.rows.trans b.rows.symm)
  have switches : y.switch_states = y'.switch_states := alloc.vec.Vec.ext _ _ (a.ports.trans b.ports.symm)
  rw [a.rest, b.rest, hosts, switches]

theorem entry_at {hs : scalar.HostStore} {i : Usize} {s j} (here : (states hs)[i.val]? = some s) (slot : (indices hs)[i.val]? = some j) :
    ∃ b, scalar.HostStore.entry_mut hs i = ok (some (s, j), b) := by
  obtain ⟨o, b, run, no⟩ := entry_returns hs i
  cases o with
  | none => rcases no rfl with h | h
            · cases here.symm.trans h
            · cases slot.symm.trans h
  | some a =>
    obtain ⟨s', j'⟩ := a
    have E := entered run
    cases here.symm.trans E.state
    cases slot.symm.trans E.index
    exact ⟨b, run⟩

theorem mapped_set {α : Type} (f : Nat → α → α) (l : List α) (i : Nat) (a : α) : (l.set i a).mapIdx f = (l.mapIdx f).set i (f i a) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  split
  · subst_vars; split <;> simp_all
  · simp

/-- **The table of blocks at an LP is the same before and after the change**, and a write to it goes the same way. -/
theorem Later.live {t b} (L : Later h w ps os x y) (hq : HostQuiet h) (wq : PortQuiet w) (run : scalar.sack.TransitionState.live_sack x m bit = ok (.Ok t, b)) :
    ∃ b', scalar.sack.TransitionState.live_sack y m bit = ok (.Ok t, b') ∧ ∀ t', Later h w ps os (b (.Ok t')) (b' (.Ok t')) := by
  have slots : scalar.TransitionState.local_state_slot y m = scalar.TransitionState.local_state_slot x m := by rw [L.rest]; rfl
  unfold scalar.sack.TransitionState.live_sack at run ⊢
  rw [slots]
  obtain ⟨r, slot, run⟩ := bound run
  rw [slot, bind_ok]
  cases r with
  | Err e => cases same run
  | Ok k =>
  cases kind : m.kind with
  | Host =>
    rw [kind] at run
    opens at run
    obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run
    | some p =>
    obtain ⟨s, i⟩ := p
    have E := entered lent
    obtain ⟨back', lent'⟩ := entry_at (hs := y.hosts) (i := k) (s := h k.val s) (j := i) (by rw [L.rows, List.getElem?_mapIdx, E.state]; rfl)
      (by rw [HostArm.layout_indices L.laid]; exact E.index)
    have E' := entered lent'
    rw [lent', bind_ok]
    opens at run
    cases bit with
    | true =>
      simp only [ite_true] at run ⊢
      obtain ⟨⟨o, put⟩, loan, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      unfold image.HostState.falcon_mut at loan ⊢
      rcases port : s.swift_receivers with _ | ⟨rows, _ | fh⟩ <;> rw [port] at loan <;> cases same loan
      rw [(hq _ s).2.2.1, port]
      simp only [bind_ok, uncurry]
      refine ⟨_, rfl, fun t' => ⟨?_, ?_, ?_, L.ports⟩⟩
      · dsimp only; rw [L.rest]
      · dsimp only; rw [E'.stored, E.stored, L.rows, mapped_set]
        exact congrArg (List.set _ _) ((hq _ s).2.2.2 _).symm
      · dsimp only; rw [E'.kept, E.kept]; exact L.laid
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run ⊢
      rw [(hq _ s).1]
      obtain ⟨⟨o, put⟩, sack, run⟩ := bound run
      rw [sack, bind_ok]
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      refine ⟨_, rfl, fun t' => ⟨?_, ?_, ?_, L.ports⟩⟩
      · dsimp only; rw [L.rest]
      · dsimp only; rw [E'.stored, E.stored, L.rows, mapped_set]; exact congrArg (List.set _ _) ((hq _ s).2.1 _).symm
      · dsimp only; rw [E'.kept, E.kept]; exact L.laid
  | Switch =>
    rw [kind] at run
    opens at run
    obtain ⟨⟨s, back⟩, lent, run⟩ := bound run
    obtain ⟨here, write⟩ := SwitchArm.taken lent
    obtain ⟨back', lent'⟩ := mut_of (v := y.switch_states) (i := k) (x := w k.val s) (by rw [L.ports, List.getElem?_mapIdx, here]; rfl)
    obtain ⟨-, write'⟩ := SwitchArm.taken lent'
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) y.switch_states k = _ from lent', bind_ok]
    opens at run
    obtain ⟨⟨q, bq⟩, first, run⟩ := bound run
    opens at run
    cases control : q.pfc with
    | none => rw [control] at run; obtain ⟨_, _, run⟩ := bound run; cases same run
    | some c =>
    rw [control] at run
    cases c with
    | Sack p =>
      obtain ⟨q', bq', p', first', control', live, writes⟩ := wq k.val s q bq p first control
      cases same run
      rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) (w k.val s).queues 0#usize = _ from first', bind_ok]
      dsimp only [uncurry]
      rw [control']
      dsimp only
      rw [live]
      refine ⟨_, rfl, fun t' => ⟨?_, L.rows, L.laid, ?_⟩⟩
      · dsimp only; rw [L.rest]
      · dsimp only; rw [write', write, L.ports, mapped_set, writes]
    | _ => obtain ⟨_, _, run⟩ := bound run; cases same run

theorem Later.take {id row} (L : Later h w ps os x y) (hq : HostQuiet h) (wq : PortQuiet w) (run : scalar.sack.TransitionState.take_sack x m id bit = ok (.Ok row, z)) :
    ∃ z', scalar.sack.TransitionState.take_sack y m id bit = ok (.Ok row, z') ∧ Later h w ps os z z' := by
  unfold scalar.sack.TransitionState.take_sack at run ⊢
  obtain ⟨⟨r, b⟩, live, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok t =>
  obtain ⟨b', live', later⟩ := L.live hq wq live
  rw [live', bind_ok]
  opens at run
  obtain ⟨⟨o, t'⟩, remove, run⟩ := bound run
  opens at run
  obtain ⟨r, some', run⟩ := bound run
  rw [remove, bind_ok]
  dsimp only [uncurry]
  rw [some', bind_ok]
  cases same run
  exact ⟨_, rfl, later _⟩

theorem Later.put {id row} (L : Later h w ps os x y) (hq : HostQuiet h) (wq : PortQuiet w) (run : scalar.sack.TransitionState.put_sack x m id row = ok (.Ok (), z)) :
    ∃ z', scalar.sack.TransitionState.put_sack y m id row = ok (.Ok (), z') ∧ Later h w ps os z z' := by
  unfold scalar.sack.TransitionState.put_sack at run ⊢
  obtain ⟨_, flag, run⟩ := bound run
  rw [flag, bind_ok]
  obtain ⟨⟨r, b⟩, live, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok t =>
  obtain ⟨b', live', later⟩ := L.live hq wq live
  rw [live', bind_ok]
  opens at run
  obtain ⟨⟨o, t'⟩, insert, run⟩ := bound run
  rw [insert, bind_ok]
  cases o with
  | some _ => cases same run
  | none => cases same run; exact ⟨_, rfl, later _⟩

/-- **A handover goes the same way after the change.** -/
theorem Later.forward {target packet} (L : Later h w ps os x y) (hq : HostQuiet h) (wq : PortQuiet w) (run : scalar.sack.TransitionState.forward_sack x n target packet = ok (.Ok (), z)) :
    ∃ z', scalar.sack.TransitionState.forward_sack y n target packet = ok (.Ok (), z') ∧ Later h w ps os z z' := by
  have mine : y.local_node = x.local_node := by rw [L.rest]
  have nodes : ∀ {u v : State} {i}, v.image = u.image → scalar.TransitionState.node v i = scalar.TransitionState.node u i := fun e => by
    unfold scalar.TransitionState.node; rw [e]
  unfold scalar.sack.TransitionState.forward_sack at run ⊢
  rw [mine]
  opens at run
  split at run
  swap
  · cases same run; exact ⟨_, if_neg ‹_›, L⟩
  rw [if_pos ‹_›]
  cases target with
  | Err e => cases same run; exact ⟨_, rfl, L⟩
  | Ok next =>
  opens at run
  obtain ⟨_, flag, run⟩ := bound run
  rw [flag, bind_ok]
  obtain ⟨⟨r, x₁⟩, take, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok row =>
  obtain ⟨y₁, take', L₁⟩ := L.take hq wq take
  rw [take', bind_ok]
  opens at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  obtain ⟨r, look, run⟩ := bound run
  have net : y₁.image = x₁.image := by rw [L₁.rest]
  rw [nodes net, look, bind_ok]
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  simp only [bind_ok] at run ⊢
  obtain ⟨⟨r, x₂⟩, put, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  obtain ⟨y₂, put', L₂⟩ := L₁.put hq wq put
  rw [put', bind_ok]
  opens at run
  simp only [bind_ok] at run ⊢
  cases same run
  exact ⟨_, rfl, L₂⟩

/-! ## What a handover leaves as it was -/

/-- `c'` is the control `c` of a link with another table of blocks, or with the same. -/
def Relinked (c c' : Option image.SwitchLinkControl) : Prop := c' = c ∨ ∃ p t, c = some (.Sack p) ∧ c' = some (.Sack { p with live := t })

theorem Relinked.trans {a b c} (one : Relinked a b) (two : Relinked b c) : Relinked a c := by
  rcases one with rfl | ⟨p, t, rfl, rfl⟩
  · exact two
  rcases two with rfl | ⟨p', t', h, rfl⟩
  · exact .inr ⟨p, t, rfl, rfl⟩
  · cases h; exact .inr ⟨p, t', rfl, rfl⟩

/-- Handover can write the TCP table or the live reply map of a Falcon
    endpoint. The sender, receiver and even the presence of that endpoint
    stay the same. -/
abbrev ReplyRows := image.TcpReceivers × Option SwitchArm.ReplyTable

def reblock (s : image.HostState) (t : ReplyRows) : image.HostState :=
  { s with tcp_receivers := t.1, swift_receivers :=
    match t.2 with
    | none => s.swift_receivers
    | some table => s.swift_receivers.map fun r =>
        { r with falcon := r.falcon.map fun e => { e with live := table } } }

theorem reblock_twice (s : image.HostState) (t u : ReplyRows) :
    reblock (reblock s t) u = reblock s (u.1, u.2.or t.2) := by
  rcases s with ⟨⟩
  rcases t with ⟨_, _ | a⟩ <;> rcases u with ⟨_, _ | b⟩ <;> try rfl
  simp [reblock, Option.map_map, Function.comp_def]

/-- `y` is the state `x` with other tables of blocks. -/
structure Rowed (x y : State) : Prop where
  rest : y = { x with hosts := y.hosts, switch_states := y.switch_states }
  rows : ∀ (j : Nat) s', (states y.hosts)[j]? = some s' → ∃ (s : image.HostState) (t : ReplyRows), (states x.hosts)[j]? = some s ∧ s' = reblock s t
  many : (states y.hosts).length = (states x.hosts).length
  laid : layout y.hosts = layout x.hosts
  size : y.switch_states.val.length = x.switch_states.val.length
  ports : ∀ (j : Nat) s', y.switch_states.val[j]? = some s' → ∃ s : image.SwitchState, x.switch_states.val[j]? = some s ∧ s' = { s with queues := s'.queues } ∧
    s'.queues.val.length = s.queues.val.length ∧ ∀ (q : Nat) u', s'.queues.val[q]? = some u' → ∃ (u : image.SwitchQueueState) (c : Option image.SwitchLinkControl), s.queues.val[q]? = some u ∧ u' = { u with pfc := c } ∧ Relinked u.pfc c

theorem Rowed.refl (x : State) : Rowed x x :=
  ⟨rfl, fun _ s h => ⟨s, (s.tcp_receivers, none), h, rfl⟩, rfl, rfl, rfl, fun _ s h => ⟨s, h, rfl, rfl, fun _ u h => ⟨u, u.pfc, h, rfl, .inl rfl⟩⟩⟩

theorem Rowed.trans (one : Rowed x y) (two : Rowed y z) : Rowed x z where
  rest := by rw [two.rest, one.rest]
  rows := fun j s h => by
    obtain ⟨u, t, h₁, rfl⟩ := two.rows j s h
    obtain ⟨v, t', h₂, rfl⟩ := one.rows j u h₁
    exact ⟨v, _, h₂, reblock_twice ..⟩
  many := two.many.trans one.many
  laid := two.laid.trans one.laid
  size := two.size.trans one.size
  ports := fun j s h => by
    obtain ⟨a, h, e, l, all⟩ := two.ports j s h
    obtain ⟨b, h, e', l', all'⟩ := one.ports j a h
    refine ⟨b, h, by rw [e, e'], l.trans l', fun q u h => ?_⟩
    obtain ⟨v, c, h₁, rfl, r⟩ := all q u h
    obtain ⟨w, _, h₂, rfl, r'⟩ := all' q v h₁
    exact ⟨w, c, h₂, rfl, r'.trans r⟩

/-- A host differs only in its receivers. -/
theorem Rowed.host (R : Rowed x y) {j : Nat} {s : image.HostState} (here : (states x.hosts)[j]? = some s) : ∃ t : ReplyRows, (states y.hosts)[j]? = some (reblock s t) := by
  have inside := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨s', there⟩ : ∃ s', (states y.hosts)[j]? = some s' := ⟨_, List.getElem?_eq_getElem (R.many.symm ▸ inside)⟩
  obtain ⟨_, t, h, rfl⟩ := R.rows j s' there
  cases h.symm.trans here; exact ⟨t, there⟩

private theorem Rowed.write {slot s i back} (E : Entered x.hosts slot s i back) (t : ReplyRows) :
    Rowed x { x with hosts := back (some (reblock s t, i)) } := by
  refine { Rowed.refl x with rest := rfl, many := by dsimp only; rw [E.stored, List.length_set], laid := E.kept _, rows := fun j s' h => ?_ }
  dsimp only at h
  rw [E.stored, List.getElem?_set] at h
  split at h
  · subst_vars; split at h
    · cases h; exact ⟨s, t, E.state, rfl⟩
    · cases h
  · exact ⟨s', (s'.tcp_receivers, none), h, rfl⟩

theorem Rowed.live {t b} (run : scalar.sack.TransitionState.live_sack x m bit = ok (.Ok t, b)) (t') : Rowed x (b (.Ok t')) := by
  unfold scalar.sack.TransitionState.live_sack at run
  obtain ⟨r, slot, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok k =>
  cases kind : m.kind with
  | Host =>
    rw [kind] at run
    opens at run
    obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run
    | some p =>
    obtain ⟨s, i⟩ := p
    have E := entered lent
    opens at run
    cases bit with
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨o, put⟩, loan, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      unfold image.HostState.falcon_mut at loan
      rcases port : s.swift_receivers with _ | ⟨rows, _ | fh⟩ <;> rw [port] at loan <;> cases same loan
      have H := Rowed.write E (s.tcp_receivers, some t')
      simp only [reblock, port, Option.map_some] at H
      exact H
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨o, put⟩, sack, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      exact Rowed.write E (put (some { table with live := t' }), none)
  | Switch =>
    rw [kind] at run
    opens at run
    obtain ⟨⟨s, back⟩, lent, run⟩ := bound run
    obtain ⟨here, write⟩ := SwitchArm.taken lent
    opens at run
    obtain ⟨⟨q, bq⟩, first, run⟩ := bound run
    obtain ⟨here', write'⟩ := SwitchArm.taken first
    opens at run
    cases control : q.pfc with
    | none => rw [control] at run; obtain ⟨_, _, run⟩ := bound run; cases same run
    | some c =>
    rw [control] at run
    cases c with
    | Sack p =>
      cases same run
      refine { Rowed.refl x with rest := rfl, laid := rfl, size := by dsimp only; rw [write, List.length_set], ports := fun j s' h => ?_ }
      dsimp only at h
      rw [write, List.getElem?_set] at h
      split at h
      · subst_vars; split at h
        · cases h
          refine ⟨s, here, rfl, by dsimp only; rw [write', List.length_set], fun q' u' h => ?_⟩
          dsimp only at h
          rw [write', List.getElem?_set] at h
          split at h
          · subst_vars; split at h
            · cases h; exact ⟨q, _, here', rfl, .inr ⟨p, _, control, rfl⟩⟩
            · cases h
          · exact ⟨u', u'.pfc, h, rfl, .inl rfl⟩
        · cases h
      · exact ⟨s', h, rfl, rfl, fun _ u h => ⟨u, u.pfc, h, rfl, .inl rfl⟩⟩
    | _ => obtain ⟨_, _, run⟩ := bound run; cases same run

theorem Rowed.forward {target packet} (run : scalar.sack.TransitionState.forward_sack x n target packet = ok (.Ok (), z)) : Rowed x z := by
  have took : ∀ {x z m r bit}, scalar.sack.TransitionState.take_sack x m packet.id bit = ok (.Ok r, z) → Rowed x z := fun run => by
    unfold scalar.sack.TransitionState.take_sack at run
    obtain ⟨⟨r, b⟩, live, run⟩ := bound run
    cases r with
    | Err e => cases same run
    | Ok t =>
    opens at run
    obtain ⟨⟨o, t'⟩, remove, run⟩ := bound run
    obtain ⟨r, some', run⟩ := bound run
    cases same run; exact .live live _
  have put : ∀ {x z m r}, scalar.sack.TransitionState.put_sack x m packet.id r = ok (.Ok (), z) → Rowed x z := fun run => by
    unfold scalar.sack.TransitionState.put_sack at run
    obtain ⟨_, flag, run⟩ := bound run
    obtain ⟨⟨r, b⟩, live, run⟩ := bound run
    cases r with
    | Err e => cases same run
    | Ok t =>
    opens at run
    obtain ⟨⟨o, t'⟩, remove, run⟩ := bound run
    cases o <;> cases same run; exact .live live _
  unfold scalar.sack.TransitionState.forward_sack at run
  opens at run
  split at run
  swap
  · cases same run; exact .refl _
  cases target with
  | Err e => cases same run; exact .refl _
  | Ok next =>
  opens at run
  obtain ⟨_, flag, run⟩ := bound run
  obtain ⟨⟨r, x₁⟩, take, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok row =>
  opens at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  simp only [bind_ok] at run
  obtain ⟨⟨r, x₂⟩, place, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  opens at run
  simp only [bind_ok] at run
  cases same run
  exact (took take).trans (put place)

/-- `y` is the state `z` after a handover of the blocks of one packet that leaves `n`, if it has blocks. -/
def HandedOver (n : Node) (z y : State) : Prop := ∃ target packet, Pass z y n target packet

theorem HandedOver.none (n : Node) (z : State) : HandedOver n z z :=
  ⟨.Err (.UnknownPacket 0#u64), ⟨0#u64, 0#u64, 0#u64, false, .Data⟩, by simp [Pass, carries]⟩

/-- A worker hands nothing over: it sends the blocks with the event. -/
theorem HandedOver.local {k} (H : HandedOver n z y) (mine : z.local_node = some k) : y = z := by
  obtain ⟨target, packet, pass⟩ := H
  unfold Pass at pass
  split at pass
  · unfold scalar.sack.TransitionState.forward_sack at pass
    rw [mine] at pass
    exact (congrArg (·.2) (same pass)).symm
  · exact pass

/-- Some endpoint or port has a table for TCP blocks or Falcon bits. -/
def Tabled (x : State) : Prop :=
  (∃ s ∈ states x.hosts, (∃ t, s.tcp_receivers = .WithSack t) ∨
    ∃ rows e, s.swift_receivers = some ⟨rows, some e⟩) ∨
    ∃ s ∈ x.switch_states.val, ∃ q ∈ s.queues.val, ∃ p, q.pfc = some (.Sack p)

theorem Tabled.live {t b} (run : scalar.sack.TransitionState.live_sack x m bit = ok (.Ok t, b)) : Tabled x ∧ ∀ t', Tabled (b (.Ok t')) := by
  unfold scalar.sack.TransitionState.live_sack at run
  obtain ⟨r, slot, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok k =>
  cases kind : m.kind with
  | Host =>
    rw [kind] at run
    opens at run
    obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run
    | some p =>
    obtain ⟨s, i⟩ := p
    have E := entered lent
    opens at run
    cases bit with
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨o, put⟩, loan, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      unfold image.HostState.falcon_mut at loan
      rcases port : s.swift_receivers with _ | ⟨rows, _ | fh⟩ <;> rw [port] at loan <;> cases same loan
      refine ⟨.inl ⟨s, List.mem_of_getElem? E.state, .inr ⟨_, _, port⟩⟩, fun t' =>
        .inl ⟨{ s with swift_receivers := some ⟨rows, some { table with live := t' }⟩ }, ?_, .inr ⟨_, _, rfl⟩⟩⟩
      dsimp only; rw [E.stored]
      exact List.mem_set (List.getElem?_eq_some_iff.mp E.state).1 _
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨o, put⟩, sack, run⟩ := bound run
      cases o with
      | none => obtain ⟨_, _, run⟩ := bound run; cases same run
      | some table =>
      cases same run
      unfold image.TcpReceivers.sack_mut at sack
      cases tr : s.tcp_receivers with
      | Plain l => rw [tr] at sack; cases same sack
      | WithSack host =>
        rw [tr] at sack; cases same sack
        refine ⟨.inl ⟨s, List.mem_of_getElem? E.state, .inl ⟨_, tr⟩⟩, fun t' => .inl ⟨{ s with tcp_receivers := .WithSack { table with live := t' } }, ?_, .inl ⟨_, rfl⟩⟩⟩
        dsimp only; rw [E.stored]
        exact List.mem_set (List.getElem?_eq_some_iff.mp E.state).1 _
  | Switch =>
    rw [kind] at run
    opens at run
    obtain ⟨⟨s, back⟩, lent, run⟩ := bound run
    obtain ⟨here, write⟩ := SwitchArm.taken lent
    opens at run
    obtain ⟨⟨q, bq⟩, first, run⟩ := bound run
    obtain ⟨here', write'⟩ := SwitchArm.taken first
    opens at run
    cases control : q.pfc with
    | none => rw [control] at run; obtain ⟨_, _, run⟩ := bound run; cases same run
    | some c =>
    rw [control] at run
    cases c with
    | Sack p =>
      cases same run
      refine ⟨.inr ⟨s, List.mem_of_getElem? here, q, List.mem_of_getElem? here', p, control⟩, fun t' => .inr ⟨{ s with queues := bq { q with pfc := some (.Sack { p with live := t' }) } }, ?_, { q with pfc := some (.Sack { p with live := t' }) }, ?_, _, rfl⟩⟩
      · dsimp only; rw [write]; exact List.mem_set (List.getElem?_eq_some_iff.mp here).1 _
      · dsimp only; rw [write']; exact List.mem_set (List.getElem?_eq_some_iff.mp here').1 _
    | _ => obtain ⟨_, _, run⟩ := bound run; cases same run

/-- Without tables nothing is handed over. -/
theorem HandedOver.plain (H : HandedOver n z y) (none : ¬Tabled z) : y = z := by
  obtain ⟨target, packet, pass⟩ := H
  unfold Pass at pass
  split at pass
  swap
  · exact pass
  unfold scalar.sack.TransitionState.forward_sack at pass
  opens at pass
  split at pass
  swap
  · exact (congrArg (·.2) (same pass)).symm
  cases target with
  | Err e => exact (congrArg (·.2) (same pass)).symm
  | Ok next =>
  opens at pass
  obtain ⟨_, flag, pass⟩ := bound pass
  obtain ⟨⟨r, x₁⟩, take, pass⟩ := bound pass
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pass
  | Ok row =>
  unfold scalar.sack.TransitionState.take_sack at take
  obtain ⟨⟨r, b⟩, live, take⟩ := bound take
  cases r with
  | Err e => cases same take
  | Ok t => exact (none (Tabled.live live).1).elim

/-- The same, read from the state after the call. -/
theorem HandedOver.bare (H : HandedOver n z y) (none : ¬Tabled y) : y = z := by
  obtain ⟨target, packet, pass⟩ := H
  unfold Pass at pass
  split at pass
  swap
  · exact pass
  unfold scalar.sack.TransitionState.forward_sack at pass
  opens at pass
  split at pass
  swap
  · exact (congrArg (·.2) (same pass)).symm
  cases target with
  | Err e => exact (congrArg (·.2) (same pass)).symm
  | Ok next =>
  opens at pass
  obtain ⟨_, flag, pass⟩ := bound pass
  obtain ⟨⟨r, x₁⟩, take, pass⟩ := bound pass
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pass
  | Ok row =>
  opens at pass
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at pass
  obtain ⟨r, look, pass⟩ := bound pass
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pass
  | Ok d =>
  simp only [bind_ok] at pass
  obtain ⟨⟨r, x₂⟩, place, pass⟩ := bound pass
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pass
  | Ok u =>
  opens at pass
  simp only [bind_ok] at pass
  cases same pass
  unfold scalar.sack.TransitionState.put_sack at place
  obtain ⟨_, flag, place⟩ := bound place
  obtain ⟨⟨r, b⟩, live, place⟩ := bound place
  cases r with
  | Err e => cases same place
  | Ok t =>
  opens at place
  obtain ⟨⟨o, t'⟩, remove, place⟩ := bound place
  cases o <;> cases same place; exact (none ((Tabled.live live).2 _)).elim

theorem HandedOver.rowed (H : HandedOver n z y) : Rowed z y := by
  obtain ⟨target, packet, pass⟩ := H
  unfold Pass at pass
  split at pass
  · exact .forward pass
  · exact pass ▸ .refl _

/-- A stamp reads and writes only the table of packets and the recorded copies. -/
theorem stamp_apart {hs ss node p now} (run : scalar.host.TransitionState.stamp_swift_tx_ready { x with hosts := hs, switch_states := ss } node p now = ok (.Ok (), y)) :
    ∃ ps os, y = { x with hosts := hs, switch_states := ss, packets := ps, observed_packets := os } ∧
      scalar.host.TransitionState.stamp_swift_tx_ready x node p now = ok (.Ok (), { x with packets := ps, observed_packets := os }) := by
  unfold scalar.host.TransitionState.stamp_swift_tx_ready at run ⊢
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  dsimp only at read
  rw [read, bind_ok]
  opens at run
  cases o with
  | none => cases same run
  | some r =>
  dsimp only at run ⊢
  obtain ⟨⟨k, b⟩, sort, run⟩ := bound run
  rw [sort, bind_ok]
  opens at run
  cases b with
  | false => cases same run; exact ⟨_, _, rfl, rfl⟩
  | true =>
  simp only [ite_true] at run ⊢
  obtain ⟨⟨r, d⟩, stamp, run⟩ := bound run
  rw [stamp, bind_ok]
  opens at run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  obtain ⟨full, mode, run⟩ := bound run
  rw [mode, bind_ok]
  cases full with
  | false => cases same run; exact ⟨_, _, rfl, rfl⟩
  | true =>
  simp only [ite_true] at run ⊢
  obtain ⟨⟨o, back'⟩, seen, run⟩ := bound run
  rw [seen, bind_ok]
  opens at run
  cases o <;> (cases same run; exact ⟨_, _, rfl, rfl⟩)

/-- The stamp of a packet that leaves goes the same way before the handover. -/
theorem HandedOver.stamp {node p now y'} (H : HandedOver n z y) (run : scalar.host.TransitionState.stamp_swift_tx_ready y node p now = ok (.Ok (), y')) :
    ∃ z', scalar.host.TransitionState.stamp_swift_tx_ready z node p now = ok (.Ok (), z') ∧ HandedOver n z' y' := by
  have R := H.rowed
  obtain ⟨target, packet, pass⟩ := H
  rw [R.rest] at run
  obtain ⟨ps, os, rfl, before⟩ := stamp_apart run
  refine ⟨_, before, target, packet, ?_⟩
  unfold Pass at pass ⊢
  split at pass
  swap
  · simp only [*, Bool.false_eq_true, ite_false]
  simp only [*, ite_true]
  have L : ∀ x : State, Later (fun _ s => s) (fun _ s => s) ps os x { x with packets := ps, observed_packets := os } := fun x =>
    ⟨rfl, (List.mapIdx_eq_iff.mpr fun i => by simp).symm, rfl, (List.mapIdx_eq_iff.mpr fun i => by simp).symm⟩
  obtain ⟨z'', forward, L'⟩ := (L z).forward (fun _ _ => ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩) (fun _ s q b p at' is => ⟨q, b, p, at', is, rfl, fun _ => rfl⟩) pass
  rw [forward, L'.unique (L y)]
  exact congrArg (fun y : State => (ok (core.result.Result.Ok (), { y with packets := ps, observed_packets := os }) : Result (core.result.Result Unit scalar.ExecutionError × State))) R.rest

end LocalProof
