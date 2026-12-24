import Proof.Local.Barrier
import Proof.Hpcc.Admit

/-! # The records on their way are those in the outboxes

`Manifest net W ms` says that the messages `ms` have the records `W` that are on their way, each record once. A call that sends a record adds
one message (`Manifest.mails`). At the barrier the owner of an LP installs the record of one message after the other. It may do so in any order
(`Manifest.perm`), and `Part.receives` is one such step. When no message is left, no record is on its way (`Manifest.over`). -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

abbrev Message := scalar.hpcc.OutboundHpccInt

variable {net : image.SimulationImage} {W W' W₁ W₂ : Way} {g k l l' : State} {n t t' : Node} {m : Message} {ms ms' new : List Message} {p p' : Packet} {r r' : hpcc.HpccPacketInt}

/-- The records of these messages can arrive one after the other, and then none is on its way. -/
inductive Manifest (net : image.SimulationImage) : Way → List Message → Prop
  | nil {V : Way} : (∀ i q, V.host i q = none) → (∀ i c q, V.port i c q = none) → Manifest net V []
  | cons {V V' : Way} {m : Message} {ms : List Message} {t : Node} : t ∈ net.nodes.val → t.id = m.target → Lands net V t m.packet m.record V' → Manifest net V' ms → Manifest net V (m :: ms)

/-! ## The start of a run -/

/-- The validator accepted a table with this check, so its records are in the order of their packets. -/
theorem Sorted.checked {v : Telemetry} (run : validate.hpcc.live_int_is_sorted (alloc.vec.Vec.deref v) = ok true) : Sorted v.val := by
  obtain ⟨b, run', is⟩ := HpccProof.live_int_is_sorted_iff (alloc.vec.Vec.deref v)
  cases same (run.symm.trans run')
  exact sorted_iff.mpr (by simpa [alloc.vec.Vec.deref, Slice.from_val] using is.mp rfl)

/-- No record is on its way. The ports have the links that they have in `g`. -/
def Way.start (g : State) : Way := ⟨fun _ _ => none, fun i => ⟨fun _ _ => none, (g.switch_states.val[i]?).elim [] (·.queues.val.map (·.egress_link))⟩⟩

/-- **At the start of a run no record is on its way**, if each table is in order. From there on each call keeps the order. -/
theorem Ahead.start (hosts : ∀ s ∈ HostArm.states g.hosts, Sorted (linkRecords s.pfc)) (ports : ∀ s ∈ g.switch_states.val, ∀ q ∈ s.queues.val, Sorted (portRecords q.pfc)) :
    Ahead (Way.start g) g g := by
  refine ⟨⟨?_, fun i s h => ⟨hosts s (List.mem_of_getElem? h), nofun⟩, rfl, rfl⟩, ⟨rfl, fun i s s' h h' => ?_⟩, rfl⟩
  · apply List.ext_getElem?
    intro m
    rw [List.getElem?_mapIdx]
    cases (HostArm.states g.hosts)[m]? with
    | none => rfl
    | some s => simp only [Option.map_some, Way.start, link_none]
  · cases h.symm.trans h'
    refine ⟨s.queues, rfl, ?_, by simp only [Way.start, h, Option.elim_some], fun c u here => ⟨ports s (List.mem_of_getElem? h) u (List.mem_of_getElem? here), nofun⟩⟩
    apply List.ext_getElem?
    intro m
    rw [List.getElem?_mapIdx]
    cases s.queues.val[m]? with
    | none => rfl
    | some s => simp only [Option.map_some, Way.start, control_none]

theorem Manifest.start : Manifest net (Way.start g) [] := .nil (fun _ _ => rfl) fun _ _ _ => rfl

/-! ## One record less -/

def Way.offHost (W : Way) (i : Nat) (r : hpcc.HpccPacketInt) : Way := ⟨fun j => if j = i then without (W.host j) r else W.host j, W.port⟩
def Way.offPort (W : Way) (i c : Nat) (r : hpcc.HpccPacketInt) : Way :=
  ⟨W.host, fun j => ⟨fun d => if j = i ∧ d = c then without (W.port j d) r else W.port j d, (W.port j).links⟩⟩

theorem without_some {F : Moving} {q : Nat} {x : hpcc.HpccPacketInt} (h : without F r q = some x) : F q = some x ∧ q ≠ r.payload.val := by
  unfold without at h; split at h
  · cases h
  · exact ⟨h, ‹_›⟩
theorem without_keeps {F : Moving} {q : Nat} (h : q ≠ r.payload.val) : without F r q = F q := ite_eq_right h
theorem without_comm {F : Moving} : without (without F r) r' = without (without F r') r := funext fun q => by unfold without; split <;> split <;> rfl
theorem without_more {F : Moving} (h : F r.payload.val = none) : without (more F r) r = F := funext fun q => by
  unfold without more; split
  · rename_i eq; rw [eq, h]
  · rfl

theorem PortSet.same {a b : PortSet} (h : ∀ c, a.due c = b.due c) (l : a.links = b.links) : a = b := by
  cases a; cases b; cases l; congr; exact funext h
theorem Way.same {a b : Way} (h : ∀ i, a.host i = b.host i) (p : ∀ i c, (a.port i).due c = (b.port i).due c) (l : ∀ i, (a.port i).links = (b.port i).links) : a = b := by
  cases a; cases b; congr
  · exact funext h
  · exact funext fun i => PortSet.same (p i) (l i)

/-- Two records may arrive in the other order. -/
theorem Lands.swap (one : Lands net W t p r W₁) (two : Lands net W₁ t' p' r' W₂) : ∃ X, Lands net W t' p' r' X ∧ Lands net X t p r W₂ := by
  cases one with
  | host kind due =>
    cases two with
    | host kind' due' =>
      have was : W.host (home t').val r'.payload.val = some r' ∧ ¬((home t').val = (home t).val ∧ r'.payload.val = r.payload.val) := by
        dsimp only at due'; split at due'
        · have ⟨x, ne⟩ := without_some due'; exact ⟨x, fun h => ne h.2⟩
        · exact ⟨due', fun h => absurd h.1 ‹_›⟩
      refine ⟨W.offHost (home t').val r', .host kind' was.1, ?_⟩
      have eq : (⟨fun i => if i = (home t').val then without (if i = (home t).val then without (W.host i) r else W.host i) r' else if i = (home t).val then without (W.host i) r else W.host i, W.port⟩ : Way)
          = (W.offHost (home t').val r').offHost (home t).val r := Way.same (fun i => by
        simp only [Way.offHost]; split <;> split <;> first | rfl | exact without_comm) (fun _ _ => rfl) fun _ => rfl
      rw [eq]
      refine .host kind ?_
      show (if (home t).val = (home t').val then without (W.host (home t).val) r' else W.host (home t).val) r.payload.val = some r
      split
      · rw [without_keeps fun h => was.2 ⟨Eq.symm ‹_›, h.symm⟩]; exact due
      · exact due
    | switch kind' way due' => exact ⟨W.offPort _ _ r', .switch kind' way due', .host kind due⟩
  | @switch c kind way due =>
    cases two with
    | host kind' due' => exact ⟨W.offHost _ r', .host kind' due', .switch kind way due⟩
    | @switch c' kind' way' due' =>
      have was : W.port (home t').val c' r'.payload.val = some r' ∧ ¬(((home t').val = (home t).val ∧ c' = c) ∧ r'.payload.val = r.payload.val) := by
        change (if (home t').val = (home t).val ∧ c' = c then without (W.port (home t').val c') r else W.port (home t').val c') r'.payload.val = some r' at due'
        split at due'
        · have ⟨x, ne⟩ := without_some due'; exact ⟨x, fun h => ne h.2⟩
        · exact ⟨due', fun h => absurd h.1 ‹_›⟩
      refine ⟨W.offPort (home t').val c' r', .switch kind' way' was.1, ?_⟩
      have eq : ((W.offPort (home t).val c r).offPort (home t').val c' r') = (W.offPort (home t').val c' r').offPort (home t).val c r := Way.same (fun _ => rfl) (fun i d => by
        simp only [Way.offPort]; split <;> split <;> first | rfl | exact without_comm) fun _ => rfl
      change Lands net _ t p r ((W.offPort (home t).val c r).offPort (home t').val c' r')
      rw [eq]
      refine .switch kind way ?_
      show (if (home t).val = (home t').val ∧ c = c' then without (W.port (home t).val c) r' else W.port (home t).val c) r.payload.val = some r
      split
      · rename_i h
        rw [without_keeps fun e => was.2 ⟨⟨h.1.symm, h.2.symm⟩, e.symm⟩]; exact due
      · exact due

/-- The messages may come in any order. -/
theorem Manifest.perm (M : Manifest net W ms) (same : ms.Perm ms') : Manifest net W ms' := by
  induction same generalizing W with
  | nil => exact M
  | cons m _ ih => cases M with | cons mem named lands rest => exact .cons mem named lands (ih rest)
  | swap a b _ =>
    cases M with | cons mem named lands rest =>
    cases rest with | cons mem' named' lands' rest =>
    obtain ⟨X, one, two⟩ := lands.swap lands'
    exact .cons mem' named' one (.cons mem named two rest)
  | trans _ _ one two => exact two (one M)

/-! ## One record more -/

/-- The record that a call sends comes to the others. -/
theorem Manifest.mails (M : Manifest net W ms) (sent : Mails net W W' new) : Manifest net W' (new ++ ms) := by
  cases sent with
  | none => exact M
  | @one t m _ mem named _ posts =>
    cases posts with
    | host kind free =>
      refine .cons mem named (.host kind (by simp [more])) ?_
      refine Eq.rec (motive := fun X _ => Manifest net X ms) M (Way.same (fun i => ?_) (fun _ _ => rfl) fun _ => rfl)
      dsimp only; split
      · rename_i h; rw [h, without_more free]
      · rfl
    | @switch c kind way free =>
      refine .cons mem named (.switch (c := c) kind way (by simp [more])) ?_
      refine Eq.rec (motive := fun X _ => Manifest net X ms) M (Way.same (fun _ => rfl) (fun i d => ?_) fun _ => rfl)
      dsimp only; split
      · rename_i h; rw [h.1, h.2, without_more free]
      · rfl

/-- The port does not depend on the congestion bit. -/
theorem Outlet.near {ls c} (h : Near p p') (way : Outlet net ls t p c) : Outlet net ls t p' c := by
  obtain ⟨_, rfl, _⟩ := h
  exact way

theorem Lands.near (h : Near p p') (lands : Lands net W t p r W') : Lands net W t p' r W' := by
  cases lands with
  | host kind due => exact .host kind due
  | switch kind way due => exact .switch kind (way.near h) due

/-- The descriptors in the messages may differ in the congestion bit. -/
theorem Manifest.near (M : Manifest net W ms) (all : List.Forall₂ (fun a b => b.target = a.target ∧ b.record = a.record ∧ Near a.packet b.packet) ms ms') : Manifest net W ms' := by
  induction all generalizing W with
  | nil => exact M
  | cons h _ ih => cases M with | cons mem named lands rest => exact .cons mem (named.trans h.1.symm) (h.2.1 ▸ lands.near h.2.2) (ih rest)

/-! ## What is on its way -/

/-- **A record on its way to a host is in a message for it.** -/
theorem Manifest.host (M : Manifest net W ms) {i q : Nat} (due : W.host i q = some r) :
    ∃ m ∈ ms, m.record = r ∧ r.payload.val = q ∧ ∃ t ∈ net.nodes.val, t.id = m.target ∧ t.kind = .Host ∧ (home t).val = i := by
  induction M with
  | nil no _ => rw [no] at due; cases due
  | @cons W W' m ms t mem named lands _ ih =>
    cases lands with
    | switch => obtain ⟨m, mem', rest⟩ := ih due; exact ⟨m, .tail _ mem', rest⟩
    | host kind here =>
      by_cases h : i = (home t).val ∧ q = m.record.payload.val
      · obtain ⟨rfl, rfl⟩ := h
        cases due.symm.trans here
        exact ⟨m, .head _, rfl, rfl, t, mem, named, kind, rfl⟩
      · obtain ⟨m, mem', rest⟩ := ih (by
          dsimp only; split
          · rw [without_keeps fun e => h ⟨‹_›, e⟩]; exact due
          · exact due)
        exact ⟨m, .tail _ mem', rest⟩

/-- **A record on its way to a switch is in a message for it.** -/
theorem Manifest.port (M : Manifest net W ms) {i c q : Nat} (due : W.port i c q = some r) :
    ∃ m ∈ ms, m.record = r ∧ r.payload.val = q ∧ ∃ t ∈ net.nodes.val, t.id = m.target ∧ t.kind = .Switch ∧ (home t).val = i := by
  induction M with
  | nil _ no => rw [no] at due; cases due
  | @cons W W' m ms t mem named lands _ ih =>
    cases lands with
    | host => obtain ⟨m, mem', rest⟩ := ih due; exact ⟨m, .tail _ mem', rest⟩
    | @switch d kind _ here =>
      by_cases h : (i = (home t).val ∧ c = d) ∧ q = m.record.payload.val
      · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases due.symm.trans here
        exact ⟨m, .head _, rfl, rfl, t, mem, named, kind, rfl⟩
      · obtain ⟨m, mem', rest⟩ := ih (by
          show (if i = (home t).val ∧ c = d then without (W.port i c) m.record else W.port i c) q = some r
          split
          · rw [without_keeps fun e => h ⟨‹_›, e⟩]; exact due
          · exact due)
        exact ⟨m, .tail _ mem', rest⟩

/-! ## One step of the barrier -/

/-- The installation returned, so the worker has the state of its LP. -/
theorem install_seated {packet : Packet} {rec : hpcc.HpccPacketInt} (mine : l.local_node = some n) (run : scalar.TransitionState.install_hpcc_int_at l n packet rec = ok (.Ok (), l')) :
    (n.kind = .Host → seats l.hosts 0 ≠ none) ∧ (n.kind = .Switch → vec l.switch_states 0 ≠ none) := by
  unfold scalar.TransitionState.install_hpcc_int_at at run
  obtain ⟨slot, place, run⟩ := bound run
  unfold scalar.TransitionState.local_state_slot at place
  rw [mine, local_slot_self] at place
  cases same place
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  constructor <;> intro kind <;> simp only [kind] at run
  · obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run
    | some pair =>
      obtain ⟨s, j⟩ := pair
      rw [show (0 : Nat) = (0#usize).val from rfl, seat_entered (HostArm.entered enter)]; nofun
  · obtain ⟨way, _, run⟩ := bound run
    cases way with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok way =>
      simp only [bind_ok] at run
      obtain ⟨⟨s, back⟩, lend, _⟩ := bound run
      have := (mut_get lend).1
      unfold vec
      rw [show (0 : Nat) = (0#usize).val from rfl, this]; nofun

/-- **One step of the barrier.** The worker of `n` installs the record of a message for `n`. Its state is then its part of the serial state
    without the records of the other messages, and so is the state of each other worker. The message may come at any place in the list. -/
theorem Part.receives (P : Part n k l) (X : Ahead W g k) (M : Manifest g.image W ms) (plain : g.image.spray = none) (split : ms.Perm (m :: ms'))
    (mine : ∀ t ∈ g.image.nodes.val, t.id = m.target → t = n) (run : scalar.TransitionState.install_hpcc_int_at l n m.packet m.record = ok (.Ok (), l')) :
    ∃ W' k', Ahead W' g k' ∧ Part n k' l' ∧ Manifest g.image W' ms' ∧ ∀ o j, Apart n o → Part o k j → Part o k' j := by
  cases M.perm split with | @cons _ W' _ _ t mem named lands rest =>
  obtain rfl := mine t mem named
  have ⟨seated, placed⟩ := install_seated P.mine run
  obtain ⟨k', Y, Q⟩ := P.lands X lands plain seated placed run
  refine ⟨W', k', Y, Q, rest, fun o j apart R => R.aside X Y (fun kind => ?_) fun kind => ?_⟩
  · cases lands with
    | host kind' => exact ite_eq_right (Ne.symm (apart.2 (kind'.trans kind.symm)))
    | switch => rfl
  · cases lands with
    | host => rfl
    | switch kind' =>
      exact PortSet.same (fun d => ite_eq_right fun h => apart.2 (kind'.trans kind.symm) h.1.symm) rfl

/-- **The end of the barrier.** Without a message no record is on its way, and the state of each worker is its part of the serial state itself. -/
theorem Manifest.over (M : Manifest g.image W []) (X : Ahead W g k) (P : Part n k l) : Part n g l := by
  cases M with | nil host port => exact P.landed X (fun _ q => host _ q) fun _ c q => port _ c q

end LocalProof
