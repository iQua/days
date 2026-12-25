import Proof.Round.Horizon
import Proof.Local.SwiftCall

/-! # Each handler does the same at the worker

`Shipped.agree`: on a step of the shipped serial run, the call of the worker does what the serial call does, for each of the nine handlers. So the premises
of step 3 (`Proof/Local`) hold there. This file is about runs without HPCC and Swift; [Swifts.lean](Swifts.lean) and [Hpccs.lean](Hpccs.lean) are about the
others. One premise is open: `Pinned`, a fact about the start of the workers. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (states)
open DispatchProof.Completion (same)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows}
  {n : Node} {g l x y : State}

/-! ## The dispatcher -/

section
variable {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}
open DispatchProof.Sizes (Holds)

theorem launch_out {port p target} : Holds (scalar.switch.TransitionState.launch false x n parent port p target none) fun v => v.2.2 = none := by
  unfold scalar.switch.TransitionState.launch; dsimp only; unwind <;> rfl

theorem credit_out {port} : Holds (scalar.switch.TransitionState.switch_credit_tx_ready false S x n parent port children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  dsimp only
  unwind <;> first | rfl | exact launch_out _ ‹_›

attribute [local irreducible] scalar.switch.TransitionState.switch_credit_tx_ready scalar.switch.TransitionState.launch in
theorem switch_out : Holds (scalar.switch.TransitionState.switch_tx_ready_with false S x n parent children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  dsimp only
  unwind <;> first | rfl | exact credit_out | exact launch_out _ ‹_›

theorem send_out {target d} : Holds (scalar.host.TransitionState.send_host_int false x n target d none) fun v => v.2.2 = none := by
  unfold scalar.host.TransitionState.send_host_int
  unwind; rfl

theorem host_out : Holds (scalar.host.TransitionState.host_tx_ready false S x n parent children none) fun v => v.2.2.2 = none := by
  unfold scalar.host.TransitionState.host_tx_ready
  dsimp only
  unwind <;> first | rfl | exact send_out _ ‹_›

end

/-! ## The token of a queue pair -/

section
variable {S : Bool} {parent : event.Event} {children c : alloc.vec.Vec event.Event} {e : Entry}

/-- The host found the sender of this flow. -/
def Sends (g : State) (n : Node) (flow : event.FlowId) : Prop :=
  ∃ p v back, scalar.TransitionState.flow_source_mut g n flow = ok (.Ok (some (p, v)), back)

theorem expire_sends (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) (here : packets x parent.payload.val = some e)
    (run : scalar.host.timeout.TransitionState.host_roce_timeout x n parent children = ok (.Ok (), y, c)) : Sends x n e.descriptor.flow := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout at run
  obtain ⟨⟨done, _, _, _⟩, expire, run⟩ := Completion.bound run
  cases done with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  clear run
  unfold scalar.host.timeout.TransitionState.roce_expire at expire
  obtain ⟨d, read, expire⟩ := Completion.bound expire
  cases d with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at expire
  | Ok d =>
  obtain ⟨e', at', rfl⟩ := HostArm.packet_read inv read
  cases here.symm.trans at'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at expire
  obtain ⟨_, _, expire⟩ := Completion.bound expire
  obtain ⟨class', _, expire⟩ := Completion.bound expire
  cases class' with
  | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at expire
  | Ok _ =>
  simp only [bind_ok] at expire
  obtain ⟨⟨found, back⟩, lend, expire⟩ := Completion.bound expire
  rcases found with (_ | ⟨p, v⟩) | _
  · cases same expire
  · exact ⟨p, v, back, lend⟩
  · cases same expire

/-- **A timeout of a queue pair finds the sender at its host**, if it returns without an error. -/
theorem timeout_sends (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) (here : packets x parent.payload.val = some e) (token : e.descriptor.kind = .RocePacingTimer)
    (run : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S x n parent children = ok (.Ok (), y, c)) : Sends x n e.descriptor.flow := by
  have both : ∀ SELECTIVE, scalar.host.timeout.TransitionState.host_retransmission_timeout false S SELECTIVE x n parent children = ok (.Ok (), y, c) → Sends x n e.descriptor.flow := by
    intro SELECTIVE run
    rw [timeout_eq] at run
    obtain ⟨o, got, run⟩ := Completion.bound run
    cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ inv _).symm.trans got)
    have pair : paired (StoreProof.storeMap StoreProof.payloadOf x.packets parent.payload) = true := by
      simp only [packets, StoreProof.specOf, StoreProof.storeView_eq] at here
      obtain ⟨a, at', rfl⟩ := Option.map_eq_some_iff.mp here
      have kind : a.descriptor.kind = .RocePacingTimer := token
      rw [at']; simp [paired, kind]
    rw [pair, ite_eq_left rfl] at run
    cases SELECTIVE with
    | false => exact expire_sends inv here run
    | true =>
      simp only [ite_true] at run
      unfold scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective at run
      obtain ⟨d, read, run⟩ := Completion.bound run
      cases d with
      | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok d =>
      obtain ⟨e', at', rfl⟩ := HostArm.packet_read inv read
      cases here.symm.trans at'
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨found, back⟩, lend, run⟩ := Completion.bound run
      rcases found with (_ | ⟨p, v⟩) | _
      · cases same run
      · exact ⟨p, v, back, lend⟩
      · cases same run
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout scalar.host.timeout.TransitionState.host_retransmission_timeout_selective at run
  split at run <;> exact both _ run

end

/-! ## What the serial run knows before a step -/

theorem Part.lines_host (P : Part n g l) (host : n.kind = .Host) : waiting l = [] ∨ waiting l = lines g n := by
  unfold waiting
  cases h : seats l.hosts 0 with
  | none => exact .inl rfl
  | some s => refine .inr ?_; simp only [lines, host, seat_state (P.hosts s h), Option.elim_some]

theorem Part.lines_switch (P : Part n g l) (at' : n.kind = .Switch) : queued l = [] ∨ queued l = lines g n := by
  unfold queued
  cases h : vec l.switch_states 0 with
  | none => exact .inl rfl
  | some s => refine .inr ?_; simp only [lines, at', P.switches s h, Option.elim_some, LocalProof.lined]

section
variable (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val)
include E T member

/-- No packet waits twice at an LP. -/
theorem Shipped.once : (lines s.before n).Nodup := by
  have declared := E.declared T.sync member
  rw [(rowed T.sync declared).1]
  exact (List.nodup_append.mp (T.sync.valid.2.2.2.2.1.copies _ declared)).1

omit member in
theorem Shipped.settled' : Settled (Left r) s.before s.pending := by
  obtain ⟨q, R⟩ := T.queue
  exact T.pending ▸ E.settled T.sync R.machine

omit E member in
theorem Backed.due : project r.c.marks s.parent ∈ s.pending := T.pending ▸ T.least.1

/-- A packet that an event brings does not wait at the LP. -/
theorem Shipped.out (brings : Brings (Left r) (project r.c.marks s.parent)) : s.parent.payload.val ∉ lines s.before n := fun inside => by
  have := (E.settled' T).one s.parent.payload.val (.line n.id.val) (.way (project r.c.marks s.parent)) ⟨n, member, rfl, inside⟩ ⟨Backed.due T, brings, rfl⟩
  cases this

omit E member in
/-- What the serial engine knows about selective repeat at host `n`. -/
theorem Backed.chosen (host : n.kind = .Host) : LocalProof.Chosen n s.before := by
  have still := still_of T.sync
  constructor
  · intro on
    rw [still.flag, List.any_eq_true]
    simp only [selects, Bool.and_eq_true, still.image, Option.any_eq_true] at on
    obtain ⟨_, h, at', is⟩ := on
    exact ⟨h, List.mem_of_getElem? at', is⟩
  · intro off h at'
    have there := congrArg (·[n.state_slot.val]?) still.records
    simp only [HostArm.others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at there
    obtain ⟨h₀, at₀, eq⟩ := Option.map_eq_some_iff.mp there.symm
    simp only [selects, still.image, Bool.and_eq_false_iff] at off
    rcases off with no | none'
    · simp [hosts, host] at no
    · rw [show (home n).val = n.state_slot.val by simp [home], at₀] at none'
      have none' : h₀.roce_selective = none := by simpa using none'
      rw [none'] at eq
      simpa [HostArm.recorded] using eq.symm

omit T member in
/-- A flow starts at a host if and only if this host has its sender in the image. -/
theorem Shipped.placed {m : Node} (inside : m ∈ r.net.nodes.val) (host : m.kind = .Host) {h : image.HostState} (at' : r.net.host_states.val[m.state_slot.val]? = some h)
    {v : image.FlowGeneratorState} (mem : v ∈ h.generators.val) {k : Node} (host' : k.kind = .Host) : owns r.net k v.flow = decide (m.id = k.id) := by
  obtain ⟨f, listed, flow, source⟩ := E.shared.mapped.placed (descriptor m) (E.shared.declared m inside) (congrArg EventProof.role host) h at' v mem
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp listed
  have there' : r.net.flows.val[j]? = some f := by rw [← deref_val]; exact there
  have number := E.dense j f there'
  have less : j < r.net.flows.val.length := (List.getElem?_eq_some_iff.mp there').1
  have cast : (UScalar.cast .Usize v.flow : Usize).val = j := by
    rw [← flow, UScalar.cast_val_eq, number]
    exact Nat.mod_eq_of_lt (less.trans_le (by have := r.net.flows.property; scalar_tac))
  have fits' : LocalProof.fits v.flow = true := by rw [LocalProof.fits, cast, ← flow, number]; simp
  simp only [owns, LocalProof.hosts, host', fits', cast, there, Bool.true_and, Option.any_some]
  exact decide_eq_decide.mpr ⟨fun eq => UScalar.eq_of_val_eq (source.symm.trans (congrArg UScalar.val eq)), fun eq => UScalar.eq_of_val_eq (source.trans (congrArg UScalar.val eq))⟩

/-- The flow of each sender that the worker of a host has starts at this host. `alike`: the serial engine has the same senders there. -/
theorem Shipped.rooted (host : n.kind = .Host) (alike : ∀ h i, seats l.hosts 0 = some (h, i) → ∃ h', (HostArm.states s.before.hosts)[(home n).val]? = some h' ∧ h'.generators = h.generators) :
    Roots s.before.image n l.hosts := fun h i seat v inside => by
  have still := still_of T.sync
  obtain ⟨h', at', same⟩ := alike h i seat
  obtain ⟨h₀, there, v₀, mem, own⟩ := source_of still at' (same ▸ inside)
  rw [still.image, ← own, E.placed (still.image ▸ member) host (by rwa [show (home n).val = n.state_slot.val by simp [home]] at there) mem host]
  exact decide_eq_true rfl

theorem Shipped.roots (host : n.kind = .Host) (P : Part n s.before l) : Roots s.before.image n l.hosts :=
  E.rooted T member host fun h _ seat => ⟨h, seat_state (P.hosts _ seat), rfl⟩

end

/-! ## The premises that are left -/

/-- **A fact about the start of the workers.** The worker of a host pins the tokens of its queue pairs. In a run with spraying only hosts pin packets. -/
structure Pinned (r : Setting HeapT M A Y) (pin : Node → Nat → Prop) : Prop where
  tokens : ∀ n ∈ r.net.nodes.val, n.kind = .Host → ∀ h, r.net.host_states.val[n.state_slot.val]? = some h →
    ∀ v ∈ h.generators.val, ∀ q u, SwitchArm.content r.x₀ q = some u → Paces u.2.kind → u.2.flow = v.flow → pin n q
  hosts : r.SPRAY = true → ∀ n ∈ r.net.nodes.val, ∀ q, pin n q → n.kind = .Host

/-- What step 3 needs of one step if the run has spraying: `s` is the step, `n` its LP and `l` the state of the worker. -/
structure Steering (n : Node) (s : Step) (l : State) : Prop where
  wakes : s.parent.kind = .TxReady → Ready n nothing (s.before, l)
  lands : s.parent.kind = .RemoteArrival → n.kind = .Switch → Ready n (arrival s.parent.payload) (s.before, l)
  plain : s.parent.kind = .RemoteArrival → Plain s.before l s.parent.payload
  hears : s.before.spray ≠ none → ∀ kind, returned kind = false → Hears n s.before kind
  starts : s.parent.kind = .PacketArrival → n.kind = .Host → s.before.spray ≠ none → ∀ y, packets l s.parent.payload.val = some y → LocalProof.Starts n s.before.image y.descriptor
  bare : s.parent.kind = .PacingTimer → Carried s.before s.parent.payload s.parent.payload.val → picked s.before.spray s.parent.payload.val = none

theorem Steering.off (none' : s.before.spray = none) (still : s.before.image.spray = none) : Steering n s l where
  wakes _ _ _ _ _ sprays' := by simp [HostArm.sprays, still] at sprays'
  lands _ _ _ _ _ _ sprays' := by simp [HostArm.sprays, still] at sprays'
  plain _ _ _ _ := by rw [none']; rfl
  hears no := absurd none' no
  starts _ _ no := absurd none' no
  bare _ _ := by rw [none']; rfl

/-! ## The nine handlers -/

section
variable {pin : Node → Nat → Prop}

/-- The sprayer of the run. -/
theorem Shipped.sprayer (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) : r.SPRAY = s.before.spray.isSome := by
  have sprays := (still_of T.sync).sprays
  cases on : r.SPRAY with
  | true => rw [sprays, E.shared.timeout.sprayer.on on]
  | false =>
    rw [sprays]
    by_contra no
    have := E.machine.mode (Bool.eq_true_of_not_eq_false (Ne.symm no))
    rw [on] at this; cases this

/-- The packet of a pacing timer is a token, or the timer brings it. -/
theorem Shipped.timed (E : Shipped r t false) (off : r.HPCC = false) (T : Taken r false s before b f) (kind' : s.parent.kind = .PacingTimer) (q : Nat) :
    Carried s.before s.parent.payload q ↔ Brings (Left r) (project r.c.marks s.parent) ∧ q = (project r.c.marks s.parent).payload := by
  have during := during_of T.sync
  have due : project r.c.marks s.parent ∈ before.pending := T.least.1
  have timer : (project r.c.marks s.parent).kind = .pacingTimer := congrArg kind kind'
  rcases (during.begins _ due).timer timer with is | later
  · obtain ⟨left, away, u, there, token⟩ := E.tokens _ is
    simp only [Bool.false_eq_true, ite_false, off] at token
    have token : u.2.kind = .RocePacingTimer := token.resolve_right nofun
    have now : SwitchArm.content s.before s.parent.payload.val = some u := during.tokens _ u there away fun no => by
      change Deferred (r.image.packetIdentity s.parent.payload.val).kind at no
      rw [show (r.image.packetIdentity s.parent.payload.val).kind = .rocePacingTimer from is] at no
      rcases no with no | no <;> cases no
    refine ⟨fun ⟨eq', x, here, plain⟩ => ?_, fun ⟨brings, _⟩ => ?_⟩
    · subst eq'
      obtain ⟨x', here', eq⟩ := Option.bind_eq_some_iff.mp now
      split at eq
      · cases eq
      · cases eq; cases here.symm.trans here'
        rw [show x.descriptor.kind = .RocePacingTimer from token] at plain; cases plain
    · rcases brings with no | no | ⟨_, no⟩
      · cases timer.symm.trans no
      · cases timer.symm.trans no
      · exact absurd left no
  · have books : Books r.image (project r.c.marks s.parent) := ⟨timer, later⟩
    obtain ⟨u, there, _, _, data⟩ := during.carries _ due books
    obtain ⟨x, here, eq⟩ := Option.bind_eq_some_iff.mp there
    have brings := (E.brings T.sync due).mpr (.inr books)
    refine ⟨fun ⟨eq, _⟩ => ⟨brings, eq⟩, fun ⟨_, eq'⟩ => ⟨eq', x, eq' ▸ here, ?_⟩⟩
    split at eq
    · cases eq
    · cases eq
      rcases data with data | data <;> rw [show x.descriptor.kind = _ from data] <;> rfl

omit pin in
/-- **A packet that a pacing timer brings has no path choice yet.** It has not joined a queue. -/
theorem Shipped.unsent (E : Shipped r t false) (off : r.HPCC = false) (T : Taken r false s before b f) (kind' : s.parent.kind = .PacingTimer)
    (carried : Carried s.before s.parent.payload s.parent.payload.val) : picked s.before.spray s.parent.payload.val = none := by
  have due : project r.c.marks s.parent ∈ before.pending := T.least.1
  have brings := (E.brings T.sync due).mp ((E.timed off T kind' _).mp carried).1
  have books : Books r.image (project r.c.marks s.parent) := brings.resolve_left fun h => by
    rcases h with h | h <;> cases (congrArg kind kind').symm.trans h
  by_contra some'
  refine ((during_of T.sync).noted s.parent.payload.val ⟨s.parent.payload, rfl, fun no => some' ?_⟩).2 _ due (.inl books) rfl
  unfold Completion.drawnFor at no
  cases h : s.before.spray with
  | none => rfl
  | some sp =>
    rw [h] at no
    change Completion.choiceAt sp _ = none at no
    unfold Completion.choiceAt at no
    split at no
    · cases no
    · next none' => exact none'

/-- **What step 3 needs of a step in a run with spraying**, from the state of the run and from what the worker's store shows. -/
theorem Shipped.steering (E : Shipped r t SWIFT) (off : r.HPCC = false) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val)
    (owner : n.id = s.parent.target) (P : Part n s.before l) (form : Formed SWIFT n l)
    (idle : s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0) :
    Steering n s l := by
  cases on : r.SPRAY with
  | false =>
    have none' : s.before.spray = none := by
      have := E.sprayer T
      rw [on] at this
      exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; exact Bool.false_ne_true)
    refine .off none' ?_
    have := (still_of T.sync).sprays
    rw [none'] at this
    rw [(still_of T.sync).image]
    exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; exact Bool.false_ne_true)
  | true =>
    cases SWIFT with
    | true => cases on.symm.trans (E.ends rfl).1
    | false =>
    have due : project r.c.marks s.parent ∈ before.pending := T.least.1
    have exact' : ∀ {q y}, packets l q = some y → y.resident.transmitters = 0 → ∃ x, packets s.before q = some x ∧ x.descriptor = y.descriptor := fun {q y} here zero => by
      obtain ⟨x, there, C⟩ := (P.held q).copy y here
      exact ⟨x, there, (C.exact zero).1⟩
    have table : ∀ A, n.kind = .Switch → Ready n A (s.before, l) := fun A switch p y here _ =>
      (Decided.part P (by simp [show packets l p = _ from here])).mp (form.routed switch p y here)
    refine ⟨fun _ p y here read => ?_, fun _ switch => table _ switch, fun kind' y here control' => ?_, fun _ _ other => ⟨E.densely T.sync, E.deaf T.sync on n, other⟩, fun kind' host _ y here => ?_, E.unsent off T⟩
    · rcases read with switch | ⟨_, waits, z, there, zero⟩
      · exact table nothing.has switch p y here (.inl switch)
      · cases there.symm.trans here
        obtain ⟨x, at', eq⟩ := exact' here zero
        cases h : n.kind with
        | Switch => exact table nothing.has h p y here (.inl h)
        | Host => rw [← eq]; exact E.lined T.sync on member (Part.lined P (.inl waits)) at'
    · obtain ⟨x, at', eq⟩ := exact' here (idle (.inl kind') y here)
      exact E.plainly T.sync at' (eq ▸ control')
    · obtain ⟨x, at', eq⟩ := exact' here (idle (.inr (.inl kind')) y here)
      exact eq ▸ E.sources T.sync host due (congrArg kind kind') at' (congrArg UScalar.val owner)

/-- The worker has the token of a queue pair whose timeout is due. -/
theorem Shipped.tokened (T : Taken r false s before b f) (E : Shipped r t false) (pinned : Pinned r pin) (member : n ∈ s.before.image.nodes.val) (host : n.kind = .Host)
    (keeps : ∀ q, pin n q → packets l q ≠ none) {S : Bool} {children c : alloc.vec.Vec event.Event}
    (run : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S s.before n s.parent children = ok (.Ok (), y, c)) : Tokened s.parent.payload s.before l := by
  intro x here token
  have still := still_of T.sync
  have during := during_of T.sync
  obtain ⟨p, v, back, lend⟩ := timeout_sends T.sync.valid.2.2.1.store here token run
  obtain ⟨h, i, g', L, -⟩ := HostArm.lent T.sync.valid.2.2.1.whole lend
  have flow := HostArm.found_flow still L.state L.index L.first L.generator
  obtain ⟨h₀, there, v₀, mem, own⟩ := source_of still L.state (List.mem_of_getElem? L.generator)
  have known := E.shared.listed.packet (during.identified (p := s.parent.payload.val) (t := SwitchArm.factsOf x.descriptor)
    (show (packets s.before s.parent.payload.val).map _ = _ by rw [here]; rfl))
  have kind' : (r.image.packetIdentity s.parent.payload.val).kind = .rocePacingTimer := by rw [known]; simp only [SwitchArm.factsOf, token]; rfl
  obtain ⟨-, away, u, first, -⟩ := E.tokens _ kind'
  have now : SwitchArm.content s.before s.parent.payload.val = some u := during.tokens _ u first away fun no => by
    rw [kind'] at no; rcases no with no | no <;> cases no
  obtain ⟨x', here', eq⟩ := Option.bind_eq_some_iff.mp now
  cases here.symm.trans here'
  split at eq
  · cases eq
  cases eq
  exact keeps _ (pinned.tokens n (still.image ▸ member) host h₀ there v₀ mem _ _ first (.inl token) (flow.symm.trans own.symm))

/-- What a theorem of step 3 gives, in the form of a round. -/
theorem handled {F : Bool} {A : Owned} {left : Nat → Prop} {a : Event} {g' l' : State} {c c' : alloc.vec.Vec event.Event} (both : c = c' ∧ Twin n A (g, l) g' l')
    (busy : ∀ q, ¬A.busy q) (has : ∀ q, A q ↔ Brings left a ∧ q = a.payload) (first : ∀ q, A.first q → A q ∧ a.kind ≠ .remoteArrival)
    (ends : ∀ q, A.ends q → a.kind = .txComplete ∧ q = a.payload) (stamped : ∀ q, ¬A.stamped q) : c'.val = c.val ∧ Handled F left n a g l g' l' :=
  ⟨by rw [both.1], A, both.2, busy, has, first, ends, fun q no => absurd no (stamped q)⟩

theorem host_kind {h : model.TransitionHandler} {k : NodeKind} {e : EventKind} (branch : handler h = (k, e)) (is : k = (descriptor n).kind) :
    ((handler h).1 = .host → n.kind = .Host) ∧ ((handler h).1 = .switch → n.kind = .Switch) := by
  subst is; rw [branch]
  cases i : n.kind <;> simp [descriptor, i, role]

/-- Without HPCC no call gives back a telemetry record for a packet that it sends. -/
theorem selected_out {S : Bool} {h : model.TransitionHandler} {x y : State} {a : Raw} {c : alloc.vec.Vec event.Event} {o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    (run : scalar.TransitionState.dispatch_selected false S x n h a (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, o)) : o = none := by
  cases h <;> simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  case HostTxReady => exact host_out _ run
  case SwitchTxReady => exact switch_out _ run
  all_goals (obtain ⟨⟨_, _, _⟩, _, run⟩ := Completion.bound run; cases same run; rfl)

/-- **Five handlers do the same at the worker in each run without HPCC**: those of a switch, the end of a transmission, and the first packet of a source. No one of them looks at Swift. -/
theorem Shipped.usual (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (P : Part n s.before l) (steering : Steering n s l)
    (idle : s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0)
    {h : model.TransitionHandler} (branch : handler h = (EventProof.role n.kind, EventProof.kind s.parent.kind)) {c c' : alloc.vec.Vec event.Event}
    (run : scalar.TransitionState.dispatch_selected false r.SPRAY s.before n h s.parent (alloc.vec.Vec.new _) none = ok (.Ok (), s.called, c, none))
    (run' : scalar.TransitionState.dispatch_selected false r.SPRAY l n h s.parent (alloc.vec.Vec.new _) none = ok (.Ok (), l', c', none))
    (which : n.kind = .Switch ∨ s.parent.kind = .TxComplete ∨ s.parent.kind = .PacketArrival) :
    c'.val = c.val ∧ Handled SWIFT (Left r) n (project r.c.marks s.parent) s.before l s.called l' := by
  have on := E.sprayer T
  have settled := E.settled' T
  have once := E.once T member
  have ids := E.out T member
  have role := host_kind branch rfl
  have event : (handler h).2 = (project r.c.marks s.parent).kind := by rw [branch]; rfl
  cases h <;> simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run run' <;> simp only [handler] at role event
  case HostTxReady | HostRemoteArrival | HostPacingTimer | HostRetransmissionTimeout =>
    rcases which with no | no | no
    · cases (role.1 trivial).symm.trans no
    all_goals (rw [show (project r.c.marks s.parent).kind = EventProof.kind s.parent.kind from rfl, no] at event; cases event)
  case SwitchTxReady =>
    have kind' : s.parent.kind = .TxReady := kind_injective event.symm
    refine handled (switch_tx_ready_same P (role.2 trivial) (steering.wakes kind') ?_ run run') (fun _ h => h) (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    · rcases Part.lines_switch P (role.2 trivial) with eq | eq <;> rw [eq]
      · exact .nil
      · exact once
    · rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  all_goals
    obtain ⟨⟨_, _, _⟩, one, eq⟩ := Completion.bound run
    cases same eq
    obtain ⟨⟨_, _, _⟩, two, eq⟩ := Completion.bound run'
    cases same eq
  case HostTxComplete =>
    refine handled (host_tx_complete_same P on one two) (fun _ h => h) (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun q h => ⟨event.symm, h⟩) fun _ h => h
    rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  case SwitchTxComplete =>
    refine handled (switch_tx_complete_same P on (role.2 trivial) one two) (fun _ h => h) (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun q h => ⟨event.symm, h⟩) fun _ h => h
    rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  case HostPacketArrival =>
    have kind' : s.parent.kind = .PacketArrival := kind_injective event.symm
    refine handled (host_packet_arrival_same P (role.1 trivial) (idle (.inr (.inl kind'))) (fun yes => steering.starts kind' (role.1 trivial) (fun no => ?_)) one two) (fun _ h => h)
      (fun q => ⟨fun h => ⟨.inr (.inl event.symm), h⟩, fun h => h.2⟩) (fun q h => ⟨h, fun no => ?_⟩) (fun _ h => h.elim) fun _ h => h
    · rw [yes, no] at on; cases on
    · cases event.symm.symm.trans no
  case SwitchRemoteArrival =>
    have kind' : s.parent.kind = .RemoteArrival := kind_injective event.symm
    refine handled (switch_remote_arrival_same P on (role.2 trivial) (idle (.inl kind')) ?_ (steering.lands kind' (role.2 trivial)) (steering.plain kind') one two) (fun _ h => h)
      (fun q => ⟨fun h => ⟨.inl event.symm, h⟩, fun h => h.2⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    exact fun inside => ids (.inl event.symm) (Part.lined P (.inr inside))

/-- **Each handler does the same at the worker**, in a run without HPCC and Swift. -/
theorem Shipped.agree_plain (E : Shipped r t false) (off : r.HPCC = false) (pinned : Pinned r pin) :
    AgreeOff r.c.marks r.SPRAY false (Left r) pin (Stands r false) := by
  intro n s l l' cs P form stands owner idle keeps call call'
  obtain ⟨before, b, f, T⟩ := stands
  have on := E.sprayer T
  have shown := form
  have form : swifted l = false := form.plain rfl
  obtain ⟨h, c, look, run, kids⟩ := call
  obtain ⟨h', c', look', run', rfl⟩ := call'
  rw [P.net, look] at look'
  obtain rfl : h = h' := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look'))
  rw [flag, form, Bool.and_false] at run'
  simp only [Bool.false_eq_true, ite_false] at run run'
  obtain ⟨o, run⟩ := run
  obtain ⟨o', run'⟩ := run'
  obtain rfl := selected_out run
  obtain rfl := selected_out run'
  obtain ⟨member, _, _, branch⟩ := dispatch_target look
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  have steering := E.steering off T member owner P shown idle
  rw [kids]
  refine (Classical.em (n.kind = .Switch ∨ s.parent.kind = .TxComplete ∨ s.parent.kind = .PacketArrival)).elim
    (E.usual T member P steering idle branch run run') fun which => ?_
  have role := host_kind branch rfl
  have settled := E.settled' T
  have once := E.once T member
  have ids := E.out T member
  have event : (handler h).2 = (project r.c.marks s.parent).kind := by rw [branch]; rfl
  cases h <;> simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run run' <;> simp only [handler] at role event
  case SwitchTxReady | SwitchTxComplete | SwitchRemoteArrival => exact absurd (.inl (role.2 trivial)) which
  case HostTxComplete => exact absurd (.inr (.inl (kind_injective event.symm))) which
  case HostPacketArrival => exact absurd (.inr (.inr (kind_injective event.symm))) which
  case HostTxReady =>
    have kind' : s.parent.kind = .TxReady := kind_injective event.symm
    refine handled (host_tx_ready_same P (role.1 trivial) ?_ (E.roots T member (role.1 trivial) P) (steering.wakes kind') (fun _ => (still_of T.sync).choosing.steered) run run') (fun _ h => h) (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    · rcases Part.lines_host P (role.1 trivial) with eq | eq <;> rw [eq]
      · exact .nil
      · exact once
    · rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  all_goals
    obtain ⟨⟨_, _, _⟩, one, eq⟩ := Completion.bound run
    cases same eq
    obtain ⟨⟨_, _, _⟩, two, eq⟩ := Completion.bound run'
    cases same eq
  case HostRemoteArrival =>
    have kind' : s.parent.kind = .RemoteArrival := kind_injective event.symm
    refine handled (remote_arrival_same P (role.1 trivial) on (Backed.chosen T (role.1 trivial)) (idle (.inl kind')) ?_ (steering.plain kind') (fun yes y here => steering.hears (fun no => ?_) _ ?_) one two) (fun _ h => h)
      (fun q => ⟨fun h => ⟨.inl event.symm, h⟩, fun h => h.2⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    · exact fun inside => ids (.inl event.symm) (Part.lined P (.inl inside))
    · rw [yes, no] at on; cases on
    · obtain ⟨x, there, C⟩ := (P.held _).copy y here
      rw [← (C.exact (idle (.inl kind') y here)).1]
      exact E.unreturned T.sync yes owner there one
  case HostRetransmissionTimeout =>
    refine handled (host_timeout_same P (role.1 trivial) (Backed.chosen T (role.1 trivial)) (Shipped.tokened T E pinned member (role.1 trivial) keeps one) one two) (fun _ h => h)
      (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.symm.trans h
  case HostPacingTimer =>
    have kind' : s.parent.kind = .PacingTimer := kind_injective event.symm
    refine handled (host_pacing_same P (role.1 trivial) on (idle (.inr (.inr kind'))) ?_ (steering.bare kind') one two) (fun _ h => h)
      (E.timed off T kind') (fun q h => ⟨h, fun no => ?_⟩) (fun _ h => h.elim) fun _ h => h
    · intro inside
      have inside := Part.lined P (.inl inside)
      by_cases left : Left r s.parent.payload.val
      · cases settled.one _ _ _ (show At (Left r) s.before s.pending _ (.line n.id.val) from ⟨n, member, rfl, inside⟩) (show At (Left r) s.before s.pending _ .left from left)
      · exact ids (.inr (.inr ⟨event.symm, left⟩)) inside
    · cases event.symm.symm.trans no

end

end RoundProof
