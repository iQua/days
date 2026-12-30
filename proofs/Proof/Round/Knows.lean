import Proof.Round.Ports
import Proof.Round.Horizon
import Proof.Local.SwiftCall

/-! # What the serial run knows before a step

Step 3 (`Proof/Local`) compares a worker with the state `k` that the workers together have. During a round `k` has fewer SACK blocks than the serial state
(`During`), and nothing else differs (`Rowed`). The facts here are the premises of step 3 about `k`. They come from the invariant of the serial run. One premise
is open: `Pinned`, a fact about the start of the workers. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (states)
open DispatchProof.Completion (same)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows}
  {n : Node} {g k l x y : State}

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

/-! ## The queue and the event -/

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
theorem Backed.chosen (R : Rowed s.before k) (host : n.kind = .Host) : LocalProof.Chosen n k := by
  have still := still_of T.sync
  have net : k.image = s.before.image := R.alike.image
  constructor
  · intro on
    rw [show k.has_selective_roce = s.before.has_selective_roce by rw [R.rest], still.flag, List.any_eq_true]
    simp only [selects, Bool.and_eq_true, net, still.image, Option.any_eq_true] at on
    obtain ⟨_, h, at', is⟩ := on
    exact ⟨h, List.mem_of_getElem? at', is⟩
  · intro off h' at'
    obtain ⟨h, _, was, rfl⟩ := R.rows _ _ at'
    have there := congrArg (·[n.state_slot.val]?) still.records
    simp only [HostArm.others, List.getElem?_map, List.getElem?_mapIdx, show (states s.before.hosts)[n.state_slot.val]? = some h from was, Option.map_some] at there
    obtain ⟨h₀, at₀, eq⟩ := Option.map_eq_some_iff.mp there.symm
    simp only [selects, net, still.image, Bool.and_eq_false_iff] at off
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

theorem Shipped.roots (R : Rowed s.before k) (host : n.kind = .Host) (P : Part n k l) : Roots k.image n l.hosts := by
  rw [R.alike.image]
  exact E.rooted T member host fun h _ seat => by
    obtain ⟨h', _, at', rfl⟩ := R.rows _ _ (seat_state (P.hosts _ seat))
    exact ⟨h', at', rfl⟩

end

/-- The other LPs of the serial state are those of `k`. -/
theorem waits_once (R : Rowed s.before k) (P : Part n k l) (once : (lines s.before n).Nodup) : (n.kind = .Host → (waiting l).Nodup) ∧ (n.kind = .Switch → (queued l).Nodup) := by
  rw [← R.alike.lines] at once
  constructor
  · intro host; rcases Part.lines_host P host with eq | eq <;> rw [eq] <;> first | exact .nil | exact once
  · intro switch; rcases Part.lines_switch P switch with eq | eq <;> rw [eq] <;> first | exact .nil | exact once

/-! ## The premises that are left -/

/-- **A fact about the start of the workers.** The worker of a host pins the tokens of its queue pairs. In a run with spraying only hosts pin packets. -/
structure Pinned (r : Setting HeapT M A Y) (pin : Node → Nat → Prop) : Prop where
  tokens : ∀ n ∈ r.net.nodes.val, n.kind = .Host → ∀ h, r.net.host_states.val[n.state_slot.val]? = some h →
    ∀ v ∈ h.generators.val, ∀ q u, SwitchArm.content r.x₀ q = some u → Paces u.2.kind → u.2.flow = v.flow → pin n q
  hosts : r.SPRAY = true → ∀ n ∈ r.net.nodes.val, ∀ q, pin n q → n.kind = .Host

/-- What step 3 needs of one step if the run has spraying: `s` is the step, `n` its LP, `k` the state of the workers together and `l` that of the worker of `n`. -/
structure Steering (n : Node) (s : Step) (k l : State) : Prop where
  wakes : s.parent.kind = .TxReady → Ready n nothing (k, l)
  lands : s.parent.kind = .RemoteArrival → n.kind = .Switch → Ready n (arrival s.parent.payload) (k, l)
  plain : s.parent.kind = .RemoteArrival → LocalProof.Plain k l s.parent.payload
  hears : s.parent.kind = .RemoteArrival → ∀ y, packets l s.parent.payload.val = some y → Hears n k y.descriptor
  starts : s.parent.kind = .PacketArrival → n.kind = .Host → s.before.spray ≠ none → ∀ y, packets l s.parent.payload.val = some y → LocalProof.Starts n k.image y.descriptor

/-! ## Spraying -/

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
    LocalProof.Carried s.before s.parent.payload q ↔ Brings (Left r) (project r.c.marks s.parent) ∧ q = (project r.c.marks s.parent).payload := by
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

/-- A packet that a pacing timer brings has no path choice: it was not sent. -/
theorem Shipped.unpicked (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (kind' : s.parent.kind = .PacingTimer) (brings : Brings (Left r) (project r.c.marks s.parent)) :
    picked s.before.spray s.parent.payload.val = none := by
  have due : project r.c.marks s.parent ∈ before.pending := T.least.1
  have brings := (E.brings T.sync due).mp brings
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

omit pin in
/-- **A packet that a pacing timer brings has no path choice yet.** It has not joined a queue. -/
theorem Shipped.unsent (E : Shipped r t false) (off : r.HPCC = false) (T : Taken r false s before b f) (kind' : s.parent.kind = .PacingTimer)
    (carried : LocalProof.Carried s.before s.parent.payload s.parent.payload.val) : picked s.before.spray s.parent.payload.val = none :=
  E.unpicked T kind' ((E.timed off T kind' _).mp carried).1

/-- A run without a sprayer has no path choices, and its image has no plan for spraying. -/
theorem Shipped.sprayless (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (off : r.SPRAY = false) : s.before.spray = none ∧ s.before.image.spray = none := by
  have none' : s.before.spray = none := Option.not_isSome_iff_eq_none.mp (by rw [← E.sprayer T, off]; exact Bool.false_ne_true)
  have := (still_of T.sync).sprays
  rw [none'] at this
  exact ⟨none', by rw [(still_of T.sync).image]; exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; exact Bool.false_ne_true)⟩

/-- The search of a host does not see the SACK blocks. -/
theorem cumulates_before (R : Rowed g k) {p : Packet} (pair : Cumulates n k p) : Cumulates n g p := by
  revert pair
  unfold Cumulates
  split
  · rintro ⟨h', i, at', v, here', index, first, sender⟩
    obtain ⟨h, _, there, rfl⟩ := R.rows _ _ here'
    exact ⟨h, i, at', v, there, by rwa [← HostArm.layout_indices R.laid], first, sender⟩
  · rintro ⟨h', i, at', v, here', index, first, sender⟩
    obtain ⟨h, _, there, rfl⟩ := R.rows _ _ here'
    exact ⟨h, i, at', v, there, by rwa [← HostArm.layout_indices R.laid], first, sender⟩
  · rintro ⟨h', here', all⟩
    obtain ⟨h, _, there, rfl⟩ := R.rows _ _ here'
    exact ⟨h, there, all⟩
  · exact id

/-- **A packet of a pair with go-back-N has no choice of a path.** Beside such a pair the validator accepts choices only for flows with a PLB label. -/
theorem Shipped.unchosen (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) {p : event.PayloadId} {x : Entry} (here : packets s.before p.val = some x)
    (pair : Cumulates n s.before x.descriptor) : picked s.before.spray p.val = none := by
  cases on : r.SPRAY with
  | false => rw [(E.sprayless T on).1]; rfl
  | true =>
  by_contra some'
  have still := still_of T.sync
  have remote := E.shared.remoteArrival
  have known := (E.kind_of T.sync here).1
  have named : (r.image.packetIdentity p.val).flow = x.descriptor.flow.val := by
    rw [E.shared.listed.packet known, SwitchArm.Facts.original_flow]; rfl
  obtain ⟨q, eq, drawn⟩ := noted_of some'
  obtain rfl := UScalar.eq_of_val_eq eq
  refine T.kept q drawn _ named (remote.selecting on _ ?_).1
  have replied : HostArm.kindOf x.descriptor.kind = .feedback → ∀ e, SwitchArm.edgeOf x.descriptor = some e → LocalProof.Paired s.before n x.descriptor.flow →
      Completion.GoBackN r.net x.descriptor.flow := by
    rintro kind e ends ⟨h, i, at', v, there, index, first, generator, _, transport⟩
    have plain : (SwitchArm.factsOf x.descriptor).original r.net = SwitchArm.factsOf x.descriptor := SwitchArm.Facts.intact (by change HostArm.kindOf x.descriptor.kind ≠ _; rw [kind]; decide)
    have fits := (during_of T.sync).fits q.val ((SwitchArm.factsOf x.descriptor).original r.net) (by change (packets s.before q.val).map _ = _; rw [here]; rfl)
    have cumulative := Edges.cumulative_feedback remote.separate (SwitchArm.factsOf x.descriptor) (plain ▸ fits.imp (·.2) (remote.sized _).mp) kind e ends
    have flow := HostArm.found_flow still there index first generator
    exact flow ▸ HostArm.cumulative_pair still there (List.mem_of_getElem? generator) transport (flow ▸ cumulative)
  unfold Cumulates at pair
  split at pair
  · next header is => exact replied (by rw [is]; rfl) header.acknowledgment.val (by unfold SwitchArm.edgeOf; rw [is]) pair
  · next header is => exact replied (by rw [is]; rfl) header.acknowledgment.val (by unfold SwitchArm.edgeOf; rw [is]) pair
  · obtain ⟨h, there, v, inside, eq⟩ := pair
    exact eq ▸ HostArm.heard_pair still there inside
  · cases pair

/-- **What step 3 needs of a step in a run with spraying**, from the state of the run and from what the worker's store shows. -/
theorem Shipped.steering (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val)
    (owner : n.id = s.parent.target) (R : Rowed s.before k) (P : Part n k l) (form : Formed SWIFT n l)
    (idle : s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0) :
    Steering n s k l := by
  have table' : packets k = packets s.before := by rw [R.rest]
  have net : k.image = s.before.image := R.alike.image
  have choices : k.spray = s.before.spray := R.alike.spray
  have due : project r.c.marks s.parent ∈ before.pending := T.least.1
  have exact' : ∀ {q y}, packets l q = some y → y.resident.transmitters = 0 → ∃ x, packets s.before q = some x ∧ x.descriptor = y.descriptor := fun {q y} here zero => by
    obtain ⟨x, there, C⟩ := (P.held q).copy y here
    exact ⟨x, table' ▸ there, (C.exact zero).1⟩
  have table : ∀ A, n.kind = .Switch → Ready n A (k, l) := fun A switch p y here _ =>
    (Decided.part P (by simp [show packets l p = _ from here])).mp (form.routed switch p y here)
  refine ⟨fun _ p y here read => ?_, fun _ switch => table _ switch, fun kind' y here control' => ?_, fun kind' y here => ⟨net ▸ E.densely T.sync, fun pair => ?_⟩, fun kind' host _ y here => ?_⟩
  · rcases read with switch | ⟨_, waits, z, there, zero⟩
    · exact table nothing.has switch p y here (.inl switch)
    · cases there.symm.trans here
      obtain ⟨x, at', eq⟩ := exact' here zero
      cases h : n.kind with
      | Switch => exact table nothing.has h p y here (.inl h)
      | Host =>
        cases on : r.SPRAY with
        | false =>
          intro sprays'
          simp [net, HostArm.sprays, (E.sprayless T on).2] at sprays'
        | true =>
          show Decided k.image k.spray p y.descriptor
          rw [← eq, net, choices]
          exact E.lined T.sync on member (R.alike.lines n ▸ Part.lined P (.inl waits)) at'
  · obtain ⟨x, at', eq⟩ := exact' here (idle (.inl kind') y here)
    rw [choices]
    exact E.plainly T.sync at' (eq ▸ control')
  · obtain ⟨x, at', eq⟩ := exact' here (idle (.inl kind') y here)
    rw [Part.named P here, choices]
    exact E.unchosen T at' (cumulates_before R (eq ▸ pair))
  · obtain ⟨x, at', eq⟩ := exact' here (idle (.inr (.inl kind')) y here)
    rw [net]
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
    (show (packets s.before s.parent.payload.val).map _ = _ by
      rw [here, Option.map_some, SwitchArm.Facts.intact]
      change HostArm.kindOf x.descriptor.kind ≠ _
      rw [token]; nofun))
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

end

end RoundProof
