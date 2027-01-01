import Proof.Dispatch.PortRelease
import Proof.Dispatch.ArmSpec
import Proof.Dispatch.Fresh
import Proof.Dispatch.LinkCopy
import Proof.Dispatch.PfcChoice

/-! # The invariant of all arms, and what the two completion arms share

`host_tx_complete` and `switch_tx_complete` take the parent's packet off the
wire of one LP, count it, and wake the port if a packet may follow. `Released`
states that in rows, for either role. `Released.shown` is the rest of the
argument at D1g's interface, once for both arms. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

variable {H : Type} {sentBits : SentBits} {hosts : Rust → List (Row H)} {x y : Rust}

/-- `dispatch_into` clears its buffer and calls the arm. `Routed.lean` proves
    this for each arm from `Into.Enters`. -/
def Routes {A Y : Type} (d : Driver A Rust Y) (arm : model.TransitionHandler)
    (step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)) : Prop :=
  ∀ {x n a old y out}, d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧ step x n a blank = ok (.Ok (), y, out)

variable {image : SimulationImage (family (Role H))}

section Completion

variable {R : NodeKind → Type} {image : SimulationImage (family R)} {disc : Model.Discipline R}
  {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {s : MachineState (family R)}
  {r : TransitionResult (family R) n.kind}

/-- A completion keeps the queue, frees the wire of its own packet, and emits
    at most one wake. -/
theorem _root_.DispatchProof.Model.Completes.shape
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    a.kind = .TxComplete ∧ r.nextState.serviceQueue = (s.localState n).serviceQueue ∧
      r.nextState.wireCopies.Nodup ∧
      (s.localState n).committedService.Perm (a.payload.val :: r.nextState.committedService) ∧
      a.payload.val ∉ r.nextState.wireCopies ∧
      ∀ c ∈ r.children, c.kind = .txReady ∧ c.key.phase = 2 ∧ c.key.timeNs = a.key.time_ns.val := by
  obtain ⟨p, q, marks, next, reserve, _, _, done, _, _, _, shape, _, holds, _, _, _, _, rfl⟩ := call
  obtain ⟨moved, unique, absent⟩ := holds.release
  rw [shape] at moved unique absent ⊢
  refine ⟨done, rfl, unique, moved, absent, ?_⟩
  intro c mem
  simp only [Egress.finishFrame] at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- **A completion keeps `Sound`.** It sends nothing, starts no service and
    releases only its own packet. -/
theorem _root_.DispatchProof.Model.Completes.keeps
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    Keeps image s n (wire a mark) r := by
  obtain ⟨done, queue, unique, moved, _, child⟩ := call.shape
  refine ⟨unique, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i mem other
    exact (List.mem_cons.mp (moved.mem_iff.mp mem)).resolve_left fun eq => other ⟨congrArg kind done, eq.symm⟩
  · intro i mem
    rw [RoleState.wireCopies, queue, List.mem_append] at mem
    exact .inl (List.mem_append.mpr (mem.imp_right fun hp => moved.mem_iff.mpr (List.mem_cons_of_mem _ hp)))
  · intro c mem; rw [(child c mem).1, (child c mem).2.1]; rfl
  · intro c mem kind; rw [(child c mem).1] at kind; cases kind
  · intro c mem came
    rcases came with kind | kind <;> rw [(child c mem).1] at kind <;> cases kind
  · rintro c mem _ _ (⟨kind, _⟩ | ⟨kind | kind, _⟩) <;> rw [(child c mem).1] at kind <;> cases kind

/-- **A completion keeps `Resides`**: it changes no queue, and it plans nothing but a wake that is due now. -/
theorem _root_.DispatchProof.Model.Completes.resides {X T V W : Type} {reads : Reads (family R) X T V W} {x y : X}
    (call : Completes image disc h n a mark (s.localState n) seq rows req r)
    (same : ∀ p, reads.content y p = reads.content x p)
    (logs : reads.once x → (∀ p, reads.listed x p → Below image reads.counter s p) →
      reads.once y ∧ ∀ p, reads.listed y p → reads.listed x p ∨ p ∈ r.nextState.serviceQueue ∧ n.kind = .host) :
    Resides image reads x y s n (wire a mark) r := by
  obtain ⟨done, queue, _, moved, absent, child⟩ := call.shape
  have done : (wire a mark).kind = .txComplete := congrArg kind done
  refine
    { waits := fun all p waits => same p ▸ all p (queue ▸ waits), ends := fun p came now => ?_
      serves := fun p now => ?_, pairs := fun c mem is => ?_, wakes := fun c mem _ => (child c mem).2.2, logs := logs }
  · rcases came with waits | ⟨(is | is) | books, _⟩ | gone
    · exact .inl (queue ▸ waits)
    · rw [done] at is; cases is
    · rw [done] at is; cases is
    · have := books.1; rw [done] at this; cases this
    · exact absurd ((same p).trans gone) now
  · exact .inl ⟨moved.mem_iff.mpr (List.mem_cons_of_mem _ now),
      fun same => absent (List.mem_append_right _ (show (wire a mark).payload ∈ r.nextState.committedService from same.2.symm ▸ now))⟩
  · rw [(child c mem).1] at is; cases is

/-- **A completion keeps `OnCourse`.** -/
theorem _root_.DispatchProof.Model.Completes.travels (course : Course)
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨_, queue, _, moved, _, child⟩ := call.shape
  refine ⟨fun p mem => .inl (queue ▸ mem), fun p mem => ?_, fun c mem came => ?_, fun c mem _ _ came => ?_⟩
  · exact .inl (List.mem_append_right _ (moved.mem_iff.mpr (List.mem_cons_of_mem _ mem)))
  all_goals rcases came with kind | kind <;> rw [(child c mem).1] at kind <;> cases kind

end Completion

/-- No completion is pending for an id that no LP has issued. -/
theorem unissued_free {S : StateFamily} {image : SimulationImage S} {next : Counter S} {s : MachineState S} {p : Nat}
    (wf : MachineWellFormed image s) (sound : Sound image s) (issued : Issued image next s)
    (new : ¬Below image next s p) : ∀ b ∈ s.pending, b.kind = .txComplete → b.payload ≠ p := by
  rintro b mem done rfl
  obtain ⟨_, n, member, home, _⟩ := wf.2.2.2.1 b mem
  exact new (issued.held n member _ (List.mem_append_right _ (sound.serving b mem done n member home.symm).1))

/-- The switch LPs satisfy the configuration premise of the queue rows. -/
def Good (sentBits : SentBits) (hosts : Rust → List (Row H)) (good : Kept → Prop) (x : Rust) : Prop :=
  ∀ r ∈ (storage sentBits hosts).rows x .switch, Configured good r

theorem Good.one {good : Kept → Prop}
    (single : ∀ r ∈ (storage sentBits hosts).rows x .switch, r.layout = none) :
    Good sentBits hosts good x ↔ ∀ r ∈ (storage sentBits hosts).rows x .switch, good r.rest :=
  forall_congr' fun r => forall_congr' fun mem => Configured.one (single r mem)

/-- A fact of one run. A state alone does not determine, for example, the CE
    bit of an event that is still to come. -/
abbrev Reached (H : Type) := Rust → MachineState (family (Role H)) → Prop

/-- **The one invariant of all nine arms**: the Rust state, its configuration
    and the machine, in a state that the run has reached. -/
def Inv (sentBits : SentBits) (image : SimulationImage (family (Role H))) (hosts : Rust → List (Row H))
    (good : Kept → Prop) (course : Course) (payloads : RoleState (family (Role H)) .host → Nat)
    (reached : Reached H) (x : Rust) (s : MachineState (family (Role H))) : Prop :=
  Real (storage sentBits hosts) x ∧ Good sentBits hosts good x ∧ Sound image s ∧ OnCourse image course s ∧
    Ticking image s ∧ Issued image (counters payloads) s ∧ (Lining image s ∧ SavedCopies image x s) ∧ reached x s

/-! ## One completion, in rows -/

/-- Whether this completion reserves a wake. -/
abbrev reserved {T : Type} (R : Row T) (next : Option U64) (id : Nat) : Bool := !R.pending id && next.isSome

theorem reserved_one {T : Type} (R : Row T) (next : Option U64) (id : Nat) (one : R.layout = none) :
    reserved R next id = (!R.wake && next.isSome) := by rw [reserved, R.pending_one id one]

/-- **What a completion arm does to the run.** The LP at `slot` had the
    parent's packet in service: row `R` before, row `N` after. -/
structure Released {k : NodeKind} (S : Storage Rust (Role H)) (x y : Rust) (slot : Nat) (a : Raw)
    (R N : Row (Role H k)) (next : Option U64) (e : StoreSpec.Entry RustTime.image.PacketDescriptor)
    (seq : U64) (out : Children) : Prop where
  old : (S.rows x k)[slot]? = some R
  own : S.rows y k = (S.rows x k).set slot N
  kinds : ∀ j, j ≠ k → S.rows y j = S.rows x j
  host : k = .host → R.layout = none
  release : R.Releases N a.payload.val next.isSome
  departed : N.departed = R.departed + 1
  before : R.cursor = seq.val
  after : N.cursor = seq.val + if reserved R next a.payload.val then 1 else 0
  room : reserved R next a.payload.val = true → seq.val < U64.max
  sent : out.val = if reserved R next a.payload.val then
    [(Host.wake { a with payload := next.getD a.payload } seq).event] else []
  raw : FinishedAt x.packets y.packets a.payload.val
  stored : packets x a.payload.val = some e
  table : packets y = fun p => if p = a.payload.val then
    (if e.resident.transmitters = 1 ∧ e.resident.terminal = true then none
      else some { e with resident := { e.resident with
        transmitters := e.resident.transmitters - 1 } }) else packets x p
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  whole : y.local_node = x.local_node
  net : y.image = x.image
  quiet : HostArm.Quiet x y
  paths : KeepsPaths x y
  records : HostArm.held y = HostArm.held x
  single : Routing.Inventory y.image y.switch_states.val
  timers : S.timers y = S.timers x
  wrote : Completion.Wrote [.departed (transmitted x a.payload.val e.descriptor) a.key] x y

/-- At a single queue the write frees the wire, retains the queue,
    and preserves a pending wake or schedules the eligible successor. -/
theorem Released.one {k : NodeKind} {S : Storage Rust (Role H)} {x y : Rust} {slot : Nat} {a : Raw}
    {R N : Row (Role H k)} {next : Option U64} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {seq : U64} {out : Children} (E : Released S x y slot a R N next e seq out)
    (one : R.layout = none) :
    R.busy = some a.payload.val ∧ N.busy = none ∧ N.queue = R.queue ∧
    N.wake = (R.wake || next.isSome) ∧ N.layout = none := by
  obtain ⟨p, old⟩ := R.singleton one
  obtain ⟨busy, new⟩ := (Row.Releases.one old).mp E.release
  rw [(R.single old).2.1, (R.single old).2.2.2.1, (N.single new).2.1, (N.single new).2.2.2.1]
  exact ⟨busy, rfl, E.release.waiting, rfl, E.release.single.mpr one⟩

/-- The completion shows the same packets. One that it drops had ended. -/
theorem Released.content {k : NodeKind} {S : Storage Rust (Role H)} {x y : Rust} {slot : Nat} {a : Raw}
    {R N : Row (Role H k)} {next : Option U64} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {seq : U64} {out : Children} (E : Released S x y slot a R N next e seq out) :
    SwitchArm.content y = SwitchArm.content x := by
  funext q
  unfold SwitchArm.content
  rw [E.table]
  beta_reduce
  by_cases eq : q = a.payload.val
  · subst eq
    rw [if_pos rfl, E.stored]
    by_cases drop : e.resident.transmitters = 1 ∧ e.resident.terminal = true
    · rw [if_pos drop]; simp [drop.2]
    · rw [if_neg drop]; rfl
  · rw [if_neg eq]

section Rows

variable {k : NodeKind} {slot : Nat} {a : Raw} {R N : Row (Role H k)}
  {next : Option U64} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {seq : U64} {out : Children}
  (E : Released (storage sentBits hosts) x y slot a R N next e seq out)
include E

/-- A completion stores no new packet and changes no descriptor. -/
theorem Released.same (p : Nat) (e' : StoreSpec.Entry RustTime.image.PacketDescriptor)
    (now : packets y p = some e') : ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  rw [E.table] at now
  by_cases here : p = a.payload.val
  · subst here
    simp only [ite_true] at now
    split at now
    · cases now
    · obtain rfl := Option.some.inj now; exact ⟨e, E.stored, .refl _⟩
  · simp only [here, ite_false] at now; exact ⟨e', now, .refl _⟩

/-- Two distinct rows cannot account for a single transmitter. -/
private theorem Released.more (real : Real (storage sentBits hosts) x) (j : NodeKind) (i : Nat)
    (r : Row (Role H j)) (at' : ((storage sentBits hosts).rows x j)[i]? = some r)
    (other : ¬(j = k ∧ i = slot)) (sends : a.payload.val ∈ r.committed) :
    e.resident.transmitters ≠ 1 := by
  intro last
  have most := real.counted _ e E.stored
  have one := transmission_pos at' sends
  have mine := transmission_pos E.old E.release.busy
  simp only [serving, last] at most
  by_cases kinds : j = k
  · subst kinds
    have two := transmissions_two at' E.old (fun eq => other ⟨rfl, eq⟩) sends E.release.busy
    cases j <;> omega
  · cases j <;> cases k <;> first | exact kinds rfl | omega

/-- **The shared packet table.** No other LP decodes a packet this one drops. -/
theorem Released.others (real : Real (storage sentBits hosts) x) (j : NodeKind) (i : Nat)
    (r : Row (Role H j)) (at' : ((storage sentBits hosts).rows x j)[i]? = some r)
    (other : ¬(j = k ∧ i = slot)) (p : Nat) (mem : p ∈ r.wire) :
    (storage sentBits hosts).table y p = (storage sentBits hosts).table x p := by
  change (packets y p).map resident = (packets x p).map resident
  rw [E.table]
  by_cases here : p = a.payload.val
  · subst here
    simp only [ite_true, E.stored]
    split
    · rename_i gone
      exfalso
      rcases List.mem_append.mp mem with waits | sends
      · exact real.idle _ e E.stored gone.2 j r (List.mem_of_getElem? at') waits
      · exact E.more real j i r at' other sends gone.1
    · rfl
  · simp [here]

/-- Clearing an upstream length cannot change a different busy slot. -/
theorem Released.others_active {s : MachineState (family (Role H))}
    (real : Real (storage sentBits hosts) x) (copies : SavedCopies image x s) (j : NodeKind) (i : Nat)
    (r : Row (Role H j)) (at' : ((storage sentBits hosts).rows x j)[i]? = some r)
    (other : ¬(j = k ∧ i = slot)) (p : Nat) (mem : p ∈ r.committed) :
    ((storage sentBits hosts).table y).serving p = ((storage sentBits hosts).table x).serving p := by
  change (packets y p).map (active y p) = (packets x p).map (active x p)
  by_cases here : p = a.payload.val
  · subst p
    have more := E.more real j i r at' other mem
    have zero : saved x.packets a.payload.val = 0#u32 := by
      by_contra h
      exact more (copies.single _ e E.stored h).1
    rw [E.table]
    beta_reduce
    rw [ite_eq_left rfl, ite_eq_right (fun h => more h.1), E.stored, Option.map_some, Option.map_some,
      active_zero (copies.cleared E.raw), active_zero zero]
    rfl
  · exact active_same (E.raw.other p here)

/-- **`Real` survives a completion.** -/
theorem Released.real (real : Real (storage sentBits hosts) x) : Real (storage sentBits hosts) y := by
  refine ⟨E.whole.trans real.whole, E.single, E.store, ?_, ?_, ?_⟩
  · intro p e' stored
    have count := transmissions_replaced (p := p) (u := N) E.old
    rw [E.release.perm.count_eq p, List.count_cons] at count
    simp only [beq_iff_eq] at count
    have total : serving (storage sentBits hosts) y p + (if a.payload.val = p then 1 else 0) =
        serving (storage sentBits hosts) x p := by
      cases k
      · simp only [serving, E.own, E.kinds .switch (by decide)]; omega
      · simp only [serving, E.own, E.kinds .host (by decide)]; omega
    rw [E.table] at stored
    by_cases here : p = a.payload.val
    · subst here
      simp only [ite_true] at stored total
      split at stored
      · cases stored
      · obtain rfl := Option.some.inj stored
        have := real.counted _ e E.stored
        simp only; omega
    · simp only [here, ite_false] at stored
      have := real.counted _ e' stored
      rw [if_neg (Ne.symm here)] at total
      omega
  · intro p e' stored gone j r mem
    rw [E.table] at stored
    obtain ⟨e0, stored0, gone0⟩ : ∃ e0, packets x p = some e0 ∧ e0.resident.terminal = true := by
      by_cases here : p = a.payload.val
      · subst here
        simp only [ite_true] at stored
        split at stored
        · cases stored
        · obtain rfl := Option.some.inj stored; exact ⟨e, E.stored, gone⟩
      · simp only [here, ite_false] at stored; exact ⟨e', stored, gone⟩
    by_cases kinds : j = k
    · subst kinds
      rw [E.own] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact real.idle p e0 stored0 gone0 j r old
      · rw [E.release.waiting]
        exact real.idle p e0 stored0 gone0 j _ (List.mem_of_getElem? E.old)
    · exact real.idle p e0 stored0 gone0 j r (E.kinds j kinds ▸ mem)
  · intro p e' stored gone
    rw [E.table] at stored
    by_cases here : p = a.payload.val
    · subst here
      simp only [ite_true] at stored
      split at stored
      · cases stored
      · rename_i more
        obtain rfl := Option.some.inj stored
        have := real.leaves _ e E.stored gone
        have : e.resident.transmitters ≠ 1 := fun one => more ⟨one, gone⟩
        simp only; omega
    · simp only [here, ite_false] at stored
      exact real.leaves p e' stored gone

end Rows

/-- The decoded input of an arm is the row at its slot. -/
theorem input {before : MachineState (family (Role H))} {m : NodeDescriptor} {R : Row (Role H m.kind)}
    {t : Model.Table} {rows : List (Row (Role H m.kind))}
    (read : (rows.map (decode (R := Role H) t))[m.stateSlot]? = some (before.localState m))
    (old : rows[m.stateSlot]? = some R) : before.localState m = decode t R := by
  rw [List.getElem?_map, old] at read
  exact (Option.some.inj read).symm

/-- **A completion records the same in both.** The bit of the table may be newer than that of the event;
    the record then has it already. -/
theorem departed_booked {image : SimulationImage (family (Role H))} {a : Raw} {mark : Bool} {d : RustTime.image.PacketDescriptor}
    {s : MachineState (family (Role H))} (identity : image.wirePacket (wire a mark) =
      ⟨a.payload.val, (factsOf d).flow.val, (factsOf d).size.val, (factsOf d).kind⟩)
    (named : d.id.val = a.payload.val) (wf : MachineWellFormed image s)
    (bit : d.ecn_marked = mark ∨ Trace.Marked s.observedPackets a.payload.val) :
    Ledger.Booked HostArm.kindOf s.observedPackets [.departed d a.key]
      { summary := Trace.departed (image.wirePacket (wire a mark)).sizeBytes
        packets := [(image.wirePacket (wire a mark)).toDescriptor mark]
        departures := [⟨(wire a mark).key, a.payload.val, (wire a mark).key.timeNs⟩], arrivals := [] } := by
  have base : Trace.descriptor HostArm.kindOf d =
      { (image.wirePacket (wire a mark)).toDescriptor mark with ecnMarked := d.ecn_marked } := by
    rw [identity]; simp only [Trace.descriptor, PacketIdentity.toDescriptor, named]; rfl
  refine ⟨?_, fun sorted => ?_, ?_, rfl⟩
  · rw [identity]
    simp [Ledger.notes, Ledger.Entry.note, RunSummary.add, RunSummary.zero, Trace.departed, factsOf]
  · simp only [Ledger.notes, Ledger.Entry.note, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil, base]
    rcases bit with same | mark'
    · rw [same]; rfl
    · exact Trace.Marked.same (by rw [identity]; exact mark') sorted _
  · simp only [Ledger.notes, Ledger.Entry.note, List.foldr_cons, List.foldr_nil, named]; rfl

/-- **From `Released` to D1g's interface.** An arm adds only what its port
    decides: the wake, the discipline's step, and the parts of `Inv` that read
    its private state. -/
theorem Released.shown {A Y : Type} {d : Driver A Rust Y} {disc : Discipline (Role H)}
    {good : Kept → Prop} {marks : Mark} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {before : MachineState (family (Role H))}
    {h : model.TransitionHandler} {m : NodeDescriptor} {a : Raw} {children : Children}
    {R N : Row (Role H m.kind)} {next : Option U64} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {seq : U64}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (buf : TimerBuffer d (view (storage sentBits hosts) image (Inv sentBits image hosts good course payloads reached)))
    (held : buf.held = (storage sentBits hosts).timers)
    (rest' : buf.rest = Rest (storage sentBits hosts) image (Inv sentBits image hosts good course payloads reached))
    (sync : Synced image (view (storage sentBits hosts) image
      (Inv sentBits image hosts good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : m ∈ image.nodes) (owner : m.id = a.target.val) (role : handler h = (m.kind, .txComplete))
    (done : a.kind = .TxComplete)
    (read : before.localState m = decode ((storage sentBits hosts).table x) R)
    (E : Released (storage sentBits hosts) x y m.stateSlot a R N next e seq children)
    (token : next.map (·.val) = disc.tokenAt m.kind
      (decode (R := Role H) ((storage sentBits hosts).table x) R).privateState a R.queue)
    (finish : N.rest = disc.finishAt m.kind (decode (R := Role H) ((storage sentBits hosts).table x) R).privateState a)
    (fine : Good sentBits hosts good y)
    (counts : counters payloads (decode (R := Role H) ((storage sentBits hosts).table x) R) ≤
      counters payloads (decode (R := Role H) ((storage sentBits hosts).table y) N))
    (clock : ClockAt (decode (R := Role H) ((storage sentBits hosts).table y) N))
    (behind : BehindAt a.key.time_ns.val (decode (R := Role H) ((storage sentBits hosts).table y) N))
    (lined : LinedAt (decode (R := Role H) ((storage sentBits hosts).table y) N))
    (still : (reads (H := H) SPRAY net fits payloads).still x)
    (told : (∀ e ∈ children.val, e.key.origin_node.val = m.id ∧
      before.nextOriginSeq m.id ≤ e.key.origin_seq.val) → ∀ e ∈ children.val,
        marks e = (reads (H := H) SPRAY net fits payloads).bit y e)
    {source : Nat → Option CutSource} {oldHeader newHeader known : Nat → Prop} {events : List Event}
    (call : CutCall image course source before m (wire a (marks a)) events oldHeader newHeader known)
    (names : reserved R next a.payload.val = true → (next.getD a.payload).val ∈ R.queue ∨
      m.kind = .host ∧ next.getD a.payload = a.payload)
    (stays : ∀ {seq rows req r}, Completes image disc h m a (marks a) (before.localState m) seq rows req r →
      seq.val = before.nextOriginSeq m.id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (storage sentBits hosts).timers y = req.toList →
      Stores image course (reads SPRAY net fits payloads) x y before m (project marks a) r →
      Moves image (counters payloads) course before m (project marks a) r →
      reached y (materializeScalarResult image m (project marks a) r before)) :
    ∃ seq rows req r, Shown buf image (Completes image disc) marks before x y m h a children
      seq rows req r := by
  obtain ⟨_, range, real, _, sound, on, ticking, issued, ⟨lining, copies⟩, _⟩ := sync.valid
  obtain ⟨id, k, place⟩ := m
  have doneW : (project marks a).kind = .txComplete := congrArg kind done
  have phase : a.key.phase.val = 1 := by
    have := sound.phases _ live.1; rw [doneW] at this; exact this
  obtain ⟨inService, bit⟩ := sound.serving _ live.1 doneW _ mem owner
  have snapshot : (before.localState ⟨id, k, place⟩).marked.contains a.payload.val = marks a := bit.symm
  have holds : Holds image (before.localState ⟨id, k, place⟩) a.payload.val :=
    ⟨sound.copies _ mem, inService, sound.marks _ mem, fun host => by rw [read]; exact E.host host⟩
  let p := (decode (R := Role H) ((storage sentBits hosts).table x) R).privateState
  let marked := (decode (R := Role H) ((storage sentBits hosts).table x) R).marked
  let reserve := reserved R next a.payload.val
  let mid : NodeDescriptor := ⟨id, k, place⟩
  let final : Private (Role H k) :=
    { completed p (disc.finishAt k p a) reserve a.payload.val with
      cursor := seq.val + (if reserve then 1 else 0) }
  let result := (Egress.finishFrame image mid p final R.queue marked a seq reserve (marks a)
    (next.getD a.payload) (p.services a.payload.val) (p.remaining a.payload.val)).result
  rw [read] at snapshot holds
  have absent : a.payload.val ∉ R.queue := holds.absent
  have tableAt : ∀ i ∈ R.queue, (storage sentBits hosts).table y i = (storage sentBits hosts).table x i := by
    intro i mem
    change (packets y i).map resident = (packets x i).map resident
    rw [E.table]; simp [show i ≠ a.payload.val from fun eq => absent (eq ▸ mem)]
  have order : Egress.CompletionOrder image mid a (marks a) R.queue seq reserve (next.getD a.payload) := by
    have h := copies.completionOrder (token := next.getD a.payload) (reserve := reserve) (seq := seq)
      ids call mem doneW phase (by rw [read]; exact names)
    rw [read] at h
    exact h
  have use : CutHistory.PortUse image mid (project marks a) (before.localState mid) result := by
    intro sw c inside _ _
    simp only [result, Egress.finishFrame] at inside
    split at inside
    · rename_i sending
      obtain rfl := List.mem_singleton.mp inside
      rcases names sending with queued | ⟨host, _⟩
      · exact .inl (by rw [read]; exact queued)
      · exact absurd (host.symm.trans sw) (by decide)
    · contradiction
  have written : decode (R := Role H) ((storage sentBits hosts).table y) N = result.nextState := by
    have distinct : R.committed.Nodup := (List.nodup_append.mp holds.copies).2.1
    have cur : N.cursor = R.cursor + (if reserve then 1 else 0) := E.before.symm ▸ E.after
    have write := E.release.decode (R := Role H) (k := k) distinct absent tableAt
      (fun j ne => active_same (E.raw.other j ne)) E.departed cur
    rw [write, finish]
    change (⟨completed p _ reserve a.payload.val, _, _, _⟩ : RoleState (family (Role H)) k) = _
    have start : seq.val = p.cursor := E.before.symm
    rw [← Completes.stored _ _ _ _ start]
    rfl
  have body : Completes image disc h mid a (marks a) (before.localState mid) seq
      (if reserve then [Host.wake { a with payload := next.getD a.payload } seq] else []) none
      result := by
    refine ⟨p, R.queue, marked, next, reserve, mem, owner, done, role, phase, ⟨E.room, order⟩, ?_, snapshot, ?_,
      token, rfl, rfl, rfl, rfl⟩
    · have serving := Row.services_eq (R := Role H) (k := k) ((storage sentBits hosts).table x) E.release.busy
      rw [read, show p.services a.payload.val = R.committed from serving]; rfl
    · rw [read]; exact holds
  have stateN : Wrote (storage sentBits hosts) x y mid N :=
    { own := E.own
      kinds := E.kinds
      others := fun j i r at' other => .of (E.others real j i r at' other)
        (E.others_active real copies j i r at' other) }
  have declared := cursorAt_declared (S := storage sentBits hosts) ids range mem
  have size : (if reserve then [Host.wake { a with payload := next.getD a.payload } seq]
      else []).length = if reserve then 1 else 0 := by cases reserve <;> rfl
  have batch : children.val = (if reserve then
      [Host.wake { a with payload := next.getD a.payload } seq] else []).map Recorded.event := by
    rw [E.sent]
    change (if reserve then _ else _) = _
    cases reserve <;> simp
  have start : seq.val = cursorAt (storage sentBits hosts) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 := E.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3, E.before]
  have cursor : seq.val = before.nextOriginSeq id := start.trans (congrFun sync.cursor id)
  have marked' : ∀ row ∈ (if reserve then [Host.wake { a with payload := next.getD a.payload } seq] else []),
      marks row.event = row.marked := by
    intro row' inside
    have told := told (fun e sent => by
      rw [batch] at sent
      obtain ⟨row, inside, rfl⟩ := List.mem_map.mp sent
      cases on : reserve <;> simp only [on, ite_true, Bool.false_eq_true, ite_false, List.mem_singleton,
        List.not_mem_nil] at inside
      subst inside; exact ⟨owner.symm, cursor.ge⟩) row'.event (batch ▸ List.mem_map.mpr ⟨row', inside, rfl⟩)
    cases on : reserve <;> simp only [on, ite_true, Bool.false_eq_true, ite_false, List.mem_singleton,
      List.not_mem_nil] at inside
    subst inside; exact told
  have identity : image.wirePacket (wire a (marks a)) =
      copyOf a.payload.val (transmitted x a.payload.val e.descriptor) :=
    copies.serving _ live.1 doneW e E.stored
  refine ⟨seq, _, none, result, ⟨body, start, batch, marked', ?_, ?_, ?_, ?_, fun sees => ?_, .none E.paths (firstSent_own (fun q inside => ?_) (.inr doneW))⟩⟩
  rotate_right
  · obtain rfl := List.mem_singleton.mp inside
    rw [identity]; rfl
  · rw [held, E.timers]; exact (List.append_nil _).symm
  · change Model.arena (storage sentBits hosts) y = _
    rw [stateN.arena, written]; rfl
  · rw [size]
    exact stateN.cursor owned ids range mem E.after
  · have on' := on.step distinct wf.1 ids mem live.1 owner (body.travels course)
    have issued' : Issued image (counters payloads)
        (materializeScalarResult image mid (project marks a) result before) := by
      refine issued.step wf.1 ids mem ⟨?_, ?_⟩
      · rw [read, ← written]; exact counts
      · rintro i (kept | ⟨c, inside, came, _⟩)
        · refine .inl (issued.held _ mem i ?_)
          obtain ⟨_, queue, _, moved, _, _⟩ := body.shape
          rw [RoleState.wireCopies, queue, List.mem_append] at kept
          exact List.mem_append.mpr (kept.imp_right fun h => moved.mem_iff.mpr (List.mem_cons_of_mem _ h))
        · have idle := (body.shape.2.2.2.2.2 c inside).1
          rcases came with came | came <;> rw [idle] at came <;> cases came
    have moves : Moves image (counters payloads) course before mid (project marks a) result := by
      refine ⟨body.travels course, fun p waits unused => ?_, fun c inside came => ?_, fun c inside timer => ?_, ?_,
        fun c inside => (by constructor <;> intro came <;> rw [(body.shape.2.2.2.2.2 c inside).1] at came <;> cases came), by rw [read, ← written]; exact counts, body.keeps.copies, on, issued, on', issued'⟩
      · exact absurd (List.mem_append_left _ (body.shape.2.1 ▸ waits)) (unused.1 _ mem)
      · have idle := (body.shape.2.2.2.2.2 c inside).1
        rcases came with came | came <;> rw [idle] at came <;> cases came
      · have := timer.1; rw [(body.shape.2.2.2.2.2 c inside).1] at this; cases this
      · intro c inside kind'
        rw [(body.shape.2.2.2.2.2 c inside).1] at kind'; cases kind'
    rw [rest']
    refine ⟨stateN.range range, E.real real, fine, ?_, on', ?_, issued',
      ⟨lining.step (written ▸ lined), copies.finish wf.1 live.1 doneW
        (fun c child => ⟨(body.shape.2.2.2.2.2 c child).1, (body.shape.2.2.2.2.2 c child).2.2⟩) E.raw⟩,
      stays body cursor batch marked' (E.timers.trans sync.valid.1)
        (stores still E.net E.quiet E.paths E.store E.same (by rw [read, ← written]; exact counts)
          (fun p waits => body.shape.2.1 ▸ waits) (fun _ _ _ => .inl (by rw [E.records]))
          (fun p => .inl (congrFun E.content p)) (fun c inside came => absurd came fun came => by
            have idle := (body.shape.2.2.2.2.2 c inside).1
            rcases came with came | came <;> rw [idle] at came <;> cases came)
          (fun c inside timer => by
            have idle := (body.shape.2.2.2.2.2 c inside).1
            rw [timer.1] at idle; cases idle)
          (fun c inside kind => by
            have idle := (body.shape.2.2.2.2.2 c inside).1
            rw [kind] at idle; cases idle)
          mem use (body.resides (reads := reads SPRAY net fits payloads) (x := x) (y := y) fun p => congrFun E.content p)) moves⟩
    · exact sound.step wf.1 ids mem live.1 owner
        (Completes.effects oracle body before).wire body.keeps
    · exact ticking.step wf.1 mem live.1 (least_first live)
        ⟨written ▸ clock, written ▸ behind, fun c inside => (body.shape.2.2.2.2.2 c inside).2.2.ge⟩
  · -- Rust records the packet with the CE bit that the table has now.
    have named : (transmitted x a.payload.val e.descriptor).id.val = a.payload.val := by
      rw [transmitted_id]; exact stored_id real.store E.stored
    have bit := sees.serves _ live.1 doneW e E.stored
    refine Reports.step sees wf (es := [.departed (transmitted x a.payload.val e.descriptor) a.key])
      (departed_booked identity named wf (by rw [transmitted_mark]; exact bit)) E.wrote ?_
      fun c inside kind' => by rw [(body.shape.2.2.2.2.2 c inside).1] at kind'; cases kind'
    intro p e' stored
    have own : ((image.wirePacket (wire a (marks a))).toDescriptor (marks a)).id = a.payload.val := by rw [identity]; rfl
    have sole : ∀ q ∈ result.observedPackets, q = (image.wirePacket (wire a (marks a))).toDescriptor (marks a) :=
      fun q mem => List.mem_singleton.mp mem
    rw [E.table] at stored
    by_cases here' : p = a.payload.val
    · subst here'
      simp only [ite_true] at stored
      split at stored
      · cases stored
      obtain rfl := Option.some.inj stored
      rcases bit with same | mark
      · cases on : marks a with
        | true => exact .inr (.inl ⟨_, List.mem_singleton.mpr rfl, own, on⟩)
        | false =>
          have off : e.descriptor.ecn_marked = false := same.trans on
          exact .inr (.inr ⟨fun mark => absurd (off.symm.trans mark) Bool.false_ne_true, .inl ⟨e, E.stored, rfl⟩⟩)
      · exact .inl mark
    · simp only [here', ite_false] at stored
      exact .inr (.inr ⟨fun _ q mem is => here' (by rw [← is, sole q mem, own]), .inl ⟨e', stored, rfl⟩⟩)

end DispatchProof.SwitchArm
