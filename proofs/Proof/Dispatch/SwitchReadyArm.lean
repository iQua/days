import Proof.Dispatch.SwitchTook
import Proof.Dispatch.ServeResides
import Proof.Dispatch.HostArm
import Proof.Dispatch.Alarm
import Proof.Dispatch.CreditChoice
import Proof.Dispatch.PortFacts
import Proof.Dispatch.ReadyCopies

/-! # The arm `switch_tx_ready` at D1g's interface

`ready_handles` holds for any discipline and any queue position. A row
supplies the effect of the call (`Took`) and `Starts`. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf pathVia via_link decodes Paths Known Wired Listed pathsOf service_sent remarked kindOf senders)
open scoped HostArm

/-! ## Lists -/

theorem moved_perm {α : Type} {l : List α} {i : Nat} {a : α} (at' : l[i]? = some a) :
    (l.eraseIdx i ++ [a]).Perm l := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact List.perm_append_comm.trans (List.getElem_cons_eraseIdx_perm fits)

/-- A start moves a packet from the queue to the wire. The WFQ clock stays. -/
theorem clock_served {kept kept' : Kept} {ids : List Nat}
    {seen : List Seen} {i a : Nat} {x : Seen} (clock : Clock kept ids seen)
    (same' : wfqOf kept' = wfqOf kept) (at' : ids[i]? = some a) (here : seen[i]? = some x) :
    Clock kept' (ids.eraseIdx i ++ [a]) (seen.eraseIdx i ++ [x]) := by
  have perm : (descriptors (seen.eraseIdx i ++ [x])).Perm (descriptors seen) :=
    (moved_perm here).filterMap _
  constructor
  · have last := congrArg (·[i]?) clock.named
    simp only [List.getElem?_map, at', here, Option.map_some, Option.some.injEq] at last
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, last,
      ← List.eraseIdx_map, ← List.eraseIdx_map, clock.named]
  · intro wfq which; exact clock.valid wfq (same' ▸ which)
  · intro wfq which d mem; exact clock.tagged wfq (same' ▸ which) d (perm.mem_iff.mp mem)
  · intro wfq which c fits
    rw [clock.counted wfq (same' ▸ which) c fits, perm.countP_eq]

/-! ## `Real` after the call -/

variable {sentBits : SentBits} {HPCC SPRAY TRIM : Bool} {policy : Policy} {x y : Rust}
  {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
  {slot : Nat} {R N : Row Kept}

theorem Took.moved (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) :
    Moved sentBits x y slot R N := by
  cases T with
  | idle moved => exact moved
  | serve moved => exact moved

theorem Took.free (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) : R.busy = none := by
  cases T with
  | idle _ free => exact free
  | serve _ free => exact free

/-- A switch row is decoded from the state of its slot. -/
theorem row_of (at' : ((hostStorage sentBits).rows x .switch)[slot]? = some R) :
    ∃ s, R = row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s := by
  have at' : (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image) :
    List (Row Kept))[slot]? = some R := at'
  rw [List.getElem?_mapIdx] at at'
  obtain ⟨s, _, eq⟩ := Option.map_eq_some_iff.mp at'
  exact ⟨s, eq.symm⟩

/-- **`p` is the control packet of this call.** The policy sent it from the LP's
    cursor. It was not stored before, and the port has a link out. -/
def Added (policy : Policy) (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (R : Row Kept)
    (p : Nat) : Prop :=
  ∃ (i : Nat) (first : U64) (f : Recorded) (d packet : image.PacketDescriptor)
    (way : Option spray.DecodedPath) (link : image.LinkDescriptor) (target : event.NodeId),
    R.cursor = first.val ∧ policy.sends R.rest (seenIn x R.queue) i parent first = some (f, d) ∧
      p = f.event.payload.val ∧ packets x p = none ∧
      packets y p = some ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩ ∧
      link.source = node.id ∧ wayOut way R.rest packet = some (link, target)

/-- What the call did to one packet of the store. -/
theorem Took.entry (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) (p : Nat) :
    Added policy x y node parent R p ∨ packets y p = packets x p ∧ N.busy ≠ some p ∨
      (p ∈ R.queue ∧ N.busy = some p) ∧ ∃ e bit, packets x p = some e ∧ packets y p =
        some { e with descriptor := remarkedAt e.descriptor bit
                      resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
  cases T with
  | idle _ free _ after same =>
    refine .inr (.inl ⟨by simp only [packets, same], ?_⟩)
    rw [after]; simp [free]
  | @serve i payload e link target arrival departure first cursor last way mid frame
      moved _ _ at' _ after stored _ _ sends novel table _ source _ path _ _ started =>
    have old : (∀ f ∈ frame, p ≠ f.1.event.payload.val) → packets y p = packets x p ∧ N.busy ≠ some p ∨
        (p ∈ R.queue ∧ N.busy = some p) ∧ ∃ e bit, packets x p = some e ∧ packets y p =
          some { e with descriptor := remarkedAt e.descriptor bit
                        resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
      intro other
      have : packets y p = if p = payload.val then
          some { e with descriptor := remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i parent)
                        resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
          else packets x p := by
        rw [table]
        cases frame with
        | none => rfl
        | some f => exact ite_eq_right (other f rfl)
      by_cases here : p = payload.val
      · subst here
        exact .inr ⟨⟨List.mem_of_getElem? at', by rw [after]⟩, e, _, stored, by rw [this, ite_eq_left rfl]⟩
      · exact .inl ⟨by rw [this, ite_eq_right here], by rw [after]; simpa using Ne.symm here⟩
    cases frame with
    | none => exact .inr (old (by simp))
    | some f =>
      by_cases here : p = f.1.event.payload.val
      · refine .inl ⟨i, first, f.1, f.2, _, way, link, target, started, sends, here, here ▸ novel f rfl, ?_, source, path⟩
        rw [table]; exact ite_eq_left here
      · exact .inr (old fun g mem => by cases mem; exact here)

/-- The packets that do not leave stay as they are, except that the control packet enters the store. -/
theorem Took.elsewhere (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) (other : N.busy ≠ some p) : packets y p = packets x p :=
  ((T.entry p).resolve_left old).elim And.left fun h => absurd h.1.2 other

/-- The table that every LP decodes keeps every packet that does not leave, except that the control
    packet enters it. -/
theorem Took.table (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) (other : N.busy ≠ some p) :
    (hostStorage sentBits).table y p = (hostStorage sentBits).table x p :=
  congrArg (Option.map resident) (T.elsewhere old other)

/-- The packet that leaves changes its CE bit at most, and a port does not see that bit. -/
theorem Took.seen (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) :
    ((hostStorage sentBits).table y p).map Resident.seen = ((hostStorage sentBits).table x p).map Resident.seen := by
  change ((packets y p).map _).map _ = ((packets x p).map _).map _
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, _, was, now⟩
  · rw [same]
  · rw [was, now]; rfl

/-- The packets that the store shows as running stay as they are, but for the control packet and the one that leaves. -/
theorem Took.content (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) (other : N.busy ≠ some p) : SwitchArm.content y p = SwitchArm.content x p := by
  unfold SwitchArm.content
  rw [T.elsewhere old other]

/-- The call changes no descriptor, but for its CE bit. -/
theorem Took.same (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, _, was, now'⟩
  · exact ⟨e', same ▸ now, .refl _⟩
  · obtain rfl := Option.some.inj (now.symm.trans now')
    exact ⟨e, was, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Took.lengths (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) :
    saved y.packets = saved x.packets := by
  cases T with
  | idle _ _ _ _ same => rw [same]
  | serve _ _ _ _ _ _ _ _ _ _ _ _ lengths => exact lengths

theorem Took.shorter (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) :
    ∀ p ∈ N.queue, p ∈ R.queue := by
  cases T with
  | idle _ _ _ after => subst after; exact fun _ mem => mem
  | serve _ _ _ _ _ after => subst after; exact fun _ mem => List.mem_of_mem_eraseIdx mem

/-- **`Real` survives the call**, if no LP held the id of the control packet. -/
theorem Took.real (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N)
    (real : Real (hostStorage sentBits) x)
    (apart : ∀ p, Added policy x y node parent R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage sentBits).rows x k → p ∉ r.wire) : Real (hostStorage sentBits) y := by
  have M := T.moved
  have hostRows : (hostStorage sentBits).rows y .host = (hostStorage sentBits).rows x .host := M.hosts
  have oldRow : R ∈ (hostStorage sentBits).rows x .switch := List.mem_of_getElem? M.old
  have busy : ∀ p, N.busy = some p → p ∈ R.queue := by
    intro p at'
    cases T with
    | idle _ free _ after => rw [after] at at'; simp [free] at at'
    | serve _ _ _ here _ after => rw [after] at at'; cases at'; exact List.mem_of_getElem? here
  have none' : ∀ p, Added policy x y node parent R p → serving (hostStorage sentBits) x p = 0 ∧ N.busy ≠ some p := by
    intro p new
    refine ⟨?_, fun at' => apart p new .switch R oldRow (List.mem_append_left _ (busy p at'))⟩
    have away : ∀ k, ((hostStorage sentBits).rows x k).countP (fun r => decide (r.busy = some p)) = 0 := by
      intro k
      rw [List.countP_eq_zero]
      intro r inside at'
      exact apart p new k r inside (List.mem_append_right _ (by simpa using at'))
    simp only [serving]
    exact Nat.add_eq_zero_iff.mpr ⟨away .host, away .switch⟩
  refine ⟨M.whole.trans real.whole, M.single, ?_, ?_, ?_, ?_⟩
  · cases T with
    | idle _ _ _ _ same => rw [same]; exact real.store
    | serve _ _ _ _ _ _ _ _ store => exact store
  · intro p e' stored'
    have count := countP_replaced (P := fun r : Row Kept => decide (r.busy = some p)) (b := N) M.old
    simp only [T.free, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero,
      decide_eq_true_eq] at count
    have count' : (((hostStorage sentBits).rows x .switch).set slot N).countP (·.busy = some p) =
        ((hostStorage sentBits).rows x .switch).countP (·.busy = some p) + if N.busy = some p then 1 else 0 :=
      count
    have more : serving (hostStorage sentBits) y p =
        serving (hostStorage sentBits) x p + if N.busy = some p then 1 else 0 := by
      simp only [serving, hostRows, M.new]; omega
    rw [more]
    rcases T.entry p with new | ⟨same, idle⟩ | ⟨⟨_, serves⟩, e, _, was, now⟩
    · obtain ⟨zero, idle⟩ := none' p new
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, now, _⟩ := new
      obtain rfl := Option.some.inj (stored'.symm.trans now)
      simp [zero, idle]
    · rw [ite_eq_right idle]; exact real.counted p e' (same ▸ stored')
    · obtain rfl := Option.some.inj (stored'.symm.trans now)
      have := real.counted p e was
      change _ = e.resident.transmitters + 1
      rw [ite_eq_left serves]; omega
  · intro p e' stored' gone k r mem
    rcases T.entry p with new | old
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, now, _⟩ := new
      obtain rfl := Option.some.inj (stored'.symm.trans now)
      cases gone
    have was : ∃ e, packets x p = some e ∧ e.resident.terminal = true := by
      rcases old with ⟨same, _⟩ | ⟨_, e, _, was, now⟩
      · exact ⟨e', same ▸ stored', gone⟩
      · obtain rfl := Option.some.inj (stored'.symm.trans now)
        exact ⟨e, was, gone⟩
    obtain ⟨e, was, gone⟩ := was
    cases k with
    | host => exact real.idle p e was gone .host r (hostRows ▸ mem)
    | switch =>
      rw [M.new] at mem
      rcases List.mem_or_eq_of_mem_set mem with old' | rfl
      · exact real.idle p e was gone .switch r old'
      · exact fun waits => real.idle p e was gone .switch _ oldRow (T.shorter p waits)
  · intro p e' stored' gone
    rcases T.entry p with new | ⟨same, _⟩ | ⟨_, e, _, was, now⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, now, _⟩ := new
      obtain rfl := Option.some.inj (stored'.symm.trans now)
      cases gone
    · exact real.leaves p e' (same ▸ stored') gone
    · obtain rfl := Option.some.inj (stored'.symm.trans now)
      exact Nat.succ_pos _

/-! ## The arm -/

/-- The parts of the link control of a port fit together. -/
def Mixed (kept : Kept) : Prop := ∀ q, kept.queues = [q] → SwitchArm.Compatible q.pfc

/-- What a discipline owes for the packet it starts, on the LPs that satisfy
    `good`. A start pays for no virtual time and keeps both orders of the queue. -/
structure Starts (policy : Policy) (good : Kept → Prop) : Prop where
  keeps : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → good (policy.start kept seen i parent)
  clock : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → wfqOf (policy.start kept seen i parent) = wfqOf kept
  /-- The packets behind the high FIFO stay in order. The FIFO loses its own head only. -/
  order : ∀ {kept : Kept} {queue : List Nat} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → Mixed kept → policy.pick kept queue seen = some i →
    (∀ rest, SameOrder kept (policy.start kept seen i parent) rest) ∧
      (behind (policy.start kept seen i parent) (seen.eraseIdx i)).Sublist (behind kept seen)
  mixed : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → Mixed kept → Mixed (policy.start kept seen i parent)
  wires : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → HostArm.wiresOf (policy.start kept seen i parent).queues = HostArm.wiresOf kept.queues
  classes : ∀ {kept : Kept} {queue : List Nat} {seen : List Seen} {i : Nat} {parent : event.Event}
    {cursor : Nat} {later : U64}, good kept → Lines kept cursor seen → queue.Nodup →
    seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some →
    policy.pick kept queue seen = some i → i ≤ Usize.max → cursor + 2 ≤ later.val →
    Classes (policy.start kept seen i parent) later.val (seen.eraseIdx i)

/-- At a port with an empty high FIFO each packet may leave. -/
theorem behind_low {kept : Kept} (low : headers kept = 0) (kept' : Kept) (seen : List Seen) (i : Nat) :
    (behind kept' (seen.eraseIdx i)).Sublist (behind kept seen) := by
  rw [behind_all low]
  exact (List.drop_sublist _ _).trans (List.eraseIdx_sublist seen i)

/-- New telemetry changes no other part of the link control. -/
theorem high_int (control : Option RustTime.image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    high (withInt control int) = high control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem compatible_int (control : Option RustTime.image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    SwitchArm.Compatible (withInt control int) ↔ SwitchArm.Compatible control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩) <;> simp [withInt, SwitchArm.Compatible]

theorem int_isSome (control : Option RustTime.image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    (withInt control int).isSome = control.isSome := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem tuning_int (q : RustTime.image.SwitchQueueState) (int : hpcc.SwitchIntState) :
    tuningOf { q with pfc := withInt q.pfc int } = tuningOf q := by
  unfold tuningOf
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- A new telemetry state in every queue. -/
def metering (kept : Kept) (int : hpcc.SwitchIntState) : Kept :=
  { kept with queues := kept.queues.map fun q => { q with pfc := withInt q.pfc int } }

theorem metering_queue {kept : Kept} {int : hpcc.SwitchIntState} {q : RustTime.image.SwitchQueueState}
    (one : (metering kept int).queues = [q]) : ∃ q0, kept.queues = [q0] ∧ q = { q0 with pfc := withInt q0.pfc int } := by
  obtain ⟨q0, one, eq⟩ := List.map_eq_singleton_iff.mp one
  exact ⟨q0, one, eq.symm⟩

/-- The start of a counting port is that of `policy`, with new telemetry at most. -/
theorem counting_start (HPCC : Bool) (policy : Policy) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    (counting HPCC policy).start kept seen i parent = policy.start kept seen i parent ∨ HPCC = true ∧
      ∃ int, (counting HPCC policy).start kept seen i parent = metering (policy.start kept seen i parent) int := by
  cases HPCC with
  | false => exact .inl rfl
  | true =>
    cases left : departing kept seen i parent.key.time_ns with
    | none => exact .inl (by simp only [SwitchReady.counting, ite_true, left])
    | some v => exact .inr ⟨rfl, v.1, by simp only [SwitchReady.counting, ite_true, left, metering]⟩

/-- A counting port owes what `policy` owes, if new telemetry keeps the fact of the port. -/
theorem Starts.counting {HPCC : Bool} {policy : Policy} {good : Kept → Prop} (starts : Starts policy good)
    (keeps : ∀ {kept : Kept}, HPCC = true → good kept → ∀ int, good (metering kept int)) :
    Starts (counting HPCC policy) good where
  keeps {kept seen i parent} fine := by
    have base := starts.keeps (seen := seen) (i := i) (parent := parent) fine
    rcases counting_start HPCC policy kept seen i parent with eq | ⟨on, int, eq⟩ <;> rw [eq]
    · exact base
    · exact keeps on base int
  clock {kept seen i parent} fine := by
    have base := starts.clock (seen := seen) (i := i) (parent := parent) fine
    rcases counting_start HPCC policy kept seen i parent with eq | ⟨_, int, eq⟩ <;> rw [eq]
    · exact base
    · refine Eq.trans ?_ base
      unfold wfqOf metering
      rcases (policy.start kept seen i parent).queues with _ | ⟨q, _ | ⟨_, _⟩⟩ <;> rfl
  order {kept queue seen i parent} fine mix picks := by
    have base := starts.order (seen := seen) (i := i) (parent := parent) fine mix picks
    rcases counting_start HPCC policy kept seen i parent with eq | ⟨_, int, eq⟩ <;> rw [eq]
    · exact base
    · refine ⟨fun rest q one => ?_, ?_⟩
      · obtain ⟨q0, one0, rfl⟩ := metering_queue one
        exact base.1 rest q0 one0
      · have same : headers (metering (policy.start kept seen i parent) int) = headers (policy.start kept seen i parent) := by
          simp only [headers, metering]
          rcases (policy.start kept seen i parent).queues with _ | ⟨q, _ | ⟨_, _⟩⟩ <;> try rfl
          simp only [List.map_cons, List.map_nil, high_int]
        rw [behind_same same]; exact base.2
  mixed {kept seen i parent} fine mix := by
    have base := starts.mixed (seen := seen) (i := i) (parent := parent) fine mix
    rcases counting_start HPCC policy kept seen i parent with eq | ⟨_, int, eq⟩ <;> rw [eq]
    · exact base
    · intro q one
      obtain ⟨q0, one0, rfl⟩ := metering_queue one
      exact (compatible_int _ _).mpr (base q0 one0)
  wires {kept seen i parent} fine := by
    have base := starts.wires (seen := seen) (i := i) (parent := parent) fine
    rcases counting_start HPCC policy kept seen i parent with eq | ⟨_, int, eq⟩ <;> rw [eq]
    · exact base
    · rw [← base]
      simp only [HostArm.wiresOf, metering, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, tuning_int, int_isSome]
  classes {kept queue seen i parent cursor later} fine lines unique named picks short after := by
    have base := starts.classes (parent := parent) fine lines unique named picks short after
    rcases counting_start HPCC policy kept seen i parent with eq | ⟨_, int, eq⟩ <;> rw [eq]
    · exact base
    · intro q control one which
      obtain ⟨q0, one0, rfl⟩ := metering_queue one
      exact base q0 control one0 ((pfcOf_int _ _).symm.trans which)

variable {image : SimulationImage (family (Role H))}

/-- **What the image and the run say of a control frame** that LP `n` sends for the
    event `a` from cursor `seq`: its packet has the next id of this LP, and it goes
    over a declared channel to the LP on its course. -/
structure Allowed (image : SimulationImage (family (Role H))) (course : Course) (fits : Facts → Prop)
    (n : NodeDescriptor) (a : Raw) (seq : U64) (f : Recorded) (d : RustTime.image.PacketDescriptor) : Prop where
  kind : f.event.kind = .RemoteArrival
  packet : f.event.payload = d.id
  plain : f.marked = false
  bit : d.ecn_marked = false
  id : d.id.val % image.nodes.length = n.id ∧ d.id.val / image.nodes.length = seq.val
  fits : fits (factsOf d)
  lane : (kindOf d.kind).deliveryLane ≠ some .service
  away : f.event.target.val ≠ n.id
  peer : ∃ peer ∈ image.nodes, f.event.target.val = peer.id
  onward : image.packetIdentity d.id.val = ⟨d.id.val, d.flow.val, d.size_bytes.val, kindOf d.kind⟩ →
    f.event.target.val ∈ course d.id.val ∧
      ∃ k ∈ image.channels, ChannelCarries image n.id f.wire k ∧ ChannelAdvance image (wire a false) f.wire k

/-- **Each control frame of the policy is allowed**, at every port that satisfies `good`. -/
def Frames (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (course : Course)
    (fits : Facts → Prop) (policy : Policy) (good : Kept → Prop) : Prop :=
  ∀ {n : NodeDescriptor} {kept : Kept} {seen : List Seen} {i : Nat} {a : Raw} {seq : U64} {f : Recorded}
    {d packet : RustTime.image.PacketDescriptor} {way : Option spray.DecodedPath}
    {link : RustTime.image.LinkDescriptor} {target : event.NodeId},
    n ∈ image.nodes → n.id = a.target.val → good kept → kept.net = net →
    wayOut way kept packet = some (link, target) → link.source = a.target →
    policy.sends kept seen i a seq = some (f, d) → Allowed image course fits n a seq f d

/-- A way out of a switch port leaves over a link of the image. -/
theorem way_link {way : Option spray.DecodedPath} {kept : Kept} {packet : RustTime.image.PacketDescriptor}
    {l : TimeProof.Hop} {t : U64} (path : wayOut way kept packet = some (l, t)) :
    ∃ egress, linkOf kept.net egress = some l ∧ pathVia kept.net way egress packet = some (l, t) := by
  unfold wayOut at path
  split at path
  · obtain ⟨egress, _, path⟩ := Option.bind_eq_some_iff.mp path
    exact ⟨egress, via_link path, path⟩
  · cases path

/-- The way out does not depend on the packet's CE bit. -/
theorem way_congr {way : Option spray.DecodedPath} {kept : Kept} {c d : RustTime.image.PacketDescriptor}
    (flow : c.flow = d.flow) (kind : c.kind = d.kind) : wayOut way kept c = wayOut way kept d := by
  unfold wayOut
  split
  · refine congrArg _ (funext fun egress => ?_)
    simp only [pathVia, HostArm.pathOf, HostArm.onward, flow, kind]
  · rfl

/-- The port that a run with these fixed values has. -/
abbrev portOf (HPCC TRIM : Bool) (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (policy : Policy)
    (other : Port (Role H)) : Port (Role H) := switchPort HPCC TRIM fix.carried (pathsOf fix.chosen) policy other

/-- A call that keeps the host rows changes nothing that the facts of a run read. -/
theorem quiet_rows {bits : SentBits} {x y : Rust} (same : HostArm.hosts bits y = HostArm.hosts bits x)
    (switches : HostArm.wires y.switch_states.val = HostArm.wires x.switch_states.val) (calm : HostArm.Calm x y) :
    HostArm.Quiet x y :=
  ⟨by rw [HostArm.senders_rows bits, HostArm.senders_rows bits, same],
    by rw [HostArm.others_rows bits, HostArm.others_rows bits, same], switches, calm⟩

/-- The LP `m` of the model image is a switch of the image. -/
theorem atSwitch_node {net : RustTime.image.SimulationImage} {m : NodeDescriptor} {t : Nat}
    (nodes : net.nodes.val.map descriptor = image.nodes) (mem : m ∈ image.nodes) (aim : t = m.id)
    (switch : m.kind = .switch := by rfl) : atSwitch net t = true := by
  rw [← nodes] at mem
  obtain ⟨n, declared, rfl⟩ := List.mem_map.mp mem
  rw [aim]
  refine atSwitch_here declared ?_
  cases k : n.kind with
  | Switch => rfl
  | Host => simp only [descriptor, k] at switch; cases switch

/-- The port decides on a packet that is data, or it does not trim. -/
theorem leaves_plain {kept : Kept} {seen : List Seen} {i : Nat} {stamp : Option Nat} {packet : RustTime.image.PacketDescriptor}
    (at' : seen[i]? = some (some (stamp, packet))) (some' : (leavesBy kept seen i).isSome = true) :
    ∃ q, kept.queues = [q] ∧ (trimOf q.pfc = none ∨ EcnProof.data packet.kind = true) := by
  unfold leavesBy at some'
  rw [at', Option.join_some] at some'
  split at some'
  · rename_i q _ found one is
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj is)
    split at some'
    · rename_i how
      refine ⟨q, one, ?_⟩
      simpa only [Bool.or_eq_true, Option.isNone_iff_eq_none] using how
    · cases some'
  · cases some'

theorem data_kind {k : RustTime.image.PacketKind} (data : EcnProof.data k = true) : kindOf k = .data := by
  have reads := (EcnProof.packet_kind_refines k).2
  rw [data] at reads
  cases k <;> first | rfl | simp [image.PacketKind.is_data] at reads

/-- A port marks data only, and only if it marks at departure. -/
theorem leaves_marks {policy : Policy} {kept : Kept} {seen : List Seen} {i : Nat} {a : Raw}
    (marks : marksLeaving policy kept seen i a = true) :
    ∃ q, kept.queues = [q] ∧ (atDeparture q.drop_mark).isSome = true ∧
      ∀ stamp packet, seen[i]? = some (some (stamp, packet)) → kindOf packet.kind = .data := by
  unfold marksLeaving at marks
  split at marks
  · rename_i ramp packet behind found _
    unfold leavesBy at found
    split at found
    · rename_i q stamp packet' one is
      split at found
      · obtain ⟨ramp', at', eq⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        refine ⟨q, one, by rw [at']; rfl, fun stamp' packet'' there => data_kind ?_⟩
        rw [there, Option.join_some] at is
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj is)
        by_contra other
        rw [marksAt, Bool.eq_false_iff.mpr other] at marks
        unfold mark_point.leaving ecn_ramp.ecn_ramp_decision at marks
        simp only [lift, bind_ok, Bool.false_eq_true, ite_false] at marks
        split at marks
        · rename_i mark
          split at mark
          · simp [ControlFrame.result] at mark
          · split at mark <;> simp [ControlFrame.result] at mark
        · cases marks
      · cases found
    · cases found
  · cases marks

/-- **The arm `switch_tx_ready`** for any row that supplies its effect. -/
theorem ready_handles {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage}
    {other : Port (Role H)}
    {good : Kept → Prop} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : Facts → Prop} {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    {call' : Rust → RustTime.image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxReady call')
    (took : ∀ {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
      {before out : alloc.vec.Vec event.Event}, Real (hostStorage fix.sent) x → Good fix.sent (HostArm.hosts fix.sent) good x →
      (∃ s, reached x s) → node.id = parent.target → node.kind = .Switch →
      (∀ r, ((hostStorage fix.sent).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest) → (∀ r, ((hostStorage fix.sent).rows x .switch)[node.state_slot.val]? = some r →
        (r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY (pathsOf fix.chosen) x r.queue) ∧
          Lines r.rest r.cursor (seenIn x r.queue)) → Ahead fix.sent SPRAY x node →
      call' x node parent before = ok (.Ok (), y, out) →
      ∃ R N, Took fix.sent HPCC SPRAY TRIM policy x y node parent before out node.state_slot.val R N)
    (starts : Starts (counting HPCC policy) good)
    (frames : Frames image net course fits policy good)
    (tuned : Tuned image net TRIM)
    (filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage fix.sent).rows x k).length = (image.stateArena k).length)
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxReady
      (Serves image (portOf HPCC TRIM fix policy other)) reached)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image (Inv fix.sent image (HostArm.hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image (Inv fix.sent image (HostArm.hosts fix.sent) good course payloads reached)) :
    HandlesAt buf image (Serves image (portOf HPCC TRIM fix policy other)) fix.marks .SwitchTxReady := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, arm⟩ := routes ran
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (hostStorage fix.sent).timers x shown before n .SwitchTxReady a old children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have point := run.cuts here call'
  have told := run.marked here call'
  have sends := run.sent here call'
  have given := run.hands here call'
  have made := run.made here call'
  have begun := fun {seq rows req r} => run.begun (seq := seq) (rows := rows) (req := req) (r := r) here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨timeless, range, real, fine, sound, on, ticking, issued, lines', trace⟩ := sync.valid
  obtain ⟨lining, copied⟩ := lines'
  have shape : handler .SwitchTxReady = (.switch, .txReady) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .switch := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxReady := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have isSwitch : n.kind = .Switch := by
    cases k : n.kind with
    | Switch => rfl
    | Host => simp only [descriptor, k] at kindN; cases kindN
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  let mid : NodeDescriptor := ⟨id, .switch, n.state_slot.val⟩
  rw [slotted] at read
  have single : ∀ r, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue := by
    intro r at3
    have eq : before.localState mid =
        decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) r := SwitchArm.input read at3
    have copies := sound.copies _ mem
    have clock := (ticking.clocks _ mem)
    rw [eq] at copies clock
    have both := clock.named
    simp only [List.map_append, RoleState.wireCopies] at both
    exact ⟨(List.nodup_append.mp copies).1, (List.append_inj both (by simp [decode])).1⟩
  -- The run's name for a stored packet is that of the whole packet.
  have named' : ∀ p e, packets x p = some e → image.packetIdentity p =
      let t := (factsOf e.descriptor).original net
      ⟨p, t.flow.val, t.size.val, t.kind⟩ := fun p e held => listed.packet (run.known trace _ _ (by
    change (packets x p).map _ = _
    rw [held]; rfl))
  -- The values that the run fixed for a packet that waits here.
  have known : ∀ {r}, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some r →
      ∀ {i : Nat} {payload : event.PayloadId} {e}, r.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      HostArm.Agrees image e.descriptor ∧ (image.packetIdentity payload.val).kind.deliveryLane = some .service ∧
        ∀ {v}, decodes SPRAY x e.descriptor = ok v → v = pathsOf fix.chosen e.descriptor.id := by
    intro r at3 i payload e waits stored named
    have waiting : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [SwitchArm.input read at3]; exact List.mem_of_getElem? waits
    have identity : fix.identity payload.val = some ((factsOf e.descriptor).original net) :=
      run.known trace _ _ (by
        change (packets x payload.val).map _ = _
        rw [stored]; rfl)
    obtain ⟨⟨t, is, travels⟩, path⟩ := run.waits trace mid mem _ waiting
    obtain rfl := Option.some.inj (identity.symm.trans is)
    obtain ⟨w, now, fixed⟩ := path (by
      change (packets x payload.val).map _ ≠ none
      rw [stored]; simp)
    refine ⟨listed.copy (net := net) (by rw [named]; exact identity) fun marked => ?_,
      by rw [listed.packet identity]; exact travels, fun decoded => ?_⟩
    · have some' := (point.state.active _ ⟨e, stored, marked⟩).1
      cases setting : image.trimming with
      | none => exact absurd (by simp [SimulationImage.cut, setting]) some'
      | some t => exact ⟨t, rfl, by rw [named]; exact copied.header _ e stored marked t setting⟩
    rw [chosen_decodes stored now decoded, named]
    simp only [pathsOf, fixed, Option.join_some]
  have paths : ∀ r, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some r →
      (r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY (pathsOf fix.chosen) x r.queue) ∧
        Lines r.rest r.cursor (seenIn x r.queue) := by
    intro r at3
    have lines := lining _ mem
    rw [SwitchArm.input read at3] at lines
    refine ⟨?_, lines⟩
    obtain ⟨unique, names⟩ := single r at3
    refine ⟨unique, names, fun p inside e stored way decoded => ?_⟩
    obtain ⟨i, at4⟩ := List.mem_iff_getElem?.mp inside
    have id : e.descriptor.id.val = p := by
      have := congrArg (·[i]?) names
      simp only [seenIn, List.getElem?_map, at4, Option.map_some, stored, Option.some.injEq] at this
      exact this
    rw [← id] at at4 stored
    exact (known at3 at4 stored rfl).2.2 decoded
  -- A header leaves only from a switch, and a whole packet only where the run has not cut it.
  have crosses : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
      {link : RustTime.image.LinkDescriptor},
      ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → link.source = n.id → Wiring.Crosses image net e.descriptor link := by
    intro R i payload e link at3 waits stored named source
    have waiting : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [SwitchArm.input read at3]; exact List.mem_of_getElem? waits
    have place : link.source.val = id := by rw [source]; exact owner'.trans owner.symm
    refine ⟨fun marked => ⟨⟨mid, mem, place.symm, rfl⟩, ?_⟩, fun plain => ?_⟩
    · have identity : fix.identity payload.val = some ((factsOf e.descriptor).original net) :=
        run.known trace _ _ (by
          change (packets x payload.val).map _ = _
          rw [stored]; rfl)
      rw [named, listed.bytes identity]
      exact header_bytes marked
    · rw [named, place]
      refine Bool.eq_false_iff.mpr fun h => ?_
      obtain ⟨e', now, marked⟩ := (point.state.queued mid mem _ waiting).mp h
      obtain rfl := Option.some.inj (stored.symm.trans now)
      exact plain marked
  -- The packet that leaves reaches the next LP of its course, and that LP does not hold it.
  have reaches : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
      {way : Option spray.DecodedPath} {link : RustTime.image.LinkDescriptor} {t : event.NodeId},
      ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok way →
      wayOut way R.rest e.descriptor = some (link, t) → link.source = n.id → Next course payload.val id t.val := by
    intro R i payload e way link t at3 waits stored named decoded path source
    obtain ⟨agrees, lane, chose⟩ := known at3 waits stored named
    obtain rfl := chose decoded
    obtain ⟨egress, _, onward⟩ := way_link path
    have here' : R.rest.net = net := by
      obtain ⟨_, rfl⟩ := row_of at3
      exact (run.still trace).1
    rw [here'] at onward
    have next := (wired.onward agrees onward (by
      rw [named]
      exact ⟨x, before, trace, by rw [stored]; simp⟩) (by rw [named]; exact lane)
      (crosses at3 waits stored named source)).2.1
    rw [named, source, show n.id.val = id from owner'.trans owner.symm] at next
    exact next
  have clear : Ahead fix.sent SPRAY x n := by
    intro R i payload e way link t at3 waits stored named decoded path source n' declared aim r there holds
    have onward := (reaches at3 waits stored named decoded path source).after (distinct _)
    have member := wired.nodes n' ((run.still trace).1 ▸ declared)
    have here : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [show before.localState mid = _ from SwitchArm.input read at3]; exact List.mem_of_getElem? waits
    have copy : payload.val ∈ (before.localState (descriptor n')).wireCopies := by
      rw [SwitchArm.input (sync.arena _ member) there]; exact List.mem_append_left _ holds
    have named' : (descriptor n').id = t.val := congrArg UScalar.val aim
    have back := (on.queued mid mem _ here).1 _ member (fun eq => onward.ne (by rw [← named', eq])) copy
    rw [named'] at back
    exact Nat.lt_asymm back.2.2 onward.2.2
  -- What the image says of this port.
  have still0 := run.still trace
  have fitted : ∀ r, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some r → Fitted TRIM r.rest := by
    intro r at3
    refine ⟨(paths r at3).2.controls, fun off q one => ?_⟩
    obtain ⟨departs, trims, _⟩ := tuned.plain off _ (List.mem_of_getElem? (port_kept still0 at3 one)) _ List.mem_cons_self
    simpa only [tuningOf, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using And.intro departs trims
  obtain ⟨R, N, T⟩ := took real fine ⟨_, trace⟩ (UScalar.eq_of_val_eq owner') isSwitch fitted paths clear arm
  have M := T.moved
  have input : before.localState mid =
      decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R := SwitchArm.input read M.old
  have phase : a.key.phase.val = 2 := by
    have := sound.phases _ live.1
    exact this.trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  have silent : fix.marks a = false := run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have busyR := T.free
  let p := (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R).privateState
  let bits := (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R).marked
  have inputEq : before.localState mid = ⟨p, R.queue, [], bits⟩ := by
    rw [input]; simp only [decode, busyR, p, bits, Option.toList_none]
  have unique : R.queue.Nodup := (single R M.old).1
  have localMarks : LocalMarksValid image (before.localState mid) := sound.marks _ mem
  have declared := cursorAt_declared (S := hostStorage fix.sent) ids range mem
  have oldRow : R ∈ (hostStorage fix.sent).rows x .switch := List.mem_of_getElem? M.old
  have suits : good R.rest := fine _ oldRow
  have onNet : R.rest.net = net := by
    obtain ⟨_, rfl⟩ := row_of M.old
    exact (run.still trace).1
  have counter : cursorAt (hostStorage fix.sent) image x id = before.nextOriginSeq id := congrFun sync.cursor id
  have start : R.cursor = cursorAt (hostStorage fix.sent) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 := M.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]
  have waiting : p.waiting = seenIn x R.queue := rfl
  -- The control packet is new: its id is the LP's next one.
  have here' : n.id = a.target := UScalar.eq_of_val_eq owner'
  have allowed : ∀ {i : Nat} {first : U64} {f : Recorded} {d packet : RustTime.image.PacketDescriptor}
      {way : Option spray.DecodedPath} {link : RustTime.image.LinkDescriptor} {target : event.NodeId},
      policy.sends R.rest (seenIn x R.queue) i a first = some (f, d) → link.source = n.id →
      wayOut way R.rest packet = some (link, target) → Allowed image course fits mid a first f d :=
    fun sent source path => frames mem owner suits onNet path (source.trans here') sent
  have counts : counters payloads (before.localState mid) = R.cursor := by rw [inputEq]; rfl
  have unissued : ∀ {p : Nat}, p % image.nodes.length = id → R.cursor ≤ p / image.nodes.length →
      ¬Below image (counters payloads) before p := by
    intro p mod high below
    have := below mid mem mod.symm
    change _ < counters payloads (before.localState mid) at this
    rw [counts] at this; omega
  have numbered : ∀ {p : Nat}, Added policy x shown n a R p →
      p % image.nodes.length = id ∧ p / image.nodes.length = R.cursor := by
    rintro p ⟨i, first, f, d, packet, way, link, target, start, sent, rfl, _, _, source, path⟩
    have ok := allowed sent source path
    rw [ok.packet, start]; exact ok.id
  -- A control packet is no packet of the service lane.
  have fresh : ∀ {p e'}, Added policy x shown n a R p → packets shown p = some e' →
      (kindOf e'.descriptor.kind).deliveryLane ≠ some .service := by
    rintro p e' ⟨i, first, f, d, packet, way, link, target, _, sent, _, _, entered, source, path⟩ stored
    obtain rfl := Option.some.inj (stored.symm.trans entered)
    exact (allowed sent source path).lane
  have plainly : ∀ {p e'}, Added policy x shown n a R p → packets shown p = some e' →
      (factsOf e'.descriptor).kind ≠ .roceTrimmed :=
    fun new now marked => fresh new now (by rw [show kindOf _ = _ from marked]; rfl)
  have apart : ∀ p, Added policy x shown n a R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage fix.sent).rows x k → p ∉ r.wire := by
    intro p new k r inside held'
    obtain ⟨mod, div⟩ := numbered new
    obtain ⟨i, at3⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
    rw [filled trace k] at fits'
    obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
    have at4 := sync.arena m declared'
    change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
    rw [List.getElem?_map, at3] at at4
    refine (issued.fresh (unissued mod div.ge)).1 m declared' ?_
    rw [← Option.some.inj at4]; exact held'
  have old' : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k → ∀ p ∈ r.wire,
      ¬Added policy x shown n a R p := fun k r inside p held' new => apart p new k r inside held'
  have rowAt : ∀ m ∈ image.nodes, ∀ r, ((hostStorage fix.sent).rows x m.kind)[m.stateSlot]? = some r →
      before.localState m = decode (R := Role H) ((hostStorage fix.sent).table x) r :=
    fun m mem' r at3 => SwitchArm.input (sync.arena m mem') at3
  have ready : (project fix.marks a).kind = .txReady := by change kind a.kind = _; rw [kindA]; rfl
  have clean := copied.ready sound live ready
  have serving' : ∀ q, ((hostStorage fix.sent).table shown).serving q =
      (((hostStorage fix.sent).table shown) q).map Resident.seen :=
    fun q => serving_clear _ _ _ ((congrFun T.lengths q).trans (clean q))
  -- The packet that leaves waits at no other LP.
  have leaving' : ∀ {q : Nat}, N.busy = some q → q ∈ R.queue := by
    intro q is
    cases T with
    | idle _ _ _ after => rw [after] at is; exact absurd (is.symm.trans busyR) nofun
    | serve _ _ _ here _ after => rw [after] at is; cases is; exact List.mem_of_getElem? here
  have foreign : ∀ (k : NodeKind) (i : Nat) (r : Row (Role H k)), ((hostStorage fix.sent).rows x k)[i]? = some r →
      ¬(k = mid.kind ∧ i = mid.stateSlot) → ∀ q ∈ r.queue, N.busy ≠ some q := by
    intro k i r at3 other' q inside is
    obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
    rw [filled trace k] at fits'
    obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
    have ne : m ≠ mid := fun eq => other' (by subst eq; exact ⟨rfl, rfl⟩)
    have here : q ∈ (before.localState mid).serviceQueue := by rw [input]; exact leaving' is
    have there : q ∈ (before.localState m).serviceQueue := by rw [rowAt m declared' r at3]; exact inside
    exact Nat.lt_asymm ((on.queued mid mem _ here).1 m declared' ne (List.mem_append_left _ there)).2.2
      ((on.queued m declared' _ there).1 mid mem ne.symm (List.mem_append_left _ here)).2.2
  have stateN : Wrote (hostStorage fix.sent) x shown mid N :=
    { own := M.new
      kinds := by
        intro k ne
        cases k with
        | host => exact M.hosts
        | switch => exact absurd rfl ne
      others := fun k i r at' other' => ⟨fun q inside =>
          T.table (old' k r (List.mem_of_getElem? at') q (List.mem_append_left _ inside)) (foreign k i r at' other' q inside),
        fun q busy => by
          rw [serving', serving_clear _ _ _ (clean q)]
          exact T.seen (old' k r (List.mem_of_getElem? at') q (List.mem_append_right _ busy))⟩ }
  have calm' : ∀ p ∈ R.queue, ¬Added policy x shown n a R p :=
    fun p waits => old' .switch R oldRow p (List.mem_append_left _ waits)
  have real' := T.real real apart
  have clock : Clock p.rest R.queue p.waiting := by
    have := ticking.clocks _ mem
    rw [inputEq] at this
    have serving : p.serving = [] := by simp only [p, decode, busyR]; rfl
    simpa only [ClockAt, RoleState.wireCopies, serving, List.append_nil] using this
  have behind : ∀ wfq, wfqOf p.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val := by
    have := ticking.past _ mem _ live.1
    rwa [inputEq] at this
  have lined : Lines p.rest R.cursor p.waiting := by
    have := lining _ mem
    rwa [inputEq] at this
  have valid : EventCopyValid image (wire a false) := by
    have h := point.valid (by rw [ready]; decide)
    rwa [project, silent] at h
  -- A packet that waits here whole is not cut yet.
  have early : ∀ {q e}, q ∈ R.queue → packets x q = some e → kindOf e.descriptor.kind ≠ .roceTrimmed →
      BeforeCut image (project fix.marks a) (children.val.map (project fix.marks)) q := by
    intro q e waits stored plain
    have whole : ¬IsHeader x q := by
      rintro ⟨e', now, marked⟩
      obtain rfl := Option.some.inj (stored.symm.trans now)
      exact plain marked
    refine point.before q (.inl ?_) whole ?_
    · change (packets x q).map _ ≠ none
      rw [stored]; simp
    · rintro ⟨e', now, marked⟩
      obtain ⟨v, was, alike⟩ := T.same (calm' q waits) _ now
      exact whole ⟨v, was, alike.kind.symm.trans marked⟩
  have wired' : HostArm.wiresOf N.rest.queues = HostArm.wiresOf R.rest.queues := by
    cases T with
    | idle _ _ _ after => rw [after]
    | serve _ _ _ _ _ after => rw [after]; exact starts.wires suits
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role H)) mid.kind},
      Serves image (portOf HPCC TRIM fix policy other) .SwitchTxReady mid a (fix.marks a) (before.localState mid)
        seq rows none r →
      seq.val = cursorAt (hostStorage fix.sent) image x id →
      children.val = rows.map Recorded.event → (∀ row ∈ rows, fix.marks row.event = row.marked) →
      decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table shown) N = r.nextState →
      N.cursor = seq.val + rows.length → good N.rest →
      ClockAt r.nextState → BehindAt a.key.time_ns.val r.nextState → LinedAt r.nextState →
      (∀ {i : Nat} {v : Service} {arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        (v.arrival arr nxt).wire ∈ r.children → Next course v.payload.val mid.id v.target.val) →
      (∀ f, framed (portOf HPCC TRIM fix policy other) before mid a seq = some f →
        Added policy x shown n a R f.wire.payload ∧ f.wire.target ∈ course f.wire.payload ∧
          f.wire.payload / image.nodes.length < N.cursor) →
      (∀ p, Added policy x shown n a R p →
        ∃ f, framed (portOf HPCC TRIM fix policy other) before mid a seq = some f ∧
          p = f.wire.payload ∧ p / image.nodes.length < N.cursor) →
      (∀ c ∈ r.children, Arrives c → SwitchArm.content shown c.payload ≠ none) →
      (∀ m ∈ image.nodes, ∀ p, HostArm.held shown m p = HostArm.held x m p ∨
        m = mid ∧ (p ∈ r.nextState.wireCopies ∨ Arrives (project fix.marks a) ∧ a.payload.val = p) ∨
        ∃ c ∈ r.children, Arrives c ∧ c.payload = p ∧ c.target = m.id) →
      (∀ q, N.busy = some q → ∃ c ∈ r.children, c.payload = q) →
      ∀ es, Ledger.Booked kindOf before.observedPackets es r.notes → Wrote es x shown →
      KeepsMarks x shown before r.observedPackets →
      ∃ seq rows req r, Shown buf image (Serves image (portOf HPCC TRIM fix policy other)) fix.marks before x shown mid
        .SwitchTxReady a children seq rows req r := by
    intro seq rows r body started batch marked written advanced good' clock' behind' lined' forwards joins joins' alive recorded sent' es booked wrote bits'
    refine ⟨seq, rows, none, r, ⟨body, started, batch, marked, ?_, ?_, ?_, ?_, fun sees => ?_,
      .none M.paths (firstSent_ready ready (by
        rw [still0.1]
        exact atSwitch_node tuned.nodes mem (owner.symm)))⟩⟩
    · rw [held]
      change shown.superseded_timers.val = x.superseded_timers.val ++ []
      rw [M.timers, List.append_nil]
    · change Model.arena (hostStorage fix.sent) shown = _
      rw [stateN.arena, written]; rfl
    · exact stateN.cursor owned ids range mem advanced
    · have travels := body.travels course forwards mem fun f is => by
        obtain ⟨new, onward, _⟩ := joins f is
        obtain ⟨mod, div⟩ := numbered new
        exact ⟨issued.fresh (unissued mod div.ge), onward⟩
      have wire := body.effects before
      have cursorR : counters payloads r.nextState = N.cursor := by rw [← written]; rfl
      have grows : counters payloads (before.localState mid) ≤ counters payloads r.nextState := by
        rw [← written, inputEq]
        change R.cursor ≤ N.cursor
        rw [advanced, started, start]; exact Nat.le_add_right _ _
      have on' := on.step distinct wf.1 ids mem live.1 owner travels
      have issued' := issued.step (e := project fix.marks a) wf.1 ids mem (body.issues issued mem grows fun f is _ => by
        obtain ⟨new, _, low⟩ := joins f is
        exact ⟨(numbered new).1, cursorR ▸ low⟩)
      have keeps := body.keeps on distinct mem owner travels
      have old : ∀ p ∈ r.nextState.serviceQueue, p ∈ (before.localState mid).serviceQueue := by
        intro p waits
        rw [inputEq]
        rw [← written] at waits
        exact T.shorter p waits
      have moves : Moves image (counters payloads) course before mid (project fix.marks a) r := by
        refine ⟨travels, fun p waits unused => absurd (List.mem_append_left _ (old p waits)) (unused.1 mid mem),
          fun c inside came unused => ?_, fun c inside timer => absurd timer.1 (body.untimed c inside),
          keeps.starts,
          fun c inside => ⟨fun came => absurd came (body.sourceless c inside), fun came => absurd came (body.untimed c inside)⟩, grows, keeps.copies, on, issued, on', issued'⟩
        rcases body.origins c.payload (.inr ⟨c, inside, came, rfl⟩) with here | ⟨f, is, _, eq⟩
        · exact absurd (List.mem_append_left _ here) (unused.1 mid mem)
        · obtain ⟨mod, div⟩ := numbered (joins f is).1
          rw [← eq]; exact .inl (unissued mod div.ge)
      have quiet : HostArm.Quiet x shown := quiet_rows M.hosts (HostArm.switches_kept (.inr ⟨_, _, _, M.new, M.old, wired'⟩)) M.calm
      have still := still0
      have kept : ∀ p t, (reads (H := H) SPRAY net fits payloads).identity shown p = some t →
          (reads (H := H) SPRAY net fits payloads).identity x p = some t ∨
            p % image.nodes.length = mid.id ∧ counters payloads (before.localState mid) ≤ p / image.nodes.length ∧
              p / image.nodes.length < counters payloads r.nextState ∧ fits t := by
        intro p t now
        obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
        by_cases new : Added policy x shown n a R p
        · obtain ⟨mod, div⟩ := numbered new
          obtain ⟨_, _, _, low⟩ := joins' p new
          have plain := plainly new stored
          obtain ⟨i, first, f, d, packet, way, link, target, _, sent, _, _, entered, source, path⟩ := new
          obtain rfl := Option.some.inj (stored.symm.trans entered)
          exact .inr ⟨mod, by rw [counts, div], by rw [cursorR]; exact low, by
            rw [Facts.intact plain]; exact (allowed sent source path).fits⟩
        · obtain ⟨e, before', alike⟩ := T.same new e' stored
          exact .inl (Option.map_eq_some_iff.mpr ⟨e, before', congrArg (Facts.original net) alike.facts.symm⟩)
      have stores : Stores image (reads SPRAY net fits payloads) x shown before mid (project fix.marks a) r :=
        { grows := grows
          kept := kept
          still := still.quiet M.net M.paths quiet
          chosen := by
            intro p w chose stored
            obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp stored
            obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
            have was := (reads (H := H) SPRAY net fits payloads).stored (p := p) (x := x) (by rw [chose]; simp)
            have old : ¬Added policy x shown n a R p := by
              rintro ⟨_, _, _, _, _, _, _, _, _, _, _, none, _⟩
              exact was (by change (packets x p).map _ = _; rw [none]; rfl)
            obtain ⟨e, before', alike⟩ := T.same old e' now
            exact (chosen_kept M.net still.choosing M.paths real'.store before' now alike).trans chose
          noted := fun p now => .inl (noted_same M.paths still.choosing now)
          spent := spent_kept M.paths still.choosing
          queued := fun p waits => .inl (old p waits)
          records := recorded
          content := by
            intro p
            by_cases new : Added policy x shown n a R p
            · obtain ⟨mod, div⟩ := numbered new
              exact .inr (.inr (.inr (.inl (unissued mod div.ge))))
            · by_cases leaves : N.busy = some p
              · exact .inr (.inl (by rw [input]; exact leaving' leaves))
              · exact .inl (T.content new leaves)
          sends := alive
          carries := fun c inside timer => absurd timer.1 (body.untimed c inside)
          flies := fun c inside is => .inl (body.flies c inside is)
          unchanged := by
            rintro p ⟨v, was, marked⟩ kept'
            obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp (Option.ne_none_iff_exists'.mp kept').choose_spec
            have old : ¬Added policy x shown n a R p := by
              rintro ⟨_, _, _, _, _, _, _, _, _, _, _, none, _⟩
              rw [none] at was; cases was
            obtain ⟨v', was', alike⟩ := T.same old e' now
            obtain rfl := Option.some.inj (was.symm.trans was')
            exact ⟨e', now, alike.kind.trans marked⟩
          shortened := by
            rintro p ⟨e', now, marked⟩
            by_cases new : Added policy x shown n a R p
            · exact absurd marked (plainly new now)
            · obtain ⟨v, was, alike⟩ := T.same new e' now
              exact .inl ⟨v, was, alike.kind.symm.trans marked⟩
          portUse := body.portUse
          resides := body.resides (fun p other => T.content (fun new => by
              obtain ⟨f, is, eq, _⟩ := joins' p new
              exact other f.wire (body.frames is) eq.symm) fun leaves => by
              obtain ⟨c, inside, eq⟩ := sent' p leaves
              exact other c inside eq) alive
            (logs_kept (r := r) (SPRAY := SPRAY) (net := net) (fits := fits) mem quiet.calm.ledger kept) }
      rw [rest']
      refine ⟨stateN.range range, real', ?_, ?_, on', ?_, issued', ⟨lining.step lined', copied.serviced (net := net) wf.1 sound live
          ready point.state mem named' (fun p e' now => ?_) T.lengths body.completes⟩,
        stays body (started.trans counter) batch marked
          ((congrArg (fun t => t.val) M.timers).trans timeless)
          stores moves⟩
      · intro r inside
        rw [M.new] at inside
        rcases List.mem_or_eq_of_mem_set inside with old' | rfl
        · exact fine r old'
        · exact good'
      · exact sound.step wf.1 ids mem live.1 owner wire.wire keeps
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨clock', behind', body.later⟩
      · by_cases new : Added policy x shown n a R p
        · obtain ⟨mod, div⟩ := numbered new
          refine .inr ⟨plainly new now, fun waits => ?_,
            unissued_free wf sound issued (unissued mod div.ge)⟩
          rw [input] at waits
          exact calm' p waits new
        · exact .inl (T.same new e' now)
    · refine Reports.step sees wf booked wrote bits' fun c inside done e' now => ?_
      refine .trans ?_ (begun body (started.trans counter) batch marked c inside done)
      change _ = (packets shown c.payload).any _
      rw [now]; rfl
  -- A packet that does not leave keeps its CE bit. A control packet has none.
  have resting : ∀ {p e'}, packets shown p = some e' → N.busy ≠ some p →
      (∃ old, packets x p = some old ∧ old.descriptor.ecn_marked = e'.descriptor.ecn_marked) ∨
        e'.descriptor.ecn_marked = false ∧ ∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ p := by
    intro p e' now stays'
    by_cases new : Added policy x shown n a R p
    · obtain ⟨mod, div⟩ := numbered new
      have free := unissued_free wf sound issued (unissued mod div.ge)
      obtain ⟨_, _, _, _, _, _, _, _, _, sent, _, _, entered, source, path⟩ := new
      obtain rfl := Option.some.inj (now.symm.trans entered)
      exact .inr ⟨(allowed sent source path).bit, free⟩
    · exact .inl ⟨e', T.elsewhere new stays' ▸ now, rfl⟩
  have T' := T
  cases T with
  | idle _ _ nothing after same none' quietly silently =>
    have silent' : ∀ p, ¬Added policy x shown n a R p := by
      rintro p ⟨_, _, _, _, _, _, _, _, _, _, _, none, now, _⟩
      have : packets shown p = packets x p := by simp only [packets, same]
      rw [this, none] at now; cases now
    obtain ⟨seq, seqEq⟩ : ∃ seq : U64, seq.val = R.cursor := by
      obtain ⟨s, rfl⟩ := row_of M.old
      exact ⟨s.next_origin_seq, rfl⟩
    refine finish (seq := seq) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, ⟨localMarks, valid⟩, rfl, ?_⟩
      (seqEq.trans start) ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun p new => absurd new (silent' p))
      (fun c inside => absurd inside List.not_mem_nil) (fun _ _ _ => .inl (quietly _ _))
      (fun q is => by rw [after] at is; exact absurd (is.symm.trans busyR) nofun) [] (.of rfl) (.silent silently)
      fun p e' now => .inr (.inr ⟨fun _ q mem' => absurd mem' List.not_mem_nil, .inl ⟨e', by
        rw [show packets shown p = packets x p by simp only [packets, same]] at now; exact now, rfl⟩⟩)
    · rw [show (portOf HPCC TRIM fix policy other).pick mid.kind p.rest a R.queue p.waiting = none from nothing]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · refine (decode_congr (R := Role H) (k := .switch) N (u := (hostStorage fix.sent).table x)
        (by
          have tables : ∀ q, (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q := fun q => by
            change (packets shown q).map _ = (packets x q).map _
            simp only [packets, same]
          rw [after]
          exact ⟨fun q _ => tables q, fun q busy => by rw [busyR] at busy; exact absurd busy List.not_mem_nil⟩)).trans ?_
      rw [after]
      simp only [decode, idleFrame, spent, p, bits, busyR, Option.toList_none]
    · rw [after, seqEq]; rfl
    · rw [after]; exact suits
    · change Clock p.rest (R.queue ++ []) (p.waiting ++ p.serving)
      have serving : p.serving = [] := by simp only [p, decode, busyR]; rfl
      rw [serving, List.append_nil, List.append_nil]; exact clock
    · exact behind
    · exact lined
    · intro i v _ _ _ _ none
      simp [idleFrame] at none
    · intro f is
      have picks : (portOf HPCC TRIM fix policy other).pick mid.kind p.rest a R.queue p.waiting = none := nothing
      simp only [framed, inputEq, picks, Option.bind_none, reduceCtorEq] at is
  | @serve i payload e link target arrival departure first cursor last way mid' frame _ _ picks at'' short after
      stored named store sent' novel table lengths source choice path arrives departs started' prior send records handed
      sacked settled wrote =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, cursor, 0,
      bits.contains payload.val || marksLeaving policy R.rest (seenIn x R.queue) i a⟩
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    have wireless : blank = noChildren := alloc.vec.Vec.ext _ _ empty
    have whole : Batch a first noChildren ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt) last
        children := batch_append (wireless ▸ prior) (pair_batch sent)
    obtain ⟨keys, count, grown⟩ := batch_result whole
    replace grown : children.val = ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).map
        Recorded.event := by rw [grown]; rfl
    have ahead : (portOf HPCC TRIM fix policy other).ahead mid.kind p.rest p.waiting i a first =
        frame.map (·.1) := congrArg (Option.map _) sent'
    have picked : (portOf HPCC TRIM fix policy other).pick mid.kind p.rest a R.queue p.waiting = some i :=
      picks
    have framed' : framed (portOf HPCC TRIM fix policy other) before mid a first = frame.map (·.1) := by
      simp only [framed, inputEq, picked, Option.bind_some, ahead]
    have entry : (hostStorage fix.sent).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    obtain ⟨agrees, lane, chose⟩ := known M.old at'' stored named
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain rfl := chose choice
    obtain ⟨egress, linked, onward⟩ := way_link path
    rw [onNet] at linked onward
    obtain ⟨peer, forwards, channel⟩ := wired.onward agrees onward (by
      rw [here]
      exact ⟨x, before, trace, by rw [stored]; simp⟩) (by rw [here]; exact lane)
      (crosses M.old at'' stored named source)
    have ours : link.source = a.target := source.trans here'
    have waitsHere : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [input]; exact List.mem_of_getElem? at''
    have form := point.state.queued mid mem _ waitsHere
    -- The copy that goes on the wire has the stored length.
    have physical : image.copyAt a.target.val payload.val = copyOf payload.val e.descriptor := by
      rw [← owner]; exact copied.physical (net := net) stored form (named' _ e stored)
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := fun _ _ => by
          change (if image.headerAt a.target.val payload.val then (image.copyAt a.target.val payload.val).sizeBytes
            else image.payloadBytes payload.val) = _
          split
          · rw [physical]; rfl
          · rename_i plain
            have := agrees.size fun marked => plain (owner ▸ form.mpr ⟨e, stored, marked⟩)
            rw [here] at this; exact this
        lane := lane, path := channel }
    have seenAt : p.waiting[i]? = some (some (resident e).seen) := by
      change (R.queue.map fun i => ((hostStorage fix.sent).table x i).map Resident.seen)[i]? = _
      rw [List.getElem?_map, at'']; simp [entry]
    -- The run fixes the bit that the packet keeps until it completes.
    have bitsR : bits = R.queue.filter fun i => ((hostStorage fix.sent).table x i).any Resident.marked := by
      simp only [bits, decode, busyR, Option.toList_none, List.filter_nil, List.append_nil]
    have bitX : bits.contains payload.val = e.descriptor.ecn_marked := by
      rw [bitsR, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
      simp only [entry, Option.any_some]
      exact ⟨And.right, fun bit => ⟨List.mem_of_getElem? at'', bit⟩⟩
    -- The packet in service, with the CE bit that the port decides.
    have stored1 : packets shown payload.val = some { e with
        descriptor := remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i a)
        resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
      rw [table]
      cases frame with
      | none => exact ite_eq_left rfl
      | some f =>
        refine Eq.trans (ite_eq_right fun eq => ?_) (ite_eq_left rfl)
        have none' := novel f rfl
        rw [← eq, stored] at none'; cases none'
    have markS : (reads SPRAY net fits payloads).mark shown payload.val = v.marked := by
      change (packets shown payload.val).any _ = _
      rw [stored1]
      change (e.descriptor.ecn_marked || _) = (bits.contains payload.val || _)
      rw [bitX]
    have sentS : fix.sent .switch n.state_slot.val payload.val = v.marked := by
      rw [← markS]
      exact sends { v.done departure with marked := v.marked }.event (by rw [grown]; simp [servicePair]) rfl
        owner.symm (.inl (by rw [input]; exact List.mem_of_getElem? at''))
    -- The record that the packet takes to the next LP is the run's.
    have hands' : (portOf HPCC TRIM fix policy other).hands .switch p.rest p.waiting i v := by
      have arrives' := fun n' declared' aimed => given (v.arrival arrival nxt).event (by rw [grown]; simp [servicePair])
        (.inl rfl) (.inl ⟨waitsHere, reaches M.old at'' stored named choice path source⟩) (descriptor n')
        (wired.nodes n' ((run.still trace).1 ▸ declared')) aimed
      refine ⟨fun on => ⟨(handed on).1, fun int hops dep => ?_⟩, fun on q is ack => ?_, settled⟩
      swap
      · rw [seenAt, Option.join_some] at is
        obtain rfl := Option.some.inj is
        obtain ⟨n', declared', aim, reply, mine, theirs⟩ := sacked on ack
        have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
        change HostArm.SackTable.Delivered (fix.carried payload.val target.val) (R.rest.options payload.val)
        rw [← aimed]
        refine ⟨reply, mine, ?_⟩
        exact (congrArg (fun r : SideRecords => r.read (HostArm.SackTable.tagged reply))
          (arrives' n' declared' aimed)).trans theirs
      obtain ⟨n', declared', aim, theirs⟩ := (handed on).2 int hops dep
      have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
      change (fix.carried payload.val target.val).1 = some hops
      rw [← aimed]
      exact (congrArg SideRecords.hops (arrives' n' declared' aimed)).trans theirs
    -- The control packet, if there is one.
    have control : ∀ f d, frame = some (f, d) → Added policy x shown n a R f.event.payload.val ∧
        packets shown f.event.payload.val = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ ∧
        Allowed image course fits mid a first f d := by
      rintro f d rfl
      have entered : packets shown f.event.payload.val = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
        rw [table]; exact ite_eq_left rfl
      exact ⟨⟨i, first, f, d, _, _, link, target, started', sent', rfl, novel _ rfl, entered, source, path⟩,
        entered, allowed sent' source path⟩
    have onward' : ∀ f d, frame = some (f, d) → (f.event.target.val ∈ course f.event.payload.val ∧
        ∃ k ∈ image.channels, ChannelCarries image id f.wire k ∧ ChannelAdvance image (wire a false) f.wire k) ∧
        (image.packetIdentity f.wire.payload).kind.deliveryLane ≠ some .service := by
      intro f d is
      obtain ⟨new, entered, ok⟩ := control f d is
      obtain ⟨mod, div⟩ := numbered new
      have identity := made _ _ (show (packets shown f.event.payload.val).map _ = some (factsOf d) by
          rw [entered, Option.map_some, Facts.intact (plainly new entered)])
        (unissued mod div.ge) ok.fits
      have known := listed.packet identity
      refine ⟨?_, by change (image.packetIdentity f.event.payload.val).kind.deliveryLane ≠ _; rw [known]; exact ok.lane⟩
      rw [ok.packet] at known ⊢
      exact ok.onward known
    have first' : ∀ f ∈ frame.map (·.1), SentFirst image mid a bits f := by
      intro f mem'
      obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp mem'
      obtain ⟨new, entered, ok⟩ := control f d is
      refine ⟨by change EventProof.kind f.event.kind = _; rw [ok.kind]; rfl, ok.plain, fun held' => ?_,
        by_contra fun cut => (onward' f d is).2 (by rw [point.map.data cut]; rfl), ok.away, ok.peer,
        (onward' f d is).2, (onward' f d is).1.2⟩
      rw [bitsR] at held'
      exact apart _ new .switch R oldRow (List.mem_append_left _ (List.mem_filter.mp held').1)
    -- A packet that the port looks at as it leaves is no header.
    have notedPlain : (leavesBy R.rest (seenIn x R.queue) i).isSome = true → kindOf e.descriptor.kind ≠ .roceTrimmed := by
      intro some' marked
      obtain ⟨q, one, trims⟩ := leaves_plain seenAt some'
      rcases trims with none' | data
      · have cut := (point.state.active _ ⟨e, stored, marked⟩).1
        have all := tuned.trims (fun no => cut (by simp [SimulationImage.cut, no])) _
          (List.mem_of_getElem? (port_kept still0 M.old one)) _ List.mem_cons_self
        simp [tuningOf, none'] at all
      · have := (data_kind data).symm.trans marked; cases this
    have recordEq : (leavesBy R.rest (seenIn x R.queue) i).isSome = true →
        recordOf image payload.val v.marked = Trace.descriptor kindOf
          (remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i a)) := by
      intro some'
      have whole := named' _ e stored
      rw [Facts.intact (show (factsOf e.descriptor).kind ≠ .roceTrimmed from notedPlain some')] at whole
      simp only [recordOf, whole, PacketIdentity.toDescriptor, Trace.descriptor, remarkedAt, v, bitX, here, factsOf]
    have offMark : (leavesBy R.rest (seenIn x R.queue) i).isSome = false →
        marksLeaving policy R.rest (seenIn x R.queue) i a = false := by
      intro none'
      rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at none'
      simp only [marksLeaving, none']
    have uncut : kindOf e.descriptor.kind ≠ .roceTrimmed →
        BeforeCut image (wire a false) (children.val.map (project fix.marks)) payload.val := by
      have := early (List.mem_of_getElem? at'') stored
      rwa [project, silent] at this
    have wholeAt : kindOf e.descriptor.kind ≠ .roceTrimmed → image.headerAt id payload.val = false := fun plain =>
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨e', now, marked⟩ := form.mp h
        obtain rfl := Option.some.inj (stored.symm.trans now)
        exact plain marked
    have ordered : ServiceOrder image mid (wire a false) payload.val := by
      by_cases marked : kindOf e.descriptor.kind = .roceTrimmed
      · have isHeader : IsHeader x payload.val := ⟨e, stored, marked⟩
        obtain ⟨some', later⟩ := point.state.active _ isHeader
        unfold ServiceOrder
        cases cut : image.cut payload.val with
        | none => trivial
        | some c =>
          dsimp only
          rw [ite_eq_left (form.mpr isHeader)]
          refine ⟨rfl, ?_⟩
          cases c with
          | imported => trivial
          | arrival port key rest => exact (by
              have := later port key rest cut _ point.pending
              rwa [project, silent] at this)
      · exact (uncut marked).service (wholeAt marked)
    have rowMarks : ∀ row ∈ (frame.map (·.1)).toList ++ servicePair v departure arrival nxt, fix.marks row.event = row.marked := by
      have ownKeys : ∀ e ∈ children.val, e.key.origin_node.val = id ∧
          before.nextOriginSeq id ≤ e.key.origin_seq.val := by
        have low : before.nextOriginSeq id = first.val := by rw [← counter, ← start, started']
        have all : ∀ {rows : List Recorded} {k : Nat}, Keys a k rows → ∀ r ∈ rows,
            r.event.key.origin_node.val = a.target.val ∧ k ≤ r.event.key.origin_seq.val := by
          intro rows
          induction rows with
          | nil => intro k _ r mem'; cases mem'
          | cons r' rs ih =>
            intro k keys r mem'
            rcases List.mem_cons.mp mem' with rfl | mem'
            · exact ⟨keys.1.1, keys.1.2.1.ge⟩
            · obtain ⟨one, two⟩ := ih keys.2 r mem'
              exact ⟨one, by omega⟩
        intro e inside
        rw [grown] at inside
        obtain ⟨r, mem', rfl⟩ := List.mem_map.mp inside
        rw [low]
        obtain ⟨one, two⟩ := all keys r mem'
        exact ⟨one.trans owner.symm, two⟩
      have said := told ownKeys
      intro row inside
      have event : row.event ∈ children.val := by rw [grown]; exact List.mem_map_of_mem inside
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        obtain ⟨_, entered, ok⟩ := control f d is
        refine (said _ event).trans ?_
        rw [ok.plain]
        have arrive : (reads (H := H) SPRAY net fits payloads).bit shown f.event =
            (packets shown f.event.payload.val).any fun e => e.descriptor.ecn_marked := by
          simp only [Reads.bit, ok.kind]; rfl
        rw [arrive, entered]
        exact ok.bit
      rcases List.mem_cons.mp inside with rfl | inside
      · exact (said _ event).trans markS
      · obtain rfl := List.mem_singleton.mp inside
        exact (said _ event).trans markS
    have leaves : Leaves (k := mid.kind) image (portOf HPCC TRIM fix policy other) a first p R.queue bits i v
        departure arrival nxt (frame.map (·.1)) :=
      { parent := rfl, hop := rfl, at' := at''
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, seenAt, rfl,
          (way_congr rfl rfl).trans path⟩
        marked := rfl
        gain := fun marked fresh => by
          have left : marksLeaving policy R.rest p.waiting i a = true := by
            rcases Bool.or_eq_true_iff.mp marked with old | new
            · exact absurd (List.contains_iff_mem.mp old) fresh
            · exact new
          have some' : (leavesBy R.rest (seenIn x R.queue) i).isSome = true := by
            by_contra none'
            exact absurd (left.symm.trans (offMark (Bool.eq_false_iff.mpr none'))) (by decide)
          obtain ⟨q, one, ramp, marks⟩ := leaves_marks left
          refine ⟨rfl, ?_, ?_⟩
          · rw [← owner]
            refine (tuned.departs mid mem rfl _ (port_kept still0 M.old one)).trans ?_
            simp only [tuningOf, ramp]
          · rw [physical]
            exact marks e.sourceTime { e.descriptor with ecn_marked := false } seenAt
        order := fun m atHere sw => by
          have same' : ServiceOrder image m (wire a false) payload.val = ServiceOrder image mid (wire a false) payload.val := by
            unfold ServiceOrder
            rw [atHere.trans owner.symm, sw]
          exact same' ▸ ordered
        copies := fun b inside => by
          have mine := inside
          obtain ⟨row, mem', rfl⟩ := List.mem_map.mp inside
          have pair : row.wire.payload = payload.val ∧ row.wire.key.originNode = id ∧
              (row.wire.kind = .txReady ∨ row.wire.kind = .txComplete ∨ row.wire.kind = .remoteArrival) := by
            simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at mem'
            rcases mem' with rfl | rfl <;> exact ⟨rfl, owner.symm, by first | exact .inr (.inl rfl) | exact .inr (.inr rfl)⟩
          by_cases marked : kindOf e.descriptor.kind = .roceTrimmed
          · have isHeader : IsHeader x payload.val := ⟨e, stored, marked⟩
            obtain ⟨some', later⟩ := point.state.active _ isHeader
            have after' := Alarm.sent_later whole _ (by rw [List.map_append]; exact List.mem_append_right _ mine)
            unfold EventCopyValid
            rw [pair.1, pair.2.1]
            cases cut : image.cut payload.val with
            | none => trivial
            | some c =>
              cases c with
              | imported => exact pair.2.2
              | arrival port key rest =>
                dsimp only
                rw [ite_eq_left (form.mpr isHeader)]
                exact ⟨EventKey.lt_trans (later port key rest cut _ point.pending) after', pair.2.2⟩
          · have here'' : project fix.marks row.event ∈ children.val.map (project fix.marks) :=
              List.mem_map_of_mem (by rw [grown]; exact List.mem_map_of_mem (List.mem_append_right _ mem'))
            rw [project, rowMarks row (List.mem_append_right _ mem')] at here''
            exact ((uncut marked).sent _ here'' pair.1 (by
              change row.wire.kind ≠ _
              rcases pair.2.2 with k | k | k <;> rw [k] <;> decide)).1
        noted := fun some' => by
          have plain := notedPlain some'
          have before' := uncut plain
          have identity : (recordOf image payload.val v.marked).identity = image.packetIdentity payload.val := by
            have whole := named' _ e stored
            simp only [recordOf, whole, PacketIdentity.toDescriptor, DaysExecutor.PacketDescriptor.identity]
          unfold ObservationAt
          change match image.cut payload.val with | none => _ | some cut => _
          cases cut : image.cut payload.val with
          | none => exact identity
          | some c =>
            dsimp only
            have quiet' : ¬((recordOf image payload.val v.marked).id = (wire a false).payload ∧
                ((wire a false).kind = .remoteArrival ∨ (wire a false).kind = .txComplete)) := by
              rintro ⟨_, k | k⟩ <;> · simp only [wire, kindA] at k; cases k
            rw [ite_eq_right quiet']
            refine ⟨identity, ?_⟩
            cases c with
            | imported => exact absurd cut before'.original
            | arrival port key rest => exact before'.earlier port key rest cut
        sent := ⟨_, _, _, wireless ▸ prior, sent⟩, routed := routed, handed := hands' }
    have cursorN : N.cursor = first.val + ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).length := by
      rw [after]; exact count
    have low : first.val < N.cursor := by rw [cursorN]; simp [servicePair]
    have restN : N.rest = (counting HPCC policy).start p.rest p.waiting i a := by rw [after]; rfl
    refine finish (seq := first) (rows := (frame.map (·.1)).toList ++ servicePair v departure arrival nxt)
      (r := (serveFrame image mid p (started p ((counting HPCC policy).start p.rest p.waiting i a) i cursor.val)
        R.queue bits i v departure arrival nxt (frame.map (·.1))
        (recordedAt image (portOf HPCC TRIM fix policy other) p i v)).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, ⟨localMarks, valid⟩, rfl, ?_⟩
      (started'.symm.trans start) grown ?_ ?_ cursorN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ wrote ?_
    · rw [picked]
      refine ⟨v, departure, arrival, nxt, ?_⟩
      dsimp only
      rw [ahead]
      exact ⟨leaves, first', rfl, rfl⟩
    · exact rowMarks
    · have others : ∀ q ∈ R.queue, q ≠ payload.val → (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q :=
        fun q waits ne => T'.table (calm' q waits) (by rw [after]; exact fun is => ne (Option.some.inj is).symm)
      have leftover : ∀ q ∈ R.queue.eraseIdx i, (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q := by
        intro q inside
        refine others q (List.mem_of_mem_eraseIdx inside) fun eq => ?_
        obtain ⟨fits, at3⟩ := List.getElem?_eq_some_iff.mp at''
        rw [← List.Nodup.erase_getElem unique i fits, at3] at inside
        exact ((List.Nodup.mem_erase_iff unique).mp inside).1 eq
      have marksN : ((R.queue.eraseIdx i).filter fun i => ((hostStorage fix.sent).table shown i).any Resident.marked) ++
            [payload.val].filter (fun _ => fix.sent .switch n.state_slot.val payload.val) =
          remark (atService bits payload.val v.marked) payload.val := by
        rw [List.filter_congr fun q inside => by rw [leftover q inside], sentS, bitsR]
        exact HostArm.remarked_at at'' unique _ _ (by rw [← bitsR]; exact fun on => by simp only [v, on, Bool.true_or])
      have servingN : [payload.val].map ((hostStorage fix.sent).table shown).serving = p.waiting[i]?.toList := by
        rw [seenAt]
        simp only [List.map_cons, List.map_nil, serving']
        change [(packets shown payload.val).map _ |>.map _] = _
        rw [stored1]; rfl
      have waitingN : ((R.queue.eraseIdx i).map fun i => ((hostStorage fix.sent).table shown i).map Resident.seen) =
          p.waiting.eraseIdx i := by
        rw [List.map_congr_left fun q inside => by rw [leftover q inside], ← List.eraseIdx_map]; rfl
      have cursorL : N.cursor = cursor.val + 2 := by rw [after]; exact (sent_result sent).2.2.2.1
      have privateN : (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table shown) N).privateState =
          started p ((counting HPCC policy).start p.rest p.waiting i a) i cursor.val := by
        simp only [decode, restN, cursorL, started]
        rw [after]
        simp only [Option.toList_some, servingN, waitingN]
        rfl
      refine RoleState.mk.injEq .. |>.mpr ⟨privateN, ?_, ?_, ?_⟩
      · change N.queue = R.queue.eraseIdx i
        rw [after]
      · change N.busy.toList = _
        rw [after]; rfl
      · rw [after]; exact marksN
    · rw [restN]; exact starts.keeps suits
    · change Clock ((counting HPCC policy).start p.rest p.waiting i a) (R.queue.eraseIdx i ++ [payload.val])
        (p.waiting.eraseIdx i ++ p.waiting[i]?.toList)
      rw [seenAt]
      exact clock_served clock (starts.clock suits) at'' seenAt
    · change ∀ wfq, wfqOf ((counting HPCC policy).start p.rest p.waiting i a) = some wfq → _
      exact fun wfq which => behind wfq ((starts.clock suits).symm.trans which)
    · change Lines ((counting HPCC policy).start p.rest p.waiting i a) (cursor.val + 2) (p.waiting.eraseIdx i)
      rw [← (sent_result sent).2.2.2.1]
      obtain ⟨same', less⟩ := starts.order (parent := a) suits lined.controls picks
      refine ⟨starts.classes suits lined unique clock.named picks short ?_, lined.order.leave less (same' _),
        starts.mixed suits lined.controls⟩
      rw [started', count]; simp [servicePair]
    · intro i v' arr' nxt' _ found same'
      have eq : v'.payload = v.payload ∧ v'.target = v.target := by
        have wired' : (v'.arrival arr' nxt').wire ∈ ((frame.map (·.1)).toList ++
          servicePair v departure arrival nxt).map Recorded.wire := by simpa only [serveFrame, List.map_append] using same'
        rw [List.map_append] at wired'
        rcases List.mem_append.mp wired' with inside | inside
        · obtain ⟨f, inside, eq⟩ := List.mem_map.mp inside
          obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
          have waits := List.mem_of_getElem? found
          rw [inputEq] at waits
          have eq : f.event.payload.val = v'.payload.val := congrArg DaysExecutor.Event.payload eq
          exact absurd (List.mem_append_left _ (eq ▸ waits)) (apart _ (control f d is).1 .switch R oldRow)
        · rcases List.mem_cons.mp inside with eq | inside
          · cases congrArg DaysExecutor.Event.kind eq
          · have eq := List.mem_singleton.mp inside
            exact ⟨UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.payload eq),
              UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.target eq)⟩
      rw [eq.1, eq.2]
      have forwards : Next course e.descriptor.id.val link.source.val target.val := forwards
      rw [here, ours] at forwards
      exact (show mid.id = a.target.val from owner) ▸ forwards
    · intro f is
      rw [framed'] at is
      obtain ⟨⟨f, d⟩, one, rfl⟩ := Option.map_eq_some_iff.mp is
      obtain ⟨new, _, _⟩ := control f d one
      exact ⟨new, (onward' f d one).1.1, by
        change f.event.payload.val / _ < _
        rw [(numbered new).2, started']; exact low⟩
    · intro q new
      have new' := new
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, none, now, _⟩ := new'
      cases frame with
      | none =>
        rw [table] at now
        change (if q = payload.val then _ else packets x q) = _ at now
        split at now
        · rename_i eq; rw [eq, stored] at none; cases none
        · rw [none] at now; cases now
      | some fd =>
        refine ⟨fd.1, framed', ?_, by rw [(numbered new).2, started']; exact low⟩
        by_contra other
        have other : ¬q = fd.1.event.payload.val := other
        rw [table] at now
        change (if q = fd.1.event.payload.val then _ else if q = payload.val then _ else packets x q) = _ at now
        rw [ite_eq_right other] at now
        split at now
        · rename_i eq; rw [eq, stored] at none; cases none
        · rw [none] at now; cases now
    · intro c inside _
      have inside : c ∈ ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).map Recorded.wire := by
        simpa only [serveFrame, List.map_append] using inside
      obtain ⟨g, held', rfl⟩ := List.mem_map.mp inside
      rcases List.mem_append.mp held' with inside | inside
      · obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        obtain ⟨_, entered, _⟩ := control f d is
        change SwitchArm.content shown f.event.payload.val ≠ none
        simp [SwitchArm.content, entered]
      · have eq : g.wire.payload = payload.val := by
          simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> rfl
        have shows := SwitchArm.content_waits real (k := .switch) (R := R) oldRow (List.mem_of_getElem? at'') stored
        rw [eq]
        unfold SwitchArm.content at shows ⊢
        rw [stored1]
        rw [stored] at shows
        revert shows
        cases terminal : e.resident.terminal <;> simp [terminal]
    · intro m declared' p
      refine (records m p).imp_right ?_
      rintro ⟨rfl, ours | ⟨n', declared'', aim, there⟩⟩
      · exact .inl ⟨HostArm.sole owned declared' mem ours, .inl (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · obtain rfl := HostArm.sole owned declared' (wired.nodes n' ((run.still trace).1 ▸ declared'')) there
        exact .inr ⟨(v.arrival arrival nxt).wire, by simp [serveFrame, servicePair], .inl rfl, rfl,
          (congrArg UScalar.val aim).symm⟩
    · intro q is
      rw [after] at is
      obtain rfl := Option.some.inj is
      exact ⟨(v.arrival arrival nxt).wire, by simp [serveFrame, servicePair], rfl⟩
    · change Ledger.Booked kindOf before.observedPackets _ { packets := recordedAt image (portOf HPCC TRIM fix policy other) p i v, .. }
      refine .of ?_
      have at4 : recordedAt image (portOf HPCC TRIM fix policy other) p i v =
        if (leavesBy R.rest (seenIn x R.queue) i).isSome then [recordOf image payload.val v.marked] else [] := rfl
      rw [at4]
      split
      · rename_i on; rw [recordEq on]; rfl
      · rfl
    · change KeepsMarks x shown before (if (leavesBy R.rest (seenIn x R.queue) i).isSome then [recordOf image payload.val v.marked] else [])
      intro q e' now
      by_cases mine : q = payload.val
      · subst mine
        obtain rfl := Option.some.inj (stored1.symm.trans now)
        have bitE : (remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i a)).ecn_marked = v.marked := by
          simp only [remarkedAt, v, bitX]
        cases on : (leavesBy R.rest (seenIn x R.queue) i).isSome with
        | false =>
          exact .inr (.inr ⟨fun _ _ mem' => absurd mem' (by simp), .inl ⟨e, stored, by
            simp only [remarkedAt, offMark on, Bool.or_false]⟩⟩)
        | true =>
          cases bit : v.marked with
          | true => exact .inr (.inl ⟨_, by simp only [ite_true]; exact List.mem_cons_self, rfl, rfl⟩)
          | false =>
            refine .inr (.inr ⟨fun yes => ?_, .inl ⟨e, stored, ?_⟩⟩)
            · rw [bitE, bit] at yes; cases yes
            · rw [bitE, bit]
              exact bitX.symm.trans (Bool.or_eq_false_iff.mp bit).1
      · refine .inr (.inr ⟨fun _ g mem' is => ?_, resting now (by rw [after]; exact fun is => mine (Option.some.inj is).symm)⟩)
        split at mem'
        · obtain rfl := List.mem_singleton.mp mem'; exact mine is.symm
        · cases mem'

end DispatchProof.SwitchReady
