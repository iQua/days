import Proof.Dispatch.SinglePort
import Proof.Dispatch.SwitchTook
import Proof.Dispatch.ServeResides
import Proof.Dispatch.HostArm
import Proof.Dispatch.Alarm
import Proof.Dispatch.CreditChoice
import Proof.Dispatch.PortFacts
import Proof.Dispatch.ReadyCopies

/-! # The service effect and its obligations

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

variable {tag : U64} {placement : Prop}

theorem TookOn.moved (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) :
    placement := by
  cases T with
  | idle moved => exact moved
  | serve moved => exact moved

theorem TookOn.free (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) : R.busy = none := by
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
theorem TookOn.entry (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) (p : Nat) :
    Added policy x y node parent R p ∨ packets y p = packets x p ∧ N.busy ≠ some p ∨
      (p ∈ R.queue ∧ N.busy = some p) ∧ ∃ e bit, packets x p = some e ∧ packets y p =
        some { e with descriptor := remarkedAt e.descriptor bit
                      resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
  cases T with
  | idle _ free _ after same =>
    refine .inr (.inl ⟨by simp only [packets, same], ?_⟩)
    rw [after]; exact fun eq => absurd (free.symm.trans eq) nofun
  | @serve i payload e link target arrival departure first cursor last way mid frame
      moved _ _ at' _ after stored _ _ sends novel table _ source _ path _ _ started =>
    have old : (∀ f ∈ frame, p ≠ f.1.event.payload.val) → packets y p = packets x p ∧ N.busy ≠ some p ∨
        (p ∈ R.queue ∧ N.busy = some p) ∧ ∃ e bit, packets x p = some e ∧ packets y p =
          some { e with descriptor := remarkedAt e.descriptor bit
                        resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
      intro other
      have : packets y p = if p = payload.val then
          some { e with descriptor := remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i parent tag)
                        resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
          else packets x p := by
        rw [table]
        cases frame with
        | none => rfl
        | some f => exact ite_eq_right (other f rfl)
      by_cases here : p = payload.val
      · subst here
        exact .inr ⟨⟨List.mem_of_getElem? at', by rw [after]; rfl⟩, e, _, stored, by rw [this, ite_eq_left rfl]⟩
      · exact .inl ⟨by rw [this, ite_eq_right here], by rw [after]; exact fun eq => Ne.symm here (Option.some.inj eq)⟩
    cases frame with
    | none => exact .inr (old (by simp))
    | some f =>
      by_cases here : p = f.1.event.payload.val
      · refine .inl ⟨i, first, f.1, f.2, _, way, link, target, started, sends, here, here ▸ novel f rfl, ?_, source, path⟩
        rw [table]; exact ite_eq_left here
      · exact .inr (old fun g mem => by cases mem; exact here)

/-- The packets that do not leave stay as they are, except that the control packet enters the store. -/
theorem TookOn.elsewhere (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) (other : N.busy ≠ some p) : packets y p = packets x p :=
  ((T.entry p).resolve_left old).elim And.left fun h => absurd h.1.2 other

/-- The table that every LP decodes keeps every packet that does not leave, except that the control
    packet enters it. -/
theorem TookOn.table (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) (other : N.busy ≠ some p) :
    (hostStorage sentBits).table y p = (hostStorage sentBits).table x p :=
  congrArg (Option.map resident) (T.elsewhere old other)

/-- The packet that leaves changes its CE bit at most, and a port does not see that bit. -/
theorem TookOn.seen (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) :
    ((hostStorage sentBits).table y p).map Resident.seen = ((hostStorage sentBits).table x p).map Resident.seen := by
  change ((packets y p).map _).map _ = ((packets x p).map _).map _
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, _, was, now⟩
  · rw [same]
  · rw [was, now]; rfl

/-- The packets that the store shows as running stay as they are, but for the control packet and the one that leaves. -/
theorem TookOn.content (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) (other : N.busy ≠ some p) : SwitchArm.content y p = SwitchArm.content x p := by
  unfold SwitchArm.content
  rw [T.elsewhere old other]

/-- The call changes no descriptor, but for its CE bit. -/
theorem TookOn.same (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, _, was, now'⟩
  · exact ⟨e', same ▸ now, .refl _⟩
  · obtain rfl := Option.some.inj (now.symm.trans now')
    exact ⟨e, was, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem TookOn.lengths (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) :
    saved y.packets = saved x.packets := by
  cases T with
  | idle _ _ _ _ same => rw [same]
  | serve _ _ _ _ _ _ _ _ _ _ _ _ lengths => exact lengths

theorem TookOn.shorter (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) :
    ∀ p ∈ N.queue, p ∈ R.queue := by
  cases T with
  | idle _ _ _ after => subst after; exact fun _ mem => mem
  | serve _ _ _ _ _ after => subst after; exact fun _ mem => List.mem_of_mem_eraseIdx mem

theorem Took.same (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  exact TookOn.same T old e' now

/-- **`Real` survives the call**, if no LP held the id of the control packet. -/
theorem TookOn.preserves {U V : Row Kept} (T : TookOn tag placement sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N)
    (real : Real (hostStorage sentBits) x) (M : Moved sentBits x y slot U V)
    (waits : R.queue ⊆ U.queue) (shorter : V.queue ⊆ U.queue)
    (count : ∀ p, V.committed.count p = U.committed.count p + if N.busy = some p then 1 else 0)
    (apart : ∀ p, Added policy x y node parent R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage sentBits).rows x k → p ∉ r.wire) : Real (hostStorage sentBits) y := by
  have hostRows : (hostStorage sentBits).rows y .host = (hostStorage sentBits).rows x .host := M.hosts
  have oldRow : U ∈ (hostStorage sentBits).rows x .switch := List.mem_of_getElem? M.old
  have busy : ∀ p, N.busy = some p → p ∈ R.queue := by
    intro p at'
    cases T with
    | idle _ free _ after => rw [after] at at'; exact absurd (free.symm.trans at') nofun
    | serve _ _ _ here _ after => rw [after] at at'; cases at'; exact List.mem_of_getElem? here
  have none' : ∀ p, Added policy x y node parent R p → serving (hostStorage sentBits) x p = 0 ∧ N.busy ≠ some p := by
    intro p new
    refine ⟨?_, fun at' => apart p new .switch U oldRow (List.mem_append_left _ (waits (busy p at')))⟩
    exact HostArm.no_transmissions (S := hostStorage sentBits) (x := x) fun k _ r at' =>
      apart p new k r (List.mem_of_getElem? at')
  refine ⟨M.whole.trans real.whole, M.single, ?_, ?_, ?_, ?_⟩
  · cases T with
    | idle _ _ _ _ same => rw [same]; exact real.store
    | serve _ _ _ _ _ _ _ _ store => exact store
  · intro p e' stored'
    have change := transmissions_replaced (T := Kept) (p := p) (u := V) M.old
    rw [count, Nat.add_comm (U.committed.count p), ← Nat.add_assoc] at change
    have more : serving (hostStorage sentBits) y p =
        serving (hostStorage sentBits) x p + if N.busy = some p then 1 else 0 := by
      simp only [serving, hostRows, M.new]
      erw [Nat.add_right_cancel change, Nat.add_assoc]; rfl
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
      · exact fun waits => real.idle p e was gone .switch _ oldRow (shorter waits)
  · intro p e' stored' gone
    rcases T.entry p with new | ⟨same, _⟩ | ⟨_, e, _, was, now⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, now, _⟩ := new
      obtain rfl := Option.some.inj (stored'.symm.trans now)
      cases gone
    · exact real.leaves p e' (same ▸ stored') gone
    · obtain rfl := Option.some.inj (stored'.symm.trans now)
      exact Nat.succ_pos _

/-- **`Real` survives the call**, if no LP held the id of the control packet. -/
theorem Took.real (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N)
    (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (apart : ∀ p, Added policy x y node parent R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage sentBits).rows x k → p ∉ r.wire) : Real (hostStorage sentBits) y := by
  refine T.preserves real T.moved (fun _ h => h) (fun p => T.shorter p) ?_ apart
  intro p
  have one : N.layout = none := by
    cases T with
    | idle _ _ _ after => rw [after]; rfl
    | serve _ _ _ _ _ after => rw [after]; rfl
  rw [switch_count (switch_layout real ordinary T.moved.old), switch_count one, T.free]
  simp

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
    (other : Port (Role H)) : Port (Role H) := switchPort HPCC TRIM fix.carried (pathsOf fix.chosen) policy other fix.slot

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
    {tag : U64} (marks : marksLeaving policy kept seen i a tag = true) :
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

end DispatchProof.SwitchReady
