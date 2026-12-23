import Proof.Dispatch.OnSpec.SelectiveSound
import Proof.Dispatch.OnSpec.SwitchCredits

/-! # Pause frames and credit returns at a host

A pause or resume frame changes the set of controllers of its class. When the last controller releases the class, the
transmitter wakes and the queue pairs of the class that wait for the link start again. A credit return adds its credits, and
the waiting pairs whose next packet the new balance pays for start again. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open PfcControl

/-- **How the queue pair of the flow recovers**: with Go-back-N if the host has no record of the flow (`none`), or with its selective
    record `some s`. -/
def Way (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Option roce_selective.RoceSelectiveSenderState → Prop
  | none => Bare sel flow
  | some s => recordFor sel flow = some s

/-- `g` is the queue pair at the place `i` of the host, its record is `r`, it recovers as `o` says, and its class is `cls`. -/
structure PairAt (k : HostArm.Kept) (i : Nat) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (o : Option roce_selective.RoceSelectiveSenderState) (cls : U8) : Prop where
  at' : k.state.generators.val[i]? = some g
  kind : g.kind = .Roce r
  way : Way k.state.roce_selective g.flow o
  class' : scalar.image_flow_priority k.net g.flow = ok (.Ok cls)

/-- **The pair waits for the link.** -/
def Waits (g : image.FlowGeneratorState) (r : image.RoceGenerator) : Option roce_selective.RoceSelectiveSenderState → Prop
  | none => Stalled g r
  | some s => SelectiveProof.Held g r s

/-- **A balance of `free` credits pays for the next packet of the pair.** -/
def Covers (quantum free : Nat) (g : image.FlowGeneratorState) (r : image.RoceGenerator) : Option roce_selective.RoceSelectiveSenderState → Prop
  | none => CreditSpec.fits quantum free (LeanGuard.Days.Roce.packetSize (Grid.senderConfig r) r.next_psn.val)
  | some s => ∀ ord, SelectiveSpec.nextOrdinal (SelectiveProof.selectiveConfig r s 0) (SelectiveProof.selectiveSenderState g r s) = some ord →
      CreditSpec.fits quantum free (SelectiveSpec.sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord)

/-- **The pairs at the places `ps` start again**, one after the other. Each step is the resume step of the specification, and
    `ts` are the ticks that the steps ask for. -/
abbrev Restarts (stop : U64) (sel : Option roce_selective.HostSelectiveRoceState) (a : Raw) :=
  Awakens fun g o g' => ∃ r r' way, g.kind = .Roce r ∧ g'.kind = .Roce r' ∧ Way sel g.flow way ∧
    match way with
    | none => RestartedOnSpec stop g r a o g' r'
    | some s => SelectiveRestartedOnSpec stop g r s a o g' r'

/-- **What a pause or resume frame does at a host.** The sets of controllers and the wake-up are the ones of the PFC specification
    for every mask that reads as the sets. If the frame releases its class, the queue pairs of the class that wait for the
    link start again, in the order of their places. Otherwise no pair does. The queue and the packet in service stay. -/
def HostCommanded (content : Nat → Nat → Option Content) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ packet header link, ∃ sets : SwitchArm.Paused, ∃ left : Rooms, ∃ (ready : Option event.PayloadId) (places : List Usize) (timers : _) (gens : _),
    Brings content a packet ∧ packet.kind = .Pfc header ∧ kept.state.pfc = some link ∧
    (∀ mask : LeanGuard.Days.Semantics.Pfc.PauseMask, Reception.Holds holders link.paused_by_controller mask →
      (∀ i, 8 ≤ i → mask.getD i [] = []) →
      let port : PfcControl.Port :=
        ⟨mask, waitingOf kept.net input.serviceQueue waiting, input.committedService.head?, input.privateState.wake, seq.val⟩
      Reception.Holds holders sets ((frameAt a header).maskAfter mask) ∧ ready.map UScalar.val = PfcControl.wake port (frameAt a header) ∧
      ∀ i g r o cls, PairAt kept i g r o cls → (i ∈ places.map UScalar.val ↔
        PfcControl.released port (frameAt a header) = true ∧ cls.val = header.priority.val ∧ Waits g r o)) ∧
    places.Pairwise (·.val < ·.val) ∧
    Restarts kept.net.stop_time_ns kept.state.roce_selective a places kept.state.generators.val gens.val timers ∧
    res.children = emits a seq.val (restartOps a.target a.key.time_ns ready timers) ∧
    res.nextState.privateState.wake = (input.privateState.wake || ready.isSome) ∧
    res.nextState.serviceQueue = input.serviceQueue ∧ res.nextState.committedService = input.committedService ∧
    res.nextState.privateState.waiting = waiting ∧
    res.nextState.privateState.rest = { kept with state := { kept.state with
      generators := gens, pfc := some { link with paused_by_controller := sets, pause_parked := left } } }

/-- **What a credit return does at a host.** The credits of the frame are added if they fit in the grant. An idle transmitter
    wakes if the new balance pays for its first packet. The waiting queue pairs whose next packet the new balance pays for
    start again, in the order of their places. Each is tested against the whole balance. -/
def HostRefunded (content : Nat → Nat → Option Content) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ packet header link link' old new, ∃ (ready : Option event.PayloadId) (places : List Usize) (timers : _) (gens : _),
    Brings content a packet ∧ packet.kind = .CreditReturn header ∧ kept.state.pfc = some link ∧
    counterOf link = some old ∧ counterOf link' = some new ∧ link'.paused_by_controller = link.paused_by_controller ∧
    CreditProof.grant new = CreditProof.grant old ∧
    CreditSpec.refund (CreditProof.grant old) kept.state.egress_link.val header.controlled_link.val old.available_credits.val
      header.credits.val = some new.available_credits.val ∧
    ready.map UScalar.val = CreditSpec.claim input.committedService.head?.isSome input.privateState.wake
      (if waiting.head?.any fun p => p.all fun d => decide (d.2.size_bytes.val ≤ new.available_credits.val * new.unit_bytes.val)
        then input.serviceQueue.head? else none) ∧
    (∀ i g r o cls, PairAt kept i g r o cls → (i ∈ places.map UScalar.val ↔ Waits g r o ∧
      Covers new.unit_bytes.val new.available_credits.val g r o)) ∧
    places.Pairwise (·.val < ·.val) ∧
    Restarts kept.net.stop_time_ns kept.state.roce_selective a places kept.state.generators.val gens.val timers ∧
    res.children = emits a seq.val (restartOps a.target a.key.time_ns ready timers) ∧
    res.nextState.privateState.wake = (input.privateState.wake || ready.isSome) ∧
    res.nextState.serviceQueue = input.serviceQueue ∧ res.nextState.committedService = input.committedService ∧
    res.nextState.privateState.waiting = waiting ∧
    res.nextState.privateState.rest = { kept with state := { kept.state with generators := gens, pfc := some link' } }

/-- A sender that waits for the link is no RoCE pair with DCQCN: it uses HPCC. -/
def OtherWaits (k : HostArm.Kept) : Prop :=
  ∃ link, k.state.pfc = some link ∧ ∃ w ∈ link.pause_parked.val, ∃ i ∈ members w, ∃ g, k.state.generators.val[i]? = some g ∧ Unpaired g

/-! ## The restarts -/

/-- If each listed sender is a queue pair in a good state, the shipped calls are the resume steps of the specification. -/
theorem restarts_on_spec {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {sel : Option roce_selective.HostSelectiveRoceState} {a : Raw} {stop : U64} {ps : List Usize} {l m : List image.FlowGeneratorState}
    {ts : List (event.PayloadId × U64)} (all : Awakens (Calls read a stop sel ctx) ps l m ts) (counted : ∀ g ∈ l, Counted sel g)
    (good : ∀ p ∈ ps, ∀ g, l[p.val]? = some g → ∃ r, g.kind = .Roce r ∧ (Bare sel g.flow → Good g r) ∧
      ∀ s, recordFor sel g.flow = some s → SelectiveProof.Live g r s) : Restarts stop sel a ps l m ts := by
  induction all with
  | done => exact .done
  | @more p ps l m g o g' ts at' one rest ih =>
    obtain ⟨r, kind, plain, selective⟩ := good p List.mem_cons_self g at'
    obtain ⟨_, _, step⟩ := one
    have kept := (restarted_one (counted g (List.mem_of_getElem? at')) step).1
    have flow' : g'.flow = g.flow := congrArg Prod.fst kept.fixed
    have next : ∀ r', g'.kind = .Roce r' → (Bare sel g'.flow → Good g' r') → (∀ s, recordFor sel g'.flow = some s → SelectiveProof.Live g' r' s) →
        Restarts stop sel a ps (l.set p.val g') m ts := fun r' kind' plain' selective' => by
      refine ih (fun x mem => ?_) fun q mem h there => ?_
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        exacts [counted x mem, kept.counted]
      · by_cases here : p.val = q.val
        · rw [← here, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
          obtain rfl := Option.some.inj there
          exact ⟨r', kind', plain', selective'⟩
        · rw [List.getElem?_set_ne here] at there
          exact good q (List.mem_cons_of_mem _ mem) h there
    have look := step
    unfold scalar.pfc.resume.restart_one at look
    obtain ⟨found, look, _⟩ := bound look
    obtain ⟨record, back, borrow⟩ := looks_record look
    cases found with
    | none =>
      have bare : Bare sel g.flow := ⟨back, borrow⟩
      obtain ⟨r', spec, kind', _, fine'⟩ := (plain bare).restarts kind bare step
      exact .more at' ⟨r, r', none, kind, kind', bare, spec⟩ (next r' kind' (fun _ => fine') fun s has => by
        rw [flow', record] at has; cases has)
    | some s =>
      obtain ⟨r', spec, kind', live'⟩ := (selective s record).restarts kind borrow step
      refine .more at' ⟨r, r', some s, kind, kind', record, spec⟩ (next r' kind' (fun bare => ?_) fun s' has => ?_)
      · rw [flow'] at bare
        rw [bare_record bare] at record; cases record
      · rw [flow', record] at has; cases has; exact live'

theorem bare_looks {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} (bare : Bare sel flow) :
    scalar.selective.find_sender sel flow = ok none := by
  obtain ⟨back, borrow⟩ := bare
  unfold scalar.selective.find_sender_mut at borrow
  unfold scalar.selective.find_sender
  cases sel with
  | none => rfl
  | some s =>
    obtain ⟨o, look, borrow⟩ := bound borrow
    cases o with
    | none => simp only [look, bind_ok]
    | some p =>
      obtain ⟨⟨_, _⟩, _, borrow⟩ := bound borrow
      cases same borrow

/-- **The test of the shipped code is the one of the credit specification.** -/
theorem affords_spec {node : event.NodeId} {credit : image.CreditEgressState} {gens : Slice image.FlowGeneratorState}
    {sel : Option roce_selective.HostSelectiveRoceState} {p : Usize} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    (at' : gens.val[p.val]? = some g) (kind : g.kind = .Roce r) (bare : Bare sel g.flow) :
    Affords node credit gens sel p ↔
      CreditSpec.fits credit.unit_bytes.val credit.available_credits.val (LeanGuard.Days.Roce.packetSize (Grid.senderConfig r) r.next_psn.val) := by
  have asks : scalar.credit.next_units node credit g sel = (do
      let i ← if r.next_psn < r.pacer.total_bytes then do
          let size ← roce.packet_size r r.next_psn
          image.CreditEgressState.packet_units credit size
        else ok 0#u64
      ok (.Ok i)) := by
    unfold scalar.credit.next_units scalar.credit.roce_units
    simp only [kind, bare_looks bare, bind_ok]
  unfold CreditSpec.fits
  rcases Nat.eq_zero_or_pos credit.unit_bytes.val with zero | unit
  · rw [zero, Nat.mul_zero]
    constructor
    · rintro ⟨g', units, look, run, _⟩
      obtain rfl := Option.some.inj (at'.symm.trans look)
      rw [asks] at run
      obtain ⟨i, run, _⟩ := bound run
      split at run
      · rename_i more
        obtain ⟨size, get, run⟩ := bound run
        obtain ⟨n, get', value⟩ := Grid.packet_size_refines r r.next_psn (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp more))
        cases same (get.symm.trans get')
        unfold image.CreditEgressState.packet_units at run
        split at run
        · rename_i none'; rw [← value, none']; exact Nat.le_refl 0
        · rename_i some'
          have : credit.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
          simp [this, core.num.U64.div_ceil, UScalar.div_ceil] at run
      · rename_i done
        have : r.pacer.total_bytes.val ≤ r.next_psn.val := by simpa [UScalar.lt_equiv] using done
        simp only [LeanGuard.Days.Roce.packetSize, Grid.senderConfig]; omega
    · intro none'
      have none' := Nat.le_zero.mp none'
      refine ⟨g, 0#u64, at', ?_, Nat.zero_le _⟩
      rw [asks]
      split
      · rename_i more
        obtain ⟨n, get, value⟩ := Grid.packet_size_refines r r.next_psn (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp more))
        have : n = 0#u64 := UScalar.eq_of_val_eq (by simpa [none'] using value)
        simp [get, this, image.CreditEgressState.packet_units]
      · simp
  · obtain ⟨n, run, iff⟩ := Park.needed credit r unit
    rw [Nat.mul_comm, ← iff]
    constructor
    · rintro ⟨g', units, look, run', fits⟩
      obtain rfl := Option.some.inj (at'.symm.trans look)
      rw [asks, run] at run'
      obtain rfl : n = units := by simpa using run'
      exact fits
    · intro fits
      exact ⟨g, n, at', by rw [asks, run]; simp, fits⟩

theorem record_looks {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {s : roce_selective.RoceSelectiveSenderState}
    (is : recordFor sel flow = some s) : scalar.selective.find_sender sel flow = ok (some s) := by
  obtain ⟨back, borrow⟩ := recordFor_found is
  have borrow' := borrow
  unfold scalar.selective.find_sender_mut at borrow'
  cases sel with
  | none => cases same borrow'
  | some state =>
    obtain ⟨o, position, borrow'⟩ := bound borrow'
    cases o with
    | none => cases same borrow'
    | some p =>
      obtain ⟨⟨_, _⟩, take, _⟩ := bound borrow'
      unfold Slice.index_mut_usize at take
      obtain ⟨s', look, _⟩ := bound take
      have found : scalar.selective.find_sender (some state) flow = ok (some s') := by
        unfold scalar.selective.find_sender
        simp only [position, look, bind_ok]
      rw [found, found_same found borrow]

/-- **The test of the shipped code is the one of the credit specification**, for a pair with a selective record. -/
theorem selective_affords {node : event.NodeId} {credit : image.CreditEgressState} {gens : Slice image.FlowGeneratorState}
    {sel : Option roce_selective.HostSelectiveRoceState} {p : Usize} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} (at' : gens.val[p.val]? = some g) (kind : g.kind = .Roce r)
    (live : SelectiveProof.Live g r s) (look : scalar.selective.find_sender sel g.flow = ok (some s)) :
    Affords node credit gens sel p ↔ Covers credit.unit_bytes.val credit.available_credits.val g r (some s) := by
  obtain ⟨o, pick, view, sized⟩ := SelectiveProof.next_sized 0 live.valid.inv live.valid.cursor
  have asks : scalar.credit.next_units node credit g sel = (do
      let i ← match o with
        | none => ok 0#u64
        | some ord => do
          let size ← roce_selective.size_of_ord r.pacer.mtu_bytes r.pacer.total_bytes ord
          image.CreditEgressState.packet_units credit size
      ok (.Ok i)) := by
    unfold scalar.credit.next_units scalar.credit.roce_units scalar.credit.selective_units
    simp only [kind, look, pick, bind_ok]
    cases o <;> rfl
  have shown : Affords node credit gens sel p ↔ ∃ units, scalar.credit.next_units node credit g sel = ok (.Ok units) ∧
      units.val ≤ credit.available_credits.val :=
    ⟨fun ⟨g', units, look, run, fits⟩ => by obtain rfl := Option.some.inj (at'.symm.trans look); exact ⟨units, run, fits⟩,
      fun ⟨units, run, fits⟩ => ⟨g, units, at', run, fits⟩⟩
  rw [shown, asks]
  unfold Covers
  cases o with
  | none =>
    refine ⟨fun _ ord is => ?_, fun _ => ⟨0#u64, by simp, Nat.zero_le _⟩⟩
    rw [← view] at is; cases is
  | some ord =>
    obtain ⟨size, get, value⟩ := sized ord rfl
    simp only [get, bind_ok, ← view, Option.map_some, Option.some.injEq, forall_eq', ← value]
    unfold CreditSpec.fits
    constructor
    · rintro ⟨units, run, fits⟩
      obtain ⟨i, run, eq⟩ := bound run
      cases same eq
      have cost := SelectiveProof.units_ok run
      rcases Nat.eq_zero_or_pos credit.unit_bytes.val with zero | unit
      · unfold image.CreditEgressState.packet_units at run
        split at run
        · rename_i none'; rw [none']; exact Nat.zero_le _
        · have : credit.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
          simp [this, core.num.U64.div_ceil, UScalar.div_ceil] at run
      · exact (CreditSpec.cost_le unit _ _).mp (cost ▸ fits)
    · intro fits
      rcases Nat.eq_zero_or_pos credit.unit_bytes.val with zero | unit
      · rw [zero, Nat.mul_zero] at fits
        have : size = 0#u64 := UScalar.eq_of_val_eq (by simpa using fits)
        exact ⟨0#u64, by simp [this, image.CreditEgressState.packet_units], Nat.zero_le _⟩
      · obtain ⟨n, run, cost⟩ := CreditProof.egress_units credit size unit
        exact ⟨n, by simp [run], cost ▸ (CreditSpec.cost_le unit _ _).mpr fits⟩

/-! ## The two steps -/

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat} {input : RoleState Rows .host} {a : Raw} {seq : U64}
  {res : TransitionResult Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}

/-- The set of a class holds exactly the queue pairs of the class that wait for the link. -/
theorem Linked.exact {net : image.SimulationImage} (flat : Unstaged net) (linked : Linked net ⟨id, .host, slot⟩ input) (senders : Senders net ⟨id, .host, slot⟩ input)
    (recovering : Recovering false net ⟨id, .host, slot⟩ input)
    (now : OccursAt net slot input.privateState.rest) {link : image.HostPfcState} (port : input.privateState.rest.state.pfc = some link)
    {i : Nat} {g : image.FlowGeneratorState} {r : image.RoceGenerator} {o : Option roce_selective.RoceSelectiveSenderState} {cls : U8}
    (here : PairAt input.privateState.rest i g r o cls)
    {c : Nat} {w : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global} (at' : link.pause_parked.val[c]? = some w) :
    i ∈ members w ↔ c = cls.val ∧ Waits g r o := by
  have class' := here.class'
  rw [now.occurs.image] at class'
  cases o with
  | some s =>
    have good : Recovers false net _ _ _ _ := recovering
    refine (good.held rfl link port i g r s cls here.at' here.kind here.way class' c w at').trans ?_
    simp [Waits]
  | none =>
    obtain ⟨s₀, g₀, first, at₀, records, eq, _⟩ := senders.at now here.at'
    have flow : g₀.flow = g.flow := congrArg Prod.fst eq
    have eq := congrArg Prod.snd eq
    simp only [fixedOf, here.kind] at eq
    obtain ⟨r₀, kind₀⟩ : ∃ r₀, g₀.kind = .Roce r₀ := by
      cases old : g₀.kind <;> rw [old] at eq <;> first | exact ⟨_, rfl⟩ | cases eq
    have := (linked s₀ first link port).stalled i g₀ r₀ g r cls at₀ kind₀ (flow ▸ bare_same records.symm here.way)
      (by rw [flow]; exact class') here.at' here.kind c w at'
    refine this.trans ⟨fun ⟨is, _, waits⟩ => ⟨is, waits⟩, fun ⟨is, waits⟩ => ⟨is, ?_, waits⟩⟩
    unfold PfcControl.Host.activeAt
    cases is : (s₀.stages.deref.val[i]?).join with
    | none => rfl
    | some s => exact absurd ⟨s, joined_mem (by simpa [alloc.vec.Vec.deref] using is)⟩ (flat s₀ (List.mem_of_getElem? first))

/-- The places that a frame starts again hold queue pairs in a good state. -/
private theorem listed {net : image.SimulationImage} (senders : Senders net ⟨id, .host, slot⟩ input)
    (recovering : Recovering false net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest) {i : Nat}
    {g : image.FlowGeneratorState} (at' : input.privateState.rest.state.generators.val[i]? = some g) (pair : ¬Unpaired g) :
    ∃ r, g.kind = .Roce r ∧ (Bare input.privateState.rest.state.roce_selective g.flow → Good g r) ∧
      ∀ s, recordFor input.privateState.rest.state.roce_selective g.flow = some s → SelectiveProof.Live g r s := by
  unfold Unpaired at pair
  push Not at pair
  obtain ⟨r, kind⟩ := pair
  have good : Recovers false net _ _ _ _ := recovering
  exact ⟨r, kind, fun bare => senders.good now (List.mem_of_getElem? at') kind bare, fun s => good.live i g r s at' kind⟩

/-- **Each pause or resume frame at a host is a step of the PFC specification**, or a sender with HPCC waits. -/
theorem host_commanded {content : Nat → Nat → Option Content} {net : image.SimulationImage} (flat : Unstaged net)
    (linked : Linked net ⟨id, .host, slot⟩ input) (senders : Senders net ⟨id, .host, slot⟩ input)
    (recovering : Recovering false net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest) (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : pauseReplies content .host input a plan timer) (follows : Follows a seq plan res)
    (wakes : res.nextState.privateState.wake = plan.wake) (serves : res.nextState.committedService = input.committedService)
    (waits : res.nextState.privateState.waiting = plan.waiting) :
    HostCommanded content a seq input res ∨ OtherWaits input.privateState.rest := by
  obtain ⟨packet, header, link, change, sets, busy, ready, wake, left, after, timers, brings, kind, port, _, step, serving, resumed, rfl, _⟩ := does
  obtain ⟨s₀, first⟩ := Senders.host now
  have link' := linked s₀ first link port
  have spec := commanded_sound arrives phase link'.sets step
  have small : header.priority.val < 8 := by
    obtain ⟨_, _, _, _, _, at', _⟩ := step
    simpa using (List.getElem?_eq_some_iff.mp at').1
  have rings := fun mask before outside => ring_spec
    (p := ⟨mask, waitingOf input.privateState.rest.net input.serviceQueue input.privateState.waiting, input.committedService.head?,
      input.privateState.wake, seq.val⟩) (f := frameAt a header) (owner := .switch) resumed (spec mask before).1 (spec mask before).2.1
    outside small rfl serving.symm rfl
  have stirs : wake = (input.privateState.wake || ready.isSome) := by
    obtain ⟨mask, before, outside⟩ := mask_exists link.paused_by_controller
    obtain ⟨one, two⟩ := rings mask before outside
    rw [two]
    change (_ || Option.isSome _) = _
    rw [← one, Option.isSome_map]
  unfold Resumed at resumed
  split at resumed
  · rename_i yes
    obtain ⟨_, class', positions, _, timers', _, _, at', all, starts, rfl, _⟩ := resumed
    have which := positions_all all
    have starts := awakens (fun _ _ => rfl) starts
    by_cases plain : ∀ p ∈ positions.val, ∀ g, input.privateState.rest.state.generators.val[p.val]? = some g → ¬Unpaired g
    case neg =>
      push Not at plain
      obtain ⟨p, mem, g, there, other⟩ := plain
      exact .inr ⟨link, port, class', List.mem_of_getElem? at', p.val, List.mem_map_of_mem (which ▸ mem), g, there, other⟩
    refine .inl ⟨packet, header, link, sets, left, ready, positions.val, timers'.val, (keptSenders after), brings, kind, port, fun mask before outside => ?_, ?_, ?_,
      follows.sends, wakes.trans stirs, follows.queue, serves, waits, follows.rest⟩
    · refine ⟨(spec mask before).2.2, (rings mask before outside).1, fun i g r o cls here => ?_⟩
      rw [which]
      refine (linked.exact flat senders recovering now port here at').trans ?_
      exact ⟨fun h => ⟨(spec mask before).1.symm.trans yes, h.1.symm, h.2⟩, fun h => ⟨h.2.1.symm, h.2.2⟩⟩
    · rw [which]; exact List.pairwise_map.mp (link'.order class' (List.mem_of_getElem? at'))
    · exact restarts_on_spec starts now.occurs.counted fun p mem g there => listed senders recovering now there (plain p mem g there)
  · rename_i no
    obtain ⟨rfl, _, rfl, rfl, rfl⟩ := resumed
    refine .inl ⟨packet, header, link, sets, link.pause_parked, none, [], [], _, brings, kind, port, fun mask before outside => ?_, .nil, .done,
      follows.sends, wakes.trans stirs, follows.queue, serves, waits, follows.rest⟩
    refine ⟨(spec mask before).2.2, (rings mask before outside).1, fun i g r o cls here => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩⟩
    exact absurd ((spec mask before).1.trans h.1) no

/-- A flow has a valid class. -/
theorem class_below {net : image.SimulationImage} (classes : SwitchArrive.Classed net) {flow : event.FlowId} {cls : U8}
    (run : scalar.image_flow_priority net flow = ok (.Ok cls)) : cls.val < 8 := by
  unfold scalar.image_flow_priority at run
  obtain ⟨found, look, run⟩ := bound run
  cases found with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok f =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    exact (classes flow f (by simp [flowOf, look])).1

/-- **Each credit return at a host is a refund of the credit specification**, or a sender with HPCC waits. -/
theorem host_refunded {content : Nat → Nat → Option Content} {net : image.SimulationImage} (flat : Unstaged net) (classed : SwitchArrive.Classed net)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (linked : Linked net ⟨id, .host, slot⟩ input) (senders : Senders net ⟨id, .host, slot⟩ input)
    (recovering : Recovering false net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest)
    (does : creditReplies content .host input a plan timer) (follows : Follows a seq plan res)
    (wakes : res.nextState.privateState.wake = plan.wake) (serves : res.nextState.committedService = input.committedService)
    (waits : res.nextState.privateState.waiting = plan.waiting) :
    HostRefunded content a seq input res ∨ OtherWaits input.privateState.rest := by
  obtain ⟨packet, header, link, credit, link1, candidate, busy, ready, wake, positions, left, after, records, timers,
    brings, kind, port, refund, first', serving, claim, unparks, restarts, rfl, _⟩ := does
  obtain ⟨old, was, is, grants, value⟩ := refund_spec refund
  obtain ⟨issued, run, spec⟩ := CreditProof.claim_refines candidate busy input.privateState.wake
  obtain ⟨rfl, rfl⟩ : ready = issued ∧ wake = _ := by simpa using claim.symm.trans run
  have idle : busy.isSome = input.committedService.head?.isSome := by rw [← serving]; cases busy <;> rfl
  obtain ⟨s₀, first⟩ := Senders.host now
  have link' := linked s₀ first link port
  obtain ⟨sets, parked⟩ := refund_sets refund
  obtain ⟨chosen, _, _⟩ := unparks.wakes (parked ▸ link'.order)
  have starts := awakens (fun _ _ => rfl) restarts
  by_cases plain : ∀ p ∈ positions.val, ∀ g, input.privateState.rest.state.generators.val[p.val]? = some g → ¬Unpaired g
  case neg =>
    push Not at plain
    obtain ⟨p, mem, g, there, other⟩ := plain
    obtain ⟨⟨c, w, at', mem⟩, _⟩ := (chosen p).mp mem
    exact .inr ⟨link, port, w, List.mem_of_getElem? (parked ▸ at'), p.val, List.mem_map_of_mem mem, g, there, other⟩
  have single : ∀ p ∈ positions.val, ∀ (c c' : Nat) w w', link1.pause_parked.val[c]? = some w → link1.pause_parked.val[c']? = some w' →
      p ∈ w.entries → p ∈ w'.entries → c = c' := by
    intro p mem c c' w w' at1 at2 mem1 mem2
    obtain ⟨g, _, there, units, _⟩ := ((chosen p).mp mem).2
    obtain ⟨r, kind, _⟩ := listed senders recovering now there (plain p mem g there)
    obtain ⟨o, way⟩ : ∃ o, Way input.privateState.rest.state.roce_selective g.flow o := by
      unfold scalar.credit.next_units scalar.credit.roce_units at units
      simp only [kind] at units
      obtain ⟨_, units, _⟩ := bound units
      obtain ⟨found, look, _⟩ := bound units
      obtain ⟨record, borrow⟩ := looks_record look
      cases found with
      | none => exact ⟨none, borrow⟩
      | some s => exact ⟨some s, record⟩
    have here : ∀ cls, scalar.image_flow_priority input.privateState.rest.net g.flow = ok (.Ok cls) → PairAt input.privateState.rest p.val g r o cls :=
      fun _ class' => ⟨there, kind, way, class'⟩
    obtain ⟨cls, class'⟩ := sender_class flowed senders now there
    rw [← now.occurs.image] at class'
    exact ((linked.exact flat senders recovering now port (here cls class') (parked ▸ at1)).mp (List.mem_map_of_mem mem1)).1.trans
      ((linked.exact flat senders recovering now port (here cls class') (parked ▸ at2)).mp (List.mem_map_of_mem mem2)).1.symm
  refine .inl ⟨packet, header, link, { link1 with pause_parked := left }, old, credit, ready, positions.val, timers.val, (keptSenders after), brings, kind, port, was, is, sets, grants, value,
    by rw [spec, first', idle]; rfl, fun i g r o cls here => ?_, unparks.ascends (parked ▸ link'.order) single, ?_, follows.sends, wakes, follows.queue, serves, waits, follows.rest⟩
  · have covers : ∀ {node} (p : Usize), p.val = i → (Affords node credit _ _ p ↔ Covers _ _ g r o) := fun {_} p is => by
      obtain ⟨r', is', _, selective⟩ := listed senders recovering now here.at' fun other => other r here.kind
      cases is'.symm.trans here.kind
      have there := is.symm ▸ here.at'
      cases o with
      | none => exact affords_spec there here.kind here.way
      | some s => exact selective_affords there here.kind (selective s here.way) (record_looks here.way)
    constructor
    · intro mem
      obtain ⟨p, chose, rfl⟩ := List.mem_map.mp mem
      obtain ⟨⟨c, w, at', mem⟩, pays⟩ := (chosen p).mp chose
      exact ⟨((linked.exact flat senders recovering now port here (parked ▸ at')).mp (List.mem_map_of_mem mem)).2, (covers p rfl).mp pays⟩
    · rintro ⟨stalled, pays⟩
      have small : cls.val < 8 := class_below classed (now.occurs.image ▸ here.class')
      have at' : link.pause_parked.val[cls.val]? = some _ := List.getElem?_eq_getElem (by simpa using small)
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp ((linked.exact flat senders recovering now port here at').mpr ⟨rfl, stalled⟩)
      exact List.mem_map_of_mem ((chosen p).mpr ⟨⟨cls.val, _, parked ▸ at', mem⟩, (covers p rfl).mpr pays⟩)
  · exact restarts_on_spec starts now.occurs.counted fun p mem g there => listed senders recovering now there (plain p mem g there)

end

end DispatchProof.OnSpec
