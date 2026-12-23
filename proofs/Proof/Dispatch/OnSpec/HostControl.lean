import Proof.Dispatch.OnSpec.RestartedPairs
import Proof.Dispatch.OnSpec.SwitchCredits

/-! # Pause frames and credit returns at a host

A pause or resume frame changes the set of controllers of its class. When the last controller releases the class, the
transmitter wakes and the queue pairs of the class that wait for the link start again, of RoCE and of HPCC. A credit return adds its credits, and
the waiting pairs whose next packet the new balance pays for start again. A pair whose stage has not started has work and no tick, but
no frame starts it (`HasStarted`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open PfcControl

/-- **A queue pair**: with Go-back-N, with its selective record, or of HPCC. -/
inductive Pair
  | back (r : image.RoceGenerator)
  | selective (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState)
  | window (q : hpcc.HpccGenerator)

namespace Pair

/-- The sender `g` is this pair. `sel` has the selective records of the host. -/
def Of (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Pair → Prop
  | back r => g.kind = .Roce r ∧ Bare sel g.flow
  | selective r s => g.kind = .Roce r ∧ recordFor sel g.flow = some s
  | window q => g.kind = .Hpcc q

/-- **The pair has a packet to send and no next tick**, and its window did not stop it. If its stage has started, it waits for the link. -/
def Waits (g : image.FlowGeneratorState) : Pair → Prop
  | back r => Stalled g r
  | selective r s => SelectiveProof.Held g r s
  | window q => Halted g q

/-- **A balance of `free` credits pays for the next packet of the pair.** -/
def Covers (quantum free : Nat) (g : image.FlowGeneratorState) : Pair → Prop
  | back r => CreditSpec.fits quantum free (LeanGuard.Days.Roce.packetSize (Grid.senderConfig r) r.next_psn.val)
  | selective r s => ∀ ord, SelectiveSpec.nextOrdinal (SelectiveProof.selectiveConfig r s 0) (SelectiveProof.selectiveSenderState g r s) = some ord →
      CreditSpec.fits quantum free (SelectiveSpec.sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord)
  | window q => let s := HpccProof.senderOf g q []
      s.next < (HpccProof.flowOf q).total → CreditSpec.fits quantum free ((HpccProof.flowOf q).wire s.next)

end Pair

/-- `g` is the queue pair `x` at the place `i` of the host, and its class is `cls`. -/
structure PairAt (k : HostArm.Kept) (i : Nat) (g : image.FlowGeneratorState) (x : Pair) (cls : U8) : Prop where
  at' : k.state.generators.val[i]? = some g
  is : x.Of k.state.roce_selective g
  class' : scalar.image_flow_priority k.net g.flow = ok (.Ok cls)

/-- **The restart of an HPCC pair** is the one of the specification (`HpccSpec.Sender.restart`), whatever telemetry its host keeps. `o` is the
    token and the time of the tick that the step schedules. -/
def HpccRestartedOnSpec (stop : U64) (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (a : Raw) (o : Option (event.PayloadId × U64))
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop :=
  let after := fun history => (HpccProof.senderOf g q history).restart (HpccProof.flowOf q) a.key.time_ns.val stop.val
  (∀ history, HpccProof.senderOf g' q' history = after history) ∧ HpccProof.SenderStill g q g' q' ∧
    o.map (fun t => (t.1, t.2.val)) = (HpccSpec.scheduled (HpccProof.senderOf g q []) (after [])).map (q.pacing_timer_payload, ·)

/-- The resume step of the specification of the pair, from `g` to `g'`. -/
def Pair.Restarts (stop : U64) (a : Raw) (g : image.FlowGeneratorState) (o : Option (event.PayloadId × U64)) (g' : image.FlowGeneratorState) : Pair → Prop
  | .back r => ∃ r', g'.kind = .Roce r' ∧ RestartedOnSpec stop g r a o g' r'
  | .selective r s => ∃ r', g'.kind = .Roce r' ∧ SelectiveRestartedOnSpec stop g r s a o g' r'
  | .window q => ∃ q', g'.kind = .Hpcc q' ∧ HpccRestartedOnSpec stop g q a o g' q'

/-- **The pairs at the places `ps` start again**, one after the other. Each step is the resume step of the specification, and
    `ts` are the ticks that the steps ask for. The flow, the token and the size of each pair stay (`fixedOf`). -/
abbrev Restarts (stop : U64) (sel : Option roce_selective.HostSelectiveRoceState) (a : Raw) :=
  Awakens fun g o g' => fixedOf g' = fixedOf g ∧ ∃ x : Pair, x.Of sel g ∧ x.Restarts stop a g o g'

/-- **The pairs at `places` leave the sets** of the pairs that wait for the link. All others stay. -/
def Leaves (parked left : Rooms) (places : List Nat) : Prop :=
  ∀ (c : Nat) w', left.val[c]? = some w' → ∃ w, parked.val[c]? = some w ∧ ∀ j, j ∈ members w' ↔ j ∈ members w ∧ j ∉ places

/-- **What a pause or resume frame does at a host.** The sets of controllers and the wake-up are the ones of the PFC specification
    for every mask that reads as the sets. If the frame releases its class, the queue pairs of the class that wait for the
    link start again, in the order of their places, and leave the sets of the waiting pairs. Otherwise no pair does. The queue and the
    packet in service stay. -/
def HostCommanded (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host)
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
      ∀ i g x cls, PairAt kept i g x cls → (i ∈ places.map UScalar.val ↔
        PfcControl.released port (frameAt a header) = true ∧ cls.val = header.priority.val ∧ HasStarted kept.state.stages i ∧ x.Waits g)) ∧
    places.Pairwise (·.val < ·.val) ∧ Leaves link.pause_parked left (places.map UScalar.val) ∧
    Restarts kept.net.stop_time_ns kept.state.roce_selective a places kept.state.generators.val gens.val timers ∧
    Follows input a mark seq
      { rest := { kept with state := { kept.state with
          generators := gens, pfc := some { link with paused_by_controller := sets, pause_parked := left } } }
        wake := input.privateState.wake || ready.isSome, waiting := waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
        ops := restartOps a.target a.key.time_ns ready timers } res

/-- **What a credit return does at a host.** The credits of the frame are added if they fit in the grant. An idle transmitter
    wakes if the new balance pays for its first packet. The waiting queue pairs whose next packet the new balance pays for
    start again, in the order of their places, and leave the sets of the waiting pairs. Each is tested against the whole balance.
    Of the link, only the balance and these sets change: the telemetry of HPCC stays. -/
def HostRefunded (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ packet header link old, ∃ free : U64, ∃ left : Rooms, ∃ (ready : Option event.PayloadId) (places : List Usize) (timers : _) (gens : _),
    Brings content a packet ∧ packet.kind = .CreditReturn header ∧ kept.state.pfc = some link ∧
    counterOf link = some old ∧
    CreditSpec.refund (CreditProof.grant old) kept.state.egress_link.val header.controlled_link.val old.available_credits.val
      header.credits.val = some free.val ∧
    ready.map UScalar.val = CreditSpec.claim input.committedService.head?.isSome input.privateState.wake
      (if waiting.head?.any fun p => p.all fun d => decide (d.2.size_bytes.val ≤ free.val * old.unit_bytes.val)
        then input.serviceQueue.head? else none) ∧
    (∀ i g x cls, PairAt kept i g x cls → (i ∈ places.map UScalar.val ↔ HasStarted kept.state.stages i ∧ x.Waits g ∧
      x.Covers old.unit_bytes.val free.val g)) ∧
    places.Pairwise (·.val < ·.val) ∧ Leaves link.pause_parked left (places.map UScalar.val) ∧
    Restarts kept.net.stop_time_ns kept.state.roce_selective a places kept.state.generators.val gens.val timers ∧
    Follows input a mark seq
      { rest := { kept with state := { kept.state with 
          generators := gens, pfc := some { withBalance link { old with available_credits := free } with pause_parked := left } } }
        wake := input.privateState.wake || ready.isSome, waiting := waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
        ops := restartOps a.target a.key.time_ns ready timers } res

/-! ## The restarts -/

/-- The pair is in the good state that its specification needs. -/
def Pair.Fine (g : image.FlowGeneratorState) : Pair → Prop
  | .back r => Good g r
  | .selective r s => SelectiveProof.Live g r s
  | .window q => Holding g q

section
variable {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
  {sel : Option roce_selective.HostSelectiveRoceState} {a : Raw} {mark : Bool} {stop : U64}

/-- **The shipped restart of a pair in a good state is the resume step of its specification.** The pair stays the same pair, in a good state. -/
theorem Pair.restarts {g g' : image.FlowGeneratorState} {x : Pair} {records records'} {o : Option (event.PayloadId × U64)} (is : x.Of sel g)
    (fine : x.Fine g) (flow : g'.flow = g.flow) (step : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) :
    x.Restarts stop a g o g' ∧ ∃ x' : Pair, x'.Of sel g' ∧ x'.Fine g' := by
  cases x with
  | back r =>
    obtain ⟨r', spec, kind', _, fine'⟩ := Good.restarts fine is.1 is.2 step
    exact ⟨⟨r', kind', spec⟩, .back r', ⟨kind', flow ▸ is.2⟩, fine'⟩
  | selective r s =>
    obtain ⟨_, borrow⟩ := recordFor_found is.2
    obtain ⟨r', spec, kind', live'⟩ := SelectiveProof.Live.restarts fine is.1 borrow step
    exact ⟨⟨r', kind', spec⟩, .selective r' s, ⟨kind', flow ▸ is.2⟩, live'⟩
  | window q =>
    obtain ⟨tick, q', _, _, pace, settle, rfl, rfl, holds⟩ := Holding.restarted is fine step
    obtain ⟨_, time, _, still⟩ := HpccProof.restart_spec fine pace settle
    refine ⟨⟨q', rfl, fun history => (HpccProof.restart_spec (Holding.with fine history) pace settle).1, still, ?_⟩, .window q', rfl, holds⟩
    rw [← time, still.token]; simp only [Option.map_map]; rfl

/-- If each listed sender is a queue pair in a good state, the shipped calls are the resume steps of the specification. -/
theorem restarts_on_spec {ps : List Usize} {l m : List image.FlowGeneratorState} {ts : List (event.PayloadId × U64)}
    (all : Awakens (Calls read a stop sel ctx) ps l m ts) (counted : ∀ g ∈ l, Counted sel g)
    (good : ∀ p ∈ ps, ∀ g, l[p.val]? = some g → ∃ x : Pair, x.Of sel g ∧ x.Fine g) : Restarts stop sel a ps l m ts := by
  induction all with
  | done => exact .done
  | @more p ps l m g o g' ts at' one rest ih =>
    obtain ⟨x, is, fine⟩ := good p List.mem_cons_self g at'
    obtain ⟨_, _, step⟩ := one
    have kept := (restarted_one (counted g (List.mem_of_getElem? at')) step).1
    obtain ⟨spec, next⟩ := x.restarts is fine (congrArg Prod.fst kept.fixed) step
    refine .more at' ⟨kept.fixed, x, is, spec⟩ (ih (fun h mem => ?_) fun q mem h there => ?_)
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      exacts [counted h mem, kept.counted]
    · by_cases here : p.val = q.val
      · rw [← here, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
        obtain rfl := Option.some.inj there
        exact next
      · rw [List.getElem?_set_ne here] at there
        exact good q (List.mem_cons_of_mem _ mem) h there

end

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

/-- The shipped cost of a packet is within the balance exactly if the balance pays for its bytes. -/
theorem units_fit {credit : image.CreditEgressState} {size : U64} :
    (∃ units, (do let n ← credit.packet_units size; ok (core.result.Result.Ok (E := scalar.ExecutionError) n)) = ok (.Ok units) ∧
      units.val ≤ credit.available_credits.val) ↔ CreditSpec.fits credit.unit_bytes.val credit.available_credits.val size.val := by
  have plain : (∃ units, (do let n ← credit.packet_units size; ok (core.result.Result.Ok (E := scalar.ExecutionError) n)) = ok (.Ok units) ∧
      units.val ≤ credit.available_credits.val) ↔ ∃ n, credit.packet_units size = ok n ∧ n.val ≤ credit.available_credits.val := by
    cases credit.packet_units size <;> simp
  rw [plain]
  unfold CreditSpec.fits
  rcases Nat.eq_zero_or_pos credit.unit_bytes.val with zero | unit
  · have none' : credit.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
    rw [zero, Nat.mul_zero]
    unfold image.CreditEgressState.packet_units
    constructor
    · rintro ⟨n, run, _⟩
      split at run
      · rename_i empty; rw [empty]; exact Nat.le_refl 0
      · simp [none', core.num.U64.div_ceil, UScalar.div_ceil] at run
    · intro empty
      rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using empty))]
      exact ⟨0#u64, rfl, Nat.zero_le _⟩
  · obtain ⟨n, run, cost⟩ := CreditProof.egress_units credit size unit
    rw [run, ← CreditSpec.cost_le unit, ← cost]
    exact ⟨fun ⟨_, same', fits⟩ => same same' ▸ fits, fun fits => ⟨n, rfl, fits⟩⟩

/-- **The test of the shipped code is the one of the credit specification.** -/
theorem Pair.affords {node : event.NodeId} {credit : image.CreditEgressState} {gens : Slice image.FlowGeneratorState}
    {sel : Option roce_selective.HostSelectiveRoceState} {p : Usize} {g : image.FlowGeneratorState} {x : Pair}
    (at' : gens.val[p.val]? = some g) (is : x.Of sel g) (fine : x.Fine g) :
    Affords node credit gens sel p ↔ x.Covers credit.unit_bytes.val credit.available_credits.val g := by
  have shown : Affords node credit gens sel p ↔ ∃ units, scalar.credit.next_units node credit g sel = ok (.Ok units) ∧
      units.val ≤ credit.available_credits.val :=
    ⟨fun ⟨g', units, look, run, fits⟩ => by obtain rfl := Option.some.inj (at'.symm.trans look); exact ⟨units, run, fits⟩,
      fun ⟨units, run, fits⟩ => ⟨g, units, at', run, fits⟩⟩
  rw [shown]
  unfold scalar.credit.next_units
  cases x with
  | back r =>
    obtain ⟨kind, bare⟩ := is
    simp only [kind, scalar.credit.roce_units, bare_looks bare, bind_ok, Covers]
    by_cases more : r.next_psn < r.pacer.total_bytes
    · obtain ⟨size, get, value⟩ := Grid.packet_size_refines r r.next_psn (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp more))
      rw [ite_eq_left more, ← value, ← units_fit]
      simp only [get, bind_ok]
    · rw [ite_eq_right more]
      have done : r.pacer.total_bytes.val ≤ r.next_psn.val := by simpa [UScalar.lt_equiv] using more
      refine ⟨fun _ => ?_, fun _ => ⟨0#u64, by simp, Nat.zero_le _⟩⟩
      simp only [CreditSpec.fits, LeanGuard.Days.Roce.packetSize, Grid.senderConfig]; omega
  | selective r s =>
    obtain ⟨kind, record⟩ := is
    obtain ⟨o, pick, view, sized⟩ := SelectiveProof.next_sized 0 fine.valid.inv fine.valid.cursor
    simp only [kind, scalar.credit.roce_units, scalar.credit.selective_units, record_looks record, pick, bind_ok, Covers, ← view]
    cases o with
    | none => exact ⟨fun _ ord is => (nomatch is), fun _ => ⟨0#u64, by simp, Nat.zero_le _⟩⟩
    | some ord =>
      obtain ⟨size, get, value⟩ := sized ord rfl
      simp only [Option.map_some, Option.some.injEq, forall_eq', ← value, ← units_fit]
      simp only [get, bind_ok]
  | window q =>
    have kind : g.kind = .Hpcc q := is
    simp only [kind, Covers]
    by_cases more : q.next_psn < q.pacer.total_bytes
    · obtain ⟨o, size, wire⟩ := HpccProof.packet_wire_bytes_refines q q.next_psn
      have fits : HpccSpec.packetPayloadBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val + q.int_wire_bytes.val ≤
          HpccSpec.maxU64 := by
        have := fine.flow.wire
        simp only [HpccProof.flowOf] at this
        unfold HpccSpec.packetPayloadBytes; omega
      simp only at wire
      rw [ite_eq_left fits] at wire
      obtain ⟨v, rfl, value⟩ := Option.map_eq_some_iff.mp wire
      rw [ite_eq_left more]
      have goal : (HpccProof.flowOf q).wire (HpccProof.senderOf g q []).next = v.val := value.symm
      rw [goal, ← units_fit]
      have less : (HpccProof.senderOf g q []).next < (HpccProof.flowOf q).total := (UScalar.lt_equiv _ _).mp more
      simp only [size, less, forall_const, bind_ok, lift, core.option.Option.unwrap_or]
    · rw [ite_eq_right more]
      exact ⟨fun _ less => absurd ((UScalar.lt_equiv _ _).mpr less) more, fun _ => ⟨0#u64, by simp, Nat.zero_le _⟩⟩

/-! ## The two steps -/

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat} {input : RoleState Rows .host} {a : Raw} {mark : Bool} {seq : U64}
  {res : TransitionResult Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}

variable {net : image.SimulationImage} {s₀ : image.HostState}

/-- The set of a class holds exactly the queue pairs of the class whose stage has started and that wait for the link. -/
theorem LinkSide.exact (links : LinkSide net s₀ input.privateState.rest) (first : net.host_states.val[slot]? = some s₀)
    (now : OccursAt net slot input.privateState.rest) {link : image.HostPfcState} (port : input.privateState.rest.state.pfc = some link)
    {i : Nat} {g : image.FlowGeneratorState} {x : Pair} {cls : U8} (here : PairAt input.privateState.rest i g x cls)
    {c : Nat} {w : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global} (at' : link.pause_parked.val[c]? = some w) :
    i ∈ members w ↔ c = cls.val ∧ HasStarted input.privateState.rest.state.stages i ∧ x.Waits g := by
  obtain ⟨there, is, class'⟩ := here
  rw [now.occurs.image] at class'
  obtain ⟨g₀, at₀, flow⟩ := now.before first there
  cases x with
  | selective r s => exact links.pairs link port i g r s cls there is.1 is.2 class' c w at'
  | back r =>
    obtain ⟨g₁, r₀, at₁, kind₀⟩ := now.kinds first i g r there is.1
    cases at₀.symm.trans at₁
    exact (links.plain link port).stalled i g₀ r₀ g r cls at₀ kind₀ (flow ▸ bare_same (now.recorded first).symm is.2)
      (by rw [flow]; exact class') there is.1 c w at'
  | window q =>
    obtain ⟨g₁, at₁, pair⟩ := now.fixed_at first there
    cases at₀.symm.trans at₁
    obtain ⟨q₀, kind₀⟩ : ∃ q₀, g₀.kind = .Hpcc q₀ := by
      have kinds := congrArg Prod.snd pair
      have is : g.kind = .Hpcc q := is
      simp only [fixedOf, is] at kinds
      cases kind : g₀.kind <;> rw [kind] at kinds <;> first | exact ⟨_, rfl⟩ | cases kinds
    exact (links.plain link port).halted i g₀ q₀ g q cls at₀ kind₀ (by rw [flow]; exact class') there is c w at'

/-- A queue pair of the host is one of the three kinds, in a good state. -/
theorem Sided.fine (side : Sided net s₀ input.privateState.rest) (first : net.host_states.val[slot]? = some s₀)
    (now : OccursAt net slot input.privateState.rest) {i : Nat} {g : image.FlowGeneratorState}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) {x : Pair} (is : x.Of input.privateState.rest.state.roce_selective g) : x.Fine g := by
  cases x with
  | back r => exact side.good now first (List.mem_of_getElem? at') r is.1 is.2
  | selective r s => exact side.pairs.live i g r s at' is.1 is.2
  | window q => exact side.window now first (List.mem_of_getElem? at') is

theorem QueuePair.of {g : image.FlowGeneratorState} (pair : QueuePair g) (sel : Option roce_selective.HostSelectiveRoceState) : ∃ x : Pair, x.Of sel g := by
  rcases pair with ⟨r, kind⟩ | ⟨q, kind⟩
  · cases record : recordFor sel g.flow with
    | none => exact ⟨.back r, kind, record_bare record⟩
    | some s => exact ⟨.selective r s, kind, record⟩
  · exact ⟨.window q, kind⟩

private theorem found {R} {ps : List Usize} {l m : List image.FlowGeneratorState} {ts} (all : Awakens R ps l m ts) {p : Usize} (mem : p ∈ ps) :
    ∃ g, l[p.val]? = some g := by
  induction all with
  | done => cases mem
  | @more q _ _ _ _ _ _ _ at' _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, at'⟩
    · obtain ⟨g, there⟩ := ih mem
      by_cases here : q.val = p.val
      · exact ⟨_, here ▸ at'⟩
      · exact ⟨g, by rwa [List.getElem?_set_ne here] at there⟩

/-- A pair that starts again was in one set of the link. -/
theorem waits_once (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (first : net.host_states.val[slot]? = some s₀) (side : Sided net s₀ input.privateState.rest)
    (links : LinkSide net s₀ input.privateState.rest) (now : OccursAt net slot input.privateState.rest) {link : image.HostPfcState}
    (port : input.privateState.rest.state.pfc = some link) {p : Usize} {g : image.FlowGeneratorState}
    (there : input.privateState.rest.state.generators.val[p.val]? = some g) (pair : QueuePair g) {c c' : Nat} {w w'}
    (at1 : link.pause_parked.val[c]? = some w) (at2 : link.pause_parked.val[c']? = some w') (mem1 : p.val ∈ members w) (mem2 : p.val ∈ members w') :
    c = c' := by
  obtain ⟨x, is⟩ := pair.of input.privateState.rest.state.roce_selective
  obtain ⟨cls, class'⟩ := sender_class flowed (id := 0) (input := input) (fun s first' => by cases first.symm.trans first'; exact side.sides.sound) now there
  rw [← now.occurs.image] at class'
  have here : PairAt input.privateState.rest p.val g x cls := ⟨there, is, class'⟩
  exact ((links.exact first now port here at1).mp mem1).1.trans ((links.exact first now port here at2).mp mem2).1.symm

/-- **Each pause or resume frame at a host is a step of the PFC specification.** -/
theorem host_commanded {content : Nat → Nat → Option Content}
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (first : net.host_states.val[slot]? = some s₀) (side : Sided net s₀ input.privateState.rest)
    (links : LinkSide net s₀ input.privateState.rest) (now : OccursAt net slot input.privateState.rest) (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : pauseReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    HostCommanded content a mark seq input res := by
  obtain ⟨packet, header, link, change, sets, busy, ready, wake, left, after, timers, brings, kind, port, _, step, serving, resumed, rfl, rfl⟩ := does
  have link' := links.plain link port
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
    obtain ⟨_, class', positions, _, timers', _, _, at', all, starts, rfl, gone⟩ := resumed
    have which := positions_all all
    have starts := awakens (fun _ _ => rfl) starts
    refine ⟨packet, header, link, sets, left, ready, positions.val, timers'.val, (keptSenders after), brings, kind, port, fun mask before outside => ?_, ?_, ?_, ?_,
      by rw [← stirs]; exact follows⟩
    · refine ⟨(spec mask before).2.2, (rings mask before outside).1, fun i g x cls here => ?_⟩
      rw [which]
      refine (links.exact first now port here at').trans ?_
      exact ⟨fun h => ⟨(spec mask before).1.symm.trans yes, h.1.symm, h.2⟩, fun h => ⟨h.2.1.symm, h.2.2⟩⟩
    · rw [which]; exact List.pairwise_map.mp (link'.order class' (List.mem_of_getElem? at'))
    · intro c w' here
      rw [gone] at here
      by_cases mine : header.priority.val = c
      · subst mine
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at here
        obtain rfl := Option.some.inj here
        refine ⟨class', at', fun j => ⟨fun no => absurd no List.not_mem_nil, fun ⟨mem, no⟩ => absurd ?_ no⟩⟩
        rw [which]; exact mem
      · rw [List.getElem?_set_ne mine] at here
        refine ⟨w', here, fun j => ⟨fun mem => ⟨mem, fun mem' => mine ?_⟩, And.left⟩⟩
        obtain ⟨p, one, rfl⟩ := List.mem_map.mp mem'
        obtain ⟨g, there⟩ := found starts one
        exact waits_once flowed first side links now port there (restarted_pairs starts now.occurs.counted p one g there) at' here
          (by rw [which] at one; exact List.mem_map_of_mem one) mem
    · exact restarts_on_spec starts now.occurs.counted fun p mem g there => by
        obtain ⟨x, is⟩ := (restarted_pairs starts now.occurs.counted p mem g there).of input.privateState.rest.state.roce_selective
        exact ⟨x, is, side.fine first now there is⟩
  · rename_i no
    obtain ⟨rfl, _, rfl, rfl, rfl⟩ := resumed
    refine ⟨packet, header, link, sets, link.pause_parked, none, [], [], _, brings, kind, port, fun mask before outside => ?_, .nil,
      fun _ w here => ⟨w, here, fun j => ⟨fun mem => ⟨mem, List.not_mem_nil⟩, And.left⟩⟩, .done,
      by rw [← stirs]; exact follows⟩
    refine ⟨(spec mask before).2.2, (rings mask before outside).1, fun i g x cls here => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩⟩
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

/-- **Each credit return at a host is a refund of the credit specification.** -/
theorem host_refunded {content : Nat → Nat → Option Content} (classed : SwitchArrive.Classed net)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (first : net.host_states.val[slot]? = some s₀) (side : Sided net s₀ input.privateState.rest)
    (links : LinkSide net s₀ input.privateState.rest) (now : OccursAt net slot input.privateState.rest)
    (does : creditReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    HostRefunded content a mark seq input res := by
  obtain ⟨packet, header, link, credit, link1, candidate, busy, ready, wake, positions, left, after, records, timers,
    brings, kind, port, refund, first', serving, claim, unparks, restarts, rfl, rfl⟩ := does
  obtain ⟨old, was, is, grants, value, same', rest⟩ := refund_spec refund
  obtain ⟨issued, run, spec⟩ := CreditProof.claim_refines candidate busy input.privateState.wake
  obtain ⟨rfl, rfl⟩ : ready = issued ∧ wake = _ := by simpa using claim.symm.trans run
  have idle : busy.isSome = input.committedService.head?.isSome := by rw [← serving]; cases busy <;> rfl
  have link' := links.plain link port
  obtain ⟨sets, parked⟩ := refund_sets refund
  obtain ⟨chosen, _, leaves⟩ := unparks.wakes (parked ▸ link'.order)
  have starts := awakens (fun _ _ => rfl) restarts
  have single : ∀ p ∈ positions.val, ∀ (c c' : Nat) w w', link1.pause_parked.val[c]? = some w → link1.pause_parked.val[c']? = some w' →
      p ∈ w.entries → p ∈ w'.entries → c = c' := by
    intro p mem c c' w w' at1 at2 mem1 mem2
    obtain ⟨g, _, there, _⟩ := ((chosen p).mp mem).2
    exact waits_once flowed first side links now port there (restarted_pairs starts now.occurs.counted p mem g there) (parked ▸ at1) (parked ▸ at2)
      (List.mem_map_of_mem mem1) (List.mem_map_of_mem mem2)
  have unit : credit.unit_bytes = old.unit_bytes := by rw [rest]
  refine ⟨packet, header, link, old, credit.available_credits, left, ready, positions.val, timers.val, (keptSenders after), brings, kind, port, was, value,
    by rw [spec, first', idle, ← unit]; rfl, fun i g x cls here => ?_, unparks.ascends (parked ▸ link'.order) single, parked ▸ leaves, ?_,
    by rw [← rest, ← same']; exact follows⟩
  rw [← unit]
  · have covers : ∀ {node} (p : Usize), p.val = i → (Affords node credit _ _ p ↔ x.Covers _ _ g) := fun {_} p is => by
      have there := is.symm ▸ here.at'
      exact x.affords there here.is (side.fine first now here.at' here.is)
    constructor
    · intro mem
      obtain ⟨p, chose, rfl⟩ := List.mem_map.mp mem
      obtain ⟨⟨c, w, at', mem⟩, pays⟩ := (chosen p).mp chose
      have waits := ((links.exact first now port here (parked ▸ at')).mp (List.mem_map_of_mem mem)).2
      exact ⟨waits.1, waits.2, (covers p rfl).mp pays⟩
    · rintro ⟨started, waits, pays⟩
      have small : cls.val < 8 := class_below classed (now.occurs.image ▸ here.class')
      have at' : link.pause_parked.val[cls.val]? = some _ := List.getElem?_eq_getElem (by simpa using small)
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp ((links.exact first now port here at').mpr ⟨rfl, started, waits⟩)
      exact List.mem_map_of_mem ((chosen p).mpr ⟨⟨cls.val, _, parked ▸ at', mem⟩, (covers p rfl).mpr pays⟩)
  · exact restarts_on_spec starts now.occurs.counted fun p mem g there => by
      obtain ⟨x, is⟩ := (restarted_pairs starts now.occurs.counted p mem g there).of input.privateState.rest.state.roce_selective
      exact ⟨x, is, side.fine first now there is⟩

end

end DispatchProof.OnSpec
