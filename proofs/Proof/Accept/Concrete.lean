import Proof.Accept.Interpret
import Proof.Accept.Run
import Proof.Accept.Evaluate
import Proof.Fel.LiveWitness

/-! # A run that exists

`accepted_run`, `accepted_on_spec` and `accepted_swift_on_spec` speak of each run of an accepted image. This file gives them
one: the shipped driver with an event queue of two sorted lists ([Instances.lean](../Fel/Instances.lean)), on an image
without monitors and without notices to the stages of other ranks. Its lists `stage_joins` and `stage_streams` are empty (`image_tables`). A file about one image evaluates `started`, `loaded` and the calls of each step of the driver
(`driver_step`), and states the few returns of `Checks`. `realized` then meets every premise of the theorems.
[RenoRun.lean](RenoRun.lean), [RenoWhole.lean](RenoWhole.lean), [HpccRun.lean](HpccRun.lean), [StagesSwiftRun.lean](StagesSwiftRun.lean) and [NsccRun.lean](NsccRun.lean) are such runs. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small (answers never lit lit_val from_lit vec_val leastAt)

/-! ## The driver, step by step -/

abbrev Pending := Queue L L

/-- The observer ignores what it sees. -/
def observer : core.ops.function.FnMut Unit (ObservationArgs State) Unit := ⟨⟨fun _ _ => ok ()⟩, fun y _ => ok ((), y)⟩

/-- The shipped driver on the image, for the events before the horizon. -/
def driver (SWIFT : Bool) (im : Image) (horizon : U64) (HPCC : Bool := false) (SPRAY : Bool := false) (TRIM : Bool := false) : Driver Unit State Unit where
  hot := true
  copy := Lists.copy
  ops := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM
  callback := observer
  nodes := im.nodes.deref
  stop := im.stop_time_ns
  horizon := some horizon

/-- The event queue, with the marks of the run. -/
def containers (marks : Mark) : Containers L L Unit := ⟨Lists.store, marks, storage, bit_scan, buffered, search, allocate, (), allocates _⟩

/-- `TransitionState::new`. -/
def started (im : Image) : Result State := do
  let r ← scalar.TransitionState.new im .Summary
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

def loaded (im : Image) : Result Pending := do
  let r ← fel.ScalarFutureEvents.load heap timers Lists.copy allocate im.initial_events.deref ()
  match r with
  | .Ok q => ok q
  | .Err _ => fail .panic

def added (q : Pending) (a : Raw) : Result Pending := do
  let (r, q) ← fel.ScalarFutureEvents.insert_with heap timers allocate q a ()
  match r with
  | .Ok _ => ok q
  | .Err _ => fail .panic

def drained : Pending → List Raw → Result Pending
  | q, [] => ok q
  | q, a :: l => do
    let q ← added q a
    drained q l

/-- The number of records in the queue. A radix queue does not occur here. -/
def records : Pending → Nat
  | .Small s => s.heap.length + s.timers.length
  | .Radix _ => 1000

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {horizon : U64} {marks : Mark}

theorem drains {q out : Pending} {l : List Raw} (run : drained q l = ok out) : Drain (containers marks) q l out := by
  induction l generalizing q with
  | nil => cases ok_injective run; exact .nil _
  | cons a l ih =>
    unfold drained at run
    obtain ⟨mid, add, run⟩ := success_bind run
    unfold added at add
    obtain ⟨⟨r, q'⟩, add, same⟩ := success_bind add
    cases r with
    | Err => simp at same
    | Ok => cases ok_injective same; exact .cons add (ih run)

/-- The driver runs from here to `last` and `final`, and the memory of each step is in order. -/
def Ran (SWIFT : Bool) (im : Image) (horizon : U64) (marks : Mark) (q : Pending) (x : State) (old : Children) (ts : Timers)
    (log : List (Visit L L State)) (last : Pending) (final : State) (HPCC : Bool := false) (SPRAY : Bool := false) (TRIM : Bool := false) : Prop :=
  Calls (containers marks) (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) q x () old ts log last final ∧ ∀ visit ∈ log, StorageOK (containers marks) visit

/-- No event is left before the horizon. -/
theorem Ran.stop {q : Pending} {x : State} {old : Children} {ts : Timers} {t : Option U64}
    (peek : fel.ScalarFutureEvents.peek_min_time_ns heap timers storage q = ok t)
    (over : t.any (fun n => within im.stop_time_ns.val (some horizon.val) n.val) = false) : Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks q x old ts [] q x :=
  ⟨.done ⟨t, peek, over⟩, by simp⟩

/-- **One step of the driver**, from the returns of its calls. The driver retires the requested timers before inserting children. -/
theorem Ran.advance {q popped mid out last : Pending} {x shown next final : State} {old children : Children} {ts requests : Timers} {t : Option U64}
    {a : Raw} {node handler} {log : List (Visit L L State)}
    (peek : fel.ScalarFutureEvents.peek_min_time_ns heap timers storage q = ok t)
    (guard : t.any (fun n => within im.stop_time_ns.val (some horizon.val) n.val) = true)
    (pop : fel.ScalarFutureEvents.pop_hot heap timers storage q = ok (.Ok (some a), popped))
    (target : scalar.dispatch_target im.nodes.deref a = ok (.Ok (node, handler)))
    (dispatch : scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into (HPCC := HPCC) (SPRAY := SPRAY) (SWIFT := SWIFT) (TRIM_OR_DEPARTURE := TRIM) x node handler a old =
      ok (.Ok (), shown, children))
    (take : scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := HPCC) (SPRAY := SPRAY) (SWIFT := SWIFT) (TRIM_OR_DEPARTURE := TRIM) shown ts = ok (next, requests))
    (remove : Retirements (containers marks) popped requests.val mid)
    (insert : drained mid children.val = ok out) (small : records mid + children.val.length ≤ 100)
    (rest : Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks out next children requests log last final) :
    Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks q x old ts (⟨q, mid, shown, a, children⟩ :: log) last final := by
  refine ⟨.step ⟨t, peek, guard⟩ pop target dispatch rfl take remove (drains insert) rest.1,
    List.forall_mem_cons.mpr ⟨⟨fun layout view => ?_⟩, rest.2⟩⟩
  cases mid with
  | Radix => simp only [records] at small; omega
  | Small s =>
    cases view
    have : s.heap.length + s.timers.length + children.val.length ≤ 100 := small
    simp only [Layout.contents, Store.small, containers, Lists.store, id, List.length_append, List.length_map]
    scalar_tac

/-- **One step of the driver**, from the returns of its calls. The step retires no timer. -/
theorem Ran.step {q popped out last : Pending} {x shown next final : State} {old children : Children} {ts requests : Timers} {t : Option U64}
    {a : Raw} {node handler} {log : List (Visit L L State)}
    (peek : fel.ScalarFutureEvents.peek_min_time_ns heap timers storage q = ok t)
    (guard : t.any (fun n => within im.stop_time_ns.val (some horizon.val) n.val) = true)
    (pop : fel.ScalarFutureEvents.pop_hot heap timers storage q = ok (.Ok (some a), popped))
    (target : scalar.dispatch_target im.nodes.deref a = ok (.Ok (node, handler)))
    (dispatch : scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into (HPCC := HPCC) (SPRAY := SPRAY) (SWIFT := SWIFT) (TRIM_OR_DEPARTURE := TRIM) x node handler a old =
      ok (.Ok (), shown, children))
    (take : scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := HPCC) (SPRAY := SPRAY) (SWIFT := SWIFT) (TRIM_OR_DEPARTURE := TRIM) shown ts = ok (next, requests))
    (none' : requests.val = []) (insert : drained popped children.val = ok out) (small : records popped + children.val.length ≤ 100)
    (rest : Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks out next children requests log last final) :
    Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks q x old ts (⟨q, popped, shown, a, children⟩ :: log) last final :=
  .advance peek guard pop target dispatch take (by rw [none']; exact .nil _) insert small rest

/-! ## The tables of the driver -/

/-- A read of the notes, as `validate_channels` does it. -/
def bounds (n : Notes) : core.ops.function.FnMut Unit (event.LinkId × event.NodeId) (Option (Option U64)) :=
  ⟨⟨fun _ hop => ok ((leastAt n.possible hop).map some)⟩, fun b hop => ok ((leastAt n.possible hop).map some, b)⟩

/-- A closure that no call needs. -/
def unread {T A : Type} : core.ops.function.Fn Unit T A := ⟨⟨⟨fun _ _ => fail .panic⟩, fun _ _ => fail .panic⟩, fun _ _ => fail .panic⟩

/-- An insertion into a set. -/
def claiming (T : Type) [BEq T] : core.ops.function.FnMut (List T) T Bool :=
  ⟨⟨fun s k => ok (!s.contains k)⟩, fun s k => ok (!s.contains k, k :: s)⟩

def fresh (T : Type) [BEq T] [LawfulBEq T] : PfcControl.Validated.SetWrite (claiming T) := ⟨fun s k => k ∈ s, by
  intro t k t' run
  simp only [claiming, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨no, rfl⟩ := run
  simpa using no⟩

/-- **What the validator returned for the tables of the image.** The image has no monitor, no notice to a stage of another rank and no spray plan. -/
structure Checks (im : Image) (last : Notes) : Prop where
  links : validate.structure.links im.nodes.deref im.links.deref = ok (.Ok ())
  flows : ∀ f ∈ im.flows.val, validate.channel.ends im.nodes.deref f = ok (.Ok ())
  forth : ∀ f ∈ im.flows.val, validate.route.check im.links.deref im.nodes.deref im.switch_states.deref f.route.deref f.source f.target = ok (.Ok ())
  back : ∀ f ∈ im.flows.val, validate.route.check im.links.deref im.nodes.deref im.switch_states.deref f.reverse_route.deref f.target f.source = ok (.Ok ())
  hops : ∀ hop least, leastAt last.possible hop = some least → Hop im.links.deref im.nodes.deref im.switch_states.deref hop.1 hop.2
  channels : ∃ served, validate.channel.check (answers _ _ false) (claiming _) (bounds last) im.nodes.deref im.links.deref im.channels.deref () [] () =
    ok (.Ok (), served, ()) ∧ ∀ x ∈ last.required, x ∈ served
  nodes : (im.nodes.val.map descriptor).Pairwise fun a b => a.id ≠ b.id
  creditless : Creditless im
  pauses : pauseClaims im = []
  silent : ∀ f ∈ im.flows.val, marked im f = false
  hosts : im.host_states.val ≠ []
  switches : im.switch_states.val ≠ []

def sides (im : Image) : Sides := ⟨[], [], marked im, fun _ _ => none⟩

variable {x : State} {log : List (Visit L L State)} {last : Notes}

/-- The marks of the run (`Driven.marks`). -/
noncomputable def marking (im : Image) (x : State) (log : List (Visit L L State)) (HPCC : Bool := false) : Mark := (valuesAt HPCC (Edges.Fits im) im x log).marks
noncomputable abbrev launch (SWIFT : Bool) (im : Image) (horizon : U64) (x : State) (log : List (Visit L L State)) (HPCC : Bool := false) (SPRAY : Bool := false) (TRIM : Bool := false) : Launch L L Unit Unit :=
  Start.first HPCC SPRAY TRIM (containers (marking (HPCC := HPCC) im x log)) (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) (sides im) im x log

/-- A node is found by its id. -/
theorem found {l : List NodeDescriptor} (apart : l.Pairwise fun a b => a.id ≠ b.id) {n : NodeDescriptor} (mem : n ∈ l) :
    (l.find? fun m => m.id = n.id) = some n := by
  induction l with
  | nil => cases mem
  | cons a l ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · rw [List.find?_cons_of_neg (by simpa using first n mem)]
      exact ih rest mem

namespace Checks

variable (k : Checks im last)
include k

/-- No monitor claimed a lane, so the validator read no table for one. -/
noncomputable def control : Control (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image im.links.deref im.channels.deref [] :=
  .pause (reads := unread) (sites := unread) (ports := unread) (l := ()) (s := ()) (u := fun _ => ())
    (controllers := claiming _) (lanes := claiming _) (before := []) (after := []) (unused := []) (used := []) (monitors := [])
    ⟨im.links.deref, fun id => (((launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image.nodes.find? fun n => n.id = id).map (placeOf (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image)).getD 0,
      fun _ _ => .Switch none false, by simp [unread], by simp [unread], by simp [unread]⟩ rfl (fun n mem => by
      have := found (l := (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image.nodes) k.nodes mem
      dsimp only
      rw [this]
      rfl) (fresh _) (fresh _) (by simp) (.nil _ _)

noncomputable def notices (ids : validate.structure.flow_ids im.flows.deref = ok (.Ok ())) : Notifies (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image im.links.deref im.channels.deref [] where
  flows := im.flows.deref
  marked := marked im
  decoded := by
    change ((im.flows.val.filter _).map _).map _ = _
    rw [List.map_map, slice_val]; rfl
  ids := ids
  ends f mem := k.flows f (by rwa [slice_val] at mem)
  offFabric f mem is := by rw [k.silent f (by rwa [slice_val] at mem)] at is; cases is
  pairs := lit []
  paired p := by
    rw [lit_val _ rfl]
    exact ⟨nofun, fun ⟨f, mem, is, _⟩ => by rw [k.silent f (by rwa [slice_val] at mem)] at is; cases is⟩
  slot := answers _ _ none
  routed := unread
  k := ()
  r := ()
  sorted p o run i := by
    cases ok_injective run
    simp [lit_val]
  found := alloc.vec.Vec.new _
  ran := by simp [validate.channel.notify_lanes, core.slice.Slice.is_empty, lit_val]
  named := rfl

noncomputable def channel (ids : validate.structure.flow_ids im.flows.deref = ok (.Ok ())) : ChannelTable (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image im.links.deref where
  channels := im.channels.deref
  control := []
  notify := []
  decoded := by rw [slice_val]; rfl
  controls := k.control
  notifies := k.notices ids
  switches := im.switch_states.deref
  outOfBand := answers _ _ false
  claim := claiming _
  bound := bounds last
  o := ()
  served := []
  served' := k.channels.choose
  delays := ()
  delays' := ()
  lanes := by simp [answers, laneOf]
  once := fresh _
  hops b l t least b' run := by
    simp only [bounds, ok.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at run
    obtain ⟨⟨m, is, _⟩, _⟩ := run
    exact k.hops (l, t) m is
  ran := k.channels.choose_spec.1

noncomputable def tables (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Tables (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image where
  links := im.links.deref
  linked := by rw [slice_val]; rfl
  ids := a.linkIds
  ends := k.links
  channels := k.channel a.flowIds

theorem driven (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Start.Driven (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting (k.tables a) where
  nodes := rfl
  stop := rfl
  valid := ⟨⟨a.nodeIds, a.events.some⟩⟩
  ops := ⟨SWIFT, rfl⟩
  tabled := {
    nodes := by change im.nodes.deref.val.map _ = _; rw [slice_val]; rfl
    links := rfl
    flows := rfl
    routes := fun f mem route start terminal is => by
      rw [slice_val] at mem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at is
      rcases is with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inr (k.forth f mem)
      · exact .inr (k.back f mem) }
  marks := rfl

theorem agree (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Tables' last (k.tables (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) (horizon := horizon) (x := x) (log := log) a) where
  channels := rfl
  owners := .inl ⟨k.creditless, k.pauses.symm⟩
  marked := rfl
  used := ⟨fun b l u r b' run m is => by
    simp only [tables, channel, bounds, ok.injEq] at run
    obtain ⟨rfl, _⟩ := run
    exact congrArg (Option.map some) is, fun x h => (List.not_mem_nil : x ∉ []) h, fun x => k.channels.choose_spec.2 x⟩

/-- A state for the LPs that the image does not have. -/
noncomputable def fallback (n : NodeDescriptor) : RoleState Assembly.Rows n.kind :=
  ((launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image.stateArena n.kind).head (by
    refine List.ne_nil_of_length_pos ?_
    change 0 < ((imageRows _ im _ n.kind).map _).length
    rw [List.length_map]
    cases n.kind
    · exact (List.length_mapIdx (l := im.host_states.val)).symm ▸ List.length_pos_of_ne_nil k.hosts
    · exact (List.length_mapIdx (l := im.switch_states.val)).symm ▸ List.length_pos_of_ne_nil k.switches)

/-- **An accepted image with these returns has a run**, and it meets each premise of `accepted_run` and of `accepted_rounds_exist`. -/
theorem launched (a : Accepted HPCC SPRAY SWIFT TRIM im last) {q q' : Pending} {x' : State} (new : started im = ok x) (load : loaded im = ok q)
    (run : ∀ marks, Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks q x (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log q' x') :
    Start.Starts im .Summary x ∧
      (let r := (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting; Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (ranBodies SWIFT r))) ∧
      ∃ before frames after, InitialMachine (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image before ∧
      Execution (containers (marking (HPCC := HPCC) im x log)) (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image
        (pinned (Dispatched (ranBodies SWIFT (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting)) origin) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.shape
        q before x () q' x' log frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger x') (observe after) := by
  have start : Start.Starts im .Summary x := by
    unfold started at new
    obtain ⟨r, new, same⟩ := success_bind new
    cases r with
    | Err => simp at same
    | Ok => cases ok_injective same; exact new_starts new
  have startup : Startup (containers (marking (HPCC := HPCC) im x log)) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image q := {
    events := im.initial_events.deref
    same := by
      rw [slice_val]
      exact List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)
    copy := Lists.copy
    load := by
      unfold loaded at load
      obtain ⟨r, load, same⟩ := success_bind load
      cases r with
      | Err => simp at same
      | Ok => cases ok_injective same; exact load }
  obtain ⟨calls, memory⟩ := run (marking (HPCC := HPCC) im x log)
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  obtain ⟨before, init, lawful, frames, after, ran, sees⟩ := accepted_run a start (k.driven a) (k.agree a) rfl (k.fallback (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) (SWIFT := SWIFT) (horizon := horizon) (x := x) (log := log)) startup calls memory
  exact ⟨start, lawful, before, frames, after, init, ran, sees⟩

/-- **An accepted image with these returns has a run**, and it meets each premise of `accepted_run`. -/
theorem realized (a : Accepted HPCC SPRAY SWIFT TRIM im last) {q q' : Pending} {x' : State} (new : started im = ok x) (load : loaded im = ok q)
    (run : ∀ marks, Ran (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon marks q x (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log q' x') :
    Start.Starts im .Summary x ∧ ∃ before frames after, InitialMachine (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image before ∧
      Execution (containers (marking (HPCC := HPCC) im x log)) (driver (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.image
        (pinned (Dispatched (ranBodies SWIFT (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting)) origin) (launch (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) SWIFT im horizon x log).setting.shape
        q before x () q' x' log frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger x') (observe after) :=
  have ⟨start, _, run⟩ := k.launched a new load run
  ⟨start, run⟩

end Checks
/-! ## The returns for a compiled image -/

theorem vec_lit {T : Type} (l : List T) (small : Nat.ble l.length 4294967295 = true) : (⟨lit l⟩ : alloc.vec.Vec T).val = l := lit_val l small

/-- The queue starts with the events of the image. -/
theorem place_nil (a : Raw) : place a [] = [a] := rfl
theorem place_cons (a b : Raw) (xs : List Raw) : place a (b :: xs) =
    if a.key.time_ns.val < b.key.time_ns.val ∨ a.key.time_ns.val = b.key.time_ns.val ∧
      (a.key.phase.val < b.key.phase.val ∨ a.key.phase.val = b.key.phase.val ∧
      (a.key.origin_node.val < b.key.origin_node.val ∨ a.key.origin_node.val = b.key.origin_node.val ∧
        a.key.origin_seq.val ≤ b.key.origin_seq.val)) then a :: b :: xs else b :: place a xs := rfl
theorem drain_lit (xs : List Raw) (small : Nat.ble xs.length 4294967295 = true) : Lists.drain xs = ok ⟨lit xs⟩ := by
  have h : xs.length ≤ Usize.max := of_eq_true (fits_max _ small)
  unfold Lists.drain
  rw [dite_eq_left h, ← from_lit xs h]
  rfl

/-- The event, the LP and the handler of a call that returned `Ok`. -/
abbrev eventOf : core.result.Result (Option Raw) scalar.ExecutionError × Pending → Raw
  | (.Ok (some a), _) => a
  | _ => ⟨⟨0#u64, 0#u16, 0#u64, 0#u64⟩, 0#u64, .TxReady, 0#u64⟩
abbrev targetOf : core.result.Result (image.NodeDescriptor × model.TransitionHandler) scalar.ExecutionError → image.NodeDescriptor × model.TransitionHandler
  | .Ok p => p
  | .Err _ => (⟨0#u64, .Host, 0#u32⟩, .HostTxReady)

open Lean in
/-- `driver_step b SWIFT HPCC ← a` evaluates the calls of the step of the driver that follows the step `a`, on the image `compiled` of the
    open namespace. Use `spraying` or `trimming` before the arrow for the corresponding driver flags. Use `retiring` when the step
    supersedes a timeout. A step has the results `out` (the queue), `state`, `children` and `requests`. -/
macro "driver_step " b:ident SWIFT:term:max HPCC:term:max sprays:(&" spraying")? trims:(&" trimming")? retires:(&" retiring")? " ← " a:ident : command => do
  let SPRAY ← if sprays.isSome then `(true) else `(false)
  let TRIM ← if trims.isSome then `(true) else `(false)
  let old (s : Name) := mkIdent (a.getId ++ s)
  let new (s : Name) := mkIdent (b.getId ++ s)
  let (q, x, l, ts) := (old `out, old `state, old `children, old `requests)
  let (time, popped, event, target, node, handler, shown, taken) :=
    (new `time, new `popped, new `event, new `target, new `node, new `handler, new `shown, new `taken)
  let compiled := mkIdent `compiled
  let retire ← if retires.isSome then
      `(evaluation $(new `cleared) := scalar.retire_timers search.ops $(popped).2 $(new `requests).deref using
          [$popped:ident, $(new `requests):ident, search, inBounds, List.findM?, Lists.same, EventProof.key, DaysExecutor.EventKey.mk.injEq]
        literal $(new `rest) := $(new `cleared).2)
    else
      `(literal $(new `rest) := $(popped).2)
  `(evaluation $time := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage $q using [$q:ident, heap, timers, Lists.storage, drain_lit]
    evaluation $popped := fel.ScalarFutureEvents.pop_hot heap timers Lists.storage $q using [$q:ident, heap, timers, Lists.storage, drain_lit]
    literal $event := eventOf $popped
    evaluation $target := scalar.dispatch_target ($compiled).nodes.deref $event using [$event:ident]
    literal $node := (targetOf $target).1
    literal $handler := (targetOf $target).2
    evaluation $shown := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into (HPCC := $HPCC) (SPRAY := $SPRAY) (SWIFT := $SWIFT) (TRIM_OR_DEPARTURE := $TRIM)
      $x $node $handler $event $l using [$x:ident, $l:ident, $event:ident, $node:ident, $handler:ident]
    literal $(new `after) := $(shown).2.1
    literal $(new `children) := $(shown).2.2
    evaluation $taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := $HPCC) (SPRAY := $SPRAY) (SWIFT := $SWIFT) (TRIM_OR_DEPARTURE := $TRIM)
      $(new `after) $ts using [$(new `after):ident, $ts:ident]
    literal $(new `state) := $(taken).1
    literal $(new `requests) := $(taken).2
    $retire:command
    evaluation $(new `out) := drained $(new `rest) $(new `children).val using
      [drained, added, $(new `rest):ident, $(new `children):ident, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy])

set_option hygiene false in
/-- The validator left the notes `notes`, for an image without a spray plan. -/
macro "notes_are" notes:ident : command => `(
theorem noted_at : Noted compiled $notes := by
  refine ⟨Unit, Unit, Unit, answers _ _ (.Ok ()), answers _ _ (alloc.vec.Vec.new _), (), (), ?first, _, none, by simp [compiled], ?one, ?two, untrimmed, rfl⟩
  case one =>
    compute [answers, reads, token, ownToken, HostArm.sprays, HostArm.needsChoice, HostArm.forward, image.PacketKind.is_data, reader, wayOf, senderOf, staged, computes, HostArm.receiversOf, HostArm.tcpRows, no_links, noting, Notes.put, note, leastAt,
      settledPath, Routing.adaptive, imagePath]
    rfl
  case two =>
    compute [answers, reads, replyBytes, hasData, HostArm.receiversOf, HostArm.tcpRows, HostArm.recorded, HostArm.forward, image.PacketKind.is_data, noting,
      Notes.put, note, leastAt, lit_sat, lit_max, lit_sum]
    rfl)

set_option hygiene false in
/-- `Checks` of the image `compiled` of the open namespace, whose validator left the notes `written`. The network is the
    one of `Reno.toml`: two hosts, and a route of three links in each direction. -/
macro "table_checks" : command => `(
theorem route_forth : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [0#u64, 3#u64, 4#u64]).deref 0#u64 1#u64 = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant]
theorem route_back : validate.route.check compiled.links.deref compiled.nodes.deref compiled.switch_states.deref
    (DispatchProof.Small.vec [1#u64, 5#u64, 2#u64]).deref 1#u64 0#u64 = ok (.Ok ()) := by
  compute [no_places, validate.PhysicalLocation.read_discriminant]
theorem route_hops : ∀ hop ∈ [((0#u64, 3#u64) : event.LinkId × event.NodeId), (3#u64, 4#u64), (4#u64, 1#u64), (1#u64, 5#u64), (5#u64, 2#u64), (2#u64, 0#u64)],
    Hop compiled.links.deref compiled.nodes.deref compiled.switch_states.deref hop.1 hop.2 := by
  intro hop mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .routed (step := 0#usize) route_forth (by look []) (by compute)
  · exact .routed (step := 1#usize) route_forth (by look []) (by compute)
  · exact .routed (step := 2#usize) route_forth (by look []) (by compute)
  · exact .routed (step := 0#usize) route_back (by look []) (by compute)
  · exact .routed (step := 1#usize) route_back (by look []) (by compute)
  · exact .routed (step := 2#usize) route_back (by look []) (by compute)
theorem checks : Checks compiled written where
  links := by compute
  flows := by look []; all_goals compute
  forth := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact route_forth
  back := by
    simp only [compiled, vec_val, flows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact route_back
  hops hop least is := route_hops hop (by
    simp only [leastAt, Option.map_eq_some_iff] at is
    obtain ⟨e, found, _⟩ := is
    have : ∀ e ∈ written.possible, e.1 ∈ [((0#u64, 3#u64) : event.LinkId × event.NodeId), (3#u64, 4#u64), (4#u64, 1#u64), (1#u64, 5#u64),
      (5#u64, 2#u64), (2#u64, 0#u64)] := by look [written]
    have at' : e.1 = hop := by simpa using List.find?_some found
    exact at' ▸ this e (List.mem_of_find?_eq_some found))
  channels := ⟨[(5#u64, 2#u64), (4#u64, 1#u64), (3#u64, 4#u64), (2#u64, 0#u64), (1#u64, 5#u64), (0#u64, 3#u64)],
    by compute [answers, claiming, bounds, written, leastAt], by simp [written]⟩
  nodes := by look [descriptor]
  creditless := by unfold Creditless; look [Completion.creditOf]
  pauses := by look [pauseClaims, pauses]
  silent := by look [marked, senderOf, staged, notifies]
  hosts := by look []
  switches := by look [])

end DispatchProof.Accept
