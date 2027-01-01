import Proof.Dispatch.Loops
import Proof.Dispatch.RunImage
import Proof.Dispatch.StartPorts

/-! # The monitors of the switch ports, from the loops of the validator

`monitors::pause` and `monitors::grants` run the lane check of each distinct return lane of the
image. `paused` and `credited` build from their return the premise `Wiring.Control`, which the channel table reads,
and `Linking.watched`: the check met every monitor of every port.

What is not extracted stays a premise: the two sets that the callbacks write (`SetWrite`), the callback that
reads the link table, and that an image has PFC monitors or credit monitors, never both. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Wiring PfcControl.Validated

variable {im : Image}

/-- The tables that the loops read. -/
def tablesOf (im : Image) : validate.monitors.Tables :=
  ⟨im.nodes.deref, im.channels.deref, im.host_states.deref, im.switch_states.deref⟩

private theorem slot_at {α : Type} {s : Slice α} {slot : U32} {a : α} (run : Slice.index_usize s (UScalar.cast .Usize slot) = ok a) :
    s.val[slot.val]? = some a := by
  have := slice_at run
  rwa [show (UScalar.cast .Usize slot).val = slot.val from PfcControl.Validated.lane_width slot] at this

/-- The place of the LP with an id. -/
def siteOf {S : StateFamily} (image : SimulationImage S) (id : Nat) : Nat :=
  (image.nodes.find? fun n => n.id = id).elim 0 (placeOf image)

section Places

variable {sides : Sides} {values : Assembly.Values} {x₀ : State}

/-- `route::location` is the place of the LP in the model image. -/
theorem place_of (ids : (im.nodes.val.map (·.id.val)).Nodup) {id : event.NodeId} {p : validate.PhysicalLocation}
    (run : validate.route.location im.nodes.deref im.switch_states.deref id = ok p) :
    siteOf (runImage sides values im x₀) id.val = location p := by
  unfold validate.route.location at run
  obtain ⟨o, look, run⟩ := bound run
  obtain ⟨n, got, run⟩ := bound run
  rw [Route.expected got] at look
  obtain ⟨mem, rfl⟩ := node_at_some look
  have found := nodeOf_mem ids (List.mem_map_of_mem (f := descriptor) (by simpa using mem))
  unfold siteOf
  rw [show (runImage sides values im x₀).nodes.find? (fun m => m.id = n.id.val) = some (descriptor n) from found]
  cases kind : n.kind with
  | Host =>
    simp only [kind] at run
    cases same run
    simp [placeOf, descriptor, kind, role, location]
  | Switch =>
    simp only [kind, lift, bind_ok] at run
    obtain ⟨s, row, run⟩ := bound run
    cases same run
    have row' : im.switch_states.val[n.state_slot.val]? = some s := by simpa using slot_at row
    have slot : (nodeOf im n.id.val).elim 0 (fun m => (im.switch_states.val[m.stateSlot]?).elim 0 (·.physical_switch.val)) =
        s.physical_switch.val := by
      rw [show nodeOf im n.id.val = some (descriptor n) from found]
      simp [descriptor, row']
    simp only [Option.elim_some, placeOf, descriptor, kind, role, location]
    exact congrArg (2 * · + 1) slot

/-- Each LP of the image has its place. -/
theorem site_placed (ids : (im.nodes.val.map (·.id.val)).Nodup) :
    ∀ n ∈ (runImage sides values im x₀).nodes, siteOf (runImage sides values im x₀) n.id = placeOf (runImage sides values im x₀) n := by
  intro n mem
  unfold siteOf
  rw [show (runImage sides values im x₀).nodes.find? (fun m => m.id = n.id) = some n from nodeOf_mem ids mem]
  rfl

end Places

/-- The value of a call, or a default. -/
def valued {α : Type} (r : Result α) (d : α) : α := match r.match with | .ok a => a | _ => d

theorem valued_ok {α : Type} {r : Result α} {a d : α} (run : r = ok a) : valued r d = a := by
  subst run; simp only [valued, Result.match.ok]

private theorem pfc_shown (q : image.SwitchQueueState) : image.SwitchQueueState.pfc_state q = ok (pfcOf q.pfc) := by
  unfold image.SwitchQueueState.pfc_state image.SwitchLinkControl.pfc_in
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;>
    first | rfl | simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, pfcOf, creditOf]

private theorem grants_shown (q : image.SwitchQueueState) : image.SwitchQueueState.credit_state q = ok (creditOf q.pfc) := by
  unfold image.SwitchQueueState.credit_state image.SwitchLinkControl.credit_in
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;>
    first | rfl | simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, pfcOf, creditOf]

/-! ## PFC -/

section Pauses

variable {E L D C V : Type} {read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)} {copy : core.marker.Copy L}
  {remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool} {claim : core.ops.function.FnMut C Usize Bool}
  {visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)}
  {link : L} {d d' : D} {c c' : C} {v v' : V}

/-- The lookups that `pause` gives to the lane check: the place of an LP, and the port that feeds a link. -/
abbrev PauseSites (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)) :=
  validate.monitors.paused_queue.closure.Insts.CoreOpsFunctionFnTupleNodeIdPhysicalLocation read copy remember claim visit

abbrev PausePorts (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)) :=
  validate.monitors.paused_queue.closure_1.Insts.CoreOpsFunctionFnTupleNodeIdUpstream read copy remember claim visit

/-- `ms` passed the lane check in order. -/
abbrev PauseLanes (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)) (link : L) (im : Image)
    (ms : List (event.NodeId × image.PfcIngressState)) (x y : D × C × V) : Prop :=
  Installed read (PauseSites read copy remember claim visit) (PausePorts read copy remember claim visit) remember claim
    link (im.nodes.deref, im.switch_states.deref) (fun id => (tablesOf im, id)) im.channels.deref x.1 x.2.1 ms y.1 y.2.1

private theorem PauseLanes.append {xs ys : List (event.NodeId × image.PfcIngressState)} {x y z : D × C × V}
    (one : PauseLanes read copy remember claim visit link im xs x y) (two : PauseLanes read copy remember claim visit link im ys y z) :
    PauseLanes read copy remember claim visit link im (xs ++ ys) x z := by
  unfold PauseLanes at *
  generalize x.1 = a at one; generalize x.2.1 = b at one
  generalize y.1 = a' at one two; generalize y.2.1 = b' at one two
  induction one with
  | nil => exact two
  | cons record _ ih => exact .cons record (ih two)

/-- The monitors of the image, in the order of the check: the switch LP and the monitor. -/
def pauses (im : Image) : List (event.NodeId × image.PfcIngressState) :=
  im.nodes.val.flatMap fun n => match n.kind with
    | .Host => []
    | .Switch => (im.switch_states.val[n.state_slot.val]?).toList.flatMap fun s => s.queues.val.flatMap fun q =>
        (pfcOf q.pfc).toList.flatMap fun p => p.ingresses.val.map fun m => (n.id, m)

abbrev PauseHardware (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)) (link : L) (im : Image) :=
  PfcControl.Validated.Hardware read (PauseSites read copy remember claim visit) (PausePorts read copy remember claim visit) link
    (im.nodes.deref, im.switch_states.deref) (fun id => (tablesOf im, id))

private abbrev SeenLanes := alloc.vec.Vec (event.LinkId × Usize × U32)

private def portPauses (owner : event.NodeId) (q : image.SwitchQueueState) : List Ingress :=
  (pfcOf q.pfc).toList.flatMap fun state => state.ingresses.val.map fun m => (owner, m)

/-- An owned lane has one representative, the first monitor to claim it. -/
def pauseKey (m : Ingress) : Nat × Nat × Nat :=
  (m.1.val, m.2.control_channel_index.val, m.2.controlled_link.val)

def addPause (prior : List Ingress) (m : Ingress) : List Ingress :=
  if pauseKey m ∈ prior.map pauseKey then prior else prior ++ [m]

private theorem kept_pauses {a b : List Ingress} :
    b.foldl addPause a ⊆ a ++ b := by
  induction b generalizing a with
  | nil => simp
  | cons m ms ih =>
    intro x mem
    have sub := ih (a := addPause a m) mem
    simp only [List.mem_append, List.mem_cons]
    unfold addPause at sub
    split at sub <;> simp only [List.mem_append, List.mem_singleton] at sub <;> tauto

private theorem pause_keys {a b : List Ingress} {k : Nat × Nat × Nat} :
    k ∈ (b.foldl addPause a).map pauseKey ↔ k ∈ a.map pauseKey ∨ k ∈ b.map pauseKey := by
  induction b generalizing a with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.mem_cons, addPause]
    split
    · rename_i old
      exact ⟨fun h => h.imp_right Or.inr, fun h => by
        rcases h with prior | eq | later
        · exact .inl prior
        · exact .inl (eq.symm ▸ old)
        · exact .inr later⟩
    · simp only [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, or_assoc]

/-- Every entry of the per-switch table has an actual earlier claimant. The
    latest port index is irrelevant to this invariant. -/
private def Accounted (owner : event.NodeId) (seen : alloc.vec.Vec (event.LinkId × Usize × U32))
    (prior : List Ingress) : Prop :=
  ∀ e ∈ seen.val, (owner.val, e.2.2.val, e.1.val) ∈ prior.map pauseKey

private theorem PauseLanes.fresh {prior : List Ingress} {m : Ingress} {x y : D × C × V}
    (hw : PfcControl.Validated.Hardware read (PauseSites read copy remember claim visit)
      (PausePorts read copy remember claim visit) link (im.nodes.deref, im.switch_states.deref)
        (fun id => (tablesOf im, id)))
    (owners : SetWrite remember) (claims : SetWrite claim)
    (run : PauseLanes read copy remember claim visit link im (prior ++ [m]) x y) :
    addPause prior m = prior ++ [m] := by
  have apart := (unique_lanes hw owners claims run).1
  rw [addPause, ite_eq_right]
  intro old
  obtain ⟨q, mem, eq⟩ := List.mem_map.mp old
  have diff := (List.pairwise_append.mp apart).2.2 q mem m (by simp)
  exact diff.2 (UScalar.eq_of_val_eq (congrArg (fun k => k.2.1) eq))

private theorem addPause_keeps {prior : List Ingress} {k : Nat × Nat × Nat} (m : Ingress)
    (mem : k ∈ prior.map pauseKey) : k ∈ (addPause prior m).map pauseKey := by
  unfold addPause
  split
  · exact mem
  · rw [List.map_append]; exact List.mem_append_left _ mem

private theorem Accounted.keeps {owner : event.NodeId} {seen : SeenLanes} {prior : List Ingress}
    (old : Accounted owner seen prior) (m : Ingress) : Accounted owner seen (addPause prior m) :=
  fun e mem => addPause_keeps m (old e mem)

/-- On reuse the code changes just the stored port. In particular a different
    lane for the same controlled link cannot pass the reuse branch. -/
private theorem shared_claim {owner : event.NodeId} {seen seen' : SeenLanes} {prior : List Ingress}
    {port : Usize} {m : image.PfcIngressState} {b : Bool}
    (old : Accounted owner seen prior) (i : Usize)
    (run : validate.monitors.shared_lane_loop seen port m i = ok (.Ok b, seen')) :
    (b = true → pauseKey (owner, m) ∈ prior.map pauseKey) ∧
    Accounted owner seen' (addPause prior (owner, m)) := by
  rw [validate.monitors.shared_lane_loop] at run
  split at run
  · rename_i inside
    obtain ⟨⟨link, last, lane⟩, get, run⟩ := bound run
    have hit := vec_at get
    simp only [uncurry, event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, bind_ok, decide_eq_true_eq, bne_iff_ne] at run
    split at run
    · rename_i sameLink
      split at run
      · simp at run
      split at run
      · simp at run
      rename_i sameLane
      obtain ⟨⟨e, write⟩, read, run⟩ := bound run
      obtain ⟨at', update⟩ := taken read
      obtain rfl := Option.some.inj (at'.symm.trans hit)
      cases same run
      have key := old _ (List.mem_of_getElem? hit)
      refine ⟨fun _ => ?_, ?_⟩
      · dsimp only [pauseKey]
        rw [← sameLink, ← not_ne_iff.mp sameLane]
        exact key
      · intro e mem
        rw [update] at mem
        rcases List.mem_or_eq_of_mem_set mem with old' | rfl
        · exact (old.keeps _) _ old'
        · exact addPause_keeps _ key
    · obtain ⟨j, add, run⟩ := bound run
      exact shared_claim old j run
  · obtain ⟨out, put, run⟩ := bound run
    cases same run
    refine ⟨by simp, ?_⟩
    intro e mem
    rw [Route.pushed put, List.mem_append, List.mem_singleton] at mem
    rcases mem with old' | rfl
    · exact (old.keeps _) _ old'
    · change pauseKey (owner, m) ∈ _
      unfold addPause
      split
      · assumption
      · simp
termination_by seen.val.length - i.val
decreasing_by
  have lt : i < alloc.vec.Vec.len seen := by assumption
  rw [below_vec] at lt
  have := next add
  omega

private theorem paused_queue_lanes {owner : event.NodeId} {index : Usize} {q : image.SwitchQueueState}
    {state : image.PfcQueueState} {multi : Bool} {seen seen' : SeenLanes} {prior : List Ingress}
    {x y z : D × C × V}
    (hw : PauseHardware read copy remember claim visit link im)
    (owners : SetWrite remember) (claims : SetWrite claim)
    (old : Accounted owner seen prior) (priorRun : PauseLanes read copy remember claim visit link im prior z x)
    (run : validate.monitors.paused_queue read copy remember claim visit (tablesOf im) link owner index q state
      multi seen x.1 x.2.1 x.2.2 = ok (.Ok (), seen', y)) :
    let ms := (state.ingresses.val.map fun m => (owner, m)).foldl addPause prior
    PauseLanes read copy remember claim visit link im ms z y ∧ Accounted owner seen' ms := by
  unfold validate.monitors.paused_queue at run
  suffices ∀ (n : Nat) {i : Usize} {seen : SeenLanes} {x : D × C × V} {prior : List Ingress},
      state.ingresses.val.length - i.val = n → Accounted owner seen prior →
      PauseLanes read copy remember claim visit link im prior z x →
      validate.monitors.paused_queue_loop read copy remember claim visit im.nodes.deref im.channels.deref
        im.host_states.deref im.switch_states.deref link owner index q state multi seen x.1 x.2.1 x.2.2 i =
        ok (.Ok (), seen', y) →
      let ms := ((state.ingresses.val.drop i.val).map fun m => (owner, m)).foldl addPause prior
      PauseLanes read copy remember claim visit link im ms z y ∧ Accounted owner seen' ms from by
    simpa using this _ rfl old priorRun run
  intro n
  induction n with
  | zero =>
    intro i seen x prior gap accounted priorRun run
    have past : ¬ i < alloc.vec.Vec.len state.ingresses := by rw [below_vec]; omega
    rw [validate.monitors.paused_queue_loop] at run
    simp only [past, ↓reduceIte] at run
    cases same run
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨priorRun, accounted⟩
  | succ n ih =>
    intro i seen x prior gap accounted priorRun run
    have inside : i < alloc.vec.Vec.len state.ingresses := by rw [below_vec]; omega
    rw [validate.monitors.paused_queue_loop] at run
    simp only [inside, ↓reduceIte] at run
    obtain ⟨m, get, run⟩ := bound run
    simp only [drop_at (vec_at get), List.map_cons, List.foldl_cons]
    split at run
    case' isTrue =>
      obtain ⟨⟨r, more⟩, share, run⟩ := bound run
      cases r
      case Err => simp at run
      case' Ok b =>
        obtain ⟨reused, covered⟩ := shared_claim accounted 0#usize share
        cases b
        case true =>
          obtain ⟨o, _, run⟩ := bound run
          cases o with
          | none => simp at run
          | some controlled =>
            obtain ⟨_, _, run⟩ := bound run
            obtain ⟨_, _, run⟩ := bound run
            obtain ⟨⟨r, v1⟩, _, run⟩ := bound run
            cases r with
            | Err => simp at run
            | Ok =>
              obtain ⟨j, add, run⟩ := bound run
              have value := next add
              rw [← value]
              apply ih (x := (x.1, x.2.1, v1)) (by omega) covered _ run
              rw [addPause, ite_eq_left (reused rfl)]
              exact priorRun
    case' isFalse => have covered := accounted.keeps (owner, m)
    all_goals
      obtain ⟨⟨r, d1, c1⟩, lane, run⟩ := bound run
      cases r with
      | Err => simp at run
      | Ok pair =>
        obtain ⟨controlled, delay⟩ := pair
        obtain ⟨⟨r, v1⟩, _, run⟩ := bound run
        cases r with
        | Err => simp at run
        | Ok =>
          obtain ⟨j, add, run⟩ := bound run
          have value := next add
          rw [← value]
          have fresh : PauseLanes read copy remember claim visit link im
              (prior ++ [(owner, m)]) z (d1, c1, v1) := priorRun.append (.cons lane (.nil _ _))
          apply ih (x := (d1, c1, v1)) (by omega) covered _ run
          rw [PauseLanes.fresh hw owners claims fresh]
          exact fresh

/-- Extend a prefix of successful calls through the port scan. `seen` is
    local to this switch. The two sets of claimed keys live across switches. -/
private theorem paused_node_lanes {owner : event.NodeId} {queues : Slice image.SwitchQueueState}
    {x y z : D × C × V} {prior : List Ingress}
    (hw : PauseHardware read copy remember claim visit link im)
    (owners : SetWrite remember) (claims : SetWrite claim)
    (old : PauseLanes read copy remember claim visit link im prior z x)
    (run : validate.monitors.paused_node read copy remember claim visit (tablesOf im) link owner queues x.1 x.2.1 x.2.2 =
      ok (.Ok (), y)) :
    PauseLanes read copy remember claim visit link im
      ((queues.val.flatMap (portPauses owner)).foldl addPause prior) z y := by
  unfold validate.monitors.paused_node at run
  suffices ∀ (n : Nat) {i : Usize} {seen : SeenLanes} {x : D × C × V} {prior : List Ingress},
      queues.val.length - i.val = n → Accounted owner seen prior →
      PauseLanes read copy remember claim visit link im prior z x →
      validate.monitors.paused_node_loop read copy remember claim visit im.nodes.deref im.channels.deref
        im.host_states.deref im.switch_states.deref link owner queues x.1 x.2.1 x.2.2 seen i = ok (.Ok (), y) →
      PauseLanes read copy remember claim visit link im
        (((queues.val.drop i.val).flatMap (portPauses owner)).foldl addPause prior) z y from by
    simpa using this _ rfl (by intro e mem; cases mem) old run
  intro n
  induction n with
  | zero =>
    intro i seen x prior gap _ priorRun run
    have past : ¬ i < Slice.len queues := by rw [below]; omega
    rw [validate.monitors.paused_node_loop] at run
    simp only [past, ↓reduceIte] at run
    cases same run
    rw [List.drop_eq_nil_of_le (by omega), List.flatMap_nil, List.foldl_nil]
    exact priorRun
  | succ n ih =>
    intro i seen x prior gap accounted priorRun run
    have inside : i < Slice.len queues := by rw [below]; omega
    rw [validate.monitors.paused_node_loop] at run
    simp only [inside, ↓reduceIte] at run
    obtain ⟨q, get, run⟩ := bound run
    rw [drop_at (slice_at get), List.flatMap_cons, List.foldl_append]
    rw [pfc_shown, bind_ok] at run
    cases is : pfcOf q.pfc with
    | none =>
      simp only [is] at run
      obtain ⟨j, add, run⟩ := bound run
      have value := next add
      simp only [portPauses, is, Option.toList_none, List.flatMap_nil, List.foldl_nil, ← value]
      exact ih (by omega) accounted priorRun run
    | some state =>
      simp only [is] at run
      obtain ⟨⟨r, seen', d1, c1, v1⟩, here, run⟩ := bound run
      cases r with
      | Err => simp at run
      | Ok =>
        obtain ⟨j, add, run⟩ := bound run
        have value := next add
        obtain ⟨extended, covered⟩ := paused_queue_lanes hw owners claims accounted priorRun here
        simp only [portPauses, is, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← value]
        exact ih (by omega) covered extended run

/-- A prefix at entry, extended through one switch. -/
private def Advances (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)) (link : L) (im : Image)
    (ms : List Ingress) (x y : D × C × V) : Prop :=
  ∀ z prior, PauseLanes read copy remember claim visit link im prior z x →
    PauseLanes read copy remember claim visit link im (ms.foldl addPause prior) z y

/-- **The first monitor of each lane passed the full lane check.** Other
    ports can share it only at the same switch and for the very same link. -/
theorem pause_lanes (hw : PauseHardware read copy remember claim visit link im)
    (owners : SetWrite remember) (claims : SetWrite claim)
    (run : validate.monitors.pause read copy remember claim visit (tablesOf im) link d c v = ok (.Ok (), d', c', v')) :
    PauseLanes read copy remember claim visit link im ((pauses im).foldl addPause []) (d, c, v) (d', c', v') := by
  unfold validate.monitors.pause at run
  have all := runs (l := im.nodes.val) (b := (d', c', v')) (step := fun n s t =>
      Advances read copy remember claim visit link im (match n.kind with
        | .Host => []
        | .Switch => (im.switch_states.val[n.state_slot.val]?).toList.flatMap fun st =>
          st.queues.val.flatMap (portPauses n.id)) s t)
    (loop := fun s i => validate.monitors.pause_loop read copy remember claim visit im.nodes.deref im.channels.deref
      im.host_states.deref im.switch_states.deref link s.1 s.2.1 s.2.2 i) (fun s i run => by
      rw [validate.monitors.pause_loop] at run
      split at run
      · obtain ⟨n, get, run⟩ := bound run
        have at' : im.nodes.val[i.val]? = some n := by simpa using slice_at get
        cases kind : n.kind with
        | Host =>
          simp only [kind, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨n, s, j, at', by rw [kind]; exact fun _ _ h => h, add, run⟩
        | Switch =>
          simp only [kind, lift, bind_ok, ↓reduceIte] at run
          obtain ⟨st, row, run⟩ := bound run
          have row' : im.switch_states.val[n.state_slot.val]? = some st := by simpa using slot_at row
          obtain ⟨⟨r, d1, c1, v1⟩, here, run⟩ := bound run
          cases r with
          | Err p => obtain ⟨_, _⟩ := p; simp at run
          | Ok =>
            obtain ⟨j, add, run⟩ := bound run
            refine .inr ⟨n, (d1, c1, v1), j, at', ?_, add, run⟩
            rw [kind, row']
            intro z prior old
            simpa using paused_node_lanes hw owners claims old here
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) (s := (d, c, v)) run
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at all
  have walk : Advances read copy remember claim visit link im (pauses im) (d, c, v) (d', c', v') :=
    all.flat (fun _ _ _ h => h) (fun one two z prior old => by
      rw [List.foldl_append]; exact two z _ (one z _ old)) _ fun _ _ _ _ here => here
  exact walk _ [] (.nil _ _)

/-- The tables of the image, as the lane check reads them. -/
noncomputable def pauseTables {sides : Sides} {values : Assembly.Values} {x₀ : State} (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (reads : ∀ id o, read.call link id = ok o → validate.route.link_at im.links.deref id = ok o) :
    PauseHardware read copy remember claim visit link im where
  descriptors := im.links.deref
  site := siteOf (runImage sides values im x₀)
  upstream := fun id n => valued (validate.monitors.feeder (tablesOf im) n id) (.Switch none false)
  link id d run := ((link_at_iff (reads id _ run) d).mp rfl).symm
  place _ _ run := place_of ids run
  attachment := fun _ _ _ run => valued_ok run

end Pauses

/-! ## Credits -/

section Grants

variable {E L D C V : Type} {read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)} {copy : core.marker.Copy L}
  {remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool} {claim : core.ops.function.FnMut C Usize Bool}
  {visit : core.ops.function.FnMut V validate.monitors.Granted (core.result.Result Unit E)}
  {link : L} {d d' : D} {c c' : C} {v v' : V}

/-- The lookups that `grants` gives to the lane check: the place of an LP, and the port that feeds a link. -/
abbrev GrantSites (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Granted (core.result.Result Unit E)) :=
  validate.monitors.granted_queue.closure.Insts.CoreOpsFunctionFnTupleNodeIdPhysicalLocation read copy remember claim visit

abbrev GrantPorts (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Granted (core.result.Result Unit E)) :=
  validate.monitors.granted_queue.closure_1.Insts.CoreOpsFunctionFnPairNodeIdLinkIdOptionCreditEgressState read copy remember claim visit

/-- `ms` passed the lane check in order. -/
abbrev GrantLanes (read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)) (copy : core.marker.Copy L)
    (remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool) (claim : core.ops.function.FnMut C Usize Bool)
    (visit : core.ops.function.FnMut V validate.monitors.Granted (core.result.Result Unit E)) (link : L) (im : Image)
    (ms : List (event.NodeId × image.CreditIngressState)) (x y : D × C × V) : Prop :=
  DispatchProof.Granted read (GrantSites read copy remember claim visit) (GrantPorts read copy remember claim visit) remember claim
    link (im.nodes.deref, im.switch_states.deref) (tablesOf im) im.channels.deref x.1 x.2.1 ms y.1 y.2.1

private theorem GrantLanes.append {xs ys : List (event.NodeId × image.CreditIngressState)} {x y z : D × C × V}
    (one : GrantLanes read copy remember claim visit link im xs x y) (two : GrantLanes read copy remember claim visit link im ys y z) :
    GrantLanes read copy remember claim visit link im (xs ++ ys) x z := by
  unfold GrantLanes at *
  generalize x.1 = a at one; generalize x.2.1 = b at one
  generalize y.1 = a' at one two; generalize y.2.1 = b' at one two
  induction one with
  | nil => exact two
  | cons record _ ih => exact .cons record (ih two)

/-- The monitors of the image, in the order of the check: the switch LP and the monitor. -/
def granting (im : Image) : List (event.NodeId × image.CreditIngressState) :=
  im.nodes.val.flatMap fun n => match n.kind with
    | .Host => []
    | .Switch => (im.switch_states.val[n.state_slot.val]?).toList.flatMap fun s => s.queues.val.flatMap fun q =>
        (creditOf q.pfc).toList.flatMap fun p => p.ingresses.val.map fun m => (n.id, m)

private theorem granted_queue_lanes {owner : event.NodeId} {index : Usize} {q : image.SwitchQueueState} {state : image.CreditQueueState}
    {x y : D × C × V}
    (run : validate.monitors.granted_queue read copy remember claim visit (tablesOf im) link owner index q state x.1 x.2.1 x.2.2 = ok (.Ok (), y)) :
    GrantLanes read copy remember claim visit link im (state.ingresses.val.map fun m => (owner, m)) x y := by
  unfold validate.monitors.granted_queue at run
  suffices ∀ (n : Nat) {x : D × C × V} {held : validate.credit.Reservation} {i : Usize}, state.ingresses.val.length - i.val = n →
      validate.monitors.granted_queue_loop read copy remember claim visit im.nodes.deref im.channels.deref im.host_states.deref
        im.switch_states.deref link owner index q state x.1 x.2.1 x.2.2 held i = ok (.Ok (), y) →
      GrantLanes read copy remember claim visit link im ((state.ingresses.val.drop i.val).map fun m => (owner, m)) x y from by
    simpa using this _ rfl run
  intro n
  induction n with
  | zero =>
    intro x held i gap run
    have past : ¬ i < alloc.vec.Vec.len state.ingresses := by rw [below_vec]; omega
    rw [validate.monitors.granted_queue_loop] at run
    simp only [past, ↓reduceIte] at run
    obtain ⟨fits, _, run⟩ := bound run
    cases fits with
    | false => simp at run
    | true => cases same run; rw [List.drop_eq_nil_of_le (by omega)]; exact .nil _ _
  | succ n ih =>
    intro x held i gap run
    have inside : i < alloc.vec.Vec.len state.ingresses := by rw [below_vec]; omega
    rw [validate.monitors.granted_queue_loop] at run
    simp only [inside, ↓reduceIte] at run
    obtain ⟨m, get, run⟩ := bound run
    obtain ⟨⟨r, d1, c1⟩, here, run⟩ := bound run
    cases r with
    | Err => simp at run
    | Ok pair =>
    obtain ⟨controlled, extra⟩ := pair
    obtain ⟨⟨r, v1⟩, _, run⟩ := bound run
    cases r with
    | Err => simp at run
    | Ok =>
    obtain ⟨held', _, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next add
    rw [drop_at (vec_at get), ← value, List.map_cons]
    exact .cons here (ih (x := (d1, c1, v1)) (by omega) run)

private theorem granted_node_lanes {owner : event.NodeId} {queues : Slice image.SwitchQueueState} {x y : D × C × V}
    (run : validate.monitors.granted_node read copy remember claim visit (tablesOf im) link owner queues x.1 x.2.1 x.2.2 = ok (.Ok (), y)) :
    GrantLanes read copy remember claim visit link im (queues.val.flatMap fun q =>
      (creditOf q.pfc).toList.flatMap fun p => p.ingresses.val.map fun m => (owner, m)) x y := by
  unfold validate.monitors.granted_node at run
  have all := runs (l := queues.val) (b := y) (step := fun q s t =>
      GrantLanes read copy remember claim visit link im ((creditOf q.pfc).toList.flatMap fun p => p.ingresses.val.map fun m => (owner, m)) s t)
    (loop := fun s i => validate.monitors.granted_node_loop read copy remember claim visit im.nodes.deref im.channels.deref
      im.host_states.deref im.switch_states.deref link owner queues s.1 s.2.1 s.2.2 i) (fun s i run => by
      rw [validate.monitors.granted_node_loop] at run
      split at run
      · obtain ⟨q, get, run⟩ := bound run
        rw [grants_shown, bind_ok] at run
        cases is : creditOf q.pfc with
        | none =>
          simp only [is] at run
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨q, s, j, slice_at get, by simpa [is] using DispatchProof.Granted.nil _ _, add, run⟩
        | some state =>
          simp only [is] at run
          obtain ⟨⟨r, d1, c1, v1⟩, here, run⟩ := bound run
          cases r with
          | Err => simp at run
          | Ok =>
            obtain ⟨j, add, run⟩ := bound run
            exact .inr ⟨q, (d1, c1, v1), j, slice_at get, by simpa [is] using granted_queue_lanes here, add, run⟩
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) run
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at all
  exact all.flat (fun s => .nil _ _) (fun one two => one.append two) _ fun _ _ _ _ here => here

/-- **`monitors::grants` ran the lane check of each monitor of the image**, in node order. -/
theorem grants_lanes (run : validate.monitors.grants read copy remember claim visit (tablesOf im) link d c v = ok (.Ok (), d', c', v')) :
    GrantLanes read copy remember claim visit link im (granting im) (d, c, v) (d', c', v') := by
  unfold validate.monitors.grants at run
  have all := runs (l := im.nodes.val) (b := (d', c', v')) (step := fun n s t =>
      GrantLanes read copy remember claim visit link im (match n.kind with
        | .Host => []
        | .Switch => (im.switch_states.val[n.state_slot.val]?).toList.flatMap fun s => s.queues.val.flatMap fun q =>
          (creditOf q.pfc).toList.flatMap fun p => p.ingresses.val.map fun m => (n.id, m)) s t)
    (loop := fun s i => validate.monitors.grants_loop read copy remember claim visit im.nodes.deref im.channels.deref
      im.host_states.deref im.switch_states.deref link s.1 s.2.1 s.2.2 i) (fun s i run => by
      rw [validate.monitors.grants_loop] at run
      split at run
      · obtain ⟨n, get, run⟩ := bound run
        have at' : im.nodes.val[i.val]? = some n := by simpa using slice_at get
        cases kind : n.kind with
        | Host =>
          simp only [kind, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨n, s, j, at', by rw [kind]; exact .nil _ _, add, run⟩
        | Switch =>
          simp only [kind, lift, bind_ok, ↓reduceIte] at run
          obtain ⟨st, row, run⟩ := bound run
          have row' : im.switch_states.val[n.state_slot.val]? = some st := by simpa using slot_at row
          obtain ⟨⟨r, d1, c1, v1⟩, here, run⟩ := bound run
          cases r with
          | Err p => obtain ⟨_, _⟩ := p; simp at run
          | Ok =>
            obtain ⟨j, add, run⟩ := bound run
            refine .inr ⟨n, (d1, c1, v1), j, at', ?_, add, run⟩
            rw [kind, row']
            simpa using granted_node_lanes here
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) (s := (d, c, v)) run
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at all
  exact all.flat (fun s => .nil _ _) (fun one two => one.append two) _ fun _ _ _ _ here => here

/-- The tables of the image, as the lane check reads them. -/
noncomputable def grantTables {sides : Sides} {values : Assembly.Values} {x₀ : State} (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (reads : ∀ id o, read.call link id = ok o → validate.route.link_at im.links.deref id = ok o) :
    CreditProof.Hardware read (GrantSites read copy remember claim visit) (GrantPorts read copy remember claim visit) link
      (im.nodes.deref, im.switch_states.deref) (tablesOf im) where
  descriptors := im.links.deref
  site := siteOf (runImage sides values im x₀)
  upstream := fun n k => valued (validate.monitors.grant (tablesOf im) n k) none
  link id d run := ((link_at_iff (reads id _ run) d).mp rfl).symm
  place _ _ run := place_of ids run
  attachment := fun _ _ _ run => valued_ok run

end Grants

/-! ## The premises -/

/-- One entry for each distinct switch, return lane and controlled link. -/
def pauseClaims (im : Image) : List (Nat × Nat × Nat) :=
  ((pauses im).foldl addPause []).map pauseKey

/-- A shared lane contributes exactly one triple, independently of
    how many ports monitor this link. -/
theorem pauseClaims_nodup (im : Image) : (pauseClaims im).Nodup := by
  suffices all : ∀ xs prior : List Ingress, (prior.map pauseKey).Nodup →
      ((xs.foldl addPause prior).map pauseKey).Nodup from
    all (pauses im) [] (by simp)
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons m ms ih =>
    intro prior unique
    rw [List.foldl_cons]
    apply ih
    unfold addPause
    split
    · exact unique
    · rename_i fresh
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨unique, by simp, ?_⟩
      intro x mem y here eq
      exact fresh (by rw [← List.mem_singleton.mp here, ← eq]; exact mem)

def grantClaims (im : Image) : List (Nat × Nat × Nat) :=
  (granting im).map fun m => (m.1.val, m.2.control_channel_index.val, m.2.controlled_link.val)

private theorem switch_role {sides : Sides} {values : Assembly.Values} {x₀ : State} {n : image.NodeDescriptor} (mem : n ∈ im.nodes.val)
    (kind : n.kind = .Switch) : HasRole (runImage sides values im x₀) n.id.val .switch :=
  ⟨descriptor n, List.mem_map_of_mem mem, rfl, by simp [descriptor, kind, role]⟩

section Premises

variable {E L D C V : Type} {read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)} {copy : core.marker.Copy L}
  {remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool} {claim : core.ops.function.FnMut C Usize Bool}
  {link : L} {d d' : D} {c c' : C} {sides : Sides} {values : Assembly.Values} {x₀ : State}

/-- **The control lanes of an image with PFC monitors**, from the return of `monitors::pause`. -/
noncomputable def paused {V : Type} {visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)} {v v' : V}
    (ids : (im.nodes.val.map (·.id.val)).Nodup) (owners : SetWrite remember) (claims : SetWrite claim)
    (reads : ∀ id o, read.call link id = ok o → validate.route.link_at im.links.deref id = ok o)
    (run : validate.monitors.pause read copy remember claim visit (tablesOf im) link d c v = ok (.Ok (), d', c', v')) :
    Control (runImage sides values im x₀) im.links.deref im.channels.deref
      (((pauses im).foldl addPause []).map fun m => (m.2.control_channel_index.val, m.2.controlled_link.val)) :=
  .pause (pauseTables ids reads) rfl (site_placed ids) owners claims (fun m mem => by
    have mem : m ∈ pauses im := by simpa using kept_pauses mem
    simp only [pauses, List.mem_flatMap] at mem
    obtain ⟨n, inN, mem⟩ := mem
    cases kind : n.kind <;> simp only [kind] at mem
    · simp at mem
    · simp only [List.mem_flatMap, List.mem_map] at mem
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := mem
      exact switch_role inN kind) (pause_lanes (pauseTables (sides := sides) (values := values) (x₀ := x₀) ids reads) owners claims run)

/-- **The control lanes of an image with credit monitors**, from the return of `monitors::grants`. -/
noncomputable def credited {V : Type} {visit : core.ops.function.FnMut V validate.monitors.Granted (core.result.Result Unit E)} {v v' : V}
    (ids : (im.nodes.val.map (·.id.val)).Nodup) (owners : SetWrite remember) (claims : SetWrite claim)
    (reads : ∀ id o, read.call link id = ok o → validate.route.link_at im.links.deref id = ok o)
    (run : validate.monitors.grants read copy remember claim visit (tablesOf im) link d c v = ok (.Ok (), d', c', v')) :
    Control (runImage sides values im x₀) im.links.deref im.channels.deref
      ((granting im).map fun m => (m.2.control_channel_index.val, m.2.controlled_link.val)) :=
  .credit (grantTables ids reads) rfl (site_placed ids) owners claims (fun m mem => by
    simp only [granting, List.mem_flatMap] at mem
    obtain ⟨n, inN, mem⟩ := mem
    cases kind : n.kind <;> simp only [kind] at mem
    · simp at mem
    · simp only [List.mem_flatMap, List.mem_map] at mem
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := mem
      exact switch_role inN kind) (grants_lanes run)

end Premises

/-- The monitors that the lanes of `paused` have. -/
theorem paused_owners {E L D C V : Type} {read : core.ops.function.Fn L event.LinkId (Option image.LinkDescriptor)} {copy : core.marker.Copy L}
    {remember : core.ops.function.FnMut D (event.LinkId × event.NodeId) Bool} {claim : core.ops.function.FnMut C Usize Bool}
    {visit : core.ops.function.FnMut V validate.monitors.Paused (core.result.Result Unit E)} {link : L} {d d' : D} {c c' : C} {v v' : V}
    {sides : Sides} {values : Assembly.Values} {x₀ : State} (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (owners : SetWrite remember) (claims : SetWrite claim)
    (reads : ∀ id o, read.call link id = ok o → validate.route.link_at im.links.deref id = ok o)
    (run : validate.monitors.pause read copy remember claim visit (tablesOf im) link d c v = ok (.Ok (), d', c', v')) :
    (paused (sides := sides) (values := values) (x₀ := x₀) ids owners claims reads run).owners = pauseClaims im := rfl

/-- **`Linking.watched` for PFC**: the check met each monitor of each port, if no port has credits. -/
theorem pauses_watched (plain : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none) :
    ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
      ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, (n.id.val, m.1.val, m.2.val) ∈ pauseClaims im := by
  intro n inN kind s row q inQ m watch
  simp only [watches, plain s (List.mem_of_getElem? row) q inQ, Option.toList_none, List.flatMap_nil, List.append_nil, List.mem_flatMap,
    Option.mem_toList, List.mem_map] at watch
  obtain ⟨p, is, i, inI, rfl⟩ := watch
  rw [pauseClaims, pause_keys]
  right
  refine List.mem_map.mpr ⟨(n.id, i), ?_, rfl⟩
  simp only [pauses, List.mem_flatMap]
  refine ⟨n, inN, ?_⟩
  simp only [kind, row, List.mem_flatMap, List.mem_map, Option.mem_toList]
  exact ⟨s, rfl, q, inQ, p, is, i, inI, rfl⟩

/-- **`Linking.watched` for credits**, if no port has PFC. -/
theorem grants_watched (plain : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, pfcOf q.pfc = none) :
    ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
      ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, (n.id.val, m.1.val, m.2.val) ∈ grantClaims im := by
  intro n inN kind s row q inQ m watch
  simp only [watches, plain s (List.mem_of_getElem? row) q inQ, Option.toList_none, List.flatMap_nil, List.nil_append, List.mem_flatMap,
    Option.mem_toList, List.mem_map] at watch
  obtain ⟨p, is, i, inI, rfl⟩ := watch
  refine List.mem_map.mpr ⟨(n.id, i), ?_, rfl⟩
  simp only [granting, List.mem_flatMap]
  refine ⟨n, inN, ?_⟩
  simp only [kind, row, List.mem_flatMap, List.mem_map, Option.mem_toList]
  exact ⟨s, rfl, q, inQ, p, is, i, inI, rfl⟩

end DispatchProof.Start
