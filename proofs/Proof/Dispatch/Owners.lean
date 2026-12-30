import Proof.Dispatch.Started

/-! # Each packet is at one place: `validate/ownership.rs`

A successful `validate.ownership.unique_payloads` means that no packet waits or
is served twice, over all LPs, and that no initial event brings in a packet that
is already there. The theorem starts from the successful return. -/

namespace DispatchProof.Owners

open Aeneas Aeneas.Std Result RustTime DispatchProof.Start

abbrev Id := event.PayloadId
abbrev Owner := validate.ownership.Owner
abbrev Map := alloc.collections.btree.map.BTreeMap Id Owner alloc.alloc.Global

/-! ## Specification -/

/-- The packets at one port, each with whether it still waits. -/
def held (waiting : List Id) (served : Option Id) : List (Nat × Bool) :=
  waiting.map (·.val, true) ++ served.toList.map (·.val, false)

def hostHeld (h : image.HostState) : List (Nat × Bool) := held h.queue.contents h.in_service

def switchHeld (s : image.SwitchState) : List (Nat × Bool) :=
  s.queues.val.flatMap fun q => held (Completion.waitingPackets q) q.in_service

/-- The packets at the LP whose role state `n` names. -/
def nodeHeld (hosts : List image.HostState) (switches : List image.SwitchState)
    (n : image.NodeDescriptor) : List (Nat × Bool) :=
  match n.kind with
  | .Host => (hosts[n.state_slot.val]?).elim [] hostHeld
  | .Switch => (switches[n.state_slot.val]?).elim [] switchHeld

def allHeld (nodes : List image.NodeDescriptor) (hosts : List image.HostState)
    (switches : List image.SwitchState) : List (Nat × Bool) :=
  nodes.flatMap (nodeHeld hosts switches)

/-- An initial event agrees with the queues. -/
structure Outside (all : List (Nat × Bool)) (e : event.Event) : Prop where
  /-- A packet that a source or a pacer brings in is at no LP. -/
  input : e.kind = .PacketArrival ∨ e.kind = .PacingTimer → ∀ w, (e.payload.val, w) ∉ all
  /-- A packet in flight waits nowhere. Its sender may still serve it. -/
  flight : e.kind = .RemoteArrival → (e.payload.val, true) ∉ all

/-! ## The map -/

theorem compared (a b : Id) :
    event.PayloadId.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) := by
  simp [event.PayloadId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

theorem absent {V : Type} {k : Id} : ∀ {es : List (Id × V)},
    Entries.split ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok none →
    ∀ e ∈ es, e.1.val ≠ k.val
  | [], _ => by simp
  | (t, v) :: es, run => by
    by_cases h : t.val = k.val
    · simp [Entries.split, compared, h] at run
    · have c : compare k.val t.val ≠ .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      have rest : Entries.split ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok none := by
        cases s : Entries.split ok event.PayloadId.Insts.CoreCmpOrd.cmp k es with
        | ret o =>
          cases o with
          | none => rfl
          | some o =>
            cases o' : compare k.val t.val <;> simp_all [Entries.split, compared]
        | vis e f => cases o' : compare k.val t.val <;> simp_all [Entries.split, compared]
        | div => cases o' : compare k.val t.val <;> simp_all [Entries.split, compared]
      simpa [h] using absent rest

private theorem placed {k : Id} {v : Owner} : ∀ {es out : List (Id × Owner)},
    Entries.place event.PayloadId.Insts.CoreCmpOrd.cmp k v es = ok out → out.Perm ((k, v) :: es)
  | [], out, run => by cases same run; exact .refl _
  | (t, w) :: es, out, run => by
    unfold Entries.place at run
    rw [compared] at run
    obtain ⟨o, eq, run⟩ := bound run
    cases o with
    | lt => cases same run; exact .refl _
    | _ =>
      obtain ⟨tail, go, run⟩ := bound run
      cases same run
      exact ((placed go).cons _).trans (.swap ..)

private theorem read {k : Id} : ∀ {es : List (Id × Owner)} {o : Option Owner},
    Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok o →
    match o with
    | none => ∀ e ∈ es, e.1.val ≠ k.val
    | some v => ∃ t, (t, v) ∈ es ∧ t.val = k.val
  | [], o, run => by cases same run; simp
  | (t, v) :: es, o, run => by
    by_cases h : t.val = k.val
    · have : o = some v := by simpa [Entries.find, compared, h, eq_comm] using run
      subst this; exact ⟨t, List.mem_cons_self, h⟩
    · have c : compare k.val t.val ≠ .eq := by simpa [Nat.compare_eq_eq] using Ne.symm h
      have rest : Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok o := by
        cases o' : compare k.val t.val <;> simp_all [Entries.find, compared]
      have := read rest
      cases o with
      | none => simpa [h] using this
      | some v => obtain ⟨u, mem, eq⟩ := this; exact ⟨u, List.mem_cons_of_mem _ mem, eq⟩

private theorem start : (0#usize).val = 0 := rfl

/-! ## The claims -/

/-- The map holds exactly the claims `l`, and no packet is claimed twice. -/
structure Holds (m : Map) (l : List (Nat × Bool)) : Prop where
  entries : (m.entries.map fun e => (e.1.val, e.2.waiting)).Perm l
  once : (l.map Prod.fst).Nodup

theorem claimed {m m' : Map} {k : Id} {o : Owner} {l : List (Nat × Bool)} (holds : Holds m l)
    (run : validate.ownership.claim m k o = ok (.Ok (), m')) :
    Holds m' (l ++ [(k.val, o.waiting)]) := by
  unfold validate.ownership.claim at run
  obtain ⟨⟨old, m1⟩, insert, run⟩ := bound run
  cases old with
  | some first => simp at run
  | none =>
    obtain rfl : m1 = m' := by simpa using run
    unfold alloc.collections.btree.map.BTreeMap.insert at insert
    obtain ⟨⟨o1, out⟩, insert, eq⟩ := bound insert
    unfold Entries.insert at insert
    obtain ⟨found, split, insert⟩ := bound insert
    cases found with
    | some f => simp at insert; simp [← insert.1] at eq
    | none =>
      obtain ⟨es, place, insert⟩ := bound insert
      have perm := placed place
      have new := absent split
      obtain ⟨rfl, rfl⟩ : none = o1 ∧ es = out := by simpa using insert
      obtain rfl : (⟨es⟩ : Map) = m1 := by simpa using eq
      have moved : (es.map fun e => (e.1.val, e.2.waiting)).Perm (l ++ [(k.val, o.waiting)]) :=
        (perm.map _).trans ((holds.entries.cons _).trans (List.perm_append_singleton _ _).symm)
      refine ⟨moved, ?_⟩
      have fresh : k.val ∉ l.map Prod.fst := by
        intro mem
        rw [← (holds.entries.map Prod.fst).mem_iff] at mem
        simp only [List.map_map, List.mem_map, Function.comp] at mem
        obtain ⟨e, mem, eq⟩ := mem
        exact new e mem eq
      rw [List.map_append, List.nodup_append]
      refine ⟨holds.once, by simp, ?_⟩
      rintro a mem b one rfl
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at one
      exact fresh (one ▸ mem)

/-- The flag of a waiting packet: false when the port also serves it. -/
def flag (served : Option Id) (p : Id) : Bool := decide (served ≠ some p)

private theorem flagged {served : Option Id} {p : Id} {b : Bool}
    (run : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption event.PayloadId.Insts.CoreCmpPartialEqPayloadId)
      served (some p) = ok b) : b = flag served p := by
  cases served with
  | none =>
    simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, flag, eq_comm] using run
  | some q =>
    have : (q = p) ↔ q.val = p.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
    simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, flag, this, eq_comm] using run

theorem claim_waiting_loop {node : event.NodeId} {queue : Option Usize} {waiting : Slice Id}
    {served : Option Id} {m' : Map} (n : Nat) : ∀ {i : Usize} {m : Map} {l : List (Nat × Bool)},
    waiting.val.length - i.val = n → Holds m l →
    validate.ownership.claim_waiting_loop m node queue waiting served i = ok (.Ok (), m') →
    Holds m' (l ++ (waiting.val.drop i.val).map fun p => (p.val, flag served p)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i m l size holds run
    unfold validate.ownership.claim_waiting_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨p, at', run⟩ := bound run
      obtain ⟨b, ne, run⟩ := bound run
      obtain rfl := flagged ne
      obtain ⟨⟨r, m1⟩, claim, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · obtain ⟨j, step, run⟩ := bound run
        have step := next step
        have here := slice_at at'
        have inside := (List.getElem?_eq_some_iff.mp here).1
        have := ih _ (by omega) rfl (claimed holds claim) run
        rwa [drop_at here, List.map_cons, ← step, List.append_cons]
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    next more =>
      have past : waiting.val.length ≤ i.val := by simpa [Slice.len] using more
      obtain rfl : m = m' := by simpa using run
      simpa [List.drop_eq_nil_of_le past] using holds

theorem claim_queue {node : event.NodeId} {queue : Option Usize} {a b : Slice Id}
    {served : Option Id} {m m' : Map} {l : List (Nat × Bool)} (holds : Holds m l)
    (run : validate.ownership.claim_queue m node queue (a, b) served = ok (.Ok (), m')) :
    Holds m' (l ++ held (a.val ++ b.val) served) := by
  unfold validate.ownership.claim_queue at run
  obtain ⟨⟨r, m1⟩, first, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · obtain ⟨⟨r, m2⟩, second, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · have both := claim_waiting_loop _ rfl (claim_waiting_loop _ rfl holds first) second
      simp only [start, List.drop_zero, List.append_assoc, ← List.map_append]
        at both
      cases served with
      | none =>
        obtain rfl : m2 = m' := by simpa using run
        simpa [held, flag] using both
      | some q =>
        have all := claimed both run
        have apart : ∀ p ∈ a.val ++ b.val, flag (some q) p = true := by
          intro p mem
          have once := all.once
          rw [List.map_append, List.nodup_append] at once
          have := once.2.2 p.val (by
            rw [List.map_append]
            exact List.mem_append_right _ (List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨p, mem, rfl⟩, rfl⟩)) q.val (by simp)
          simpa [flag] using fun eq : q = p => this (eq ▸ rfl)
        rw [List.map_congr_left (g := fun p : Id => (p.val, true))
          (fun p mem => by rw [apart p mem])] at all
        simpa [held] using all
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

private theorem sliced {q : alloc.collections.vec_deque.VecDeque Id alloc.alloc.Global}
    {a b : Slice Id} (run : alloc.collections.vec_deque.VecDeque.as_slices q = ok (a, b)) :
    a.val ++ b.val = q.contents := by
  unfold alloc.collections.vec_deque.VecDeque.as_slices at run
  split at run
  · obtain ⟨rfl, rfl⟩ : _ = a ∧ _ = b := by simpa using run
    simp [Slice.from_val]
  · simp at run

theorem high_read {q : image.SwitchQueueState} {port : Option trim.TrimQueueState}
    (run : image.SwitchQueueState.trim_state q = ok port) :
    Completion.high q.pfc = (port.map (·.high.contents)).getD [] := by
  unfold image.SwitchQueueState.trim_state at run
  cases ctl : q.pfc with
  | none => rw [ctl] at run; cases same run; rfl
  | some ctrl =>
    rw [ctl] at run
    cases ctrl with
    | Sack p =>
      cases high : p.trim <;> simp [high, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref] at run <;>
        subst port <;> simp [Completion.high, high]
    | _ => cases same run; rfl

/-- The validator claims the data FIFO and the transmitter first.
The state view lists waiting high packets first, in service order. -/
theorem Holds.high {m : Map} {l : List (Nat × Bool)} {low top : List Id} {busy : Option Id}
    (h : Holds m (l ++ held low busy ++ held top none)) :
    Holds m (l ++ held (top ++ low) busy) := by
  have perm : (l ++ held low busy ++ held top none).Perm (l ++ held (top ++ low) busy) := by
    rw [List.append_assoc]
    apply List.Perm.append_left
    simpa [held, List.append_assoc] using List.perm_append_comm (l₁ := held low busy) (l₂ := held top none)
  exact ⟨h.entries.trans perm, (perm.map Prod.fst).nodup_iff.mp h.once⟩

theorem claim_switch_loop {node : event.NodeId} {queues : Slice image.SwitchQueueState}
    {m' : Map} (n : Nat) : ∀ {i : Usize} {m : Map} {l : List (Nat × Bool)},
    queues.val.length - i.val = n → Holds m l →
    validate.ownership.claim_switch_loop m node queues i = ok (.Ok (), m') →
    Holds m' (l ++ (queues.val.drop i.val).flatMap fun q => held (Completion.waitingPackets q) q.in_service) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i m l size holds run
    unfold validate.ownership.claim_switch_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨q, at', run⟩ := bound run
      obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
      obtain ⟨⟨r, m1⟩, claim, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · obtain ⟨port, trimAt, run⟩ := bound run
        have high := high_read trimAt
        have here := slice_at at'
        have inside := (List.getElem?_eq_some_iff.mp here).1
        have first := claim_queue holds claim
        rw [sliced cut] at first
        rw [drop_at here, List.flatMap_cons, ← List.append_assoc, Completion.waitingPackets, high]
        cases port with
        | none =>
          obtain ⟨j, step, run⟩ := bound run
          have step := next step
          rw [← step]
          exact ih _ (by omega) rfl first run
        | some t =>
          obtain ⟨⟨u, v⟩, slices, run⟩ := bound run
          obtain ⟨⟨r, m2⟩, more, run⟩ := bound run
          obtain ⟨cf, branch, run⟩ := bound run
          rcases carried branch with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
          · obtain ⟨j, step, run⟩ := bound run
            have step := next step
            have both := claim_queue first more
            rw [sliced slices] at both
            rw [← step]
            exact ih _ (by omega) rfl both.high run
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    next more =>
      have past : queues.val.length ≤ i.val := by simpa [Slice.len] using more
      obtain rfl : m = m' := by simpa using run
      simpa [List.drop_eq_nil_of_le past] using holds

theorem claim_nodes_loop {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {m' : Map} (n : Nat) :
    ∀ {i : Usize} {m : Map} {l : List (Nat × Bool)},
    nodes.val.length - i.val = n → Holds m l →
    validate.ownership.claim_nodes_loop nodes hosts switches m i = ok (.Ok m') →
    Holds m' (l ++ allHeld (nodes.val.drop i.val) hosts.val switches.val) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i m l size holds run
    unfold validate.ownership.claim_nodes_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨d, at', run⟩ := bound run
      obtain ⟨slot, place, run⟩ := bound run
      have slotted : slot.val = d.state_slot.val := by
        cases same place; exact StoreProof.cast_u32 d.state_slot
      have here := slice_at at'
      have inside := (List.getElem?_eq_some_iff.mp here).1
      split at run
      next kind =>
        obtain ⟨h, read, run⟩ := bound run
        obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
        obtain ⟨⟨r, m1⟩, claim, run⟩ := bound run
        obtain ⟨cf, branch, run⟩ := bound run
        rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨j, step, run⟩ := bound run
          have step := next step
          have := ih _ (by omega) rfl (claim_queue holds claim) run
          have role : nodeHeld hosts.val switches.val d = held (a.val ++ b.val) h.in_service := by
            simp [nodeHeld, kind, ← slotted, slice_at read, hostHeld, sliced cut]
          rwa [drop_at here, allHeld, List.flatMap_cons, ← allHeld, role, ← step,
            ← List.append_assoc]
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      next kind =>
        obtain ⟨s, read, run⟩ := bound run
        obtain ⟨⟨r, m1⟩, claim, run⟩ := bound run
        obtain ⟨cf, branch, run⟩ := bound run
        rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨j, step, run⟩ := bound run
          have step := next step
          have loaded : Holds m1 (l ++ switchHeld s) := by
            have := claim_switch_loop _ rfl holds claim
            rwa [start, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at this
          have := ih _ (by omega) rfl loaded run
          have role : nodeHeld hosts.val switches.val d = switchHeld s := by
            simp [nodeHeld, kind, ← slotted, slice_at read]
          rwa [drop_at here, allHeld, List.flatMap_cons, ← allHeld, role, ← step,
            ← List.append_assoc]
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    next more =>
      have past : nodes.val.length ≤ i.val := by simpa [Slice.len] using more
      obtain rfl : m = m' := by simpa using run
      simpa [allHeld, List.drop_eq_nil_of_le past] using holds

/-! ## The events -/

private theorem none_held {m : Map} {l : List (Nat × Bool)} {k : Id} (holds : Holds m l)
    (new : ∀ e ∈ m.entries, e.1.val ≠ k.val) (w : Bool) : (k.val, w) ∉ l := by
  intro mem
  rw [← holds.entries.mem_iff, List.mem_map] at mem
  obtain ⟨e, mem, eq⟩ := mem
  exact new e mem (congrArg Prod.fst eq)

private theorem served_only {m : Map} {l : List (Nat × Bool)} {k t : Id} {o : Owner}
    (holds : Holds m l) (mem : (t, o) ∈ m.entries) (eq : t.val = k.val) (w : o.waiting = false) :
    (k.val, true) ∉ l := by
  intro other
  have this : (k.val, false) ∈ l := by
    rw [← holds.entries.mem_iff, List.mem_map]
    exact ⟨_, mem, by rw [eq, w]⟩
  have := List.inj_on_of_nodup_map holds.once other this rfl
  simp at this

theorem check_events_loop {m : Map} {l : List (Nat × Bool)} {events : Slice event.Event}
    (holds : Holds m l) (n : Nat) : ∀ {i : Usize}, events.val.length - i.val = n →
    validate.ownership.check_events_loop m events i = ok (.Ok ()) →
    ∀ e ∈ events.val.drop i.val, Outside l e := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i size run
    unfold validate.ownership.check_events_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨e, at', run⟩ := bound run
      have here := slice_at at'
      have inside := (List.getElem?_eq_some_iff.mp here).1
      have go (out : Outside l e) (run : (do
          let j ← i + 1#usize
          validate.ownership.check_events_loop m events j) = ok (.Ok ())) :
          ∀ e ∈ events.val.drop i.val, Outside l e := by
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        intro x mem
        rw [drop_at here] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact out
        · exact ih _ (by omega) rfl run x (step ▸ mem)
      cases kind : e.kind <;> simp only [kind] at run
      case TxReady | TxComplete | RetransmissionTimeout =>
        exact go ⟨by simp [kind], by simp [kind]⟩ run
      case PacketArrival | PacingTimer =>
        obtain ⟨o, get, run⟩ := bound run
        have seen := read (es := m.entries) get
        cases o with
        | none => exact go ⟨fun _ => none_held holds seen, by simp [kind]⟩ run
        | some o => simp at run
      case RemoteArrival =>
        obtain ⟨o, get, run⟩ := bound run
        have seen := read (es := m.entries) get
        cases o with
        | none => exact go ⟨by simp [kind], fun _ => none_held holds seen true⟩ run
        | some o =>
          obtain ⟨t, mem, eq⟩ := seen
          cases w : o.waiting with
          | true => simp [w] at run
          | false =>
            simp only [w] at run
            exact go ⟨by simp [kind], fun _ => served_only holds mem eq w⟩ run
    next more =>
      have past : events.val.length ≤ i.val := by simpa [Slice.len] using more
      simp [List.drop_eq_nil_of_le past]

/-- **A successful `unique_payloads`**: no packet waits or is served twice, and
    every initial event agrees with the queues. -/
theorem unique_payloads {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {events : Slice event.Event}
    (run : validate.ownership.unique_payloads nodes hosts switches events = ok (.Ok ())) :
    ((allHeld nodes.val hosts.val switches.val).map Prod.fst).Nodup ∧
      ∀ e ∈ events.val, Outside (allHeld nodes.val hosts.val switches.val) e := by
  unfold validate.ownership.unique_payloads validate.ownership.claim_nodes at run
  obtain ⟨r, claims, run⟩ := bound run
  obtain ⟨m, new, claims⟩ := bound claims
  obtain ⟨cf, branch, run⟩ := bound run
  rcases carried branch with ⟨m', rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · cases same new
    have holds := claim_nodes_loop (l := []) _ rfl ⟨.refl _, List.nodup_nil⟩ claims
    simp only [List.nil_append, start, List.drop_zero] at holds
    refine ⟨holds.once, ?_⟩
    simpa using check_events_loop holds _ rfl run
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

end DispatchProof.Owners
