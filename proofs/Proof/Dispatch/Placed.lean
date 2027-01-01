import Proof.Dispatch.Owners
import Proof.Dispatch.LinkTable

/-! # The events of each packet: `validate/placement.rs`

A successful `service_events` means that an LP serves a packet exactly if a
completion of it is pending there. A successful `positions` means that a packet
has at most one pending input, completion and arrival, that a packet that a
source brings in has no other event, and that a completion and an arrival of one
packet are of one transmission. Both theorems start from the successful return. -/

namespace DispatchProof.Placed

open Aeneas Aeneas.Std Result RustTime DispatchProof.Start DispatchProof.Owners DispatchProof.SwitchArm

abbrev Ev := event.Event
abbrev Kind := event.EventKind
abbrev Service := validate.placement.Service

/-! ## One pending completion per served packet -/

def completes : Kind → Bool
  | .TxComplete => true
  | _ => false

theorem completes_iff {k : Kind} : completes k = true ↔ k = .TxComplete := by
  cases k <;> simp [completes]

/-- The completions pending at slot `n`. -/
def pending (events : List Ev) (n : Nat) : List Ev :=
  events.filter fun e => completes e.kind && decide ((UScalar.cast .Usize e.target).val = n)

/-- The counts describe the events `done`. -/
structure Counts (done : List Ev) (v : List Service) : Prop where
  count : ∀ n s, v[n]? = some s → s.completions.val = (pending done n).length
  last : ∀ n s e, v[n]? = some s → (pending done n).getLast? = some e → s.payload = e.payload

theorem pending_other {done : List Ev} {e : Ev} {n : Nat}
    (other : completes e.kind = false ∨ (UScalar.cast .Usize e.target).val ≠ n) :
    pending (done ++ [e]) n = pending done n := by
  have no : (completes e.kind && decide ((UScalar.cast .Usize e.target).val = n)) = false := by
    rcases other with h | h
    · rw [h, Bool.false_and]
    · rw [decide_eq_false h, Bool.and_false]
  unfold pending
  rw [List.filter_append, List.filter_cons_of_neg (by rw [no]; decide), List.filter_nil, List.append_nil]

theorem pending_here {done : List Ev} {e : Ev} (kind : e.kind = .TxComplete) :
    pending (done ++ [e]) (UScalar.cast .Usize e.target).val =
      pending done (UScalar.cast .Usize e.target).val ++ [e] := by
  simp [pending, kind, completes]

/-- An event that is no completion leaves the counts of completions alone. -/
theorem Counts.skip {done : List Ev} {e : Ev} {v w : List Service} (counts : Counts done v)
    (kind : completes e.kind = false)
    (kept : ∀ (n : Nat) (s : Service), w[n]? = some s → ∃ old : Service, v[n]? = some old ∧ s.completions = old.completions ∧
      s.payload = old.payload) : Counts (done ++ [e]) w := by
  constructor
  · intro n s here
    obtain ⟨old, was, same, _⟩ := kept n s here
    rw [pending_other (.inl kind), same]; exact counts.count n old was
  · intro n s f here last
    obtain ⟨old, was, _, same⟩ := kept n s here
    rw [pending_other (.inl kind)] at last
    rw [same]; exact counts.last n old f was last

theorem services_loop (events : Slice Ev) (n : Nat) : ∀ {i : Usize} {v w : alloc.vec.Vec Service},
    events.val.length - i.val = n → Counts (events.val.take i.val) v.val →
    validate.placement.services_loop events v i = ok w → Counts events.val w.val := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i v w size counts run
    unfold validate.placement.services_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨e, at', run⟩ := bound run
      obtain ⟨target, place, run⟩ := bound run
      obtain ⟨mid, step, run⟩ := bound run
      obtain ⟨j, add, run⟩ := bound run
      have add := next add
      have here := slice_at at'
      have inside := (List.getElem?_eq_some_iff.mp here).1
      refine ih _ (by omega) rfl ?_ run
      rw [add, List.take_add_one, here]
      simp only [Option.toList_some]
      obtain rfl : target = UScalar.cast .Usize e.target := (same place).symm
      cases kind : e.kind with
      | TxReady =>
        simp only [kind] at step
        obtain ⟨⟨s, back⟩, take, step⟩ := bound step
        obtain ⟨r, _, step⟩ := bound step
        obtain ⟨was, put⟩ := taken take
        cases same step
        refine counts.skip (by simp [kind, completes]) fun n s' at'' => ?_
        rw [put] at at''
        by_cases eq : (UScalar.cast .Usize e.target).val = n
        · subst eq
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at at''
          cases at''; exact ⟨s, was, rfl, rfl⟩
        · rw [List.getElem?_set_ne eq] at at''; exact ⟨s', at'', rfl, rfl⟩
      | TxComplete =>
        simp only [kind] at step
        obtain ⟨⟨s, back⟩, take, step⟩ := bound step
        obtain ⟨c, more, step⟩ := bound step
        obtain ⟨⟨s1, back1⟩, again, step⟩ := bound step
        obtain ⟨was, put⟩ := taken take
        obtain ⟨now, put1⟩ := taken again
        have more := next more
        have slot := (List.getElem?_eq_some_iff.mp was).1
        rw [put, List.getElem?_set_self slot] at now
        cases now
        cases same step
        have look : ∀ n s', (back1 { s with completions := c, payload := e.payload }).val[n]? = some s' →
            (n = (UScalar.cast .Usize e.target).val ∧ s' = { s with completions := c, payload := e.payload }) ∨
            ((UScalar.cast .Usize e.target).val ≠ n ∧ v.val[n]? = some s') := by
          intro n s' at''
          rw [put1, put, List.set_set] at at''
          by_cases eq : (UScalar.cast .Usize e.target).val = n
          · subst eq
            rw [List.getElem?_set_self slot] at at''
            exact .inl ⟨rfl, (Option.some.inj at'').symm⟩
          · rw [List.getElem?_set_ne eq] at at''; exact .inr ⟨eq, at''⟩
        constructor
        · intro n s' at''
          rcases look n s' at'' with ⟨rfl, rfl⟩ | ⟨other, at''⟩
          · rw [pending_here kind, List.length_append, ← counts.count _ s was]; exact more
          · rw [pending_other (.inr other)]; exact counts.count n s' at''
        · intro n s' f at'' last
          rcases look n s' at'' with ⟨rfl, rfl⟩ | ⟨other, at''⟩
          · rw [pending_here kind, List.getLast?_append] at last
            simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at last
            rw [← last]
          · rw [pending_other (.inr other)] at last; exact counts.last n s' f at'' last
      | _ =>
        simp only [kind] at step
        cases same step
        exact counts.skip (by simp [kind, completes]) fun n s at'' => ⟨s, at'', rfl, rfl⟩
    next more =>
      have past : events.val.length ≤ i.val := by simpa [Slice.len] using more
      cases same run
      rwa [List.take_of_length_le past] at counts

theorem services {events : Slice Ev} {n : Usize} {w : alloc.vec.Vec Service}
    (run : validate.placement.services events n = ok w) : Counts events.val w.val := by
  unfold validate.placement.services at run
  obtain ⟨v, make, run⟩ := bound run
  obtain ⟨v', made, all, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec
    validate.placement.Service.Insts.CoreCloneClone ⟨0#usize, 0#usize, 0#u64⟩ n rfl)
  cases same (make.symm.trans made)
  refine services_loop events _ rfl ?_ run
  constructor
  · intro k s here
    rw [all] at here
    rw [List.eq_of_mem_replicate (List.mem_of_getElem? here)]; simp [pending]
  · intro k s e _ last; simp [pending] at last

/-- The port serves the packet of its only completion, or it is idle and has none. -/
def Serves (s : Service) : Option event.PayloadId → Prop
  | some p => s.completions.val = 1 ∧ s.payload = p
  | none => s.completions.val = 0

theorem port {i : Usize} {s : Service} {b : Bool} {served : Option event.PayloadId}
    (run : validate.placement.port i s b served = ok (.Ok ())) : Serves s served := by
  unfold validate.placement.port at run
  split at run
  · cases same run
  split at run
  · cases same run
  cases served with
  | none =>
    simp only at run
    split at run
    · rename_i none; simpa [Serves, UScalar.eq_equiv] using none
    · cases same run
  | some p =>
    simp only at run
    split at run
    · rename_i one
      obtain ⟨b, test, run⟩ := bound run
      cases b with
      | true => exact ⟨by simpa [UScalar.eq_equiv] using one, by simpa using same test⟩
      | false => simp at run
    · cases same run

deriving instance DecidableEq for model.NodeKind

private theorem node_kind (a b : model.NodeKind) :
    model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq, model.NodeKind.read_discriminant]

theorem host_ports {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {services : Slice Service} (n : Nat) : ∀ {i : Usize}, nodes.val.length - i.val = n →
    validate.placement.host_ports_loop nodes hosts services i = ok (.Ok ()) →
    ∀ j d, i.val ≤ j → nodes.val[j]? = some d → d.kind = .Host → ∃ h s,
      hosts.val[d.state_slot.val]? = some h ∧ services.val[j]? = some s ∧ Serves s h.in_service := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i size run j d low found kind
    unfold validate.placement.host_ports_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨d', at', run⟩ := bound run
      obtain ⟨b, test, run⟩ := bound run
      rw [node_kind] at test
      have here := slice_at at'
      have inside := (List.getElem?_eq_some_iff.mp here).1
      rcases Nat.eq_or_lt_of_le low with rfl | past
      · obtain rfl : d' = d := Option.some.inj (here.symm.trans found)
        cases same test
        simp only [kind, decide_true, ite_true] at run
        obtain ⟨slot, place, run⟩ := bound run
        have slotted : slot.val = d'.state_slot.val := by
          cases same place; exact StoreProof.cast_u32 d'.state_slot
        obtain ⟨h, read, run⟩ := bound run
        obtain ⟨s, count, run⟩ := bound run
        obtain ⟨r, check, run⟩ := bound run
        obtain ⟨c, branch, run⟩ := bound run
        rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · exact ⟨h, s, slotted ▸ slice_at read, slice_at count, port check⟩
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      · cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨k, step, run⟩ := bound run
          have step := next step
          exact ih _ (by omega) rfl run j d (by omega) found kind
        | true =>
          simp only [ite_true] at run
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨r, _, run⟩ := bound run
          obtain ⟨c, branch, run⟩ := bound run
          rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
          · obtain ⟨k, step, run⟩ := bound run
            have step := next step
            exact ih _ (by omega) rfl run j d (by omega) found kind
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    next more =>
      have past : nodes.val.length ≤ i.val := by simpa [Slice.len] using more
      have := (List.getElem?_eq_some_iff.mp found).1
      omega

theorem switch_ports {nodes : Slice image.NodeDescriptor} {switches : Slice image.SwitchState}
    {services : Slice Service} (n : Nat) : ∀ {i : Usize}, nodes.val.length - i.val = n →
    validate.placement.switch_ports_loop nodes switches services i = ok (.Ok ()) →
    ∀ j d, i.val ≤ j → nodes.val[j]? = some d → d.kind = .Switch → ∃ t,
      switches.val[d.state_slot.val]? = some t ∧ ∀ q, t.queues.val[0]? = some q →
        ∃ s, services.val[j]? = some s ∧ Serves s q.in_service := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i size run j d low found kind
    unfold validate.placement.switch_ports_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨d', at', run⟩ := bound run
      obtain ⟨b, test, run⟩ := bound run
      rw [node_kind] at test
      have here := slice_at at'
      have inside := (List.getElem?_eq_some_iff.mp here).1
      rcases Nat.eq_or_lt_of_le low with rfl | past
      · obtain rfl : d' = d := Option.some.inj (here.symm.trans found)
        cases same test
        simp only [kind, decide_true, ite_true] at run
        obtain ⟨slot, place, run⟩ := bound run
        have slotted : slot.val = d'.state_slot.val := by
          cases same place; exact StoreProof.cast_u32 d'.state_slot
        obtain ⟨t, read, run⟩ := bound run
        obtain ⟨empty, test, run⟩ := bound run
        refine ⟨t, slotted ▸ slice_at read, fun q first => ?_⟩
        cases empty with
        | true =>
          have := same test
          rw [show t.queues.val = [] by simpa using this] at first; cases first
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨q', head, run⟩ := bound run
          obtain rfl : q' = q := Option.some.inj ((vec_at head).symm.trans first)
          obtain ⟨s, count, run⟩ := bound run
          obtain ⟨r, check, run⟩ := bound run
          obtain ⟨c, branch, run⟩ := bound run
          rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
          · exact ⟨s, slice_at count, port check⟩
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      · have on : ∀ {k : Usize}, i + 1#usize = ok k →
            validate.placement.switch_ports_loop nodes switches services k = ok (.Ok ()) → ∃ t,
              switches.val[d.state_slot.val]? = some t ∧ ∀ q, t.queues.val[0]? = some q →
                ∃ s, services.val[j]? = some s ∧ Serves s q.in_service := by
          intro k step run
          have step := next step
          exact ih _ (by omega) rfl run j d (by omega) found kind
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨k, step, run⟩ := bound run
          exact on step run
        | true =>
          simp only [ite_true] at run
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨empty, _, run⟩ := bound run
          cases empty with
          | true =>
            simp only [ite_true] at run
            obtain ⟨k, step, run⟩ := bound run
            exact on step run
          | false =>
            simp only [Bool.false_eq_true, ite_false] at run
            obtain ⟨_, _, run⟩ := bound run
            obtain ⟨_, _, run⟩ := bound run
            obtain ⟨r, _, run⟩ := bound run
            obtain ⟨c, branch, run⟩ := bound run
            rcases carried branch with ⟨t, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
            · obtain ⟨k, step, run⟩ := bound run
              exact on step run
            · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    next more =>
      have past : nodes.val.length ≤ i.val := by simpa [Slice.len] using more
      have := (List.getElem?_eq_some_iff.mp found).1
      omega

theorem served_iff {waiting : List Id} {served : Option Id} {p : Nat} :
    (p, false) ∈ held waiting served ↔ ∃ q, served = some q ∧ q.val = p := by
  cases served <;> simp [held, eq_comm]

/-- The count and last payload of one (host or switch) port identify
    precisely its pending completion. -/
theorem Counts.served {nodes : Slice image.NodeDescriptor} {events : Slice Ev} {counts : List Service}
    {s : Service} {served : Option Id} {j : Nat} (inside : j < nodes.val.length)
    (counts' : Counts events.val counts) (count : counts[j]? = some s) (serves : Serves s served)
    (id : nodes.val[j].id.val = j) (declared : ∀ e ∈ events.val, e.target.val < nodes.val.length) (p : Nat) :
    (∃ q, served = some q ∧ q.val = p) ↔
      ∃ e ∈ events.val, e.kind = .TxComplete ∧ e.target.val = nodes.val[j].id.val ∧ e.payload.val = p := by
  have mem (e : Ev) : e ∈ pending events.val j ↔
      e ∈ events.val ∧ e.kind = .TxComplete ∧ e.target.val = nodes.val[j].id.val := by
    simp only [pending, List.mem_filter, Bool.and_eq_true, completes_iff, decide_eq_true_eq, id]
    refine and_congr_right fun inside' => and_congr_right fun _ => ?_
    have small := declared e inside'
    rw [cast_usize e.target nodes.len (by simpa using small)]
  constructor
  · rintro ⟨q, rfl, rfl⟩
    have size := counts'.count j s count
    rw [serves.1] at size
    obtain ⟨e, alone⟩ := List.length_eq_one_iff.mp size.symm
    have last := counts'.last j s e count (by rw [alone]; rfl)
    obtain ⟨inside', kind, target⟩ := (mem e).mp (by rw [alone]; exact List.mem_cons_self)
    exact ⟨e, inside', kind, target, by rw [← last, serves.2]⟩
  · rintro ⟨e, inside', kind, target, rfl⟩
    have here := (mem e).mpr ⟨inside', kind, target⟩
    have size := counts'.count j s count
    cases served with
    | none =>
      rw [serves] at size
      rw [List.length_eq_zero_iff.mp size.symm] at here; cases here
    | some q =>
      rw [serves.1] at size
      obtain ⟨f, alone⟩ := List.length_eq_one_iff.mp size.symm
      rw [alone] at here
      obtain rfl := List.mem_singleton.mp here
      have last := counts'.last j s e count (by rw [alone]; rfl)
      exact ⟨q, rfl, by rw [← last, serves.2]⟩

/-- **An LP serves a packet exactly if a completion of it is pending there**,
    from a successful `service_events`. -/
theorem service_events {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {events : Slice Ev}
    (run : validate.placement.service_events nodes hosts switches events = ok (.Ok ()))
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), nodes.val[i]? = some d → d.id.val = i)
    (declared : ∀ e ∈ events.val, e.target.val < nodes.val.length)
    (one : ∀ s ∈ switches.val, s.queues.val.length = 1)
    {d : image.NodeDescriptor} (own : d ∈ nodes.val) (p : Nat) :
    (p, false) ∈ nodeHeld hosts.val switches.val d ↔
      ∃ e ∈ events.val, e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p := by
  unfold validate.placement.service_events at run
  dsimp only at run
  obtain ⟨counts, build, run⟩ := bound run
  have counts' := services build
  obtain ⟨r, atHosts, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem own
  have found := List.getElem?_eq_getElem inside
  have id := dense j _ found
  have start : (0#usize).val ≤ j := by simp
  have listed : counts.deref.val = counts.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  -- The port of this LP, whichever its role.
  obtain ⟨s, served, count, serves, view⟩ : ∃ s served, counts.val[j]? = some s ∧ Serves s served ∧
      ((p, false) ∈ nodeHeld hosts.val switches.val nodes.val[j] ↔ ∃ q, served = some q ∧ q.val = p) := by
    cases kind : nodes.val[j].kind with
    | Host =>
      obtain ⟨h, s, read, count, serves⟩ := host_ports _ rfl atHosts j _ start found kind
      exact ⟨s, _, listed ▸ count, serves, by simp only [nodeHeld, kind, read]; exact served_iff⟩
    | Switch =>
      obtain ⟨t, read, ports⟩ := switch_ports _ rfl run j _ start found kind
      obtain ⟨q, shape⟩ := List.length_eq_one_iff.mp (one t (List.mem_of_getElem? read))
      obtain ⟨s, count, serves⟩ := ports q (by rw [shape]; rfl)
      refine ⟨s, _, listed ▸ count, serves, ?_⟩
      simp only [nodeHeld, kind, read, Option.elim_some, switchHeld, shape, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact served_iff
  exact view.trans (counts'.served (nodes := nodes) (events := events) inside count serves id declared p)

/-! ## One position per packet -/

abbrev Named := validate.placement.Named
abbrev Names := alloc.collections.btree.map.BTreeMap Id Named alloc.alloc.Global

/-- `one` and `two` hold the first two events of `done` with `P`, by index. -/
structure Kept (done : List Ev) (P : Ev → Prop) (one two : Option Usize) : Prop where
  order : one = none → two = none
  sole : two = none → ∀ i e, done[i]? = some e → P e → ∃ j, one = some j ∧ j.val = i
  real : ∀ j, one = some j → ∃ e, done[j.val]? = some e ∧ P e

theorem Kept.longer {done : List Ev} {P : Ev → Prop} {one two : Option Usize} (kept : Kept done P one two) (e : Ev) :
    ∀ j, one = some j → ∃ f, (done ++ [e])[j.val]? = some f ∧ P f := fun j is => by
  obtain ⟨f, at', holds⟩ := kept.real j is
  exact ⟨f, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]; exact at', holds⟩

theorem Kept.miss {done : List Ev} {P : Ev → Prop} {one two : Option Usize} {e : Ev} (kept : Kept done P one two)
    (other : ¬P e) : Kept (done ++ [e]) P one two := by
  refine ⟨kept.order, fun no i f at' holds => ?_, kept.longer e⟩
  rcases Nat.lt_or_ge i done.length with less | more
  · rw [List.getElem?_append_left less] at at'; exact kept.sole no i f at' holds
  · rw [List.getElem?_append_right more] at at'
    have := List.mem_of_getElem? at'
    simp only [List.mem_singleton] at this
    exact absurd (this ▸ holds) other

theorem Kept.hit {done : List Ev} {P : Ev → Prop} {one two one' two' : Option Usize} {e : Ev} {i : Usize}
    (kept : Kept done P one two) (at' : i.val = done.length) (here : P e)
    (run : validate.placement.first_two one two i = ok (one', two')) : Kept (done ++ [e]) P one' two' := by
  cases one with
  | none =>
    obtain rfl := kept.order rfl
    obtain ⟨rfl, rfl⟩ : some i = one' ∧ none = two' := by
      simpa [validate.placement.first_two, core.option.Option.is_none] using run
    refine ⟨by simp, fun _ j f found holds => ⟨i, rfl, ?_⟩, fun j is => ⟨e, ?_, here⟩⟩
    swap; · cases is; simp [at']
    rcases Nat.lt_or_ge j done.length with less | more
    · rw [List.getElem?_append_left less] at found
      obtain ⟨_, eq, _⟩ := kept.sole rfl j f found holds
      cases eq
    · have := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at this
      omega
  | some j =>
    cases two with
    | none =>
      obtain ⟨rfl, rfl⟩ : some j = one' ∧ some i = two' := by
        simpa [validate.placement.first_two, validate.placement.first, core.option.Option.is_none] using run
      exact ⟨by simp, by simp, kept.longer e⟩
    | some k =>
      obtain ⟨rfl, rfl⟩ : some j = one' ∧ some k = two' := by
        simpa [validate.placement.first_two, validate.placement.first, core.option.Option.is_none] using run
      exact ⟨by simp, by simp, kept.longer e⟩

/-- An event of packet `p` of kind `k`. -/
def Of (p : Nat) (k : Kind) (e : Ev) : Prop := e.payload.val = p ∧ e.kind = k

/-- The record of packet `p` describes the events `done`. -/
structure Sums (done : List Ev) (p : Nat) (n : Named) : Prop where
  input : Kept done (Of p .PacketArrival) n.input n.second_input
  completion : Kept done (Of p .TxComplete) n.completion n.second_completion
  arrival : Kept done (Of p .RemoteArrival) n.arrival n.second_arrival
  timer : Kept done (Of p .PacingTimer) n.timer n.second_timer
  other : n.other = none → ∀ e ∈ done, e.payload.val = p → e.kind = .PacketArrival
  still : n.live = false → ∀ e ∈ done, e.payload.val = p → e.kind = .PacingTimer ∨ e.kind = .RetransmissionTimeout

theorem Sums.skip {done : List Ev} {p : Nat} {n : Named} {e : Ev} (sums : Sums done p n)
    (other : e.payload.val ≠ p) : Sums (done ++ [e]) p n := by
  have no (k : Kind) : ¬Of p k e := fun h => other h.1
  refine ⟨sums.input.miss (no _), sums.completion.miss (no _), sums.arrival.miss (no _), sums.timer.miss (no _),
    fun none f mem here => ?_, fun none f mem here => ?_⟩ <;> rcases List.mem_append.mp mem with mem | mem
  · exact sums.other none f mem here
  · obtain rfl := List.mem_singleton.mp mem; exact absurd here other
  · exact sums.still none f mem here
  · obtain rfl := List.mem_singleton.mp mem; exact absurd here other

deriving instance DecidableEq for event.EventKind

private theorem event_kind (a b : Kind) :
    event.EventKind.Insts.CoreCmpPartialEqEventKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [event.EventKind.Insts.CoreCmpPartialEqEventKind.eq, event.EventKind.read_discriminant]

theorem Sums.note {done : List Ev} {n m : Named} {e : Ev} {i : Usize} (sums : Sums done e.payload.val n)
    (at' : i.val = done.length) (run : validate.placement.note n e.kind i = ok m) :
    Sums (done ++ [e]) e.payload.val m := by
  have no {k : Kind} (h : e.kind ≠ k) : ¬Of e.payload.val k e := fun of => h of.2
  have more {P : Kind → Prop} (h : P e.kind) (all : ∀ f ∈ done, f.payload.val = e.payload.val → P f.kind) :
      ∀ f ∈ done ++ [e], f.payload.val = e.payload.val → P f.kind := by
    intro f mem here
    rcases List.mem_append.mp mem with mem | mem
    · exact all f mem here
    · obtain rfl := List.mem_singleton.mp mem; exact h
  have some_other {o : Option Usize} (step : validate.placement.first n.other i = ok o) : o ≠ none := by
    rintro rfl
    cases h : n.other <;> simp [validate.placement.first, core.option.Option.is_none, h] at step
  unfold validate.placement.note at run
  simp only [event_kind, bind_ok] at run
  cases kind : e.kind with
  | PacketArrival =>
    simp only [kind, decide_true, ite_true, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false,
      bind_ok] at run
    obtain ⟨⟨_, _, _⟩, step, run⟩ := bound run
    obtain ⟨⟨a, b⟩, two, step⟩ := bound step
    cases same step
    cases same run
    exact ⟨sums.input.hit at' ⟨rfl, kind⟩ two, sums.completion.miss (no (by simp [kind])), sums.arrival.miss (no (by simp [kind])),
      sums.timer.miss (no (by simp [kind])), fun h => more (P := (· = .PacketArrival)) kind (sums.other h), by simp⟩
  | TxComplete =>
    simp only [kind, decide_true, ite_true, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false,
      bind_ok] at run
    obtain ⟨⟨_, _, _⟩, step, run⟩ := bound run
    obtain ⟨o, one, step⟩ := bound step
    cases same step
    obtain ⟨⟨a, b⟩, two, run⟩ := bound run
    cases same run
    exact ⟨sums.input.miss (no (by simp [kind])), sums.completion.hit at' ⟨rfl, kind⟩ two, sums.arrival.miss (no (by simp [kind])),
      sums.timer.miss (no (by simp [kind])), fun h => absurd h (some_other one), by simp⟩
  | RemoteArrival =>
    simp only [kind, decide_true, ite_true, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false,
      bind_ok] at run
    obtain ⟨⟨_, _, _⟩, step, run⟩ := bound run
    obtain ⟨o, one, step⟩ := bound step
    cases same step
    obtain ⟨⟨a, b⟩, two, run⟩ := bound run
    cases same run
    exact ⟨sums.input.miss (no (by simp [kind])), sums.completion.miss (no (by simp [kind])), sums.arrival.hit at' ⟨rfl, kind⟩ two,
      sums.timer.miss (no (by simp [kind])), fun h => absurd h (some_other one), by simp⟩
  | TxReady =>
    simp only [kind, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, step, run⟩ := bound run
    obtain ⟨o, one, step⟩ := bound step
    cases same step
    cases same run
    exact ⟨sums.input.miss (no (by simp [kind])), sums.completion.miss (no (by simp [kind])),
      sums.arrival.miss (no (by simp [kind])), sums.timer.miss (no (by simp [kind])),
      fun h => absurd h (some_other one), by simp⟩
  | RetransmissionTimeout =>
    simp only [kind, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, step, run⟩ := bound run
    obtain ⟨o, one, step⟩ := bound step
    cases same step
    cases same run
    exact ⟨sums.input.miss (no (by simp [kind])), sums.completion.miss (no (by simp [kind])),
      sums.arrival.miss (no (by simp [kind])), sums.timer.miss (no (by simp [kind])),
      fun h => absurd h (some_other one),
      fun h => more (P := fun k => k = .PacingTimer ∨ k = .RetransmissionTimeout) (.inr kind) (sums.still h)⟩
  | PacingTimer =>
    simp only [kind, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, step, run⟩ := bound run
    obtain ⟨o, one, step⟩ := bound step
    cases same step
    obtain ⟨⟨a, b, l⟩, step, run⟩ := bound run
    obtain ⟨⟨a', b'⟩, two, step⟩ := bound step
    cases same step
    cases same run
    exact ⟨sums.input.miss (no (by simp [kind])), sums.completion.miss (no (by simp [kind])),
      sums.arrival.miss (no (by simp [kind])), sums.timer.hit at' ⟨rfl, kind⟩ two, fun h => absurd h (some_other one),
      fun h => more (P := fun k => k = .PacingTimer ∨ k = .RetransmissionTimeout) (.inl kind) (sums.still h)⟩

/-- The map has one record for each packet that `done` names, and no other. -/
structure Grouped (done : List Ev) (m : Names) : Prop where
  once : (m.entries.map fun x => x.1.val).Nodup
  sums : ∀ x ∈ m.entries, Sums done x.1.val x.2
  covers : ∀ e ∈ done, ∃ x ∈ m.entries, x.1.val = e.payload.val

private theorem found {V : Type} {k : Id} : ∀ {es : List (Id × V)} {b a : List (Id × V)} {t : Id} {v : V},
    Entries.split ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok (some (b, t, v, a)) →
    es = b ++ (t, v) :: a ∧ t.val = k.val
  | [], _, _, _, _, run => by cases same run
  | (u, w) :: es, b, a, t, v, run => by
    unfold Entries.split at run
    simp only [bind_ok, compared] at run
    cases o : compare k.val u.val with
    | eq => rw [o] at run; cases same run; exact ⟨rfl, (Nat.compare_eq_eq.mp o).symm⟩
    | _ =>
      rw [o] at run
      obtain ⟨r, rest, run⟩ := bound run
      cases r with
      | none => cases same run
      | some r =>
        obtain ⟨b', t', v', a'⟩ := r
        cases same run
        obtain ⟨rfl, eq⟩ := found rest
        exact ⟨rfl, eq⟩

private theorem cut {V : Type} {k : Id} : ∀ {es : List (Id × V)} {p : List (Id × V) × List (Id × V)},
    Entries.cut ok event.PayloadId.Insts.CoreCmpOrd.cmp k es = ok p →
    es.Perm (p.1 ++ p.2) ∧ ∀ x ∈ es, k.val ≤ x.1.val → x ∈ p.2
  | [], p, run => by cases same run; simp
  | x :: es, p, run => by
    unfold Entries.cut at run
    simp only [bind_ok, compared] at run
    obtain ⟨q, rest, run⟩ := bound run
    obtain ⟨perm, above⟩ := cut rest
    cases o : compare k.val x.1.val with
    | gt =>
      rw [o] at run; cases same run
      refine ⟨perm.cons _, fun y mem le => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · have := Nat.compare_eq_gt.mp o; omega
      · exact above y mem le
    | _ =>
      rw [o] at run; cases same run
      refine ⟨(perm.cons _).trans List.perm_middle.symm, fun y mem le => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (above y mem le)

/-- One event updates the record of its packet. -/
theorem Grouped.step {done : List Ev} {m out : Names} {e : Ev} {i : Usize} {e1 back n back' n1}
    (grouped : Grouped done m) (at' : i.val = done.length)
    (enter : alloc.collections.btree.map.BTreeMap.entry alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      event.PayloadId.Insts.CoreCmpOrd m e.payload = ok (e1, back))
    (dflt : alloc.collections.btree.map.entry.Entry.or_default event.PayloadId.Insts.CoreCmpOrd
      validate.placement.Named.Insts.CoreDefaultDefault alloc.alloc.Global.Insts.CoreAllocAllocatorClone e1 =
        ok (n, back'))
    (note : validate.placement.note n e.kind i = ok n1) (run : back (back' n1) = out) :
    Grouped (done ++ [e]) out := by
  -- The updated record is new, or it replaces the packet's old one.
  obtain ⟨b, a, t, rfl, named, old, rest⟩ : ∃ b a t, out = ⟨b ++ (t, n1) :: a⟩ ∧ t.val = e.payload.val ∧
      Sums done e.payload.val n ∧ (m.entries.Perm (b ++ a) ∧ (∀ x ∈ m.entries, x.1.val ≠ e.payload.val) ∨
        m.entries = b ++ (t, n) :: a) := by
    unfold alloc.collections.btree.map.BTreeMap.entry at enter
    obtain ⟨o, split, enter⟩ := bound enter
    cases o with
    | some o =>
      obtain ⟨b, t, v, a⟩ := o
      cases same enter
      cases same dflt
      subst run
      obtain ⟨shape, eq⟩ := found split
      exact ⟨b, a, t, rfl, eq, eq ▸ grouped.sums (t, v) (by rw [shape]; simp), .inr shape⟩
    | none =>
      obtain ⟨p, parts, enter⟩ := bound enter
      cases same enter
      obtain ⟨v, fresh, dflt⟩ := bound dflt
      cases same dflt
      subst run
      have new := absent split
      have silent : ∀ f ∈ done, f.payload.val ≠ e.payload.val := by
        intro f mem eq
        obtain ⟨x, inside, at''⟩ := grouped.covers f mem
        exact new x inside (at''.trans eq)
      have blank : n = ⟨none, none, none, none, none, false, none, none, none, none⟩ := by
        have := same fresh
        rw [← this]
      have none_of (k : Kind) : Kept done (Of e.payload.val k) none none :=
        ⟨fun _ => rfl, fun _ j f at'' of => absurd of.1 (silent f (List.mem_of_getElem? at'')), by simp⟩
      refine ⟨p.1, p.2, e.payload, rfl, rfl, ?_, .inl ⟨(cut parts).1, new⟩⟩
      subst blank
      exact ⟨none_of _, none_of _, none_of _, none_of _, fun _ f mem eq => absurd eq (silent f mem),
        fun _ f mem eq => absurd eq (silent f mem)⟩
  have others : ∀ x ∈ b ++ a, x ∈ m.entries ∧ x.1.val ≠ e.payload.val := by
    intro x mem
    rcases rest with ⟨perm, new⟩ | shape
    · have := perm.mem_iff.mpr mem; exact ⟨this, new x this⟩
    · have once := grouped.once
      rw [shape, List.map_append, List.map_cons, List.nodup_middle] at once
      refine ⟨by rw [shape]; rcases List.mem_append.mp mem with h | h <;> simp [h], fun eq => ?_⟩
      refine (List.nodup_cons.mp once).1 ?_
      rw [← List.map_append, named, ← eq]
      exact List.mem_map_of_mem mem
  have apart : ((b ++ a).map fun x => x.1.val).Nodup := by
    rcases rest with ⟨perm, _⟩ | shape
    · exact (perm.map _).nodup_iff.mp grouped.once
    · have once := grouped.once
      rw [shape, List.map_append, List.map_cons, List.nodup_middle] at once
      rw [List.map_append]; exact (List.nodup_cons.mp once).2
  have now := old.note at' note
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.map_cons, List.nodup_middle, ← List.map_append]
    refine List.nodup_cons.mpr ⟨fun mem => ?_, apart⟩
    obtain ⟨x, inside, eq⟩ := List.mem_map.mp mem
    exact (others x inside).2 (eq.trans named)
  · intro x mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨was, ne⟩ := others x (List.mem_append_left _ h)
      exact (grouped.sums x was).skip (Ne.symm ne)
    · rcases List.mem_cons.mp h with rfl | h
      · simpa [named] using now
      · obtain ⟨was, ne⟩ := others x (List.mem_append_right _ h)
        exact (grouped.sums x was).skip (Ne.symm ne)
  · intro f mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨x, inside, eq⟩ := grouped.covers f h
      by_cases self : x.1.val = e.payload.val
      · exact ⟨(t, n1), by simp, by simpa [named] using self ▸ eq⟩
      · refine ⟨x, ?_, eq⟩
        have : x ∈ b ++ a := by
          rcases rest with ⟨perm, _⟩ | shape
          · exact perm.mem_iff.mp inside
          · rw [shape] at inside
            rcases List.mem_append.mp inside with h | h
            · exact List.mem_append_left _ h
            · rcases List.mem_cons.mp h with rfl | h
              · exact absurd named self
              · exact List.mem_append_right _ h
        rcases List.mem_append.mp this with h | h <;> simp [h]
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨(t, n1), by simp, named⟩

theorem by_packet_loop (events : Slice Ev) (n : Nat) : ∀ {i : Usize} {m out : Names},
    events.val.length - i.val = n → Grouped (events.val.take i.val) m →
    validate.placement.by_packet_loop events m i = ok (.Ok out) → Grouped events.val out := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i m out size grouped run
    unfold validate.placement.by_packet_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨e, at', run⟩ := bound run
      have here := slice_at at'
      have inside := (List.getElem?_eq_some_iff.mp here).1
      obtain ⟨b, test, run⟩ := bound run
      cases b with
      | true => simp only [ite_true] at run; cases same run
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨⟨e1, back⟩, enter, run⟩ := bound run
        obtain ⟨⟨r, back'⟩, dflt, run⟩ := bound run
        obtain ⟨r1, note, run⟩ := bound run
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        refine ih _ (by omega) rfl ?_ run
        rw [step, List.take_add_one, here]
        exact grouped.step (by rw [List.length_take, Nat.min_eq_left inside.le])
          enter dflt note rfl
    next more =>
      have past : events.val.length ≤ i.val := by simpa [Slice.len] using more
      cases same run
      rwa [List.take_of_length_le past] at grouped

/-- **No `TxReady` is pending at the start.** A checkpoint is taken after the events of its instant. -/
theorem by_packet_quiet (events : Slice Ev) (n : Nat) : ∀ {i : Usize} {m out : Names}, events.val.length - i.val = n →
    validate.placement.by_packet_loop events m i = ok (.Ok out) → ∀ e ∈ events.val.drop i.val, e.kind ≠ .TxReady := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i m out size run
    unfold validate.placement.by_packet_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨e, at', run⟩ := bound run
      obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp (slice_at at')
      obtain ⟨b, test, run⟩ := bound run
      cases b with
      | true => simp only [ite_true] at run; cases same run
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := bound run
        obtain ⟨⟨_, _⟩, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        rw [List.drop_eq_getElem_cons inside, here]
        intro a mem
        rcases List.mem_cons.mp mem with rfl | mem
        · intro is
          rw [is] at test
          simp [event.EventKind.Insts.CoreCmpPartialEqEventKind.eq] at test
        · exact ih _ (by omega) rfl run a (step ▸ mem)
    next more =>
      have past : events.val.length ≤ i.val := by simpa [Slice.len] using more
      rw [List.drop_eq_nil_of_le past]; simp

section Accepts

variable {T1 : Type} {siblings : core.ops.function.Fn T1 (Ev × Ev) Bool} {s1 : T1} {events : Slice Ev}

/-- What `compatible` accepts. -/
structure Accepts (siblings : core.ops.function.Fn T1 (Ev × Ev) Bool) (s1 : T1) (events : List Ev)
    (n : Named) : Prop where
  input : n.input = none ∨ n.other = none
  inputs : n.input = none ∨ n.second_input = none
  live : n.timer = none ∨ n.live = false
  timers : n.timer = none ∨ n.second_timer = none
  completions : n.completion = none ∨ n.second_completion = none
  arrivals : n.arrival = none ∨ n.second_arrival = none
  pair : ∀ c, n.completion = some c → ∃ a, n.arrival = some a ∧ ∃ x y, events[c.val]? = some x ∧
    events[a.val]? = some y ∧ siblings.call s1 (x, y) = ok true

private theorem apart {p : Id} {a b : Option Usize} {r}
    (run : validate.placement.apart p a b = ok r) (fine : r = .Ok ()) : a = none ∨ b = none := by
  subst fine
  cases a <;> cases b <;> simp [validate.placement.apart] at run <;> simp

private theorem last {p : Id} {n : Named}
    (run : (match n.completion with
      | none => ok (core.result.Result.Ok ())
      | some completion =>
        match n.arrival with
        | none => ok (core.result.Result.Err (validate.placement.PositionRefusal.Lone p))
        | some arrival => do
          let e ← Slice.index_usize events completion
          let e1 ← Slice.index_usize events arrival
          let b ← siblings.call s1 (e, e1)
          if b then ok (core.result.Result.Ok ())
          else ok (core.result.Result.Err (validate.placement.PositionRefusal.Incompatible p completion
            arrival))) = ok (.Ok ())) :
    ∀ c, n.completion = some c → ∃ a, n.arrival = some a ∧ ∃ x y, events.val[c.val]? = some x ∧
      events.val[a.val]? = some y ∧ siblings.call s1 (x, y) = ok true := by
  intro c hc
  rw [hc] at run
  cases ha : n.arrival with
  | none => simp [ha] at run
  | some a =>
  rw [ha] at run
  obtain ⟨x, first, run⟩ := bound run
  obtain ⟨y, second, run⟩ := bound run
  obtain ⟨b, test, run⟩ := bound run
  cases b with
  | true => exact ⟨a, rfl, x, y, slice_at first, slice_at second, test⟩
  | false => simp at run

theorem compatible {p : Id} {n : Named}
    (run : validate.placement.compatible siblings events p n s1 = ok (.Ok ())) :
    Accepts siblings s1 events.val n := by
  unfold validate.placement.compatible at run
  obtain ⟨r, one, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨r, two, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  have live : n.timer = none ∨ n.live = false := by
    cases h : n.timer with
    | none => exact .inl rfl
    | some _ =>
      cases l : n.live with
      | false => exact .inr rfl
      | true => simp [core.option.Option.is_some, h, l] at run
  simp only at run
  split at run
  · split at run
    · cases same run
    obtain ⟨r, three, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨r, four, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨r, five, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    exact ⟨apart one rfl, apart two rfl, live, apart three rfl, apart four rfl, apart five rfl, last run⟩
  · obtain ⟨r, three, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨r, four, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨r, five, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    exact ⟨apart one rfl, apart two rfl, live, apart three rfl, apart four rfl, apart five rfl, last run⟩

theorem positions_loop (l : List (Id × Named)) :
    validate.placement.positions_loop siblings ⟨l⟩ events s1 = ok (.Ok ()) →
    ∀ x ∈ l, Accepts siblings s1 events.val x.2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro run
    unfold validate.placement.positions_loop at run
    obtain ⟨⟨o, rest⟩, step, run⟩ := bound run
    cases same step
    obtain ⟨r, check, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact compatible check
      · exact ih run y mem
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- **Each packet is at one position of its route.** -/
structure Single (siblings : core.ops.function.Fn T1 (Ev × Ev) Bool) (s1 : T1) (events : List Ev) : Prop where
  once : ∀ k ∈ [event.EventKind.PacketArrival, .TxComplete, .RemoteArrival, .PacingTimer], ∀ a ∈ events, ∀ b ∈ events,
    a.kind = k → b.kind = k → a.payload.val = b.payload.val → a = b
  /-- A packet that a source brings in has no other event. -/
  input : ∀ a ∈ events, ∀ b ∈ events, a.kind = .PacketArrival → a.payload.val = b.payload.val →
    b.kind = .PacketArrival
  /-- The packet of a pacing timer has no event but this timer and timeouts. -/
  timer : ∀ a ∈ events, ∀ b ∈ events, a.kind = .PacingTimer → a.payload.val = b.payload.val →
    b.kind = .PacingTimer ∨ b.kind = .RetransmissionTimeout
  siblings : ∀ a ∈ events, ∀ b ∈ events, a.kind = .TxComplete → b.kind = .RemoteArrival →
    a.payload.val = b.payload.val → siblings.call s1 (a, b) = ok true
  /-- A packet in transmission has its arrival among the events. -/
  arrives : ∀ a ∈ events, a.kind = .TxComplete → ∃ b ∈ events, b.kind = .RemoteArrival ∧ b.payload.val = a.payload.val
  quiet : ∀ a ∈ events, a.kind ≠ .TxReady

theorem Kept.one {done : List Ev} {P : Ev → Prop} {one two : Option Usize} (kept : Kept done P one two)
    (single : one = none ∨ two = none) {i : Nat} {e : Ev} (at' : done[i]? = some e) (holds : P e) :
    ∃ j, one = some j ∧ j.val = i := by
  have no : two = none := single.elim kept.order id
  exact kept.sole no i e at' holds

theorem positions (run : validate.placement.positions siblings events s1 = ok (.Ok ())) :
    Single siblings s1 events.val := by
  unfold validate.placement.positions at run
  obtain ⟨r, group, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨m, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  have ⟨grouped, quiet⟩ : Grouped events.val m ∧ ∀ e ∈ events.val, e.kind ≠ .TxReady := by
    unfold validate.placement.by_packet at group
    obtain ⟨m0, new, group⟩ := bound group
    cases same new
    exact ⟨by_packet_loop events _ rfl ⟨by simp, by simp, by simp⟩ group, by simpa using by_packet_quiet events _ rfl group⟩
  obtain ⟨rest, whole, run⟩ := bound run
  have all : ∀ x ∈ m.entries, x ∈ rest.rest := by
    unfold alloc.collections.btree.map.BTreeMap.range at whole
    simp only [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, bind_ok] at whole
    obtain ⟨p, parts, whole⟩ := bound whole
    cases same whole
    exact fun x mem => (cut parts).2 x mem (by simp)
  have accepts := positions_loop rest.rest run
  -- The record of a packet that an event names.
  have record : ∀ a ∈ events.val, ∃ n, Sums events.val a.payload.val n ∧ Accepts siblings s1 events.val n := by
    intro a mem
    obtain ⟨x, inside, eq⟩ := grouped.covers a mem
    exact ⟨x.2, eq ▸ grouped.sums x inside, accepts x (all x inside)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, quiet⟩
  · intro k known a ma b mb ka kb same'
    obtain ⟨n, sums, fine⟩ := record a ma
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mb
    have ai := List.getElem?_eq_getElem hi
    have bj := List.getElem?_eq_getElem hj
    have alike {one two : Option Usize} {k : Kind} (kept : Kept events.val (Of events.val[i].payload.val k) one two)
        (single : one = none ∨ two = none) (ka : events.val[i].kind = k) (kb : events.val[j].kind = k) :
        events.val[i] = events.val[j] := by
      obtain ⟨u, hu, eu⟩ := kept.one single ai ⟨rfl, ka⟩
      obtain ⟨w, hw, ew⟩ := kept.one single bj ⟨same'.symm, kb⟩
      obtain rfl := Option.some.inj (hu.symm.trans hw)
      obtain rfl : i = j := eu.symm.trans ew
      rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl
    · exact alike sums.input fine.inputs ka kb
    · exact alike sums.completion fine.completions ka kb
    · exact alike sums.arrival fine.arrivals ka kb
    · exact alike sums.timer fine.timers ka kb
  · intro a ma b mb ka same'
    obtain ⟨n, sums, fine⟩ := record a ma
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    obtain ⟨u, hu, _⟩ := sums.input.one fine.inputs (List.getElem?_eq_getElem hi) ⟨rfl, ka⟩
    have quiet : n.other = none := fine.input.resolve_left (by simp [hu])
    exact sums.other quiet b mb same'.symm
  · intro a ma b mb ka same'
    obtain ⟨n, sums, fine⟩ := record a ma
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    obtain ⟨u, hu, _⟩ := sums.timer.one fine.timers (List.getElem?_eq_getElem hi) ⟨rfl, ka⟩
    exact sums.still (fine.live.resolve_left (by simp [hu])) b mb same'.symm
  · intro a ma b mb ka kb same'
    obtain ⟨n, sums, fine⟩ := record a ma
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mb
    obtain ⟨c, hc, ec⟩ := sums.completion.one fine.completions (List.getElem?_eq_getElem hi) ⟨rfl, ka⟩
    obtain ⟨d, hd, ed⟩ := sums.arrival.one fine.arrivals (List.getElem?_eq_getElem hj) ⟨same'.symm, kb⟩
    obtain ⟨d', hd', x, y, hx, hy, call⟩ := fine.pair c hc
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    rw [ec, List.getElem?_eq_getElem hi] at hx
    rw [ed, List.getElem?_eq_getElem hj] at hy
    rw [Option.some.inj hx, Option.some.inj hy]; exact call
  · intro a ma ka
    obtain ⟨n, sums, fine⟩ := record a ma
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
    obtain ⟨c, hc, _⟩ := sums.completion.one fine.completions (List.getElem?_eq_getElem hi) ⟨rfl, ka⟩
    obtain ⟨d, hd, _⟩ := fine.pair c hc
    obtain ⟨b, at', id, kind⟩ := sums.arrival.real d hd
    exact ⟨b, List.mem_of_getElem? at', kind, id⟩

end Accepts

end DispatchProof.Placed
