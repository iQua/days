import Proof.Adaptive.Ports
import Proof.Dispatch.Library

/-! # A busy port of a switch has exactly one completion

Under adaptive routing a switch can serve one packet at each of its ports. The validator checks its completions with
`placement::switch_service_events`. A completion names a packet and a node, and no port. So the port of a completion is
the port that serves its packet. -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime
open StoreProof (returned)
open DispatchProof (Library.split Library.place Library.found)

def completes : event.EventKind → Bool
  | .TxComplete => true
  | _ => false

/-- The completions among the events that node `n` waits for. -/
def completionsAt (events : List event.Event) (n : event.NodeId) : List event.Event :=
  events.filter fun e => completes e.kind && decide (e.target = n)

/-- The packets in service at the ports of a switch. -/
def busy (ss : image.SwitchState) : List event.PayloadId := ss.queues.val.filterMap (·.in_service)

abbrev Sent := alloc.collections.btree.map.BTreeMap event.PayloadId event.NodeId alloc.alloc.Global

private def look (m : Sent) (i : Nat) : Option event.NodeId := (m.entries.find? (·.1.val = i)).map (·.2)

private theorem inserted {m m' : Sent} {k : event.PayloadId} {v : event.NodeId} {o : Option event.NodeId}
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      event.PayloadId.Insts.CoreCmpOrd m k v = ok (o, m')) (i : Nat) :
    look m' i = if i = k.val then some v else look m i := by
  rcases Library.split k m.entries with ⟨split, absent⟩ | ⟨before, t, w, after, split, all, same, absent⟩
  · obtain ⟨rows, placed, found⟩ := Library.place k v m.entries absent
    simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, placed, bind_ok] at run
    obtain ⟨-, rfl⟩ : none = o ∧ (⟨rows⟩ : Sent) = m' := by simpa using run
    simp only [look, found]
    split <;> rfl
  · simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, bind_ok] at run
    obtain ⟨-, rfl⟩ : some w = o ∧ (⟨before ++ (t, v) :: after⟩ : Sent) = m' := by simpa using run
    simp only [look, all, List.find?_append, List.find?_cons, same]
    by_cases h : i = k.val
    · subst h
      have : before.find? (fun e => decide (e.1.val = k.val)) = none := by simpa [List.find?_eq_none] using absent
      simp [this]
    · simp [h, Ne.symm h]

/-- Each entry of the map is a completion among the events read so far. -/
private def Noted (done : List event.Event) (m : Sent) : Prop :=
  ∀ (p : event.PayloadId) n, look m p.val = some n → ∃ e ∈ completionsAt done n, e.payload = p

private theorem readSlice'' {α : Type} {v : Slice α} {i : Usize} {a : α} (h : Slice.index_usize v i = ok a) :
    v.val[i.val]? = some a := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at h
  split at h <;> simp_all

private theorem plus {a b c : Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this
  exact this.2.1

private theorem is_completion (k : event.EventKind) :
    event.EventKind.Insts.CoreCmpPartialEqEventKind.eq k .TxComplete = ok (completes k) := by
  cases k <;> simp [completes, event.EventKind.Insts.CoreCmpPartialEqEventKind.eq, event.EventKind.read_discriminant]

private theorem noted_loop (events : Slice event.Event) {last : Sent} (k : Nat) :
    ∀ (m : Sent) (i : Usize), events.val.length - i.val = k →
    validate.placement.completions_loop events m i = ok last → Noted (events.val.take i.val) m → Noted events.val last := by
  induction k with
  | zero =>
    intro m i gap run noted
    rw [validate.placement.completions_loop.eq_def] at run
    have out : ¬ i < Slice.len events := by
      intro inside
      have : i.val < events.val.length := inside
      omega
    simp only [out, ↓reduceIte, ok.injEq] at run
    subst run
    rwa [List.take_of_length_le (by omega)] at noted
  | succ k ih =>
    intro m i gap run noted
    rw [validate.placement.completions_loop.eq_def] at run
    have inside : i < Slice.len events := show i.val < events.val.length by omega
    simp only [inside, ↓reduceIte] at run
    obtain ⟨e, read, run⟩ := returned run
    obtain ⟨m', note, run⟩ := returned run
    obtain ⟨j, add, run⟩ := returned run
    have step : j.val = i.val + 1 := plus add
    refine ih m' j (by omega) run ?_
    rw [step, List.take_add_one, readSlice'' read]
    simp only [Option.toList_some]
    have grows {n f} (h : f ∈ completionsAt (events.val.take i.val) n) :
        f ∈ completionsAt (events.val.take i.val ++ [e]) n := by
      simp only [completionsAt, List.filter_append, List.mem_append]; exact .inl h
    unfold validate.placement.note_completion at note
    rw [is_completion] at note
    intro p n here
    cases kind : completes e.kind with
    | true =>
      simp only [kind, bind_ok, ↓reduceIte] at note
      obtain ⟨⟨o, m1⟩, insert, note⟩ := returned note
      obtain rfl : m1 = m' := by simpa using note
      rw [inserted insert] at here
      split at here
      · rename_i same
        exact ⟨e, by simp [completionsAt, kind, Option.some.inj here], (UScalar.eq_of_val_eq same).symm⟩
      · obtain ⟨f, mem, eq⟩ := noted p n here
        exact ⟨f, grows mem, eq⟩
    | false =>
      simp only [kind, bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at note
      subst note
      obtain ⟨f, mem, eq⟩ := noted p n here
      exact ⟨f, grows mem, eq⟩

private theorem noted {events : Slice event.Event} {sent : Sent}
    (run : validate.placement.completions events = ok sent) : Noted events.val sent := by
  unfold validate.placement.completions at run
  obtain ⟨m, new, run⟩ := returned run
  refine noted_loop events _ m 0#usize rfl run ?_
  intro p n here
  obtain rfl : (⟨[]⟩ : Sent) = m := by
    simpa [alloc.collections.btree.map.BTreeMapKVGlobal.new] using new
  simp [look] at here

/-! ## The counts -/

private def counted (events : List event.Event) (j : Nat) : List event.Event :=
  events.filter fun e => completes e.kind && decide ((UScalar.cast .Usize e.target : Usize).val = j)

/-- The counts of completions describe the events read so far. -/
private def Tallied (done : List event.Event) (v : List validate.placement.Service) : Prop :=
  ∀ j s, v[j]? = some s → s.completions.val = (counted done j).length

private theorem readVec'' {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) : v.val[i.val]? = some a := by
  cases at_i : v.val[i.val]? with
  | some b => rw [readVec at_i] at h; simpa using h
  | none =>
    have none' : v.slice.val[i.val]? = none := at_i
    simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, none'] at h

private theorem lent {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) :
    v.val[i.val]? = some a ∧ ∀ b, (back b).val = v.val.set i.val b := by
  by_cases small : i.val < v.val.length
  · rw [StoreProof.vindex_mut _ _ small] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.getElem?_eq_getElem small, fun b => by simp⟩
  · have none' : v.slice.val[i.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt small)
    simp [alloc.vec.Vec.index_mut, core.slice.index.Usize.index_mut, Slice.index_mut_usize, Slice.index_usize, none'] at h
    obtain ⟨_, bad, _⟩ := returned h
    simp at bad

private theorem tallied_loop (events : Slice event.Event) {last : alloc.vec.Vec validate.placement.Service} (k : Nat) :
    ∀ (v : alloc.vec.Vec validate.placement.Service) (i : Usize), events.val.length - i.val = k →
    validate.placement.services_loop events v i = ok last → Tallied (events.val.take i.val) v.val →
    Tallied events.val last.val := by
  induction k with
  | zero =>
    intro v i gap run tallied
    rw [validate.placement.services_loop.eq_def] at run
    have out : ¬ i < Slice.len events := by
      intro inside
      have : i.val < events.val.length := inside
      omega
    simp only [out, ↓reduceIte, ok.injEq] at run
    subst run
    rwa [List.take_of_length_le (by omega)] at tallied
  | succ k ih =>
    intro v i gap run tallied
    rw [validate.placement.services_loop.eq_def] at run
    have inside : i < Slice.len events := show i.val < events.val.length by omega
    simp only [inside, ↓reduceIte, lift, bind_ok] at run
    obtain ⟨e, read, run⟩ := returned run
    obtain ⟨v', write, run⟩ := returned run
    obtain ⟨j, add, run⟩ := returned run
    have step : j.val = i.val + 1 := plus add
    refine ih v' j (by omega) run ?_
    rw [step, List.take_add_one, readSlice'' read]
    simp only [Option.toList_some]
    -- An event of another kind changes no count.
    have skip (other : completes e.kind = false)
        (kept : ∀ (n : Nat) s, v'.val[n]? = some s → ∃ old, v.val[n]? = some old ∧ s.completions = old.completions) :
        Tallied (events.val.take i.val ++ [e]) v'.val := by
      intro n s here
      obtain ⟨old, was, same⟩ := kept n s here
      rw [same, tallied n old was]
      simp [counted, other]
    cases kind : e.kind with
    | TxReady =>
      simp only [kind] at write
      obtain ⟨⟨s, back⟩, take, write⟩ := returned write
      obtain ⟨r, _, write⟩ := returned write
      obtain ⟨was, put⟩ := lent take
      obtain rfl : back { s with ready := r } = v' := by simpa using write
      refine skip (by simp [kind, completes]) fun n s' here => ?_
      rw [put, List.getElem?_set] at here
      split at here
      · rename_i eq
        split at here
        · cases here; exact ⟨s, eq ▸ was, rfl⟩
        · cases here
      · exact ⟨s', here, rfl⟩
    | TxComplete =>
      simp only [kind] at write
      obtain ⟨⟨s, back⟩, take, write⟩ := returned write
      obtain ⟨c, more, write⟩ := returned write
      obtain ⟨⟨s1, back1⟩, again, write⟩ := returned write
      obtain ⟨was, put⟩ := lent take
      obtain ⟨now, put1⟩ := lent again
      have slot := (List.getElem?_eq_some_iff.mp was).1
      rw [put, List.getElem?_set_self slot] at now
      obtain rfl := Option.some.inj now
      obtain rfl : back1 { s with completions := c, payload := e.payload } = v' := by simpa using write
      intro n s' here
      rw [put1, put, List.set_set, List.getElem?_set] at here
      by_cases eq : (UScalar.cast .Usize e.target : Usize).val = n
      · simp only [eq, eq ▸ slot, ↓reduceIte, Option.some.injEq] at here
        subst here
        have old := tallied n s (eq ▸ was)
        have more := plus more
        have counts : (completes e.kind && decide ((UScalar.cast .Usize e.target : Usize).val = n)) = true := by
          rw [kind, decide_eq_true eq]; rfl
        unfold counted at old ⊢
        simp only [List.filter_append, List.length_append, List.filter_cons, counts, ↓reduceIte, List.filter_nil, ← old]
        exact more
      · simp only [eq, ↓reduceIte] at here
        have skips : (completes e.kind && decide ((UScalar.cast .Usize e.target : Usize).val = n)) = false := by
          rw [decide_eq_false eq, Bool.and_false]
        rw [tallied n s' here]
        simp only [counted, List.filter_append, List.filter_cons, skips, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.append_nil]
    | _ =>
      simp only [kind, ok.injEq] at write
      subst write
      exact skip (by simp [kind, completes]) fun n s here => ⟨s, here, rfl⟩

private theorem tallied {events : Slice event.Event} {n : Usize} {v : alloc.vec.Vec validate.placement.Service}
    (run : validate.placement.services events n = ok v) : Tallied events.val v.val := by
  unfold validate.placement.services at run
  obtain ⟨first, made, run⟩ := returned run
  obtain ⟨w, made', zero, _⟩ := success (alloc.vec.from_elem_global_spec
    validate.placement.Service.Insts.CoreCloneClone ⟨0#usize, 0#usize, 0#u64⟩ n rfl)
  obtain rfl : first = w := by simpa using made.symm.trans made'
  refine tallied_loop events _ first 0#usize rfl run ?_
  intro j s here
  rw [zero] at here
  rw [List.eq_of_mem_replicate (List.mem_of_getElem? here)]
  simp [counted]

/-! ## The ports -/

private theorem branched {A E : Type} {r : core.result.Result A E} {cf}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ a, r = .Ok a ∧ cf = .Continue a) ∨ ∃ e, r = .Err e ∧ cf = .Break (.Err e) := by
  cases r with
  | Ok a => exact .inl ⟨a, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run.symm⟩
  | Err e => exact .inr ⟨e, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run.symm⟩

private theorem every_port_loop {index : Usize} {owner : event.NodeId} {queues : Slice image.SwitchQueueState}
    {service : validate.placement.Service} {sent : Sent} (k : Nat) :
    ∀ (count slot : Usize), queues.val.length - slot.val = k →
    validate.placement.every_port_loop index owner queues service sent count slot = ok (.Ok ()) →
    service.completions.val = count.val + ((queues.val.drop slot.val).filterMap (·.in_service)).length ∧
      ∀ q ∈ queues.val.drop slot.val, q.tx_ready_pending = false ∧
        ∀ p, q.in_service = some p → look sent p.val = some owner := by
  induction k with
  | zero =>
    intro count slot gap run
    rw [validate.placement.every_port_loop.eq_def] at run
    have out : ¬ slot < Slice.len queues := by
      intro inside
      have : slot.val < queues.val.length := inside
      omega
    simp only [out, ↓reduceIte] at run
    rw [List.drop_eq_nil_of_le (by omega)]
    split at run
    · rename_i equal
      exact ⟨by simp [equal], by simp⟩
    · simp at run
  | succ k ih =>
    intro count slot gap run
    rw [validate.placement.every_port_loop.eq_def] at run
    have small : slot.val < queues.val.length := by omega
    have inside : slot < Slice.len queues := small
    simp only [inside, ↓reduceIte] at run
    obtain ⟨q, read, run⟩ := returned run
    obtain ⟨r, served, run⟩ := returned run
    have at_q := readSlice'' read
    obtain ⟨_, is_q⟩ := List.getElem?_eq_some_iff.mp at_q
    rw [List.drop_eq_getElem_cons small, is_q]
    obtain ⟨cf, branch, run⟩ := returned run
    rcases branched branch with ⟨n, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨count', more, run⟩ := returned run
    obtain ⟨slot', add, run⟩ := returned run
    have step : slot'.val = slot.val + 1 := plus add
    obtain ⟨total, rest⟩ := ih count' slot' (by omega) run
    rw [step] at total rest
    rw [plus more] at total
    unfold validate.placement.served at served
    cases ready : q.tx_ready_pending with
    | true => simp [ready] at served
    | false =>
    simp only [ready, Bool.false_eq_true, ↓reduceIte] at served
    cases serving : q.in_service with
    | none =>
      simp only [serving, ok.injEq, core.result.Result.Ok.injEq] at served
      subst served
      refine ⟨by simpa [List.filterMap_cons, serving] using total, ?_⟩
      intro q' mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨ready, by simp [serving]⟩
      · exact rest q' mem
    | some p =>
      simp only [serving] at served
      obtain ⟨o, get, served⟩ := returned served
      have get' : Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp p sent.entries = ok o := get
      rw [Library.found, ok.injEq] at get'
      cases o with
      | none => simp at served
      | some node =>
      simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok, decide_eq_true_eq] at served
      by_cases mine : node = owner
      · subst mine
        obtain rfl : 1#usize = n := by simpa using served
        refine ⟨?_, ?_⟩
        · rw [List.filterMap_cons, serving, List.length_cons, total]
          simp only [UScalar.ofNatCore_val_eq]
          omega
        · intro q' mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨ready, fun p' same => by rw [serving] at same; cases same; exact get'⟩
          · exact rest q' mem
      · simp [mine] at served

private theorem is_switch (k : model.NodeKind) : model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq k .Switch =
    ok (match k with | .Switch => true | .Host => false) := by
  cases k <;> simp [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq, model.NodeKind.read_discriminant]

private theorem ports_loop {nodes : Slice image.NodeDescriptor} {switches : Slice image.SwitchState}
    {services : alloc.vec.Vec validate.placement.Service} {sent : Sent} (k : Nat) :
    ∀ (i : Usize), nodes.val.length - i.val = k →
    validate.placement.switch_service_events_loop nodes switches services sent i = ok (.Ok ()) →
    ∀ j ≥ i.val, ∀ n, nodes.val[j]? = some n → n.kind = .Switch → ∃ ss s, switches.val[n.state_slot.val]? = some ss ∧
      services.val[j]? = some s ∧ s.completions.val = (busy ss).length ∧
      ∀ q ∈ ss.queues.val, q.tx_ready_pending = false ∧ ∀ p, q.in_service = some p → look sent p.val = some n.id := by
  induction k with
  | zero =>
    intro i gap run j low n here
    have := (List.getElem?_eq_some_iff.mp here).1
    omega
  | succ k ih =>
    intro i gap run j low n here kind
    rw [validate.placement.switch_service_events_loop.eq_def] at run
    have inside : i < Slice.len nodes := show i.val < nodes.val.length by omega
    simp only [inside, ↓reduceIte] at run
    obtain ⟨d, read, run⟩ := returned run
    have at_i := readSlice'' read
    cases is : d.kind with
    | Host =>
      simp only [is_switch, is, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨i', add, run⟩ := returned run
      have step : i'.val = i.val + 1 := plus add
      rcases Nat.eq_or_lt_of_le low with rfl | above
      · cases at_i.symm.trans here
        exact nomatch is.symm.trans kind
      · exact ih i' (by omega) run j (by omega) n here kind
    | Switch =>
      simp only [is_switch, is, bind_ok, ↓reduceIte, lift] at run
      obtain ⟨ss, state, run⟩ := returned run
      obtain ⟨s, count, run⟩ := returned run
      obtain ⟨r, port, run⟩ := returned run
      obtain ⟨cf, branch, run⟩ := returned run
      rcases branched branch with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨i', add, run⟩ := returned run
      have step : i'.val = i.val + 1 := plus add
      rcases Nat.eq_or_lt_of_le low with rfl | above
      · cases at_i.symm.trans here
        have at_s := readSlice'' state
        rw [StoreProof.cast_u32] at at_s
        obtain ⟨total, all⟩ := every_port_loop _ 0#usize 0#usize rfl port
        exact ⟨ss, s, at_s, readVec'' count, by simpa [busy, viewVec] using total, by simpa [viewVec] using all⟩
      · exact ih i' (by omega) run j (by omega) n here kind

/-! ## The result -/

/-- **The completions of a switch are those of the packets that it serves, one for each**, from a successful
`placement::switch_service_events`. No wakeup is pending. `apart`: no packet is served at two ports of the switch
(`ownership::unique_payloads`). `dense` and `declared` are checks of `validate/structure.rs`. -/
theorem completions_ports {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {events : Slice event.Event}
    (run : validate.placement.switch_service_events nodes hosts switches events = ok (.Ok ()))
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), nodes.val[i]? = some d → d.id.val = i)
    (declared : ∀ e ∈ events.val, e.target.val < nodes.val.length)
    {n : image.NodeDescriptor} (mem : n ∈ nodes.val) (kind : n.kind = .Switch) {ss : image.SwitchState}
    (state : switches.val[n.state_slot.val]? = some ss) (apart : (busy ss).Nodup) :
    ((completionsAt events.val n.id).map (·.payload)).Perm (busy ss) ∧ ∀ q ∈ ss.queues.val, q.tx_ready_pending = false := by
  unfold validate.placement.switch_service_events at run
  simp only at run
  obtain ⟨v, count, run⟩ := returned run
  obtain ⟨r, _, run⟩ := returned run
  obtain ⟨cf, branch, run⟩ := returned run
  rcases branched branch with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨sent, note, run⟩ := returned run
  obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s', s, at_s, at_v, size, ports⟩ := ports_loop _ 0#usize rfl run j (Nat.zero_le _) n here kind
  cases state.symm.trans at_s
  have same : counted events.val j = completionsAt events.val n.id := by
    unfold counted completionsAt
    refine List.filter_congr fun e inside => ?_
    have small := declared e inside
    have cast : (UScalar.cast .Usize e.target : Usize).val = e.target.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := nodes.len.hBounds
      have len : nodes.len.val = nodes.val.length := by simp
      simp only [UScalarTy.Usize_numBits_eq] at this ⊢
      omega
    simp only [cast, UScalar.eq_equiv, dense j n here]
  have total : (completionsAt events.val n.id).length = (busy ss).length := by
    rw [← same, ← tallied count j s at_v, size]
  refine ⟨?_, fun q inside => (ports q inside).1⟩
  have within : busy ss ⊆ (completionsAt events.val n.id).map (·.payload) := by
    intro p serves
    obtain ⟨q, inside, serving⟩ := List.mem_filterMap.mp serves
    obtain ⟨e, waits, eq⟩ := noted note p n.id ((ports q inside).2 p serving)
    exact List.mem_map.mpr ⟨e, waits, eq⟩
  exact ((List.subperm_of_subset apart within).perm_of_length_le (by simp [total])).symm

/-- **A busy port has exactly one completion**, and the packet of a completion is served at exactly one port, so **an
idle port has none**. -/
theorem port_completions {ss : image.SwitchState} {events : List event.Event} {n : event.NodeId}
    (perm : ((completionsAt events n).map (·.payload)).Perm (busy ss)) (apart : (busy ss).Nodup) :
    (∀ q ∈ ss.queues.val, ∀ p, q.in_service = some p → ∃ e, (completionsAt events n).filter (·.payload = p) = [e]) ∧
    ∀ e ∈ completionsAt events n, ∃! i : Nat, (ss.queues.val[i]?).bind image.SwitchQueueState.in_service = some e.payload := by
  have once : ((completionsAt events n).map (·.payload)).Nodup := perm.nodup_iff.mpr apart
  constructor
  · intro q inside p serving
    have serves : p ∈ (completionsAt events n).map (·.payload) :=
      perm.mem_iff.mpr (List.mem_filterMap.mpr ⟨q, inside, serving⟩)
    have one : (((completionsAt events n).filter (·.payload = p)).map (·.payload)).length = 1 := by
      rw [show ((completionsAt events n).filter (·.payload = p)).map (·.payload) =
        ((completionsAt events n).map (·.payload)).filter (· = p) by rw [List.filter_map]; rfl]
      rw [← List.countP_eq_length_filter]
      simpa [List.count, beq_eq_decide] using List.count_eq_one_of_mem once serves
    exact List.length_eq_one_iff.mp (by simpa using one)
  · intro e waits
    obtain ⟨q, inside, serving⟩ := List.mem_filterMap.mp (perm.mem_iff.mp (List.mem_map_of_mem waits))
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp inside
    refine ⟨i, by simp [here, serving], ?_⟩
    intro j there
    obtain ⟨q', at_j, serving'⟩ := Option.bind_eq_some_iff.mp there
    -- Two ports with one packet would make the list of served packets repeat it.
    have pairs : ss.queues.val.Pairwise fun a b => ∀ p, a.in_service = some p → b.in_service ≠ some p := by
      have := List.pairwise_filterMap.mp apart
      exact this.imp fun h p a b => h p a p b rfl
    have order {a b : Nat} {x y : image.SwitchQueueState} (lt : a < b) (at_a : ss.queues.val[a]? = some x)
        (at_b : ss.queues.val[b]? = some y) (sx : x.in_service = some e.payload) (sy : y.in_service = some e.payload) :
        False := by
      obtain ⟨la, rfl⟩ := List.getElem?_eq_some_iff.mp at_a
      obtain ⟨lb, rfl⟩ := List.getElem?_eq_some_iff.mp at_b
      exact List.pairwise_iff_getElem.mp pairs a b la lb lt _ sx sy
    rcases Nat.lt_trichotomy i j with lt | eq | lt
    · exact (order lt here at_j serving serving').elim
    · exact eq.symm
    · exact (order lt at_j here serving' serving).elim

end AdaptiveProof
