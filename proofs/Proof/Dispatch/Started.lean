import Proof.Dispatch.Start
import Proof.Dispatch.Cloned
import Proof.Tcp.Image

/-! # The constructors build the state of `Start.lean`

Partial correctness: each theorem starts from a successful return. An image
that lists a payload twice, or a port that sends an unknown packet, makes the
constructor fail, so the returned state has neither. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime StoreProof

abbrev Store := packet_store.PacketStore scalar.ResidentPacket

/-! ## Loop steps -/

theorem bound {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => cases e; simp at h
  | div => simp at h

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem next {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 := by
  by_cases fits : i.val + 1 ≤ Usize.max
  · obtain ⟨k, step, val⟩ := succ_usize i fits
    cases same (run.symm.trans step); exact val
  · have := UScalar.add_equiv i 1#usize
    rw [run] at this
    simpa using this.2.1

theorem slice_at {α : Type} {s : Slice α} {i : Usize} {a : α} (run : Slice.index_usize s i = ok a) :
    s.val[i.val]? = some a := by
  unfold Slice.index_usize at run
  cases h : s.val[i.val]? <;> simp_all

theorem vec_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) :
    v.val[i.val]? = some a := by
  by_cases h : i.val < v.val.length
  · rw [vindex v i h] at run; cases same run; exact List.getElem?_eq_getElem h
  · simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.not_lt.mp h)] at run

theorem drop_at {α : Type} {l : List α} {i : Nat} {a : α} (at' : l[i]? = some a) :
    l.drop i = a :: l.drop (i + 1) := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact List.drop_eq_getElem_cons h

/-- `?` on a `Result`: the continuing branch. -/
theorem carried {T E : Type} {r : core.result.Result T E} {b}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok b) :
    (∃ t, r = .Ok t ∧ b = .Continue t) ∨ ∃ e, r = .Err e ∧ b = .Break (.Err e) := by
  cases r with
  | Ok t => exact .inl ⟨t, rfl, (same run).symm⟩
  | Err e => exact .inr ⟨e, rfl, (same run).symm⟩

/-! ## The packet table -/

/-- The table of `initial`, with the store's invariant and size. -/
structure Table' (packets : List Packet) (sends : List event.PayloadId) (t : Store) : Prop where
  inv : StoreInv payloadOf t
  view : specOf storeView t = initial packets sends
  size : storeSize t ≤ packets.length
  distinct : (packets.map (·.id.val)).Nodup
  resident : ∀ p ∈ sends, p ∈ packets.map (·.id)

theorem lookup_iff {packets : List Packet} {sends : List event.PayloadId} {p : Nat} :
    initial packets sends p = none ↔ p ∉ packets.map (·.id.val) := by
  simp [initial, List.find?_eq_none]

theorem Table'.new : Table' [] [] (.Small (alloc.vec.Vec.new _)) where
  inv := by simp [StoreInv, Distinct]
  view := by funext p; simp [specOf, new_store.2, StoreSpec.Map.empty, initial]
  size := by simp [storeSize]
  distinct := by simp
  resident := by simp

theorem room {t : Store} (small : storeSize t < 2 ^ 30) : storeRoom t := by
  cases t <;> simp_all [storeRoom, storeSize]

theorem size_start {t t' : Store} {node : event.NodeId} {payload : event.PayloadId}
    {r : core.result.Result Packet scalar.ExecutionError} (inv : StoreInv payloadOf t)
    (run : scalar.residency.start shippedStore t node payload = ok (r, t')) :
    storeSize t' = storeSize t := by
  unfold scalar.residency.start at run
  obtain ⟨⟨o, back⟩, get, run⟩ := bound run
  obtain ⟨back', get', absent, written⟩ := packet_store_ops.get_mut t payload inv
  cases same (get.symm.trans get')
  have sized := shipped_sized.get_mut t payload inv _ _ get
  cases seen : storeView t payload.val with
  | none =>
    simp only [seen] at run
    cases same run; rw [absent seen]
  | some e =>
    have key : e.descriptor.id = payload :=
      UScalar.eq_of_val_eq (packet_store_ops.keys t inv _ _ seen)
    have keep (f : scalar.ResidentPacket) (id : f.descriptor.id = payload) :
        storeSize (back (some f)) = storeSize t := sized f id (by simp [seen])
    simp only [seen] at run
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | none =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      rw [← run.2]; exact keep _ key
    | some z =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      rw [← run.2]; exact keep _ key

/-- One more transmission of a packet the table holds. -/
theorem Table'.start {packets : List Packet} {sends : List event.PayloadId} {t t' : Store}
    {node : event.NodeId} {payload : event.PayloadId} {d : Packet} (h : Table' packets sends t)
    (run : scalar.residency.start shippedStore t node payload = ok (.Ok d, t')) :
    Table' packets (sends ++ [payload]) t' := by
  have spec := shipped_start t h.inv node payload
  have size := size_start h.inv run
  unfold StoreSpec.start at spec
  rw [h.view] at spec
  cases seen : initial packets sends payload.val with
  | none =>
    simp only [seen, Refines] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (run.symm.trans ran)
  | some e =>
    simp only [seen] at spec
    split at spec
    · obtain ⟨_, ran, _⟩ := spec
      cases same (run.symm.trans ran)
    · obtain ⟨u, ran, inv, view⟩ := spec
      cases same (run.symm.trans ran)
      have here : payload ∈ packets.map (·.id) := by
        by_contra absent
        have none' : initial packets sends payload.val = none := lookup_iff.mpr fun mem => by
          obtain ⟨d, inside, eq⟩ := List.mem_map.mp mem
          exact absent (List.mem_map.mpr ⟨d, inside, UScalar.eq_of_val_eq eq⟩)
        rw [none'] at seen; cases seen
      refine ⟨inv, ?_, size ▸ h.size, h.distinct, ?_⟩
      · rw [view]
        funext p
        simp only [initial, Option.map_eq_some_iff] at seen
        obtain ⟨d, found, rfl⟩ := seen
        by_cases eq : p = payload.val
        · subst eq
          simp [StoreSpec.Map.put, initial, found, QueueSpec.Resident.start, List.count_append]
        · simp [StoreSpec.Map.put, initial, eq, List.count_append, Ne.symm eq]
      · intro p mem
        rcases List.mem_append.mp mem with old | new
        · exact h.resident p old
        · rw [List.mem_singleton.mp new]; exact here

/-- One more packet. A payload the table holds already is an error. -/
theorem Table'.load {packets : List Packet} {t t' : Store} {d : Packet} (h : Table' packets [] t)
    (small : packets.length < 2 ^ 30) (run : scalar.load_packet t d = ok (.Ok (), t')) :
    Table' (packets ++ [d]) [] t' := by
  have fits : storeRoom t := room (h.size.trans_lt small)
  unfold scalar.load_packet at run
  obtain ⟨⟨o, u⟩, put, run⟩ := bound run
  obtain ⟨u', ran, inv, view⟩ := packet_store_ops.insert t
    { descriptor := d, source_time_ns := none, transmitters := 0#u64, terminal := false } h.inv
    fun _ => fits
  have size := shipped_sized.insert t _ h.inv (fun _ => fits) _ _ put
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (put.symm.trans ran))
  cases held : storeView t d.id.val with
  | some e => simp [held, core.option.Option.is_some] at run
  | none =>
    simp [held, core.option.Option.is_some] at run
    subst run
    have fresh : d.id.val ∉ packets.map (·.id.val) := by
      apply lookup_iff.mp
      rw [← h.view]; simp [specOf, held]
    refine ⟨inv, ?_, ?_, ?_, by simp⟩
    · rw [spec_put t _ _ _ view, h.view]
      funext p
      by_cases eq : p = d.id.val
      · subst eq
        have : packets.find? (fun e => e.id.val = d.id.val) = none :=
          List.find?_eq_none.mpr fun e mem => by
            simpa using fun eq => fresh (List.mem_map.mpr ⟨e, mem, eq⟩)
        simp [StoreSpec.Map.put, initial, List.find?_append, this, entryOf]
      · simp [StoreSpec.Map.put, initial, List.find?_append, eq, Ne.symm eq]
    · have := h.size; simp; omega
    · rw [List.map_append, List.nodup_append]
      exact ⟨h.distinct, by simp,
        by simpa using fun a mem eq => fresh (by simpa [← eq] using ⟨a, mem, rfl⟩)⟩

/-! ## Transmissions in progress -/

theorem hosts_loop {node : event.NodeId} {hosts : Slice image.HostState} {packets : List Packet} :
    ∀ (n : Nat) {i : Usize} {sends : List event.PayloadId} {t t' : Store},
      hosts.val.length - i.val = n → Table' packets sends t →
      scalar.start_hosts_loop t node hosts i = ok (.Ok (), t') →
      Table' packets (sends ++ hostSends (hosts.val.drop i.val)) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i sends t t' left h run
    rw [scalar.start_hosts_loop] at run
    by_cases more : i < Slice.len hosts
    · have inside : i.val < hosts.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨host, read, run⟩ := bound run
      rw [drop_at (slice_at read)]
      cases busy : host.in_service with
      | none =>
        simp only [busy] at run
        obtain ⟨j, step, run⟩ := bound run
        have at' := next step
        have := ih _ (by omega) rfl h run
        simpa [hostSends, busy, at'] using this
      | some payload =>
        simp only [busy] at run
        obtain ⟨⟨r, u⟩, ran, run⟩ := bound run
        obtain ⟨b, branch, run⟩ := bound run
        rcases carried branch with ⟨d, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨j, step, run⟩ := bound run
          have at' := next step
          have := ih _ (by omega) rfl (h.start ran) run
          simpa [hostSends, busy, at'] using this
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    · have past : hosts.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past, hostSends] using h

theorem queues_loop {node : event.NodeId} {queues : Slice image.SwitchQueueState}
    {packets : List Packet} :
    ∀ (n : Nat) {i : Usize} {sends : List event.PayloadId} {t t' : Store},
      queues.val.length - i.val = n → Table' packets sends t →
      scalar.start_queues_loop t node queues i = ok (.Ok (), t') →
      Table' packets (sends ++ (queues.val.drop i.val).filterMap (·.in_service)) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i sends t t' left h run
    rw [scalar.start_queues_loop] at run
    by_cases more : i < Slice.len queues
    · have inside : i.val < queues.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨queue, read, run⟩ := bound run
      rw [drop_at (slice_at read)]
      cases busy : queue.in_service with
      | none =>
        simp only [busy] at run
        obtain ⟨j, step, run⟩ := bound run
        have at' := next step
        have := ih _ (by omega) rfl h run
        simpa [busy, at'] using this
      | some payload =>
        simp only [busy] at run
        obtain ⟨⟨r, u⟩, ran, run⟩ := bound run
        obtain ⟨b, branch, run⟩ := bound run
        rcases carried branch with ⟨d, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨j, step, run⟩ := bound run
          have at' := next step
          have := ih _ (by omega) rfl (h.start ran) run
          simpa [busy, at'] using this
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    · have past : queues.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

theorem switches_loop {node : event.NodeId} {switches : Slice image.SwitchState}
    {packets : List Packet} :
    ∀ (n : Nat) {i : Usize} {sends : List event.PayloadId} {t t' : Store},
      switches.val.length - i.val = n → Table' packets sends t →
      scalar.start_switches_loop t node switches i = ok (.Ok (), t') →
      Table' packets (sends ++ switchSends (switches.val.drop i.val)) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i sends t t' left h run
    rw [scalar.start_switches_loop] at run
    by_cases more : i < Slice.len switches
    · have inside : i.val < switches.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨state, read, run⟩ := bound run
      rw [drop_at (slice_at read)]
      obtain ⟨⟨r, u⟩, ran, run⟩ := bound run
      obtain ⟨b, branch, run⟩ := bound run
      rcases carried branch with ⟨d, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · obtain ⟨j, step, run⟩ := bound run
        have at' := next step
        have one := queues_loop _ rfl h ran
        have := ih _ (by omega) rfl one run
        simpa [switchSends, at', alloc.vec.Vec.deref] using this
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    · have past : switches.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past, switchSends] using h

/-! ## The payloads on a wire -/

abbrev markInst := event.PayloadId.Insts.Days_executorPacket_storeResident
abbrev markCopy := event.PayloadId.Insts.CoreMarkerCopy

/-- The set holds exactly the payloads of `l`. -/
structure Marks (l : List event.PayloadId) (t : packet_store.PacketStore event.PayloadId) : Prop where
  inv : StoreInv (V := event.PayloadId) id t
  view : ∀ p : event.PayloadId, storeMap (V := event.PayloadId) id t p.val ≠ none ↔ p ∈ l
  size : storeSize t ≤ l.length

theorem mark_reads : Reads (V := event.PayloadId) markInst id := fun _ => rfl

theorem Marks.new : Marks [] (.Small (alloc.vec.Vec.new _)) where
  inv := by simp [StoreInv, Distinct]
  view := by simp [storeMap, StoreProof.lookup]
  size := by simp [storeSize]

theorem Marks.contains {l : List event.PayloadId} {t : packet_store.PacketStore event.PayloadId}
    (h : Marks l t) {p : event.PayloadId} {b : Bool}
    (run : packet_store.PacketStore.contains_key markInst markCopy t p = ok b) :
    b = decide (p ∈ l) := by
  unfold packet_store.PacketStore.contains_key at run
  rw [store_get markInst markCopy (V := event.PayloadId) id mark_reads t h.inv p] at run
  have held := h.view p
  simp only [bind_ok, ok.injEq] at run
  subst run
  cases seen : storeMap (V := event.PayloadId) id t p.val <;> simp_all [core.option.Option.is_some]

theorem Marks.insert {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId}
    (h : Marks l t) {p : event.PayloadId} {o : Option event.PayloadId} (small : l.length < 2 ^ 30)
    (run : packet_store.PacketStore.insert markInst markCopy t p = ok (o, t')) :
    Marks (l ++ [p]) t' := by
  have fits : Room t := by
    have := h.size.trans_lt small
    cases t <;> simp_all [Room, storeSize]
  obtain ⟨u, ran, inv, view, size⟩ :=
    store_insert markInst markCopy (V := event.PayloadId) id mark_reads t h.inv p fun _ => fits
  cases same (run.symm.trans ran)
  refine ⟨inv, fun q => ?_, ?_⟩
  · rw [view, List.mem_append, ← h.view q]
    by_cases eq : q = p
    · subst eq; simp [StoreSpec.Map.put]
    · have : q.val ≠ p.val := fun v => eq (UScalar.eq_of_val_eq v)
      simp [StoreSpec.Map.put, eq, this]
  · have := h.size; simp; omega

theorem place_left {s : Slice event.PayloadId} :
    ∀ (n : Nat) {i : Usize} {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId},
      s.val.length - i.val = n → Marks l t → (l ++ s.val.drop i.val).length ≤ 2 ^ 30 →
      scalar.place_payloads_loop0 t s i = ok t' → Marks (l ++ s.val.drop i.val) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l t t' left h small run
    rw [scalar.place_payloads_loop0] at run
    by_cases more : i < Slice.len s
    · have inside : i.val < s.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨p, read, run⟩ := bound run
      obtain ⟨⟨o, u⟩, put, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [drop_at (slice_at read)] at small ⊢
      have one := h.insert (by simp at small; omega) put
      have := ih _ (by omega) rfl one (by simpa [at'] using small) run
      simpa [at'] using this
    · have past : s.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

theorem place_right {s : Slice event.PayloadId} :
    ∀ (n : Nat) {i : Usize} {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId},
      s.val.length - i.val = n → Marks l t → (l ++ s.val.drop i.val).length ≤ 2 ^ 30 →
      scalar.place_payloads_loop1 t s i = ok t' → Marks (l ++ s.val.drop i.val) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l t t' left h small run
    rw [scalar.place_payloads_loop1] at run
    by_cases more : i < Slice.len s
    · have inside : i.val < s.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨p, read, run⟩ := bound run
      obtain ⟨⟨o, u⟩, put, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [drop_at (slice_at read)] at small ⊢
      have one := h.insert (by simp at small; omega) put
      have := ih _ (by omega) rfl one (by simpa [at'] using small) run
      simpa [at'] using this
    · have past : s.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

/-- One egress port. -/
theorem place {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {left right : Slice event.PayloadId} {busy : Option event.PayloadId}
    {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId} (h : Marks l t)
    (cut : alloc.collections.vec_deque.VecDeque.as_slices q = ok (left, right))
    (small : (l ++ port q.contents busy).length ≤ 2 ^ 30)
    (run : scalar.place_payloads t (left, right) busy = ok t') :
    Marks (l ++ port q.contents busy) t' := by
  have whole : q.contents = left.val ++ right.val := by
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same cut)
      simp [Slice.from_val]
    · simp at cut
  unfold scalar.place_payloads at run
  obtain ⟨u, first, run⟩ := bound run
  obtain ⟨v, second, run⟩ := bound run
  simp only [port, whole, List.length_append] at small ⊢
  have a := place_left _ rfl h (by simp; omega) first
  have b := place_right _ rfl a (by simp; omega) second
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at b
  cases busy with
  | none => cases same run; simpa using b
  | some p =>
    obtain ⟨⟨o, w⟩, put, run⟩ := bound run
    cases same run
    simpa using b.insert (by simp at small ⊢; omega) put

theorem arrivals_loop {im : Image} {hs : alloc.vec.Vec image.HostState}
    {ss : alloc.vec.Vec image.SwitchState} :
    ∀ (n : Nat) {i : Usize} {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId},
      im.initial_events.val.length - i.val = n → Marks l t →
      (l ++ arriving (im.initial_events.val.drop i.val)).length ≤ 2 ^ 30 →
      scalar.tcp_wire_payloads_loop0 im t i = ok (hs, ss, t') →
      hs = im.host_states ∧ ss = im.switch_states ∧
        Marks (l ++ arriving (im.initial_events.val.drop i.val)) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l t t' left h small run
    rw [scalar.tcp_wire_payloads_loop0] at run
    by_cases more : i < alloc.vec.Vec.len im.initial_events
    · have inside : i.val < im.initial_events.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨e, read, run⟩ := bound run
      obtain ⟨u, mark, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [drop_at (vec_at read)] at small ⊢
      have one : Marks (l ++ arriving [e]) u := by
        cases kind : e.kind <;> simp only [kind] at mark <;>
          first
          | (cases same mark; simpa [arriving, kind] using h)
          | (obtain ⟨⟨o, w⟩, put, mark⟩ := bound mark
             cases same mark
             have : l.length < 2 ^ 30 := by simp [arriving, kind] at small; omega
             simpa [arriving, kind] using h.insert this put)
      have split' : arriving (e :: im.initial_events.val.drop (i.val + 1)) =
          arriving [e] ++ arriving (im.initial_events.val.drop (i.val + 1)) := by
        simp only [arriving, ← List.filterMap_append, List.singleton_append]
      rw [split', ← List.append_assoc] at small ⊢
      have := ih _ (by omega) rfl one (by simpa [at'] using small) run
      simpa [at'] using this
    · have past : im.initial_events.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      refine ⟨rfl, rfl, ?_⟩
      simpa [List.drop_eq_nil_of_le past, arriving] using h

theorem host_ports {v : alloc.vec.Vec image.HostState} :
    ∀ (n : Nat) {i : Usize} {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId},
      v.val.length - i.val = n → Marks l t →
      (l ++ (v.val.drop i.val).flatMap hostWire).length ≤ 2 ^ 30 →
      scalar.tcp_wire_payloads_loop1 v t i = ok t' →
      Marks (l ++ (v.val.drop i.val).flatMap hostWire) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l t t' left h small run
    rw [scalar.tcp_wire_payloads_loop1] at run
    by_cases more : i < alloc.vec.Vec.len v
    · have inside : i.val < v.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨host, read, run⟩ := bound run
      obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
      obtain ⟨u, mark, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [drop_at (vec_at read), List.flatMap_cons, ← List.append_assoc] at small ⊢
      have one := place h cut (by simp [hostWire] at small ⊢; omega) mark
      have := ih _ (by omega) rfl one (by simpa [at', hostWire] using small) run
      simpa [at', hostWire] using this
    · have past : v.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

theorem queue_ports {v : alloc.vec.Vec image.SwitchQueueState} :
    ∀ (n : Nat) {i : Usize} {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId},
      v.val.length - i.val = n → Marks l t →
      (l ++ (v.val.drop i.val).flatMap fun q => port q.queue.contents q.in_service).length ≤ 2 ^ 30 →
      scalar.tcp_wire_payloads_loop2_loop0 t v i = ok t' →
      Marks (l ++ (v.val.drop i.val).flatMap fun q => port q.queue.contents q.in_service) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l t t' left h small run
    rw [scalar.tcp_wire_payloads_loop2_loop0] at run
    by_cases more : i < alloc.vec.Vec.len v
    · have inside : i.val < v.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨queue, read, run⟩ := bound run
      obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
      obtain ⟨u, mark, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [drop_at (vec_at read), List.flatMap_cons, ← List.append_assoc] at small ⊢
      have one := place h cut (by simp at small ⊢; omega) mark
      have := ih _ (by omega) rfl one (by simpa [at'] using small) run
      simpa [at'] using this
    · have past : v.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

theorem switch_ports {v : alloc.vec.Vec image.SwitchState} :
    ∀ (n : Nat) {i : Usize} {l : List event.PayloadId} {t t' : packet_store.PacketStore event.PayloadId},
      v.val.length - i.val = n → Marks l t →
      (l ++ (v.val.drop i.val).flatMap switchWire).length ≤ 2 ^ 30 →
      scalar.tcp_wire_payloads_loop2 v t i = ok t' →
      Marks (l ++ (v.val.drop i.val).flatMap switchWire) t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l t t' left h small run
    rw [scalar.tcp_wire_payloads_loop2] at run
    by_cases more : i < alloc.vec.Vec.len v
    · have inside : i.val < v.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨state, read, run⟩ := bound run
      obtain ⟨u, mark, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [drop_at (vec_at read), List.flatMap_cons, ← List.append_assoc] at small ⊢
      have one := queue_ports _ rfl h (by simp [switchWire] at small ⊢; omega) mark
      have := ih _ (by omega) rfl one (by simpa [at', switchWire] using small) run
      simpa [at', switchWire] using this
    · have past : v.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

/-- `tcp_wire_payloads` collects exactly the placed payloads. -/
theorem wire_payloads {im : Image} {t : packet_store.PacketStore event.PayloadId}
    (small : (placed im).length ≤ 2 ^ 30) (run : scalar.tcp_wire_payloads im = ok t) :
    Marks (placed im) t := by
  unfold scalar.tcp_wire_payloads at run
  obtain ⟨a, new, run⟩ := bound run
  obtain ⟨⟨hs, ss, b⟩, first, run⟩ := bound run
  replace run : (do
      let live2 ← scalar.tcp_wire_payloads_loop1 hs b 0#usize
      scalar.tcp_wire_payloads_loop2 ss live2 0#usize) = ok t := run
  obtain ⟨c, second, third⟩ := bound run
  have start : a = .Small (alloc.vec.Vec.new _) := (same new).symm
  subst start
  simp only [placed, List.length_append] at small
  have zero : (0#usize : Usize).val = 0 := by simp
  obtain ⟨rfl, rfl, one⟩ := arrivals_loop _ rfl Marks.new
    (by simp only [zero, List.drop_zero, List.nil_append]; omega) first
  have two := host_ports _ rfl one
    (by simp only [zero, List.drop_zero, List.nil_append, List.length_append]; omega) second
  have three := switch_ports _ rfl two
    (by simp only [zero, List.drop_zero, List.nil_append, List.length_append]; omega) third
  simpa [placed] using three

/-! ## The imported packets -/

theorem has_tcp {packets : Slice Packet} :
    ∀ (n : Nat) {i : Usize} {b : Bool}, packets.val.length - i.val = n →
      scalar.has_tcp_data_loop packets i = ok b →
      b = false → ∀ d ∈ packets.val.drop i.val, isTcpData d = false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i b left run none'
    subst none'
    rw [scalar.has_tcp_data_loop] at run
    by_cases more : i < Slice.len packets
    · have inside : i.val < packets.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨d, read, run⟩ := bound run
      rw [drop_at (slice_at read)]
      obtain ⟨tcp, choose, run⟩ := bound run
      obtain rfl : tcp = isTcpData d := by
        unfold isTcpData
        revert choose
        cases d.kind <;> (intro choose; exact (same choose).symm)
      cases plain : isTcpData d with
      | true => simp [plain] at run
      | false =>
      simp only [plain, Bool.false_eq_true, ite_false] at run
      obtain ⟨j, step, rest⟩ := bound run
      have at' := next step
      have tail := ih _ (by omega) rfl rest rfl
      intro e mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact plain
      · exact tail e (by rw [at']; exact mem)
    · have past : packets.val.length ≤ i.val := by simpa using more
      simp [List.drop_eq_nil_of_le past]

theorem import_loop {im : Image} {live : packet_store.PacketStore event.PayloadId}
    (keep : Packet → Bool)
    (known : ∀ d ∈ im.initial_packets.val, isTcpData d = false → keep d = true)
    (asked : ∀ d ∈ im.initial_packets.val, isTcpData d = true → ∀ b,
      packet_store.PacketStore.contains_key markInst markCopy live d.id = ok b → keep d = b) :
    ∀ (n : Nat) {i : Usize} {packets : List Packet} {t t' : Store},
      im.initial_packets.val.length - i.val = n → Table' packets [] t →
      packets.length + (im.initial_packets.val.drop i.val).length ≤ 2 ^ 30 →
      scalar.import_packets_loop im.initial_packets t live i = ok (.Ok (), t') →
      Table' (packets ++ (im.initial_packets.val.drop i.val).filter keep) [] t' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i packets t t' left h small run
    rw [scalar.import_packets_loop] at run
    by_cases more : i < alloc.vec.Vec.len im.initial_packets
    · have inside : i.val < im.initial_packets.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨d, read, run⟩ := bound run
      have mem : d ∈ im.initial_packets.val := List.mem_of_getElem? (vec_at read)
      rw [drop_at (vec_at read)] at small ⊢
      simp only [List.length_cons] at small
      obtain ⟨⟨kind, tcp⟩, choose, run⟩ := bound run
      obtain ⟨rfl, rfl⟩ : kind = d.kind ∧ tcp = isTcpData d := by
        unfold isTcpData
        revert choose
        cases d.kind <;> (intro choose; cases same choose; exact ⟨rfl, rfl⟩)
      have entered {j : Usize} {u : Store} (yes : keep d = true) (step : i + 1#usize = ok j)
          (ran : scalar.load_packet t d = ok (.Ok (), u))
          (rest : scalar.import_packets_loop im.initial_packets u live j = ok (.Ok (), t')) :
          Table' (packets ++ (d :: im.initial_packets.val.drop (i.val + 1)).filter keep) [] t' := by
        have at' := next step
        have one := h.load (by omega) ran
        have := ih _ (by omega) rfl one (by simp [at'] at small ⊢; omega) rest
        simpa [at', yes] using this
      have skipped {j : Usize} (no : keep d = false) (step : i + 1#usize = ok j)
          (rest : scalar.import_packets_loop im.initial_packets t live j = ok (.Ok (), t')) :
          Table' (packets ++ (d :: im.initial_packets.val.drop (i.val + 1)).filter keep) [] t' := by
        have at' := next step
        have := ih _ (by omega) rfl h (by simp [at'] at small ⊢; omega) rest
        simpa [at', no] using this
      cases isTcp : isTcpData d with
      | true =>
        simp only [isTcp, ite_true] at run
        obtain ⟨b, ask, run⟩ := bound run
        have verdict := asked d mem isTcp b ask
        cases b with
        | true =>
          simp only [ite_true] at run
          obtain ⟨⟨r, u⟩, ran, run⟩ := bound run
          obtain ⟨c, branch, run⟩ := bound run
          rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
          · obtain ⟨j, step, run⟩ := bound run
            exact entered verdict step ran run
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨j, step, run⟩ := bound run
          exact skipped verdict step run
      | false =>
        simp only [isTcp, Bool.false_eq_true, ite_false] at run
        obtain ⟨⟨r, u⟩, ran, run⟩ := bound run
        obtain ⟨c, branch, run⟩ := bound run
        rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        · obtain ⟨j, step, run⟩ := bound run
          exact entered (known d mem isTcp) step ran run
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    · have past : im.initial_packets.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      simpa [List.drop_eq_nil_of_le past] using h

/-- `import_packets` builds the table of `imported`. -/
theorem import_table {im : Image} {t : Store} (packets : im.initial_packets.val.length ≤ 2 ^ 30)
    (wire : (placed im).length ≤ 2 ^ 30)
    (run : scalar.import_packets im (.Small (alloc.vec.Vec.new _)) = ok (.Ok (), t)) :
    Table' (imported im) [] t := by
  unfold scalar.import_packets at run
  obtain ⟨b, check, run⟩ := bound run
  obtain ⟨live, collect, run⟩ := bound run
  have result := import_loop (live := live)
    (im := im) (fun d => !isTcpData d || decide (d.id ∈ placed im)) (fun d _ no => by simp [no])
    ?_ _ rfl Table'.new (by simpa using packets) run
  · simpa [imported] using result
  · intro d mem isTcp a ask
    cases b with
    | true =>
      simp only [ite_true] at collect
      simpa [isTcp] using ((wire_payloads wire collect).contains ask).symm
    | false =>
      exfalso
      have none' := has_tcp _ rfl check rfl d (by simpa [alloc.vec.Vec.deref] using mem)
      rw [none'] at isTcp; cases isTcp

/-! ## The tables -/

theorem copied {T : Type} {clone : T → Result T} {R : T → T → Prop}
    (each : ∀ a b, clone a = ok b → R a b) :
    ∀ {l : List T} {m : { m : List T // m.length = l.length }}, List.clone clone l = ok m →
      List.Forall₂ R l m.val := by
  intro l
  induction l with
  | nil =>
    intro m run
    obtain ⟨m, len⟩ := m
    obtain rfl := List.length_eq_zero_iff.mp len
    exact .nil
  | cons a l ih =>
    intro m run
    simp only [List.clone, List.mapM_with_length] at run
    obtain ⟨n, rest, run⟩ := bound run
    obtain ⟨b, one, run⟩ := bound run
    cases same run
    exact .cons (each a b one) (ih rest)

theorem copied_vec {T : Type} {c : core.clone.Clone T} {R : T → T → Prop}
    (each : ∀ a b, c.clone a = ok b → R a b) {v w : alloc.vec.Vec T}
    (run : alloc.vec.CloneVec.clone c v = ok w) : List.Forall₂ R v.val w.val := by
  unfold alloc.vec.CloneVec.clone Slice.clone at run
  obtain ⟨s, inner, run⟩ := bound run
  obtain ⟨m, clone, inner⟩ := bound inner
  cases same inner; cases same run
  simpa [alloc.vec.Vec.val, Slice.from_val] using copied each clone

theorem host_copy {a b : image.HostState} (run : image.HostState.Insts.CoreCloneClone.clone a = ok b) :
    HostCopy a b := by
  obtain ⟨q, clone, contents⟩ := Cloned.host a
  cases same (run.symm.trans clone)
  exact ⟨rfl, contents⟩

theorem queue_copy {a b : image.SwitchQueueState}
    (run : image.SwitchQueueState.Insts.CoreCloneClone.clone a = ok b) : QueueCopy a b := by
  obtain ⟨q, clone, contents⟩ := Cloned.queue a
  cases same (run.symm.trans clone)
  exact ⟨rfl, contents⟩

theorem switch_copy {a b : image.SwitchState}
    (run : image.SwitchState.Insts.CoreCloneClone.clone a = ok b) : SwitchCopy a b := by
  unfold image.SwitchState.Insts.CoreCloneClone.clone at run
  simp only [lift, bind_ok] at run
  obtain ⟨queues, clone, run⟩ := bound run
  cases same run
  exact ⟨rfl, copied_vec (fun _ _ => queue_copy) clone⟩

theorem swift_loop {v : alloc.vec.Vec image.FlowGeneratorState} (none : ∀ g ∈ v.val, ∀ w, g.kind ≠ .Swift w) :
    ∀ (n : Nat) {i : Usize} {b : Bool}, v.val.length - i.val = n →
      scalar.swift.host_has_swift_loop v i = ok b → b = false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i b left run
    rw [scalar.swift.host_has_swift_loop] at run
    by_cases more : i < alloc.vec.Vec.len v
    · have inside : i.val < v.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨g, get, run⟩ := bound run
      have other := none g (List.mem_of_getElem? (vec_at get))
      obtain ⟨c, which, run⟩ := bound run
      obtain rfl : c = false := by
        cases kind : g.kind <;> rw [kind] at which <;> first | exact (same which).symm | exact absurd kind (other _)
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      exact ih _ (by omega) rfl run
    · simp only [more, ite_false] at run
      exact (same run).symm

/-- **The shipped test for Swift at a host.** -/
theorem no_swift {s : image.HostState} {b : Bool} (receivers : s.swift_receivers = none)
    (senders : ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w) (run : scalar.swift.host_has_swift s = ok b) :
    b = false := by
  unfold scalar.swift.host_has_swift at run
  rw [receivers] at run
  exact swift_loop senders _ rfl run

theorem index_loop {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} :
    ∀ (n : Nat) {i : Usize} {a b : alloc.vec.Vec stage_index.HostStageSlot} {swift swift' : Bool},
      states.val.length - i.val = n → i.val ≤ states.val.length → a.val.length = i.val →
      (∀ (slot : Nat) k s, a.val[slot]? = some k → states.val[slot]? = some s →
        stage_index.HostStageSlot.build s joins = ok k) →
      scalar.HostStore.tables_loop0 states joins a swift i = ok (b, swift') →
      b.val.length = states.val.length ∧
      (∀ (slot : Nat) k s, b.val[slot]? = some k → states.val[slot]? = some s →
        stage_index.HostStageSlot.build s joins = ok k) ∧
      (swift = false → (∀ s ∈ states.val, s.swift_receivers = none ∧
        ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w) → swift' = false) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b swift swift' left within size done run
    rw [scalar.HostStore.tables_loop0] at run
    by_cases more : i < alloc.vec.Vec.len states
    · have inside : i.val < states.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨state, read, run⟩ := bound run
      obtain ⟨slot, build, run⟩ := bound run
      obtain ⟨c, push, run⟩ := bound run
      obtain ⟨more', test, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      have grown : c.val = a.val ++ [slot] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases same push; simp
        · simp at push
      have done' : ∀ (k : Nat) entry s, c.val[k]? = some entry → states.val[k]? = some s →
          stage_index.HostStageSlot.build s joins = ok entry := by
        intro k entry s here there
        rw [grown, List.getElem?_append] at here
        split at here
        · exact done k entry s here there
        · obtain rfl : k = i.val := by
            have := (List.getElem?_eq_some_iff.mp here).1; simp at this; omega
          obtain rfl : slot = entry := by simpa [size] using here
          cases Option.some.inj ((vec_at read).symm.trans there); exact build
      obtain ⟨count, built, form⟩ := ih _ (by omega) rfl (by omega) (by simp [grown]; omega) done' run
      refine ⟨count, built, fun off without => form ?_ without⟩
      obtain ⟨receivers, senders⟩ := without state (List.mem_of_getElem? (vec_at read))
      rw [off] at test
      exact no_swift receivers senders test
    · have past : states.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run; exact ⟨by omega, done, fun off _ => off⟩

/-- The copied hosts have the same senders. -/
theorem senders_copy {a b : List image.HostState} (copies : List.Forall₂ HostCopy a b) :
    a.map (·.generators) = b.map (·.generators) := by
  induction copies with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1]

theorem swiftless_copy {a b : List image.HostState} (copies : List.Forall₂ HostCopy a b)
    (without : ∀ s ∈ a, s.swift_receivers = none ∧ ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w) :
    ∀ s ∈ b, s.swift_receivers = none ∧ ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w := by
  intro s mem
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  have fits : i < a.length := by rw [copies.length_eq]; exact inside
  have copy := (List.forall₂_iff_get.mp copies).2 i fits inside
  obtain ⟨receivers, senders⟩ := without _ (List.getElem_mem fits)
  simp only [List.get_eq_getElem] at copy
  rw [copy.1]
  exact ⟨receivers, senders⟩

theorem tables {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId}
    {h : scalar.HostStore} (run : scalar.HostStore.tables states joins = ok h) :
    HostArm.states h = states.val ∧ (HostArm.indices h).length = states.val.length ∧
      (∀ (slot : Nat) i s, (HostArm.indices h)[slot]? = some i → (HostArm.states h)[slot]? = some s →
        stage_index.HostStageSlot.build s joins = ok i) ∧
      ((∀ s ∈ states.val, s.swift_receivers = none ∧ ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w) →
        HostArm.tabled h = (true, none)) := by
  unfold scalar.HostStore.tables at run
  obtain ⟨⟨indices, swift⟩, build, run⟩ := bound run
  obtain ⟨count, built, form⟩ := index_loop _ rfl (by simp) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) build
  cases swift with
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨a, b⟩, _, run⟩ := bound run
    cases same run
    exact ⟨rfl, count, built, fun without => absurd (form rfl without) (by simp)⟩
  | false => cases same run; exact ⟨rfl, count, built, fun _ => rfl⟩

/-- The flag says whether a host has a selective record. -/
theorem flag_loop {hosts : Slice image.HostState} (n : Nat) : ∀ {i : Usize} {b : Bool}, hosts.val.length - i.val = n →
    scalar.owns_selective_roce_loop hosts i = ok b →
      b = (hosts.val.drop i.val).any (·.roce_selective.isSome) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i b left run
    rw [scalar.owns_selective_roce_loop] at run
    split at run
    · next more =>
      obtain ⟨host, read, run⟩ := bound run
      obtain ⟨here, test, run⟩ := bound run
      have at' := slice_at read
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
      have is' : here = host.roce_selective.isSome := by
        unfold image.HostState.has_selective_roce at test
        cases kept : host.roce_selective <;> simp_all [core.option.Option.is_some]
      rw [List.drop_eq_getElem_cons inside, is, List.any_cons, ← is']
      cases b' : here with
      | true => rw [b'] at run; simpa using (same run).symm
      | false =>
        rw [b'] at run
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        rw [ih _ (by omega) rfl run, step]
        rfl
    · next past =>
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at past
      rw [List.drop_eq_nil_of_le (by omega)]
      exact (same run).symm

/-- The table of path choices holds the choices of the plan. -/
theorem choices_loop {plan : spray.SprayImage} (few : plan.packet_choices.val.length ≤ 2 ^ 30) (n : Nat) :
    ∀ {i : Usize} {t : packet_store.PacketStore scalar.SprayPacketEntry} {r},
      plan.packet_choices.val.length - i.val = n → StoreInv Completion.choiceOf t → storeSize t ≤ i.val →
      storeMap Completion.choiceOf t = choices (plan.packet_choices.val.take i.val) →
      scalar.SprayRuntime.for_scalar_loop plan t i = ok r →
      r.1 = plan.flows ∧ StoreInv Completion.choiceOf r.2 ∧ storeMap Completion.choiceOf r.2 = choices plan.packet_choices.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i t r left inv size view run
    rw [scalar.SprayRuntime.for_scalar_loop] at run
    by_cases more : i < alloc.vec.Vec.len plan.packet_choices
    · have inside : i.val < plan.packet_choices.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨c, read, run⟩ := bound run
      obtain ⟨e, made, run⟩ := bound run
      cases same made
      obtain ⟨⟨old, t'⟩, put, run⟩ := bound run
      obtain ⟨j, add, run⟩ := bound run
      have add := next add
      obtain ⟨t2, put', inv', view', size'⟩ := store_insert Completion.choiceInst Completion.choiceCopy
        Completion.choiceOf Completion.choice_reads t inv ⟨c.payload, c.value⟩ (fun _ => by
          cases t with
          | Small => trivial
          | Large s => simp only [storeSize] at size; simp only [Room]; omega)
      obtain rfl : t' = t2 := congrArg Prod.snd (same (put.symm.trans put'))
      refine ih _ (by omega) rfl inv' (by omega) ?_ run
      rw [view', view, add, List.take_add_one, vec_at read]
      simp [choices, Completion.choiceOf]
    · have all : plan.packet_choices.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      exact ⟨rfl, inv, by rw [view, List.take_of_length_le all]⟩

theorem for_scalar {plan : spray.SprayImage} {runtime : scalar.SprayRuntime}
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (run : scalar.SprayRuntime.for_scalar plan = ok runtime) :
    StoreInv Completion.choiceOf runtime.packets ∧
      storeMap Completion.choiceOf runtime.packets = choices plan.packet_choices.val ∧
      runtime.departed.val = [] ∧ ∃ flows caches, runtime.flows = .Dense flows caches ∧ caches.val.length = flows.val.length ∧
        flows.val.map Completion.aim = plan.flows.val.map Completion.aim ∧ ∀ c ∈ caches.val, c.valid = false := by
  unfold scalar.SprayRuntime.for_scalar at run
  obtain ⟨t, start, run⟩ := bound run
  obtain ⟨⟨flows, t'⟩, load, run⟩ := bound run
  obtain ⟨copy, clone, run⟩ := bound run
  obtain ⟨blank, unseen, run⟩ := bound run
  obtain ⟨caches, filled, run⟩ := bound run
  cases same run
  have empty : t = .Small (alloc.vec.Vec.new _) := by
    unfold packet_store.PacketStore.new at start; exact (same start).symm
  subst empty
  obtain ⟨rfl, inv, view⟩ := choices_loop few _ rfl (by simp [StoreInv, Distinct]) (by simp [storeSize])
    (by rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero]; rfl) load
  have aims : copy.val.map Completion.aim = plan.flows.val.map Completion.aim := by
    have each := copied_vec (R := fun a b => Completion.aim b = Completion.aim a) (fun a b run => by
      change spray.SprayFlowState.Insts.CoreCloneClone.clone a = ok b at run
      unfold spray.SprayFlowState.Insts.CoreCloneClone.clone at run
      simp only [lift, bind_ok] at run
      obtain ⟨o, _, run⟩ := bound run
      cases same run; rfl) clone
    generalize copy.val = l at each ⊢
    generalize plan.flows.val = m at each ⊢
    clear * - each
    induction each with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one]
  have off : blank.valid = false := by
    unfold spray.SprayEpochCache.Insts.CoreDefaultDefault.default core.default.DefaultBool.default at unseen
    rw [bind_ok] at unseen
    cases same unseen; rfl
  obtain ⟨v, make, all, size⟩ := Protocols.success (alloc.vec.from_elem_global_spec
    spray.SprayEpochCache.Insts.CoreCloneClone blank (alloc.vec.Vec.len plan.flows) rfl)
  obtain rfl : v = caches := same (make.symm.trans filled)
  have long : copy.val.length = plan.flows.val.length := by simpa using congrArg List.length aims
  exact ⟨inv, view, rfl, copy, v, rfl, by simpa [long] using size, aims, fun c mem => by
    rw [all] at mem; rw [List.eq_of_mem_replicate mem]; exact off⟩

/-- Deriving the byte counts and class orders changes nothing else. -/
theorem derived {x y : State} (run : scalar.TransitionState.derive_switch_queues x = ok (.Ok (), y)) :
    ∃ bytes orders, y = { x with switch_queue_bytes := bytes, switch_pfc_orders := orders } ∧
      (x.switch_pfc_orders = none → Derived y) := by
  unfold scalar.TransitionState.derive_switch_queues at run
  obtain ⟨⟨o, im, owners⟩, pick, run⟩ := bound run
  obtain ⟨rfl, rfl⟩ : o = x.local_node ∧ im = x.image := by
    cases node : x.local_node with
    | none =>
      simp only [node] at pick
      obtain ⟨_, _, pick⟩ := bound pick
      cases same pick; exact ⟨rfl, rfl⟩
    | some n =>
      simp only [node] at pick
      obtain ⟨_, _, pick⟩ := bound pick
      cases same pick; exact ⟨node ▸ rfl, rfl⟩
  obtain ⟨⟨r, paused⟩, count, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨bytes, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · obtain ⟨boxed, box, run⟩ := bound run
    obtain ⟨b, _, run⟩ := bound run
    cases b with
    | true => simp only [ite_true] at run; cases same run; exact ⟨_, x.switch_pfc_orders, rfl, fun none => ⟨_, _, _, count, box, .inl none⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨r, order, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨orders, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · cases same run; exact ⟨_, _, rfl, fun _ => ⟨_, _, _, count, box, .inr ⟨_, rfl, order⟩⟩⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

theorem blank {im : Image} {node : Option image.NodeDescriptor} {mode : scalar.ObservationMode}
    {x : State} (run : scalar.TransitionState.blank im node mode = ok x) :
    x.image = im ∧ x.observation_mode = mode ∧ x.local_node = node ∧ x.hosts = .Empty ∧
      x.switch_states.val = [] ∧ x.packets = .Small (alloc.vec.Vec.new _) ∧ x.spray = none ∧ Unused x ∧ x.switch_pfc_orders = none := by
  unfold scalar.TransitionState.blank at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨p, store, run⟩ := bound run
  obtain ⟨_, counted, run⟩ := bound run
  obtain ⟨_, retained, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same counted
  cases same retained
  cases same (store.symm.trans new_store.1)
  cases same run
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **`TransitionState::new` returns the state of `Starts`.** -/
theorem new_starts {im : Image} {mode : scalar.ObservationMode} {x : State}
    (packets : im.initial_packets.val.length ≤ 2 ^ 30) (wire : (placed im).length ≤ 2 ^ 30)
    (run : scalar.TransitionState.new im mode = ok (.Ok x)) : Starts im mode x := by
  unfold scalar.TransitionState.new at run
  obtain ⟨s, start, run⟩ := bound run
  obtain ⟨im', mode', node, _, _, empty, noSpray, unused, unordered⟩ := blank start
  obtain ⟨seeds, seed, run⟩ := bound run
  obtain ⟨_, wrap, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨ledger, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, a⟩, load, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, b⟩, hosts, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, d⟩, switches, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨flag, ask, run⟩ := bound run
  obtain ⟨hostTable, cloneHosts, run⟩ := bound run
  obtain ⟨store, index, run⟩ := bound run
  obtain ⟨switchTable, cloneSwitches, run⟩ := bound run
  obtain ⟨sprays, choose, run⟩ := bound run
  obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  cases same run
  rw [empty] at load
  have one := import_table packets wire load
  have two := hosts_loop _ rfl one hosts
  have three := switches_loop _ rfl two switches
  simp only [List.nil_append, UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.deref,
    Slice.from_val] at two three
  obtain ⟨kept, count, built, form⟩ := tables index
  have copies : List.Forall₂ HostCopy im.host_states.val hostTable.val := copied_vec (fun _ _ => host_copy) cloneHosts
  obtain ⟨_, _, rfl, tables⟩ := derived derive
  exact
    { image := im', mode := mode', store := three.inv, table := three.view
      distinct := three.distinct, resident := three.resident
      unused := ⟨unused.timers, unused.departures, unused.arrivals, unused.tcp, unused.aqm,
        unused.mechanisms, unused.observed, unused.summary⟩
      whole := node
      hosts := kept ▸ copied_vec (fun _ _ => host_copy) cloneHosts
      indexed := count.trans (congrArg List.length kept).symm
      form := fun without => form (swiftless_copy copies without)
      lists := (HostArm.built_lists index).copied (senders_copy copies)
      switches := copied_vec (fun _ _ => switch_copy) cloneSwitches
      flagged := by
        have is := flag_loop _ rfl ask
        simpa [alloc.vec.Vec.deref, Slice.from_val] using is
      ledger := by
        cases seeds with
        | Ok l => cases same wrap; exact seed
        | Err e =>
          unfold scalar.seeded at wrap
          obtain ⟨_, _, wrap⟩ := bound wrap
          cases same wrap
      built
      sprayed := fun few => by
        unfold Sprayed
        cases plan : im.spray with
        | none => rw [plan] at choose; cases same choose; exact noSpray
        | some plan' =>
          rw [plan] at choose
          obtain ⟨runtime, build, choose⟩ := bound choose
          cases same choose
          exact ⟨runtime, rfl, for_scalar (few _ plan) build⟩
      derived := tables unordered }

/-! ## One CPU LP -/

/-- `enter_packets` builds the table of the packets its source yields. -/
theorem enter_table {T : Type} {src : TcpProof.Bank.Next T Packet} {it : T} {rest : List Packet}
    (source : TcpProof.Bank.Reads src it rest) :
    ∀ {packets : List Packet} {t t' : Store}, Table' packets [] t →
      (packets ++ rest).length ≤ 2 ^ 30 →
      scalar.enter_packets_loop src t it = ok (.Ok (), t') → Table' (packets ++ rest) [] t' := by
  induction source with
  | nil last =>
    intro packets t t' h _ run
    rw [scalar.enter_packets_loop] at run
    simp only [last, bind_ok] at run
    cases same run
    simpa using h
  | @cons it next' d rest pull _ ih =>
    intro packets t t' h small run
    rw [scalar.enter_packets_loop] at run
    simp only [pull, bind_ok] at run
    obtain ⟨⟨r, u⟩, ran, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · have one := h.load (by simp at small; omega) ran
      simpa using ih one (by simpa using small) run
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

theorem lone_host {v : alloc.vec.Vec image.HostState} {i j : Usize} {h : image.HostState}
    {s : Slice image.HostState} (at' : v.val[i.val]? = some h) (step : i + 1#usize = ok j)
    (cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice image.HostState) v
      { start := i, «end» := j } = ok s) : s.val = [h] := by
  have next := next step
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  simp only [alloc.vec.Vec.index, Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at cut
  split at cut
  · cases same cut
    rw [Slice.from_val]
    have one : v.slice.val.slice i.val j.val = (v.val.drop i.val).take 1 := by
      simp [List.slice, next, alloc.vec.Vec.val, List.take_drop]
    rw [one, List.drop_eq_getElem_cons inside]
    rfl
  · simp at cut

theorem SwitchCopy.sends {a b : image.SwitchState} (h : SwitchCopy a b) :
    switchSends [b] = switchSends [a] := by
  obtain ⟨_, queues⟩ := h
  simp only [switchSends, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  generalize a.queues.val = l at queues ⊢
  generalize b.queues.val = m at queues ⊢
  induction queues with
  | nil => rfl
  | cons one _ ih =>
    have busy := congrArg image.SwitchQueueState.in_service one.1
    simp only [List.filterMap_cons, busy, ih]

/-- **`TransitionState::new_local` returns the state of `StartsLocal`**: the
    role state its descriptor names, at slot zero, and the packets its owner
    hands it. -/
theorem new_local_starts {T : Type} {src : TcpProof.Bank.Next T Packet} {it : T} {im : Image}
    {node : image.NodeDescriptor} {segments : Slice Packet} {resident : List Packet}
    {mode : scalar.ObservationMode} {x : State} (source : TcpProof.Bank.Reads src it resident)
    (small : resident.length ≤ 2 ^ 30)
    (run : scalar.TransitionState.new_local src im node it segments mode = ok (.Ok x)) :
    StartsLocal im node resident mode x := by
  unfold scalar.TransitionState.new_local at run
  obtain ⟨slot, place, run⟩ := bound run
  have slotted : slot.val = node.state_slot.val := by
    cases same place; exact StoreProof.cast_u32 node.state_slot
  obtain ⟨s, start, run⟩ := bound run
  obtain ⟨im', mode', owner, noHosts, noSwitches, empty, _, unused, _⟩ := blank start
  cases role : node.kind with
  | Host =>
    simp only [role] at run
    split at run
    · cases same run
    obtain ⟨h, read, run⟩ := bound run
    have here : im.host_states.val[node.state_slot.val]? = some h := slotted ▸ vec_at read
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨copy, clone, run⟩ := bound run
    obtain ⟨store, build, run⟩ := bound run
    obtain ⟨⟨r, a⟩, load, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨j, step, run⟩ := bound run
    obtain ⟨own, cut, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨ledger, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, b⟩, sends, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    cases same run
    rw [empty] at load
    have one := enter_table source Table'.new (by simpa using small) load
    have two := hosts_loop _ rfl one sends
    simp only [List.nil_append, UScalar.ofNatCore_val_eq, List.drop_zero,
      lone_host (vec_at read) step cut] at two
    obtain ⟨_, _, rfl, _⟩ := derived derive
    unfold scalar.HostStore.local at build
    obtain ⟨index, _, build⟩ := bound build
    obtain ⟨swift, _, build⟩ := bound build
    have kept : HostArm.states store = [copy] := by
      cases swift with
      | true =>
        simp only [ite_true] at build
        obtain ⟨_, _, build⟩ := bound build
        obtain ⟨_, _, build⟩ := bound build
        cases same build; rfl
      | false => cases same build; rfl
    refine ⟨owner, ?_⟩
    rw [role]
    exact ⟨h, here, ⟨_, kept, host_copy clone⟩, noSwitches,
      { image := im', mode := mode', store := two.inv, table := two.view
        distinct := two.distinct, resident := two.resident
        unused := ⟨unused.timers, unused.departures, unused.arrivals, unused.tcp, unused.aqm,
          unused.mechanisms, unused.observed, unused.summary⟩ }⟩
  | Switch =>
    simp only [role] at run
    split at run
    · cases same run
    obtain ⟨h, read, run⟩ := bound run
    have here : im.switch_states.val[node.state_slot.val]? = some h := slotted ▸ vec_at read
    obtain ⟨copy, clone, run⟩ := bound run
    obtain ⟨y, list, run⟩ := bound run
    cases same list
    obtain ⟨⟨r, a⟩, load, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, b⟩, sends, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    cases same run
    rw [empty] at load
    have one := enter_table source Table'.new (by simpa using small) load
    have two := switches_loop _ rfl one sends
    have copied := switch_copy clone
    simp only [List.nil_append, UScalar.ofNatCore_val_eq, List.drop_zero, alloc.vec.Vec.deref,
      alloc.slice.Slice.into_vec, Array.to_slice, Slice.from_val, alloc.vec.Vec.val, Array.make_val,
      copied.sends] at two
    obtain ⟨_, _, rfl, _⟩ := derived derive
    refine ⟨owner, ?_⟩
    rw [role]
    exact ⟨h, here, noHosts,
      ⟨copy, by simp [alloc.slice.Slice.into_vec, Array.to_slice, alloc.vec.Vec.val], copied⟩,
      { image := im', mode := mode', store := two.inv, table := two.view
        distinct := two.distinct, resident := two.resident
        unused := ⟨unused.timers, unused.departures, unused.arrivals, unused.tcp, unused.aqm,
          unused.mechanisms, unused.observed, unused.summary⟩ }⟩

end DispatchProof.Start
