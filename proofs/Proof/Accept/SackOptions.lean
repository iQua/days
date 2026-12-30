import Proof.Dispatch.Ways
import Proof.Dispatch.SackTable
import Proof.Dispatch.PfcChoice

/-! # Each live SACK option belongs to an acknowledgment of the image

`validate::sack::gather` collects the options of all LPs, and `validate::sack::settle` takes that of each SACK acknowledgment away and refuses the image if
one is left. `known` gives the two parts of `Tabled` about SACK, and `compatible` that no port with SACK has trimming beside PFC or telemetry. -/

namespace DispatchProof.Accept.Options

open Aeneas Aeneas.Std Result RustTime Completion SwitchArm
open DispatchProof.Start (optioned)
open DispatchProof.Route (next_step)

abbrev Live := alloc.collections.btree.map.BTreeMap event.PayloadId (event.NodeId × image.SackReply) alloc.alloc.Global

/-- The map has an entry for `k`. -/
def Has {V : Type} (m : alloc.collections.btree.map.BTreeMap event.PayloadId V alloc.alloc.Global) (k : ℕ) : Prop := ∃ e ∈ m.entries, e.1.val = k

private theorem has_iff {V : Type} {m : alloc.collections.btree.map.BTreeMap event.PayloadId V alloc.alloc.Global} {k : ℕ} :
    Has m k ↔ m.entries.find? (·.1.val = k) ≠ none := by
  simp [Has, List.find?_eq_none]

private theorem put {m m' : Live} {k : event.PayloadId} {v : event.NodeId × image.SackReply} {o : Option (event.NodeId × image.SackReply)}
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd m k v = ok (o, m'))
    (fresh : core.option.Option.is_some o = false) (j : ℕ) : Has m' j ↔ j = k.val ∨ Has m j := by
  rcases Library.split k m.entries with ⟨split, absent⟩ | ⟨_, _, _, _, split, _⟩
  · obtain ⟨rows, placed, look⟩ := Library.place k v m.entries absent
    simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, placed, bind_ok] at run
    cases same run
    rw [has_iff, has_iff, look j]
    by_cases h : j = k.val <;> simp [h]
  · simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, bind_ok] at run
    cases same run
    simp [core.option.Option.is_some] at fresh

private theorem removed {m m' : Live} {k : event.PayloadId} {o : Option (event.NodeId × image.SackReply)}
    (run : alloc.collections.btree.map.BTreeMap.remove alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
      event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd m k = ok (o, m')) (j : ℕ) (has : Has m j) : j = k.val ∨ Has m' j := by
  have borrow : (core.borrow.Borrow.Blanket.borrow : event.PayloadId → Result event.PayloadId) = ok := rfl
  simp only [alloc.collections.btree.map.BTreeMap.remove, Entries.remove, borrow, Library.found, Library.others, bind_ok] at run
  obtain ⟨-, rfl⟩ := Prod.mk.inj (same run)
  obtain ⟨e, mem, rfl⟩ := has
  by_cases h : e.1.val = k.val
  · exact .inl h
  · exact .inr ⟨e, List.mem_filter.mpr ⟨mem, by simpa using h⟩, rfl⟩

private theorem all_from_zero {V : Type} (es : List (event.PayloadId × V)) :
    Entries.cut core.borrow.Borrow.Blanket.borrow event.PayloadId.Insts.CoreCmpOrd.cmp 0#u64 es = ok ([], es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have borrow : (core.borrow.Borrow.Blanket.borrow : event.PayloadId → Result event.PayloadId) e.1 = ok e.1 := rfl
    simp only [Entries.cut, borrow, bind_ok, Library.compared, ih]
    cases c : compare (0#u64 : event.PayloadId).val e.1.val with
    | gt => have := Nat.compare_eq_gt.mp c; simp at this
    | _ => rfl

private theorem take_run {node : event.NodeId} : ∀ {l : List (event.PayloadId × image.SackReply)} {live live' : Live},
    validate.sack.take_loop ⟨l⟩ node live = ok (true, live') → (∀ j, Has live j → Has live' j) ∧ ∀ e ∈ l, Has live' e.1.val
  | [], live, live', run => by
    rw [validate.sack.take_loop] at run
    simp only [alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_ok, List.head?_nil] at run
    cases same run
    exact ⟨fun _ h => h, by simp⟩
  | e :: l, live, live', run => by
    rw [validate.sack.take_loop] at run
    simp only [alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_ok, List.head?_cons, List.tail_cons] at run
    obtain ⟨⟨o, mid⟩, insert, run⟩ := bound run
    cases fresh : core.option.Option.is_some o with
    | true => rw [uncurry] at run; rw [fresh] at run; simp at run
    | false =>
      rw [uncurry] at run
      rw [fresh] at run
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨keeps, all⟩ := take_run run
      have here := put insert fresh
      refine ⟨fun j h => keeps j ((here j).mpr (.inr h)), fun r mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keeps _ ((here _).mpr (.inl rfl))
      · exact all r mem

private theorem add_run {rows : Option ReplyTable} {node : event.NodeId} {live live' : Live}
    (run : validate.sack.add rows node live = ok (.Ok (), live')) :
    (∀ j, Has live j → Has live' j) ∧ ∀ table, rows = some table → ∀ j, Has table j → Has live' j := by
  unfold validate.sack.add at run
  cases rows with
  | none =>
    simp only [bind_ok] at run
    cases same run
    exact ⟨fun _ h => h, by simp⟩
  | some table =>
    simp only at run
    obtain ⟨⟨mid, single⟩, one, run⟩ := bound run
    obtain ⟨⟨whole, after⟩, take, one⟩ := bound one
    cases same one
    cases single with
    | false => simp at run
    | true =>
      rw [uncurry] at run
      simp only [↓reduceIte] at run
      cases same run
      unfold validate.sack.take alloc.collections.btree.map.BTreeMap.range at take
      simp only [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
        core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, bind_ok, all_from_zero] at take
      obtain ⟨keeps, all⟩ := take_run take
      refine ⟨keeps, fun t is j has => ?_⟩
      cases Option.some.inj is
      obtain ⟨e, mem, rfl⟩ := has
      exact all e mem

/-- Only the first queue of a switch has a table, and its port does not mix trimming with PFC or telemetry. -/
private theorem seated_run {queues : Slice image.SwitchQueueState} {node : event.NodeId} (left : ℕ) : ∀ {ports ports'} {i : Usize},
    queues.val.length - i.val = left → validate.sack.seated_loop queues node ports i = ok (.Ok (), ports') →
    ∀ k u port, i.val ≤ k → queues.val[k]? = some u → u.pfc = some (.Sack port) → k = 0 ∧ Compatible u.pfc := by
  induction left with
  | zero =>
    intro ports ports' i gap run k u port le at'
    have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ left ih =>
    intro ports ports' i gap run k u port le at' is
    rw [validate.sack.seated_loop] at run
    have here : i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    have onward {ports ports'} (run : (do let j ← i + 1#usize; validate.sack.seated_loop queues node ports j) = ok (.Ok (), ports')) (less : i.val < k) : k = 0 ∧ Compatible u.pfc := by
      obtain ⟨j, add, run⟩ := bound run
      have := next_step add
      exact ih (by omega) run k u port (by omega) at' is
    rcases Nat.lt_or_ge i.val k with less | less
    · cases kind : v.pfc with
      | none => rw [kind] at run; exact onward run less
      | some control =>
        rw [kind] at run
        cases control with
        | Sack port' =>
          simp only at run
          split at run
          · simp at run
          · obtain ⟨⟨b, ports1⟩, _, run⟩ := bound run
            rw [uncurry] at run
            repeat' split at run
            all_goals first | (simp at run) | exact onward run less
        | _ => exact onward run less
    · obtain rfl : i.val = k := by omega
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      rw [is] at run
      simp only at run
      split at run
      · simp at run
      · rename_i zero
        refine ⟨by by_contra some'; exact zero (by simpa using fun e => some' (by rw [e])), ?_⟩
        obtain ⟨⟨b, ports1⟩, _, run⟩ := bound run
        rw [uncurry] at run
        rw [is]
        intro trims
        cases b with
        | false => simp at run
        | true =>
          simp only [↓reduceIte] at run
          split at run
          · split at run
            · simp at run
            · rename_i int
              split at run
              · simp at run
              · rename_i pfc
                exact ⟨by simpa using pfc, by simpa using int⟩
          · rename_i plain
            exact absurd (by simpa using plain) trims

private theorem port_table_run {queues : Slice image.SwitchQueueState} {o : Option ReplyTable} (run : validate.sack.port_table queues = ok o)
    {u : image.SwitchQueueState} {port : image.SackPort} (at' : queues.val[0]? = some u) (is : u.pfc = some (.Sack port)) : o = some port.live := by
  unfold validate.sack.port_table at run
  obtain ⟨b, empty, run⟩ := bound run
  have some' : 0 < queues.val.length := (List.getElem?_eq_some_iff.mp at').1
  cases b with
  | true =>
    simp only [core.slice.Slice.is_empty] at empty
    have := same empty
    simp only [Slice.length, decide_eq_true_eq] at this
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    cases Option.some.inj ((Route.slice_at read).symm.trans at')
    rw [is] at run
    exact (same run).symm

private theorem whole {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]

/-- What one node adds. -/
private def Covered (hosts : Slice image.HostState) (switches : Slice image.SwitchState) (n : image.NodeDescriptor) (live : Live) : Prop :=
  match n.kind with
  | .Host => ∀ s, hosts.val[(UScalar.cast .Usize n.state_slot).val]? = some s → ∀ j, Has (HostArm.optionsOf s.tcp_receivers) j → Has live j
  | .Switch => ∀ s, switches.val[(UScalar.cast .Usize n.state_slot).val]? = some s → ∀ u ∈ s.queues.val, Compatible u.pfc ∧ ∀ j, Has (SwitchArm.optionsOf u.pfc) j → Has live j

private theorem Covered.more {hosts : Slice image.HostState} {switches : Slice image.SwitchState} {n : image.NodeDescriptor} {live live' : Live}
    (c : Covered hosts switches n live) (keeps : ∀ j, Has live j → Has live' j) : Covered hosts switches n live' := by
  unfold Covered at c ⊢
  cases h : n.kind with
  | Host => rw [h] at c; exact fun s a j b => keeps j (c s a j b)
  | Switch => rw [h] at c; exact fun s a u m => ⟨(c s a u m).1, fun j b => keeps j ((c s a u m).2 j b)⟩

private theorem none_of {V : Type} {k : ℕ} : ¬ Has (V := V) ⟨[]⟩ k := by simp [Has]

private theorem collect_run {hosts : Slice image.HostState} {switches : Slice image.SwitchState} {n : image.NodeDescriptor} {ports ports' live live'}
    (run : validate.sack.collect n hosts switches ports live = ok (.Ok (), ports', live')) :
    (∀ j, Has live j → Has live' j) ∧ Covered hosts switches n live' := by
  unfold validate.sack.collect at run
  simp only [lift, bind_ok] at run
  unfold Covered
  cases kind : n.kind with
  | Host =>
    rw [kind] at run
    simp only at run ⊢
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨o, table, run⟩ := bound run
    obtain ⟨⟨r, after⟩, add, run⟩ := bound run
    cases same run
    obtain ⟨keeps, all⟩ := add_run add
    refine ⟨keeps, fun s' at' j has => ?_⟩
    cases Option.some.inj ((Route.slice_at read).symm.trans at')
    unfold validate.sack.host_table image.TcpReceivers.sack at table
    cases rows : s.tcp_receivers with
    | Plain _ => rw [rows] at has; exact absurd has none_of
    | WithSack t =>
      rw [rows] at table has
      rw [bind_ok] at table
      exact all _ (same table).symm j has
  | Switch =>
    rw [kind] at run
    simp only at run ⊢
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨⟨r, ports1⟩, seat, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      rw [uncurry] at run
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨o, table, run⟩ := bound run
      obtain ⟨⟨r1, after⟩, add, run⟩ := bound run
      cases same run
      obtain ⟨keeps, all⟩ := add_run add
      refine ⟨keeps, fun s' at' u mem => ?_⟩
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      cases pfc : u.pfc with
      | none => exact ⟨trivial, fun j has => absurd has none_of⟩
      | some control =>
        cases control with
        | Sack port =>
          obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp mem
          obtain ⟨rfl, mix⟩ := seated_run _ rfl seat k u port (Nat.zero_le _) (whole _ ▸ look) pfc
          exact ⟨pfc ▸ mix, fun j has => all _ (port_table_run table (whole _ ▸ look) pfc) j has⟩
        | _ => exact ⟨trivial, fun j has => absurd has none_of⟩

private theorem gather_run {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState} {switches : Slice image.SwitchState} (left : ℕ) :
    ∀ {ports ports' live live'} {i : Usize}, nodes.val.length - i.val = left →
    validate.sack.gather_loop nodes hosts switches ports live i = ok (.Ok (), ports', live') →
    (∀ j, Has live j → Has live' j) ∧ ∀ k, i.val ≤ k → ∀ n, nodes.val[k]? = some n → Covered hosts switches n live' := by
  induction left with
  | zero =>
    intro ports ports' live live' i gap run
    rw [validate.sack.gather_loop] at run
    have stop : ¬ i < nodes.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨fun _ h => h, fun k le n at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro ports ports' live live' i gap run
    rw [validate.sack.gather_loop] at run
    have here : i < nodes.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨n, read, run⟩ := bound run
    obtain ⟨⟨r, ports1, live1⟩, one, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      rw [uncurry, uncurry] at run
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨j, add, run⟩ := bound run
      have value := next_step add
      obtain ⟨before, first⟩ := collect_run one
      obtain ⟨after, rest⟩ := ih (by omega) run
      refine ⟨fun k h => after k (before k h), fun k le m at' => ?_⟩
      rcases Nat.lt_or_ge i.val k with less | less
      · exact rest k (by omega) m at'
      · obtain rfl : i.val = k := by omega
        cases Option.some.inj ((Route.slice_at read).symm.trans at')
        exact first.more after

private theorem settle_run {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {a : A} {d : D}
    {packets : Slice image.PacketDescriptor} (left : ℕ) : ∀ {live : Live} {i : Usize}, packets.val.length - i.val = left →
    validate.sack.settle_loop ack data packets live a d i = ok (.Ok ()) → ∀ j, Has live j → ∃ q ∈ packets.val, q.id.val = j ∧ optioned q.kind = true := by
  induction left with
  | zero =>
    intro live i gap run j has
    rw [validate.sack.settle_loop] at run
    have stop : ¬ i < packets.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    obtain ⟨b, empty, run⟩ := bound run
    have empty := same empty
    cases b with
    | false => simp at run
    | true =>
      obtain ⟨e, mem, _⟩ := has
      rw [List.isEmpty_iff.mp empty] at mem
      simp at mem
  | succ left ih =>
    intro live i gap run j has
    rw [validate.sack.settle_loop] at run
    have here : i < packets.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨q, read, run⟩ := bound run
    have onward {live : Live} (run : (do let k ← i + 1#usize; validate.sack.settle_loop ack data packets live a d k) = ok (.Ok ())) (has : Has live j) :
        ∃ q ∈ packets.val, q.id.val = j ∧ optioned q.kind = true := by
      obtain ⟨k, add, run⟩ := bound run
      have := next_step add
      exact ih (by omega) run j has
    cases kind : q.kind with
    | TcpSackAck header =>
      rw [kind] at run
      simp only at run
      obtain ⟨⟨row, live1⟩, take, run⟩ := bound run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        rcases removed take j has with rfl | has
        · exact ⟨q, List.mem_of_getElem? (Route.slice_at read), rfl, by rw [kind]; rfl⟩
        · exact onward run has
    | TcpData header =>
      rw [kind] at run
      simp only at run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        exact onward run has
    | _ => rw [kind] at run; exact onward run has

/-- The returns of both checks of the live options. -/
structure Checked {A D : Type} (ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str))
    (data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)) (im : RustTime.image.SimulationImage) (a : A) (d : D) : Prop where
  run : ∃ ports ports' live live', validate.sack.gather im.nodes.deref im.host_states.deref im.switch_states.deref ports live = ok (.Ok (), ports', live') ∧
    validate.sack.settle ack data im.initial_packets.deref live' a d = ok (.Ok ())

/-- **Each live option belongs to a SACK acknowledgment of the image.** `hosted` and `switched` say that each state has an LP. -/
theorem known {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (hosted : ∀ k s, im.host_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Host ∧ (UScalar.cast .Usize n.state_slot).val = k)
    (switched : ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    (∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.optionsOf s.tcp_receivers) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true) ∧
    ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ p, replyIn (SwitchArm.optionsOf u.pfc) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true := by
  obtain ⟨_, _, _, live', gather, settle⟩ := checked.run
  have all := (gather_run _ rfl gather).2
  have ends := settle_run _ rfl settle
  rw [whole] at ends
  simp only [whole] at all
  have row {t : ReplyTable} {p : ℕ} (some' : replyIn t p ≠ none) : Has t p := has_iff.mpr fun no => some' (by simp [replyIn, no])
  constructor
  · intro s mem p some'
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := hosted k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact ends p (c s (slot ▸ at') p (row some'))
  · intro s mem u mu p some'
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := switched k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact ends p ((c s (slot ▸ at') u mu).2 p (row some'))

/-- **No port with SACK mixes trimming with PFC or telemetry.** -/
theorem compatible {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (switched : ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, Compatible u.pfc := by
  obtain ⟨_, _, _, live', gather, _⟩ := checked.run
  have all := (gather_run _ rfl gather).2
  simp only [whole] at all
  intro s mem u mu
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n, inside, kind, slot⟩ := switched k s at'
  obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
  have c := all i (Nat.zero_le _) n place
  unfold Covered at c
  rw [kind] at c
  simp only [whole] at c
  exact (c s (slot ▸ at') u mu).1

end DispatchProof.Accept.Options
