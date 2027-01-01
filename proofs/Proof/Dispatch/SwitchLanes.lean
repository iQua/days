import Proof.Dispatch.SwitchPause
import Proof.Dispatch.SwitchReady
import Proof.Dispatch.Pausing
import Proof.Dispatch.ControlFrame

/-! # The first pause frame at a FIFO port builds its class order

`pfc::reception::ensure` builds the class order of a port when the first pause frame reaches it,
from the packets that wait there. `indexed` is that order, as a function of the queue. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm PfcControl
open ControlFrame (result)
open HostArm (seenAt)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The table of the orders -/

private abbrev pairs := Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize

private theorem compared (slot a queue b : Usize) :
    pairs.cmp (slot, queue) (a, b) = ok ((compare slot.val a.val).then (compare queue.val b.val)) := by
  simp only [Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, bind_ok]
  cases compare slot.val a.val <;> rfl

/-- The class order at one switch and queue. -/
private def at' (es : List ((Usize × Usize) × Order)) (i j : Nat) : Option Order :=
  (es.find? fun e => e.1.1.val = i ∧ e.1.2.val = j).map (·.2)

private theorem placed {slot queue : Usize} {o : Order} :
    ∀ {es out : List ((Usize × Usize) × Order)}, Entries.place pairs.cmp (slot, queue) o es = ok out →
      (∀ e ∈ es, ¬(e.1.1.val = slot.val ∧ e.1.2.val = queue.val)) →
      ∀ i j, at' out i j = if i = slot.val ∧ j = queue.val then some o else at' es i j
  | [], out, run, _, i, j => by
    cases same run
    by_cases hit : i = slot.val ∧ j = queue.val
    · obtain ⟨rfl, rfl⟩ := hit; simp [at']
    · have miss : ¬(slot.val = i ∧ queue.val = j) := fun eq => hit ⟨eq.1.symm, eq.2.symm⟩
      simp [at', hit, miss]
  | ⟨⟨a, b⟩, v⟩ :: es, out, run, no, i, j => by
    have here := no _ List.mem_cons_self
    rw [Entries.place, compared, bind_ok] at run
    split at run
    · cases same run
      by_cases hit : i = slot.val ∧ j = queue.val
      · obtain ⟨rfl, rfl⟩ := hit; simp [at']
      · have miss : ¬(slot.val = i ∧ queue.val = j) := fun eq => hit ⟨eq.1.symm, eq.2.symm⟩
        simp only [at', List.find?_cons, miss, hit, decide_false, ↓reduceIte]
    · obtain ⟨tail, rest, run⟩ := bound run
      cases same run
      have ih := placed rest (fun e mem => no e (List.mem_cons_of_mem _ mem)) i j
      by_cases hit : a.val = i ∧ b.val = j
      · have ne : ¬(i = slot.val ∧ j = queue.val) := fun eq =>
          here ⟨hit.1.trans eq.1, hit.2.trans eq.2⟩
        simp [at', hit, ne]
      · simp only [at', List.find?_cons, hit, decide_false] at ih ⊢
        exact ih

private theorem replaced {slot queue : Usize} {o : Order}
    {front rest : List ((Usize × Usize) × Order)} {k : Usize × Usize} {w : Order} (one : k.1.val = slot.val)
    (two : k.2.val = queue.val) (no : ∀ e ∈ front, ¬(e.1.1.val = slot.val ∧ e.1.2.val = queue.val)) (i j : Nat) :
    at' (front ++ (k, o) :: rest) i j = if i = slot.val ∧ j = queue.val then some o
      else at' (front ++ (k, w) :: rest) i j := by
  simp only [at', List.find?_append, List.find?_cons]
  by_cases eq : i = slot.val ∧ j = queue.val
  · obtain ⟨rfl, rfl⟩ := eq
    have none' : front.find? (fun e => decide (e.1.1.val = slot.val ∧ e.1.2.val = queue.val)) = none := by
      rw [List.find?_eq_none]; intro e mem; simpa using no e mem
    rw [none']; simp [one, two]
  · have miss : ¬(k.1.val = i ∧ k.2.val = j) := fun h =>
      eq ⟨h.1.symm.trans one, h.2.symm.trans two⟩
    simp [miss, eq]

/-- **`install` writes the order of one port**, and no other. -/
theorem order_installed_at {x y : Rust} {slot queue : Usize} {o : Order}
    (run : scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install
      x slot queue o = ok y) : ∃ t, y = { x with switch_pfc_orders := t } ∧
      ∀ i j, orderAt t i j = if i = slot.val ∧ j = queue.val then some o else orderAt x.switch_pfc_orders i j := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install at run
  dsimp only at run
  obtain ⟨table, make, run⟩ := bound run
  obtain ⟨map, rfl, old⟩ : ∃ map, table = some map ∧ ∀ i j, at' map.entries i j = orderAt x.switch_pfc_orders i j := by
    cases have' : x.switch_pfc_orders with
    | none =>
      simp only [have', core.option.Option.is_none, Option.isNone_none, ite_true] at make
      obtain ⟨m, new, make⟩ := bound make
      cases same make
      cases same new
      exact ⟨_, rfl, fun i j => rfl⟩
    | some map =>
      simp only [have', core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false] at make
      cases same make
      exact ⟨_, rfl, fun i j => rfl⟩
  dsimp only at run
  obtain ⟨⟨was, m⟩, insert, run⟩ := bound run
  cases same run
  refine ⟨_, rfl, fun i j => ?_⟩
  change at' m.entries i j = _
  rw [← old i j]
  unfold alloc.collections.btree.map.BTreeMap.insert Entries.insert at insert
  obtain ⟨⟨was', es⟩, inner, eq⟩ := bound insert
  clear insert
  cases same eq
  obtain ⟨found, search, insert⟩ := bound inner
  clear inner
  have around := split_at (found := found) search
  cases found with
  | none =>
    obtain ⟨es', place, insert⟩ := bound insert
    cases same insert
    exact placed place around i j
  | some hit =>
    obtain ⟨front, k, w, rest⟩ := hit
    obtain ⟨all, one, two, no⟩ := around
    cases same insert
    rw [all]
    exact replaced one two no i j

theorem order_installed {x y : Rust} {slot queue : Usize} {o : Order} (zero : queue.val = 0)
    (run : scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install
      x slot queue o = ok y) : ∃ t, y = { x with switch_pfc_orders := t } ∧
      ∀ i, orderAt t i = if i = slot.val then some o else orderAt x.switch_pfc_orders i := by
  obtain ⟨t, eq, order⟩ := order_installed_at run
  exact ⟨t, eq, fun i => by simpa [zero] using order i 0⟩

/-! ## The order -/

theorem result_some {α : Type} {m : Result α} {a : α} (is : result m = some a) : m = ok a := by
  cases m with
  | ret r => simp only [result, Result.match.ok] at is; cases is; rfl
  | vis e k => simp [result, Result.match.vis] at is
  | div => simp [result, Result.match.div] at is

/-- The class of a waiting packet, as the shipped code computes it. -/
def classOf (net : image.SimulationImage) (p : Seen) : Option Usize :=
  p.bind fun p => match result (scalar.flow_class net p.2.flow p.2.kind) with
    | some (.Ok c) => some c
    | _ => none

/-- Each packet in turn joins the lane of its class. -/
def laned (net : image.SimulationImage) : List Seen → Order → Option Order
  | [], o => some o
  | p :: rest, o => (classOf net p).bind fun c =>
      (result (scalar.pfc.order.PfcClassOrder.push ringOps o c)).bind (laned net rest)

/-- **The class order of a port whose queue is `seen`.** -/
def indexed (net : image.SimulationImage) (seen : List Seen) : Option Order :=
  (result (core.default.DefaultArray.default 8#usize
    (alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault U64))).bind fun empty =>
      laned net seen ⟨0#u64, empty⟩

/-- The class of a stored packet, as each lookup of the shipped engine reads it. -/
def residentClass (x : Rust) (id : event.PayloadId) : Result (core.result.Result Usize scalar.ExecutionError) := do
  let r ← scalar.resident_packet x.packets id
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue d => scalar.flow_class x.image d.flow d.kind
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
      (core.convert.FromSame scalar.ExecutionError) residual

/-- A lookup that reads the class of a packet from the table. -/
def Classes {T : Type} (lookup : Switch.ClassRead T) (ctx : T) (x : Rust) : Prop :=
  ∀ id, lookup.call ctx id = residentClass x id

theorem class_seen {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {id : event.PayloadId}
    {p : Usize} (run : residentClass x id = ok (.Ok p)) :
    classOf x.image (seenAt x id) = some p := by
  unfold residentClass at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok d =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨e, stored, rfl⟩ := HostArm.packet_read inv read
  dsimp only at run
  simp only [classOf, seenAt, stored, Option.map_some, Option.bind_some, Resident.seen, resident, run]
  rfl

theorem build_loop {T : Type} {lookup : Switch.ClassRead T} {ctx : T} {x : Rust} (reads : Classes lookup ctx x)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {left right : Slice event.PayloadId} {out : Order} :
    ∀ (n : Nat) {o : Order} {i : Usize}, (left.val ++ right.val).length - i.val = n →
      scalar.pfc.order.PfcClassOrder.build_loop ringOps lookup left right ctx o i = ok (.Ok out) →
      laned x.image (((left.val ++ right.val).drop i.val).map (seenAt x)) o = some out := by
  intro n
  induction n with
  | zero =>
    intro o i size run
    rw [scalar.pfc.order.PfcClassOrder.build_loop.eq_def] at run
    dsimp only at run
    obtain ⟨n, add, run⟩ := bound run
    have total : n.val = (left.val ++ right.val).length := by
      have := UScalar.add_equiv left.len right.len
      rw [add] at this; simpa using this.2.1
    split at run
    · rename_i more
      have := (UScalar.lt_equiv _ _).mp more; omega
    · cases same run
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro o i size run
    rw [scalar.pfc.order.PfcClassOrder.build_loop.eq_def] at run
    dsimp only at run
    obtain ⟨m, add, run⟩ := bound run
    have total : m.val = (left.val ++ right.val).length := by
      have := UScalar.add_equiv left.len right.len
      rw [add] at this; simpa using this.2.1
    split at run
    swap
    · rename_i stop
      have := mt (UScalar.lt_equiv i m).mpr stop; omega
    have inside : i.val < (left.val ++ right.val).length := by omega
    obtain ⟨id, get, run⟩ := bound run
    have here : (left.val ++ right.val)[i.val] = id := by
      rw [Switch.at_refines event.PayloadId.Insts.CoreMarkerCopy left right i inside] at get
      exact same get
    obtain ⟨r, call, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok c =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    dsimp only at run
    obtain ⟨o1, push, run⟩ := bound run
    obtain ⟨next, step, run⟩ := bound run
    have eq : next.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [step] at this; simpa using this.2.1
    rw [List.drop_eq_getElem_cons inside, here, List.map_cons, laned, class_seen inv ((reads id).symm.trans call),
      Option.bind_some, push, show result (ok o1) = some o1 from rfl, Option.bind_some, ← eq]
    exact ih (by omega) run

/-- **The shipped build is `indexed`**, for every place where the ring of the queue wraps. -/
theorem built {T : Type} {lookup : Switch.ClassRead T} {ctx : T} {x : Rust} (reads : Classes lookup ctx x)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {q : HostArm.Contents} {left right : Slice event.PayloadId}
    {empty} {out : Order} (whole : left.val ++ right.val = q.contents)
    (fresh : core.default.DefaultArray.default 8#usize
      (alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault U64) = ok empty)
    (run : scalar.pfc.order.PfcClassOrder.build ringOps lookup empty left right ctx = ok (.Ok out)) :
    indexed x.image (seenOf x q.contents) = some out := by
  have := build_loop reads inv _ rfl run
  rw [show (0#usize).val = 0 from rfl, List.drop_zero, whole] at this
  rw [indexed, fresh]
  exact this

/-- The two slices of a queue. -/
theorem sliced {q : HostArm.Contents} {left right : Slice event.PayloadId}
    (cut : alloc.collections.vec_deque.VecDeque.as_slices q = ok (left, right)) :
    left.val ++ right.val = q.contents ∧ q.contents.length ≤ Usize.max := by
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  · rename_i fits
    cases same cut; exact ⟨by simp [Slice.from_val], fits⟩
  · simp at cut

/-- The rows of a queue for a lookup in the table. -/
theorem rowed {T : Type} {lookup : Switch.ClassRead T} {ctx : T} {x : Rust} (reads : Classes lookup ctx x)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {ids : List event.PayloadId}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)} (all : List.Forall₂ (Entry x) ids xs)
    {left right : Slice event.PayloadId} (whole : left.val ++ right.val = ids) (fits : ids.length ≤ Usize.max) :
    Switch.Rows lookup ctx left right (xs.map Switch.waiter) := by
  have ds := described inv all
  refine Switch.Resident.rows ⟨whole.trans ds.ids_match, by rw [← all.length_eq]; exact fits, ds.classes, fun p mem => ?_⟩
  rw [reads]
  unfold residentClass
  have read : scalar.resident_packet x.packets p.2.id = ok (.Ok p.2) := ds.packet p mem
  have class' : scalar.flow_class x.image p.2.flow p.2.kind = _ := classed all p mem
  simp only [read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, class']

/-- **A packet joins the class order**, by the success of the call, and gets the next number.
    No bound on the length of the queue is needed. -/
theorem joins {o o1 : Order} {es : List Switch.Storage.Entry} {cursor : U64} {c : Usize} {w : Waiting}
    (table : Switch.Storage.Table (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) o es cursor)
    (class' : c.val = w.priority) (small : w.priority < 8)
    (run : scalar.pfc.order.PfcClassOrder.push ringOps o c = ok o1) :
    Switch.Storage.Table (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) o1
      (es ++ [(o.next_seq, w)]) cursor ∧ o1.next_seq.val = o.next_seq.val + 1 := by
  unfold scalar.pfc.order.PfcClassOrder.push at run
  obtain ⟨k, get, view⟩ := table.read c.val (class' ▸ small)
  simp only [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, get, bind_tc_ok, bind_ok, uncurry] at run
  obtain ⟨k', append, run⟩ := bound run
  obtain ⟨next, add, run⟩ := bound run
  cases same run
  have after : k'.contents = k.contents ++ [o.next_seq] := by
    have := same append; rw [← this]
  have inc : next.val = o.next_seq.val + 1 := by
    have := UScalar.add_equiv o.next_seq 1#u64
    rw [add] at this; simpa using this.2.1
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, inc⟩
  · intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact table.valid.priority e old
    · rw [List.mem_singleton.mp new]; exact small
  · rw [List.map_append, List.pairwise_append]
    refine ⟨table.valid.strict, by simp, fun a old b new => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at new
    rw [new]; exact table.valid.below a old
  · intro a mem
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · have := table.valid.below a old
      change a.val < next.val; omega
    · change o.next_seq.val < next.val; omega
  · have := table.valid.budget
    change 2 * next.val ≤ _
    simp only [List.length_append, List.length_singleton]; omega
  · intro p low
    have split : Switch.Storage.classKeys (es ++ [(o.next_seq, w)]) p =
        if w.priority = p then Switch.Storage.classKeys es p ++ [o.next_seq] else Switch.Storage.classKeys es p := by
      by_cases eq : w.priority = p <;> simp [Switch.Storage.classKeys, List.filter_append, eq]
    rw [split, Array.set_val_eq]
    by_cases eq : w.priority = p
    · subst eq
      rw [ite_eq_left rfl, class', List.getElem?_set_self (by simpa using small)]
      exact ⟨k', rfl, by rw [after, ← class', view]⟩
    · rw [ite_eq_right eq, List.getElem?_set_ne (by omega)]
      exact table.read p low

private theorem laned_table {x : Rust} {out : Order} {cursor : U64} {ids : List event.PayloadId}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)} (all : List.Forall₂ (Entry x) ids xs) :
    ∀ {o : Order} {es : List Switch.Storage.Entry},
      Switch.Storage.Table (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) o es cursor →
      o.next_seq.val = es.length → laned x.image (seenOf x ids) o = some out →
      ∃ es', Switch.Storage.Table (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) out es' cursor ∧
        es'.map Prod.snd = es.map Prod.snd ++ xs.map Switch.waiter := by
  induction all with
  | nil => intro o es table _ run; cases run; exact ⟨es, table, by simp⟩
  | @cons i p ids xs here _ ih =>
    intro o es table count run
    obtain ⟨e, stored, eq⟩ := here.stored
    rw [show seenOf x (i :: ids) = seenAt x i :: seenOf x ids from rfl, laned] at run
    obtain ⟨c, class', run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨o1, push, run⟩ := Option.bind_eq_some_iff.mp run
    have value : c.val = (Switch.waiter p).priority := by
      simp only [classOf, seenAt, stored, Option.map_some, Option.bind_some, Resident.seen, resident, eq] at class'
      split at class' <;> cases class'
      rename_i ran
      obtain ⟨f, look, value⟩ := HostArm.class_read (result_some ran)
      rw [here.flow] at look
      obtain rfl := Option.some.inj look
      exact value
    obtain ⟨table1, count1⟩ := joins table value (class_small p here.classes) (result_some push)
    obtain ⟨es', table', names⟩ := ih table1 (by simp [count1, count]) run
    exact ⟨es', table', by rw [names]; simp⟩

/-- **After the build, the class order agrees with the queue**, whatever the cursor is. -/
theorem indexed_lined {x : Rust} {ids : List event.PayloadId} {old : Option Order} {out : Order} {cursor : Nat} (later : U64)
    (named : (seenOf x ids).map (fun x => x.map fun y => y.2.id.val) = (ids.map (·.val)).map some)
    (lined : Lined x.image old cursor (seenOf x ids)) (is : indexed x.image (seenOf x ids) = some out) :
    Lined x.image (some out) later.val (seenOf x ids) := by
  obtain ⟨xs, all⟩ := entries named lined
  obtain ⟨empty, fresh, is⟩ := Option.bind_eq_some_iff.mp is
  have empties : ∀ p : Nat, p < 8 → ∃ k, empty.val[p]? = some k ∧
      alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global) k = [] := by
    intro p small
    have eq := result_some fresh
    unfold core.default.DefaultArray.default at eq
    obtain ⟨lane, new, eq⟩ := bound eq
    cases same new
    cases same eq
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨es, table, names⟩ := laned_table (cursor := later) all
    ⟨Switch.Storage.empty later, fun p small => by simpa [Switch.Storage.classKeys] using empties p small⟩ rfl is
  refine ⟨lined.flows, fun o' mem => ?_⟩
  cases mem
  refine ⟨es, later, rfl, table, ?_⟩
  rw [seen_packets all, List.map_map]
  have := congrArg (List.map fun w : Waiting => (w.payload, some w.priority)) names
  rw [List.map_map] at this
  refine this.trans ?_
  rw [List.map_nil, List.nil_append, List.map_map]
  refine List.map_congr_left fun p mem => ?_
  obtain ⟨i, here⟩ := entry_of all p mem
  exact (label x.image p here.flow).symm

/-! ## The first open packet, with or without a class order -/

/-- Any gate bits are the bits of some pause mask. -/
theorem gated (bits : Array Bool 8#usize) : ∃ m, Switch.Mask bits m := by
  let rows := (List.range 8).map fun i => (i, if bits.val[i]? = some true then [0] else [])
  have keys : rows.Pairwise fun a b => (a.1 == b.1) = false := by
    refine List.pairwise_map.mpr (List.nodup_range.imp fun ne => ?_)
    simpa using ne
  refine ⟨Std.HashMap.ofList rows, fun i small => ?_⟩
  have look : (Std.HashMap.ofList rows).getD i [] = if bits.val[i]? = some true then [0] else [] :=
    Std.HashMap.getD_ofList_of_mem (k := i) (k' := i) (by simp) keys (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩)
  have inside : i < bits.val.length := by simpa using small
  rw [LeanGuard.Days.Semantics.Pfc.eligible, look, List.getElem?_eq_getElem inside]
  cases bits.val[i] <;> simp

/-- **`Waiting::first` finds the first packet whose class is open.** The class order, if the
    port has one, does not change which packet that is. -/
theorem first_clear {T : Type} {lookup : Switch.ClassRead T} {ctx : T} {x : Rust} (reads : Classes lookup ctx x)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {q : HostArm.Contents} {left right : Slice event.PayloadId}
    {old order : Option Order} {cursor : Nat} {node : event.NodeId} {bits : Array Bool 8#usize} {waiting : scalar.pfc.Waiting}
    {hit : Option (Usize × event.PayloadId)} {count : Usize}
    (cut : alloc.collections.vec_deque.VecDeque.as_slices q = ok (left, right))
    (named : (seenOf x q.contents).map (fun x => x.map fun y => y.2.id.val) = (q.contents.map (·.val)).map some)
    (lined : Lined x.image old cursor (seenOf x q.contents)) (which : order = none ∨ order = old)
    (load : scalar.pfc.order.Waiting.from_slices ringOps (left, right) order = ok waiting)
    (run : scalar.pfc.Waiting.first lookup waiting node bits ctx = ok (.Ok (hit, count))) :
    hit.map (·.2.val) = HostArm.firstClear x.image bits (q.contents.map UScalar.val) (seenOf x q.contents) := by
  obtain ⟨whole, fits⟩ := sliced cut
  obtain ⟨xs, all⟩ := entries named lined
  have rows := rowed reads inv all whole fits
  have kept : Switch.Stored (alloc.collections.vec_deque.VecDeque.contents (A := alloc.alloc.Global)) order xs := by
    rcases which with rfl | rfl
    · intro v mem; cases mem
    · exact SwitchArm.stored all lined
  obtain ⟨w, load', _, view⟩ := Switch.Storage.queue_view rings order rows
    (by rw [List.length_map, ← all.length_eq]; exact fits) kept
  cases same (load.symm.trans load')
  obtain ⟨m, mask⟩ := gated bits
  obtain ⟨hit', count', ran, first, _⟩ := Switch.waiting_refines view mask node
  cases same (ran.symm.trans run)
  have picked := congrArg (Option.map Prod.snd) first
  rw [Option.map_map] at picked
  refine Eq.trans picked ?_
  rw [Option.map_map, HostArm.firstClear]
  have zip : (q.contents.map UScalar.val).zip (seenOf x q.contents) = q.contents.map fun id => (id.val, seenAt x id) := by
    rw [seenOf, List.zip_map']; rfl
  rw [zip, List.find?_map, List.find?_map, Option.map_map, Option.map_map]
  clear rows kept view load load' first picked ran zip named lined whole fits cut run
  generalize q.contents = ids at all
  induction all with
  | nil => rfl
  | @cons i p ids xs here _ ih =>
    obtain ⟨e, stored, eq⟩ := here.stored
    have agree : (HostArm.clear x.image bits ∘ Prod.snd ∘ fun id => (id.val, seenAt x id)) i =
        LeanGuard.Days.Semantics.Pfc.eligible m (Switch.waiter p).priority := by
      have small := class_small p here.classes
      have bit := mask _ small
      simp only [Function.comp, HostArm.clear, seenAt, stored, Option.map_some, Option.all_some, Resident.seen, resident,
        eq, here.flow]
      change Option.all _ (bits.val[(Switch.waiter p).priority]?) = _
      rw [bit]; simp
    simp only [List.find?_cons, Function.comp] at ih agree ⊢
    rw [agree]
    split
    · simp [Switch.waiter, here.id]
    · exact ih

end DispatchProof.SwitchReady
