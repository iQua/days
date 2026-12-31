import Proof.Card.Call
import Proof.Time.Funs

/-!
# The store of Falcon's senders and receivers at a host

A host keeps its senders and its receivers of Falcon in two tables by flow. The generator of a flow has only a handle. The code looks an
end up, changes it, and puts it back. `senderAt` and `receiverAt` are what a look-up finds. A change of one flow leaves the ends of all
other flows and all of the other table as they were.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result RustTime RustTime.image

variable {V : Type}

/-- The entry of a flow in a table. -/
def entry (flow : event.FlowId) : List (event.FlowId × V) → Option V
  | [] => none
  | (f, v) :: rest => if f = flow then some v else entry flow rest

abbrev endsOf (host : Option SwiftHostReceivers) : Option FalconHost := host.bind (·.falcon)

/-- The sender of a flow at a host. -/
def senderAt (host : Option SwiftHostReceivers) (flow : event.FlowId) : Option falcon.FalconSender :=
  (endsOf host).bind fun f => entry flow f.senders.entries

/-- The receiver of a flow at a host. -/
def receiverAt (host : Option SwiftHostReceivers) (flow : event.FlowId) : Option falcon.FalconReceiver :=
  (endsOf host).bind fun f => entry flow f.receivers.entries

theorem compared (k t : event.FlowId) : event.FlowId.Insts.CoreCmpOrd.cmp k t = ok (compare k.val t.val) := by
  simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

private theorem split (k : event.FlowId) (es : List (event.FlowId × V)) :
    (Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok none ∧ entry k es = none) ∨
    ∃ before w after, Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok (some (before, k, w, after)) ∧
      entry k es = some w ∧ es = before ++ (k, w) :: after ∧
      ∀ v f, entry f (before ++ (k, v) :: after) = if f = k then some v else entry f es := by
  induction es with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k.val = t.val
    · obtain rfl : k = t := UScalar.eq_of_val_eq eq
      refine .inr ⟨[], w, es, ?_, by simp [entry], rfl, fun v f => ?_⟩
      · simp only [Entries.split, bind_ok, compared, Nat.compare_eq_eq.mpr]
      · by_cases same : k = f <;> simp [entry, same, eq_comm]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (Nat.compare_eq_eq.mp h)
      have apart : ¬t = k := fun h => eq (by rw [h])
      rcases ih with ⟨run, absent⟩ | ⟨before, v, after, run, found, rfl, put⟩
      · exact .inl ⟨by simp only [Entries.split, bind_ok, compared, run], by simp [entry, apart, absent]⟩
      · refine .inr ⟨(t, w) :: before, v, after, by simp only [Entries.split, bind_ok, compared, run],
          by simp [entry, apart, found], rfl, fun x f => ?_⟩
        rw [List.cons_append, entry, put, entry]
        by_cases first : t = f
        · subst first; simp [apart]
        · simp [first]

/-- A look-up without a change. -/
theorem read (m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global) (flow : event.FlowId) :
    alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow =
        ok (entry flow m.entries) := by
  have all : ∀ es : List (event.FlowId × V), Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp flow es = ok (entry flow es) := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨t, w⟩ := e
      by_cases eq : flow.val = t.val
      · obtain rfl : flow = t := UScalar.eq_of_val_eq eq
        simp only [Entries.find, bind_ok, compared, Nat.compare_eq_eq.mpr, entry, ite_true]
      · have other : compare flow.val t.val ≠ .eq := fun h => eq (Nat.compare_eq_eq.mp h)
        have apart : ¬t = flow := fun h => eq (by rw [h])
        simp only [Entries.find, bind_ok, compared, ih, entry, apart, ite_false]
  exact all m.entries

/-- A look-up with a way back. If the flow is there, a new value takes its place and nothing else changes. -/
theorem lent (m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global) (flow : event.FlowId) :
    ∃ back, alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow =
          ok (entry flow m.entries, back) ∧
      back none = m ∧ (∀ v, entry flow m.entries = some v → back (some v) = m ∧
        ∀ w f, entry f (back (some w)).entries = if f = flow then some w else entry f m.entries) := by
  unfold alloc.collections.btree.map.BTreeMap.get_mut
  rcases split flow m.entries with ⟨run, absent⟩ | ⟨before, w, after, run, found, eq, put⟩
  · have run : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries = _ := run
    exact ⟨fun _ => m, by simp only [run, bind_ok, absent], rfl, fun v some_ => by simp [absent] at some_⟩
  · have run : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries = _ := run
    refine ⟨fun
      | none => m
      | some v => ⟨before ++ (flow, v) :: after⟩, by simp only [run, bind_ok, found]; rfl, rfl, fun v some_ => ?_⟩
    obtain rfl : w = v := by simpa [found] using some_
    exact ⟨by cases m; exact congrArg _ eq.symm, put⟩

/-- The same look-up, read after it has returned. -/
theorem lent_ran {m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global} {flow : event.FlowId} {o back}
    (run : alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow = ok (o, back)) :
    o = entry flow m.entries ∧ back none = m ∧ (∀ v, o = some v → back (some v) = m ∧
      ∀ w f, entry f (back (some w)).entries = if f = flow then some w else entry f m.entries) := by
  obtain ⟨back', is, rest⟩ := lent m flow
  have same : (o, back) = (_, back') := CardProof.same (run.symm.trans is)
  cases same
  exact ⟨rfl, rest⟩

/-- The new value goes in the very place of the old one. This keeps the list of timer tokens in order. -/
theorem lent_place {m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global} {flow : event.FlowId} {v : V} {back}
    (run : alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow = ok (some v, back)) :
    ∃ l r, m.entries = l ++ (flow, v) :: r ∧ ∀ w, (back (some w)).entries = l ++ (flow, w) :: r := by
  unfold alloc.collections.btree.map.BTreeMap.get_mut at run
  rcases split flow m.entries with ⟨is, _⟩ | ⟨l, w, r, is, _, eq, _⟩
  · have is : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries = _ := is
    simp only [is, bind_ok] at run
    cases CardProof.same run
  · have is : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries = _ := is
    simp only [is, bind_ok] at run
    cases CardProof.same run
    exact ⟨l, r, eq, fun _ => rfl⟩

/-- What a change of one sender does to the store. -/
structure PutSender (flow : event.FlowId) (s : falcon.FalconSender) (host host' : Option SwiftHostReceivers) : Prop where
  senders : ∀ f, senderAt host' f = if f = flow then some s else senderAt host f
  receivers : ∀ f, receiverAt host' f = receiverAt host f
  swift : host'.map (·.receivers) = host.map (·.receivers)

/-- What a change of one receiver does to the store. -/
structure PutReceiver (flow : event.FlowId) (r : falcon.FalconReceiver) (host host' : Option SwiftHostReceivers) : Prop where
  receivers : ∀ f, receiverAt host' f = if f = flow then some r else receiverAt host f
  senders : ∀ f, senderAt host' f = senderAt host f
  swift : host'.map (·.receivers) = host.map (·.receivers)

/-- `host::falcon::ends` lends the ends of a host. -/
theorem ends_ran {host : Option SwiftHostReceivers} {o back} (run : scalar.host.falcon.ends host = ok (o, back)) :
    o = endsOf host ∧ back none = host ∧ ∀ x, o = some x → back (some x) = host ∧
      ∀ y, endsOf (back (some y)) = some y ∧ (back (some y)).map (·.receivers) = host.map (·.receivers) := by
  unfold scalar.host.falcon.ends at run
  cases host with
  | none => cases CardProof.same run; exact ⟨rfl, rfl, by simp⟩
  | some h =>
    try dsimp only at run
    split at run <;> rename_i eq
    · cases CardProof.same run
      exact ⟨by simp [endsOf, eq], rfl, by simp⟩
    · cases CardProof.same run
      refine ⟨by simp [endsOf], ?_, fun x some_ => ⟨?_, fun y => ⟨rfl, rfl⟩⟩⟩
      · cases h; simp_all
      · cases h; simp_all

theorem tokens_ne (a b : event.PayloadId) :
    core.cmp.PartialEq.ne.trait_default event.PayloadId.Insts.CoreCmpPartialEqPayloadId a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  exact UScalar.eq_equiv a b

/-- **`host::falcon::sender_mut` lends the sender of a flow.** If nothing is changed, the store stays as it was. A new sender takes the
place of the old one. -/
theorem sender_mut_ran {host : Option SwiftHostReceivers} {flow : event.FlowId} {o back}
    (run : scalar.host.falcon.sender_mut host flow = ok (o, back)) :
    o = senderAt host flow ∧ (o = none → back none = host) ∧ ∀ s, o = some s → back (some s) = host ∧
      ∀ s', PutSender flow s' host (back (some s')) := by
  unfold scalar.host.falcon.sender_mut at run
  obtain ⟨⟨f, put⟩, first, run⟩ := CardProof.ran run
  obtain ⟨is, keep, change⟩ := ends_ran first
  try dsimp only at run
  cases f with
  | none =>
    cases CardProof.same run
    exact ⟨by simp [senderAt, ← is], fun _ => keep, by simp⟩
  | some f =>
    obtain ⟨⟨q, put'⟩, second, run⟩ := CardProof.ran run
    obtain ⟨is', keep', change'⟩ := lent_ran second
    cases CardProof.same run
    obtain ⟨same, new⟩ := change f rfl
    refine ⟨by simp [senderAt, ← is, is'], fun _ => ?_, fun s some_ => ⟨?_, fun s' => ⟨fun g => ?_, fun g => ?_, (new _).2⟩⟩⟩
    · show put (some { f with senders := put' none }) = host
      rw [keep']; exact same
    · show put (some { f with senders := put' (some s) }) = host
      rw [(change' s some_).1]; exact same
    · show senderAt (put (some { f with senders := put' (some s') })) g = _
      simp only [senderAt, (new _).1, ← is, Option.bind_some, (change' s some_).2]
    · show receiverAt (put (some { f with senders := put' (some s') })) g = _
      simp only [receiverAt, (new _).1, ← is, Option.bind_some]

/-- The look-up of a receiver, as each function of the host that has one writes it out. -/
theorem receiver_ran {host : Option SwiftHostReceivers} {flow : event.FlowId} {f : FalconHost} {put : Option FalconHost → _}
    {o : Option falcon.FalconReceiver} {put'} (first : scalar.host.falcon.ends host = ok (some f, put))
    (second : alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd f.receivers flow =
          ok (o, put')) :
    o = receiverAt host flow ∧ put (some { f with receivers := put' none }) = host ∧
      ∀ r, o = some r → put (some { f with receivers := put' (some r) }) = host ∧
        ∀ r', PutReceiver flow r' host (put (some { f with receivers := put' (some r') })) := by
  obtain ⟨is, -, change⟩ := ends_ran first
  obtain ⟨is', keep', change'⟩ := lent_ran second
  obtain ⟨same, new⟩ := change f rfl
  refine ⟨by simp [receiverAt, ← is, is'], by rw [keep']; exact same, fun r some_ => ⟨?_, fun r' => ⟨fun g => ?_, fun g => ?_, (new _).2⟩⟩⟩
  · rw [(change' r some_).1]; exact same
  · simp only [receiverAt, (new _).1, ← is, Option.bind_some, (change' r some_).2]
  · simp only [senderAt, (new _).1, ← is, Option.bind_some]

end FalconProof
