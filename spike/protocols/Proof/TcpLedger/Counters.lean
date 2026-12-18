import Proof.TcpLedger.Funded

namespace TcpSendProof

open Aeneas Aeneas.Std Result RustTcpLedger.image

variable {r : Request} {x z : SenderWords} {fill : Bool}
         {retry : Option U64} {ts : List Segment}

private def Indexed (r : Request) (base : U64) (ts : List Segment) (last : U64) : Prop :=
  last.val = base.val + ts.length ∧
    ∀ i t, ts[i]? = some t → t.id.val = r.node.val + r.count.val * (base.val + i)

private theorem cursor_step {t : Segment} {mid last : U64} (a : Acquire r x t.id mid)
    (tail : Indexed r mid ts last) : Indexed r x.cursor (t :: ts) last := by
  obtain ⟨value, inc⟩ := (acquire_iff _ _ _ _).mp a
  obtain ⟨count, earlier⟩ := tail
  refine ⟨by rw [List.length_cons]; omega, ?_⟩
  intro i v hit
  cases i with
  | zero =>
    cases hit
    exact value
  | succ i =>
    rw [List.getElem?_cons_succ] at hit
    rw [earlier i v hit, inc, Nat.add_assoc, Nat.add_comm 1 i]

theorem cursor_effect (plan : Plan r x retry fill ts z) :
    z.cursor.val = x.cursor.val + ts.length ∧
    ∀ i t, ts[i]? = some t → t.id.val = r.node.val + r.count.val * (x.cursor.val + i) := by
  change Indexed r x.cursor ts z.cursor
  induction plan with
  | idle | full => simp [Indexed]
  | retry alloc _ ih => exact cursor_step alloc ih
  | fresh _ add _ _ ih => exact cursor_step add.1 ih

theorem plan_counts (plan : Plan r x retry fill ts z)
    (internal : 0 < TcpProof.mss r.control) (mtu : 0 < r.mss.val) :
    let k := demand r x.next.val x.flight.val fill
    ts.length = k.1 + retry.toList.length ∧ z.packets.val = x.packets.val + k.1 ∧
    z.bytes.val = x.bytes.val + k.2 ∧ z.next.val = x.next.val + k.2 ∧
    z.flight.val = x.flight.val + k.2 := by
  induction plan with
  | idle x => simp [demand]
  | @full x call =>
    have zero := (stop_iff _ _ internal mtu).mp call
    unfold budget at zero
    rw [demand]
    simp [zero]
  | retry _ _ ih =>
    simp only [List.length_cons, Option.toList_some, Option.toList_none, List.length_nil,
      Nat.add_zero] at ih ⊢
    exact ⟨congrArg (· + 1) ih.1, ih.2⟩
  | fresh call add read _ ih =>
    obtain ⟨eq, positive⟩ := (offer_iff _ _ _ internal mtu).mp call
    simp only [Advance, checked_iff, show (1#u64).val = 1 from rfl] at add
    obtain ⟨_, seq, carried, sent, total⟩ := add
    simp only [phase_iff _ _ internal read, seq, carried, sent, total, demand_cons eq positive,
      List.length_cons, Option.toList_none, List.length_nil, Nat.add_zero] at ih ⊢
    omega

/-- The host counts all attempts, unlike the sender's fresh-only count.
    Every successful loop has a length representable as u64. -/
def Counted (sourced : U64) (ts : List Segment) (after : U64) : Prop :=
  ∃ n : U64, n.val = ts.length ∧ U64.checked_add sourced n = some after

theorem sourced_iff (plan : Plan r x retry fill ts z) (sourced after : U64) :
    Counted sourced ts after ↔ after.val = sourced.val + ts.length := by
  have count := (cursor_effect plan).1
  have bound := U64.le_max z.cursor
  rw [← U64.max_eq] at bound
  constructor
  · rintro ⟨n, len, step⟩
    rw [checked_iff, len] at step
    exact step
  · intro eq
    obtain ⟨n, len⟩ := TimeProof.word (n := ts.length) (by omega)
    exact ⟨n, len, by rwa [checked_iff, len]⟩

/-- Actual Aeneas vector pushes of the produced descriptors, starting at
    any buffer large enough for the batch. -/
abbrev Buffer := alloc.vec.Vec PacketDescriptor

def Store (r : Request) (before : Buffer) : List Segment → Buffer → Prop
  | [], out => out = before
  | t :: rest, out => ∃ mid, before.push (descriptor r t) = ok mid ∧ Store r mid rest out

theorem store_iff (r : Request) (before : Buffer) (ts : List Segment) :
    (∃ out, Store r before ts out ∧ out.val = before.val ++ ts.map (descriptor r)) ↔
      before.val.length + ts.length ≤ Usize.max := by
  constructor
  · rintro ⟨out, _, eq⟩
    have bound := out.property
    rwa [eq, List.length_append, List.length_map] at bound
  · induction ts generalizing before with
    | nil => exact fun _ => ⟨_, rfl, by simp⟩
    | cons t ts ih =>
      intro room
      rw [List.length_cons] at room
      obtain ⟨mid, run, value⟩ := Protocols.success
        (alloc.vec.Vec.push_spec before (descriptor r t) (by omega))
      obtain ⟨out, rest, eq⟩ := ih mid (by
        rw [value, List.length_append, List.length_singleton]
        omega)
      exact ⟨out, ⟨mid, run, rest⟩, by rw [eq, value]; simp⟩

theorem store_plan (plan : Plan r x retry fill ts z) (width : System.Platform.numBits = 64) :
    let empty : Buffer := alloc.vec.Vec.from [] (Nat.zero_le _)
    ∃ out, Store r empty ts out ∧ out.val = ts.map (descriptor r) := by
  let empty : Buffer := alloc.vec.Vec.from [] (Nat.zero_le _)
  have count := (cursor_effect plan).1
  have bound := U64.le_max z.cursor
  have h : Usize.max = U64.max := by
    rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, width, U64.max_eq]
    rfl
  have room : empty.val.length + ts.length ≤ Usize.max := by
    change 0 + ts.length ≤ _
    rw [h, U64.max_eq]
    omega
  exact (store_iff r empty ts).mpr room

end TcpSendProof
