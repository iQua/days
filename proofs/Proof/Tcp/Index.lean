import Proof.Tcp.Limits
import Proof.Tcp.Arith

/-! The imported ACK index. Credit is once per eligible instant in event
order. Other imported ACKs buy their own slots. Entries past stop still
count for the unreleased-stage check. -/

namespace TcpProof.Admit

open Aeneas Aeneas.Std Result RustTime TcpStream

set_option maxHeartbeats 700000

def completion (e : event.Event) : Bool :=
  match e.kind with
  | .TxComplete => true
  | _ => false

theorem is_completion (e : event.Event) :
    event.EventKind.Insts.CoreCmpPartialEqEventKind.eq e.kind .TxComplete = ok (completion e) := by
  unfold completion
  cases e.kind <;> rfl

def sibling (arrival : event.Event) (lookup : event.EventKey → Option event.Event)
    (time seq : ℕ) : Prop :=
  ∃ (k : event.EventKey) (s : event.Event),
    k.origin_node = arrival.key.origin_node ∧ k.phase = 1#u16 ∧ k.time_ns.val = time ∧
    k.origin_seq.val + 1 = seq ∧ lookup k = some s ∧ completion s ∧ s.payload = arrival.payload

theorem at_key (arrival : event.Event) (lookup : event.EventKey → Option event.Event)
    (t i : U64) (v : i.val + 1 = arrival.key.origin_seq.val) :
    let key := {arrival.key with time_ns := t, phase := 1#u16, origin_seq := i}
    sibling arrival lookup t.val arrival.key.origin_seq.val ↔
      ∃ s, lookup key = some s ∧ completion s ∧ s.payload = arrival.payload := by
  intro key
  constructor
  · rintro ⟨k, s, onode, ph, ti, origin, get, ok, eq⟩
    have it : k.origin_seq = i := UScalar.eq_of_val_eq (by omega)
    have tt : k.time_ns = t := UScalar.eq_of_val_eq ti
    have e : k = key := by
      unfold key
      cases k
      simp only at onode ph it tt
      simp only [onode, ph, it, tt]
    exact ⟨s, e ▸ get, ok, eq⟩
  · rintro ⟨s, get, ok, eq⟩
    exact ⟨key, s, rfl, rfl, rfl, v, get, ok, eq⟩

theorem serialized {T : Type}
    (get : core.ops.function.FnOnce T event.EventKey (Option event.Event))
    (x : T) (e : event.Event) (prop first : U64)
    (lookup : event.EventKey → Option event.Event) (read : ∀ k, get.call_once x k = ok (lookup k)) :
    ∃ b, validate.tcp.serialized get e prop first x = ok b ∧
      (b ↔ e.key.time_ns.val - prop.val ≤ first.val ∨
        sibling e lookup (e.key.time_ns.val - prop.val) e.key.origin_seq.val) := by
  let t := core.num.U64.saturating_sub e.key.time_ns prop
  change ∃ b, _ ∧ (b = true ↔ _)
  rewrite [← sat_sub_val]
  simp only [validate.tcp.serialized, lift, bind_ok, UScalar.le_equiv]
  by_cases h : t.val ≤ first.val
  · exact ⟨true, by rw [ite_eq_left h], by exact iff_of_true rfl (Or.inl h)⟩
  rw [ite_eq_right h, or_iff_right h]
  have sub := U64.checked_sub_bv_spec e.key.origin_seq 1#u64
  have one : (1#u64).val = 1 := rfl
  cases hi : U64.checked_sub e.key.origin_seq 1#u64 <;> rw [hi] at sub
  · refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨k, s, _, _, _, v, _⟩
    omega
  · rename_i i
    have iv : i.val + 1 = e.key.origin_seq.val := by omega
    have fe : event.event_phase .TxComplete = ok 1#u16 := rfl
    have key := at_key e lookup t i iv
    dsimp only at key
    rewrite [key]
    simp only [fe, bind_ok, read]
    cases lookup {e.key with time_ns := t, phase := 1#u16, origin_seq := i} with
    | none => exact ⟨false, rfl, by simp⟩
    | some s =>
      simp only [is_completion, bind_ok, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
        Option.some.injEq, exists_eq_left']
      split <;> refine ⟨_, rfl, ?_⟩ <;> simp_all

structure Counts where
  total : ℕ
  inside : ℕ
  serial : ℕ
  last : ℕ

abbrev Acks := validate.PreloadedTcpAcks

def counts (a : Acks) : Counts :=
  ⟨a.total.val, a.within_stop_time.val, a.serialized.val, a.last_serialized_ns.val⟩

def eligible (c : Counts) (t : ℕ) (within serial : Bool) : Bool :=
  within && serial && (c.serial == 0 || c.last != t)

def observe (c : Counts) (t : ℕ) (within serial : Bool) : Counts :=
  let use := eligible c t within serial
  ⟨c.total + 1, c.inside + within.toNat, c.serial + use.toNat, if use then t else c.last⟩

def ValidCounts (c : Counts) : Prop := c.serial ≤ c.inside ∧ c.inside ≤ c.total

theorem observe_valid (c : Counts) (t : ℕ) (w s : Bool) (h : ValidCounts c) :
    ValidCounts (observe c t w s) := by
  unfold ValidCounts observe eligible at *
  have le : (c.serial == 0 || c.last != t).toNat ≤ 1 := by
    cases (c.serial == 0 || c.last != t) <;> decide
  cases w <;> cases s <;> simp <;> omega

theorem plus_one (n : U64) (h : n.val < word) :
    ∃ m, n + 1#u64 = ok m ∧ m.val = n.val + 1 := by
  obtain ⟨m, run, v⟩ := Protocols.success (U64.add_spec (x := n) (y := 1#u64) (by
    simp only [U64.max_eq, show (1#u64).val = 1 by rfl]; unfold word at h; omega))
  exact ⟨m, run, by simpa using v⟩

theorem observe_refines {T : Type} (get : core.ops.function.FnOnce T Unit Bool) (x : T)
    (a : Acks) (t : U64) (within serial : Bool) (read : get.call_once x () = ok serial)
    (h : ValidCounts (counts a)) (space : a.total.val < word) :
    ∃ a', a.observe get t within x = ok a' ∧
      counts a' = observe (counts a) t.val within serial ∧ ValidCounts (counts a') := by
  have good := observe_valid (counts a) t.val within serial h
  simp only [ValidCounts, counts] at h
  obtain ⟨n, inc, nv⟩ := plus_one a.total space
  obtain ⟨w, inside, wv⟩ := plus_one a.within_stop_time (by omega)
  obtain ⟨s, credit, sv⟩ := plus_one a.serialized (by omega)
  suffices run : ∃ b, validate.PreloadedTcpAcks.observe get a t within x = ok b ∧
      counts b = observe (counts a) t.val within serial by
    obtain ⟨b, r, v⟩ := run
    exact ⟨b, r, v, v.symm ▸ good⟩
  simp only [validate.PreloadedTcpAcks.observe, inc, inside, credit, bind_ok, read, bne_iff_ne,
    ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 by rfl]
  cases within <;> cases serial <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> refine ⟨_, rfl, ?_⟩ <;> simp_all [counts, observe, eligible]

end TcpProof.Admit
