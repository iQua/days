import Proof.RoceTick.History

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

def Pair.floor (a : Pair) : Option Nat :=
  if a.r.window_parked then some a.g.next_emission.departure_time_ns.val else none

structure Corresponds (a : Pair) (f : FlowTrack) : Prop where
  steady : Steady a
  config : f.config = a.config
  state : f.state = a.view
  dataClass : f.dataClass = a.dataClass.val
  known : f.rateBps = some a.rate
  controller : f.controller = none
  floor : f.windowParkFloor = a.floor

def lookup (d : Network) (s : World) (key : Nat × Nat) : Option Pair :=
  if key.1 = (d.owner key.2).val then s.pairs key.2 else none

def copies : Option Pair → Option FlowTrack → Prop
  | none, none => True
  | some a, some f => Corresponds a f
  | _, _ => False

def nextId (d : Network) (s : World) (n : Nat) : Nat :=
  n + d.count.val * (s.hosts n).seq.val

/-- Every entry, even on another node, is related to the word world.
    The last issued ID lies strictly below the next source allocation. -/
structure Aligned (d : Network) (s : World) (p : SenderTrack) : Prop where
  flow : ∀ key, copies (lookup d s key) (p.flows.get? key)
  next : ∀ n last, p.lastPayload.get? n = some last → last < nextId d s n
  idle : p.expectation = none
  quiet : p.hostPausedLinks = ∅
  given : p.stop = {}

inductive Prior (d : Network) (p : SenderTrack) (a : Pair) : Prop
  | fresh (empty : p.flows.get? (a.slot d) = none) (init : Initial a)
  | known {f} (entry : p.flows.get? (a.slot d) = some f) (good : Corresponds a f)

theorem Aligned.starting (d : Network) (hosts : Nat → Counters) : Aligned d (start hosts) {} := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro key
    simp [lookup, start, copies]
  · simp

theorem Aligned.prior {d : Network} {s : World} {p : SenderTrack} (h : Aligned d s p)
    {a : Pair} {k : event.EventKey} (arrival : Arrives d s a k) : Prior d p a := by
  have pair := h.flow (a.slot d)
  have previous := arrival.previous
  rw [show lookup d s (a.slot d) = s.pairs a.flow by simp [lookup, Pair.slot, Pair.node]] at pair
  cases hp : s.pairs a.flow <;> cases hf : p.flows.get? (a.slot d) <;>
    simp only [hp, hf, copies] at pair previous
  · exact .fresh hf previous
  · subst_vars
    exact .known hf pair

theorem Prior.ready {d : Network} {s : World} {p : SenderTrack} {a : Pair} {k : event.EventKey}
    (h : Prior d p a) (arrival : Arrives d s a k) :
    Steady a ∧ Ready (params d s a k) a.g a.r k := by
  have active : Steady a := by
    cases h with
    | fresh _ init => exact init.1
    | known _ good => exact good.steady
  exact ⟨active, active.config, active.state, arrival.armed, arrival.departure, rfl, arrival.phase⟩

theorem Aligned.closed {d : Network} {s : World} {p : SenderTrack} (h : Aligned d s p)
    (ending : Ends d s) : Closed d.stop.val d.horizon p := by
  refine ⟨h.given, h.idle, ?_⟩
  intro key f entry
  have pair := h.flow key
  rw [entry, lookup] at pair
  split at pair
  · cases ha : s.pairs key.2 with
    | none => simp [ha, copies] at pair
    | some a =>
      simp only [ha, copies] at pair
      rw [pair.config, pair.state]
      exact ⟨pair.steady.interval, ending _ _ ha⟩
  · contradiction

theorem lookup_write (d : Network) (s : World) (a : Pair) (o : Output) (key : Nat × Nat) :
    lookup d (write d s a o) key =
      if a.slot d = key then some (advance a o) else lookup d s key := by
  rcases key with ⟨n, id⟩
  by_cases eq : id = a.flow
  · subst id
    simp [lookup, write, Pair.slot, Pair.node, eq_comm]
    split <;> rfl
  · simp [lookup, write, Pair.slot, eq, Ne.symm eq]

def projected (d : Network) (s : World) (a : Pair) (k : event.EventKey) (o : Output) (line : Nat) :=
  row (params d s a k) a.g a.r k a.dataClass o line

theorem allocation {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    (line : Nat) (h : Faithful (params d s a k) a.g a.r false o) :
    (projected d s a k o line).emittedPayload =
        o.sent.map (fun _ => nextId d s (a.node d).val) ∧
      o.seq.val = (s.hosts (a.node d).val).seq.val + o.sent.isSome.toNat := by
  have data := h.payload
  have seq := h.seq
  rw [← h.emissionEq, Option.map_map] at data
  rw [← h.emissionEq, Option.isSome_map] at seq
  exact ⟨data, seq⟩

theorem Aligned.order {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    {p : SenderTrack} (align : Aligned d s p) (line : Nat)
    (h : Faithful (params d s a k) a.g a.r false o) :
    payloadOrder p (projected d s a k o line) := by
  intro id prev issued last
  rw [(allocation line h).1] at issued
  simp at issued
  rw [← issued.2]
  exact align.next _ _ last

theorem Aligned.cursor {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    {p : SenderTrack} (align : Aligned d s p) (line : Nat)
    (h : Faithful (params d s a k) a.g a.r false o) (count : 0 < d.count.val)
    (n last : Nat) (mem : (nextPayload p (projected d s a k o line)).get? n = some last) :
    last < nextId d (write d s a o) n := by
  obtain ⟨pay, seq⟩ := allocation line h
  rw [nextPayload, pay] at mem
  cases hs : o.sent with
  | none =>
    rw [hs] at seq mem
    simp only [Option.map_none] at mem
    simp only [Option.isSome_none, Bool.toNat_false, Nat.add_zero] at seq
    have before := align.next n last mem
    simp only [nextId, write]
    split
    · subst n
      rw [seq]
      exact before
    · exact before
  | some sent =>
    rw [hs] at seq mem
    have node : (projected d s a k o line).nodeId = (a.node d).val := rfl
    simp only [Option.map_some, node, Std.HashMap.get?_insert, beq_iff_eq] at mem
    simp only [Option.isSome_some, Bool.toNat_true] at seq
    by_cases eq : (a.node d).val = n
    · subst n
      rw [ite_eq_left rfl, Option.some.injEq] at mem
      rw [← mem]
      simp [nextId, write, seq, Nat.mul_add]
      exact count
    · rw [ite_eq_right eq] at mem
      have before := align.next _ _ mem
      simpa [nextId, write, Ne.symm eq] using before

end RoceTickProof
