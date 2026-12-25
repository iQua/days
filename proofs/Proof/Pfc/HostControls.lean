import Proof.Pfc.ForecastPass
import Proof.Pfc.ValidatedCheckpoint
import Proof.Pfc.ValidatedHost

/-! # The control frames that reach a host

`reserve::controls` counts, for each host, the frames that the switches can still send to it and those on the way. Here: in a run
at most so many reach the host. -/

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control RustTime.validate.pfc.reserve
open Forecast

/-- A control frame that reaches the host, and its lane. `sent` says that a switch sent it in this run; the others are on the way
in the image. -/
structure Reaching where
  command : Command
  lane : Nat
  sent : Bool

/-- **What a run delivers to the host `target`.** Each frame comes over a lane that ends there. Those of the image are different
frames of the image, each on the lane of its controller. The others are at most as many as the monitors at the lane can send. -/
structure Reached (target : Nat) (channels : List RemoteChannel) (signals : Signals) (installed : List Ingress)
    (table : Address → Option PfcIngressState) (raw : List Command) (xs : List Reaching) : Prop where
  ends : ∀ x ∈ xs, ∃ c, channels[x.lane]? = some c ∧ c.target.val = target
  old : ∃ rest, (((xs.filter (!·.sent)).map (·.command)) ++ rest).Perm raw
  lanes : ∀ x ∈ xs, x.sent = false → ∀ m, table (address x.command) = some m → m.control_channel_index.val = x.lane
  fresh : ∀ i, (xs.filter fun x => x.sent && x.lane == i).length ≤ onIndex byLane signals i installed

variable {table : Address → Option PfcIngressState} {raw : List Command} {xs : List Reaching}

private def inLane (table : Address → Option PfcIngressState) (i : Nat) (c : Command) : Bool :=
  (table (address c)).any fun m => m.control_channel_index.val == i

private theorem sum_step {f g : Nat → Nat} (ps : List Nat) (mono : ∀ p, f p ≤ g p) (extra : Bool)
    (hit : extra → ∃ p ∈ ps, f p < g p) : (ps.map f).sum + extra.toNat ≤ (ps.map g).sum := by
  induction ps generalizing extra with
  | nil => cases extra <;> simp_all
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have same := mono p
    by_cases more : f p < g p
    · have tail := ih false (by simp)
      cases extra <;> simp at tail ⊢ <;> omega
    · have tail := ih extra fun on => by
        obtain ⟨q, member, grows⟩ := hit on
        rcases List.mem_cons.mp member with rfl | later
        · contradiction
        · exact ⟨q, later, grows⟩
      omega

/-- The frames of the image on lane `i` are among those that the validator grouped by lane and class. -/
private theorem image_lane (declared : ∀ c ∈ raw, Declared table c) (i : Nat) :
    (raw.filter (inLane table i)).length ≤ onTheWay (pendingBits table raw) (i % 2^32) := by
  induction raw with
  | nil => simp
  | cons c tail ih =>
    obtain ⟨m, atKey, priority, _⟩ := declared c (.head _)
    have rest := ih fun a ha => declared a (.tail _ ha)
    have grow : onTheWay (pendingBits table tail) (i % 2^32) + (inLane table i c).toNat ≤
        onTheWay (pendingBits table (c :: tail)) (i % 2^32) := by
      apply sum_step
      · intro p
        unfold pendingBits
        split_ifs <;> try exact le_rfl
        unfold assignments
        rw [List.filter_cons]
        split <;> simp
      · intro on
        simp only [inLane, atKey, Option.any_some, beq_iff_eq] at on
        refine ⟨c.2.priority.val, List.mem_range.mpr priority, ?_⟩
        have hl : m.control_channel_index.val < 2^UScalarTy.U32.numBits := by scalar_tac
        have hp : c.2.priority.val < 2^UScalarTy.U8.numBits := by scalar_tac
        have lane : UScalar.ofNatCore (ty := .U32) _ hl = m.control_channel_index :=
          (UScalar.eq_equiv _ _).mpr (UScalar.ofNatCore_val_eq hl)
        have prio : UScalar.ofNatCore (ty := .U8) _ hp = c.2.priority :=
          (UScalar.eq_equiv _ _).mpr (UScalar.ofNatCore_val_eq hp)
        rw [← on, Nat.mod_eq_of_lt (show m.control_channel_index.val < 2^32 from hl)]
        simp only [pendingBits, dite_eq_left hl, dite_eq_left hp, lane, prio]
        simp [assignments, belongs, atKey]
    rw [List.filter_cons]
    cases hit : inLane table i c <;> simp [hit] at grow rest ⊢ <;> omega

variable {target : Nat} {channels : List RemoteChannel} {work : List ControlWork} {signals : Signals} {installed : List Ingress}
  {a z : Origins} {b w : Charges}

private theorem one_lane (reached : Reached target channels signals installed table raw xs)
    (pass : Pass signals a b installed z w) (healthy : Healthy installed) (declared : ∀ c ∈ raw, Declared table c) (i : Nat) :
    (xs.filter fun x => x.lane == i).length ≤ (w i).frames.val + onTheWay (pendingBits table raw) (i % 2^32) := by
  have both : (xs.filter fun x => x.lane == i).length =
      (xs.filter fun x => x.sent && x.lane == i).length + ((xs.filter (!·.sent)).filter fun x => x.lane == i).length := by
    rw [List.filter_filter]
    clear reached
    induction xs with
    | nil => rfl
    | cons x xs ih => cases s : x.sent <;> by_cases l : x.lane = i <;> simp [s, l, ih] <;> omega
  have fresh := (reached.fresh i).trans ((Nat.le_add_left _ _).trans (pass.totals healthy i).2)
  obtain ⟨rest, some'⟩ := reached.old
  have old : ((xs.filter (!·.sent)).filter fun x => x.lane == i).length ≤ (raw.filter (inLane table i)).length := by
    rw [← (some'.filter (inLane table i)).length_eq, List.filter_append, List.length_append]
    refine le_trans ?_ (Nat.le_add_right _ _)
    rw [List.filter_map, List.length_map]
    refine le_of_eq (congrArg List.length (List.filter_congr fun x mem => ?_))
    obtain ⟨mem, image⟩ := List.mem_filter.mp mem
    obtain ⟨m, at', _⟩ := declared x.command (some'.mem_iff.mp (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, image⟩))))
    simp [inLane, at', reached.lanes x mem (by simpa using image) m at']
  have := image_lane declared i
  omega

/-- **At most as many control frames reach a host as `reserve::controls` counts.** -/
theorem Reached.counted {I S : Type} {ops : Actions S} {log : Log ops} {index : Index I} {ctx : I} {initial final : S}
    (reached : Reached target channels signals installed table raw xs)
    (pass : Pass signals a b installed z w) (healthy : Healthy installed)
    (journal : Journal log index ctx table initial final raw)
    (aligned : work.length = channels.length) (slots : ∀ i, i < channels.length → work[i]? = some (w i)) :
    xs.length ≤ stillArriving (pendingBits table raw) target 0 channels work := by
  have declared := (imported log journal.lookup journal.run).1
  have from' : ∀ n i, channels.length - i = n → (xs.filter fun x => decide (i ≤ x.lane)).length ≤
      stillArriving (pendingBits table raw) target i (channels.drop i) (work.drop i) := by
    intro n
    induction n with
    | zero =>
      intro i left
      rw [List.filter_eq_nil_iff.mpr fun x mem => by
        obtain ⟨c, at', _⟩ := reached.ends x mem
        have := (List.getElem?_eq_some_iff.mp at').choose
        simp; omega]
      exact Nat.zero_le _
    | succ n ih =>
      intro i left
      have more : i < channels.length := by omega
      have inside : i < work.length := by omega
      have here := one_lane reached pass healthy declared i
      have rest := ih (i + 1) (by omega)
      have both : (xs.filter fun x => decide (i ≤ x.lane)).length =
          (xs.filter fun x => x.lane == i).length + (xs.filter fun x => decide (i + 1 ≤ x.lane)).length := by
        clear reached here rest ih
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rcases Nat.lt_trichotomy x.lane i with l | l | l
          · simp [Nat.not_le.mpr l, Nat.ne_of_lt l, Nat.not_lt.mpr (Nat.le_of_lt l), ih]
          · simp [l, ih]; omega
          · simp [Nat.le_of_lt l, Nat.ne_of_gt l, l, ih]; omega
      rw [List.drop_eq_getElem_cons more, List.drop_eq_getElem_cons inside, stillArriving, both]
      have slot : work[i] = w i := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans (slots i more))
      split
      · rw [slot]; omega
      · rename_i other
        have none : (xs.filter fun x => x.lane == i) = [] := List.filter_eq_nil_iff.mpr fun x mem => by
          obtain ⟨c, at', is⟩ := reached.ends x mem
          rintro on
          simp only [beq_iff_eq] at on
          rw [on, List.getElem?_eq_getElem more] at at'
          exact other (Option.some.inj at' ▸ is)
        rw [none]
        simpa using rest
  simpa using from' _ 0 rfl

end PfcControl.Validated
