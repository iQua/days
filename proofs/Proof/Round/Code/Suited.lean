import Proof.Round.Shipped
import Proof.Round.Code.Images

/-! # What a run with HPCC needs for its records stays true

`Suited` says that no route comes back to an LP and that each event is for its LP. No call and no merge changes the image. The events that an LP
gets are for it. So `Suited` holds at the start of each round if it holds at the start of the run. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor FelProof FelProof.Live DispatchProof LocalProof RoundProof

variable {m : Mark} {HPCC S W F T : Bool} {pin : Nat → Prop} {n k : Node} {a : Raw} {x y : Seat} {l l' : State} {fs : List Mail} {cs : List Raw}

theorem withdraw_mem {ts : List scalar.SupersededTimer} {es : List Event} {e : Event} (mem : e ∈ ts.foldr withdraw es) : e ∈ es := by
  induction ts with
  | nil => exact mem
  | cons t ts ih => exact ih (List.mem_of_mem_eraseP mem)

/-! ## One call -/

theorem calls_image (call : Calls HPCC S F T k a l l' cs) : l'.image = l.image := by
  obtain ⟨h, v, _, run, _⟩ := call
  cases F with
  | true => exact (Image.scalar.TransitionState.dispatch_swift_selected _ _ _ _ _ _ _ l.image rfl _ run).2.1
  | false => obtain ⟨o, run⟩ := run; exact (Image.scalar.TransitionState.dispatch_selected _ _ _ _ _ _ _ _ _ l.image rfl _ run).2.1

theorem works_image (call : Works HPCC S F T k a l l' cs fs) : l'.image = l.image := by
  cases HPCC with
  | true => obtain ⟨rs, ⟨h, v, out, o, _, run, _⟩, _⟩ := call; exact (Image.scalar.TransitionState.dispatch_selected _ _ _ _ _ _ _ _ _ l.image rfl _ run).2.1
  | false => exact calls_image call.1

theorem hands_image {kept : Option event.PayloadId} {bs : List Raw} (H : Hands S kept l bs fs l') : l'.image = l.image := by
  induction H with
  | nil => rfl
  | cons _ _ _ ih => exact ih

theorem takes_image (take : Takes T n l fs l') : l'.image = l.image := by
  induction take with
  | nil => rfl
  | keep _ _ _ ih => exact ih
  | take _ _ run _ ih => exact ih.trans (Image.scalar.sack.TransitionState.take_sack _ _ _ _ _ rfl _ run).2

theorem blocks_image {bs : List (event.PayloadId × image.SackReply)} (B : Blocks n bs l l') : l'.image = l.image := by
  induction B with
  | nil => rfl
  | cons one _ ih => exact ih.trans (Image.scalar.sack.TransitionState.put_sack _ _ _ _ _ rfl _ one).2

/-- A turn does not change the image. -/
theorem turn_image (turn : Turn m HPCC S W T pin n a x y fs) : y.state.image = x.state.image := by
  obtain ⟨l₁, l₂, l₃, kept, k, cs, _, call, back, hands, takes, _⟩ := turn
  refine ((takes_image takes).trans (hands_image hands)).trans (Eq.trans ?_ (works_image call))
  rcases back with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- The events of an LP stay events for it. -/
theorem turn_mine (turn : Turn m HPCC S W T pin n a x y fs) (mine : ∀ e ∈ x.events, e.target = n.id.val) : ∀ e ∈ y.events, e.target = n.id.val := by
  obtain ⟨l₁, l₂, l₃, kept, k, cs, _, _, _, _, _, events⟩ := turn
  intro e mem
  rw [events] at mem
  rcases (mem_insertEvents_iff ..).mp mem with mem | mem
  · obtain ⟨b, inside, rfl⟩ := List.mem_map.mp mem
    exact congrArg UScalar.val (of_decide_eq_true (List.mem_filter.mp inside).2)
  · exact mine e (List.mem_of_mem_erase (withdraw_mem mem))

theorem turns_image {h : Nat} (turns : Turns m HPCC S W T h pin n x fs y) : y.state.image = x.state.image := by
  induction turns with
  | over => rfl
  | turn _ one _ ih => exact ih.trans (turn_image one)

theorem turns_mine {h : Nat} (turns : Turns m HPCC S W T h pin n x fs y) (mine : ∀ e ∈ x.events, e.target = n.id.val) : ∀ e ∈ y.events, e.target = n.id.val := by
  induction turns with
  | over => exact mine
  | turn _ one _ ih => exact ih (turn_mine one mine)

/-! ## A merge -/

theorem noted_image {rs : List scalar.hpcc.OutboundHpccInt} (noted : Noted rs l l') : l'.image = l.image := by
  induction noted with
  | nil => rfl
  | @cons r rs l l₁ l' one _ ih => exact ih.trans (Image.scalar.TransitionState.install_hpcc_int _ _ _ l.image rfl _ one).2

theorem merge_image (merge : Merge m n fs x y) : y.state.image = x.state.image := by
  obtain ⟨rs, l₀, bs, l, -, noted, -, blocks, cs, l₁, -, chosen, enters⟩ := merge
  have two : l₁.image = l.image := by
    clear enters noted blocks
    generalize eq : (⟨l, x.events⟩ : Seat).state = z at chosen
    rw [show l = z from eq]
    clear eq
    induction chosen with
    | nil => rfl
    | cons one _ ih => obtain ⟨_, rfl, _⟩ := one; exact ih
  have three : y.state.image = l₁.image := by
    clear two chosen noted blocks
    generalize eq : (⟨l₁, x.events⟩ : Seat) = z at enters
    rw [show l₁ = z.state from eq ▸ rfl]
    clear eq
    induction enters with
    | nil => rfl
    | cons one _ ih => obtain ⟨_, rfl, _⟩ := one; exact ih
  exact three.trans (two.trans ((blocks_image blocks).trans (noted_image noted)))

theorem merge_mine (merge : Merge m n fs x y) (own : ∀ f ∈ fs, f.event.target = n.id) (mine : ∀ e ∈ x.events, e.target = n.id.val) : ∀ e ∈ y.events, e.target = n.id.val := by
  obtain ⟨rs, l₀, bs, l, -, -, -, -, cs, l₁, -, -, enters⟩ := merge
  generalize eq : (⟨l₁, x.events⟩ : Seat) = z at enters
  rw [show x.events = z.events from eq ▸ rfl] at mine
  clear eq
  induction enters with
  | nil => exact mine
  | @cons f fs x l y one _ ih =>
    have ⟨first, others⟩ := List.forall_mem_cons.mp own
    refine ih others fun e mem => ?_
    rcases (mem_insertEvents_iff ..).mp mem with mem | mem
    · cases List.mem_singleton.mp mem; exact congrArg UScalar.val first
    · exact mine e mem

end RoundCode
