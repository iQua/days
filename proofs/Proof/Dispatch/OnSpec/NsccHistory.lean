import Proof.Nscc.Expiry
import Proof.Nscc.Turn
import Proof.Dispatch.OnSpec.NsccReceiver

/-!
# The history of one pair with NSCC

The theorems about a step of the sender ask for facts that a single state does not show: an ACK tells the time of the last copy, the
receiver has counted no more than the flow has, and the counters of the controller have room. `Story` is the relation between the
sender and all frames that the pair has sent (`Sent`). It holds with no frame for a pair that has sent nothing (`Story.start`), and
each step of the sender keeps it (`Story.tick`, `Story.frame`, `Story.ack`, `Story.nack`, `Story.timeout`).

`Copy` and `Trip.Of` are the facts about a packet on its way. They speak of the frames only, and they stay when more frames leave
(`Copy.later`, `Trip.Of.later`). So packets may be on their way in any number, arrive in any order, twice or never.
-/

namespace DispatchProof.OnSpec.Nscc

open LeanGuard.Days
open NsccSpec (Sender SendRecord State rcvdUnits)
open SelectiveSpec (mem sizeOfOrd totalPackets SelectiveSenderState rangeOrd)
open NsccProof (Charges recordOf mostEvents maxTimeNs ackCharge)

/-! ## The frames of a pair -/

/-- The frames that have left, the last one first: which packet, and when. -/
abbrev Sent := List (Nat × Nat)

/-- When the copies of packet `ord` left, the last one first. -/
def times (H : Sent) (ord : Nat) : List Nat := (H.filter (·.1 = ord)).map (·.2)

/-- The bytes of all frames. -/
def sentBytes (c : SelectiveSpec.Config) (H : Sent) : Nat := (NsccSpec.sizesOf c (H.map (·.1))).sum

/-- **One frame of the history:** packet `ord` left at `t`, and `again` says if an earlier copy of it had left. -/
def Copy (H : Sent) (ord t : Nat) (again : Bool) : Prop :=
  ∃ before, (ord, t) :: before <:+ H ∧ again = decide (ord ∈ before.map (·.1))

/-- **A packet that names one copy of the history:** by the number of its first byte, by the time at which it left, and by the flag of a
repair. A data packet, what a switch leaves of it, and the NACK that answers this all say these three. -/
def Names (c : SelectiveSpec.Config) (H : Sent) (psn sent : Nat) (again : Bool) : Prop :=
  ∃ ord, psn = SelectiveSpec.psnOfOrd c.sender.mtuBytes ord ∧ Copy H ord sent again

/-- **The trip of an ACK belongs to this history:** its copy has left, and the receiver has counted no more than what has left and no
more than the flow has. -/
structure Trip.Of (c : SelectiveSpec.Config) (H : Sent) (t : Trip) : Prop where
  copy : Copy H t.ord t.sent t.again
  sent : t.counted ≤ sentBytes c H
  total : t.counted ≤ c.sender.totalBytes

/-- **The receiver of the pair:** it has counted what it holds, and what it holds has left. -/
structure Receives (c : SelectiveSpec.Config) (H : Sent) (x : SelectiveSpec.ReceiverState) (count : Nat) : Prop where
  count : count = heldBytes c.sender.mtuBytes c.sender.totalBytes x
  sent : ∀ o, held x o = true → times H o ≠ []

/-! ## The sender -/

/-- The packets whose last copy is neither acknowledged nor taken for lost. A pair that has given up waits for none. -/
def onWay (x : SelectiveSenderState) : List Nat :=
  if x.exhausted then [] else (rangeOrd x.unaOrd x.highOrd).filter fun o => !mem o x.acked && !mem o x.pendingRepairs

/-- The bytes of these packets. -/
def bytesOf (c : SelectiveSpec.Config) (ords : List Nat) : Nat := (NsccSpec.sizesOf c ords).sum

/-- The time between two frames of a pair: that of a full packet on its line. -/
def gap (c : SelectiveSpec.Config) (k : NsccSpec.Config) : Nat := Turn.frameNs c.sender.mtuBytes k.linkBps

/-- **The sender has done what the history says.** `stop` is the end of the run. `budget` is what the steps have charged to the counters
of the controller. `at_` is the time of the last step, or the end of the last frame if that is later. -/
structure Story (c : SelectiveSpec.Config) (k : NsccSpec.Config) (stop : Nat) (H : Sent) (budget at_ : Nat) (q : Sender) : Prop where
  /-- The packets that have left are those below `highOrd`. -/
  seen : ∀ o, times H o ≠ [] ↔ o < q.recovery.highOrd
  /-- Each record is that of all copies of its packet. -/
  records : ∀ o x, q.record o = some x → recordOf (times H o) = some x
  charges : Charges (sentBytes c H) (bytesOf c (onWay q.recovery)) (bytesOf c q.recovery.pendingRepairs) q.control.prevRcvdUnits budget
  reported : q.control.prevRcvdUnits ≤ rcvdUnits (sentBytes c H)
  /-- The last frame, and the frames before it, each at least a gap after the other. -/
  last : ∀ o t before, H = (o, t) :: before → q.recovery.lastFrameNs = t ∧ t ≤ at_ ∧ t ≤ stop ∧ before.length * gap c k ≤ t
  /-- A sender waits at the card only when its turn has come. -/
  turn : q.recovery.pacer = .waiting → ∀ o t before, H = (o, t) :: before → t + gap c k ≤ at_

/-- **What the admission of a pair gives for its whole run:** the end of the run is before the last time that NSCC admits, and what the
pair can send until then leaves room in the counters. -/
structure Limits (c : SelectiveSpec.Config) (k : NsccSpec.Config) (stop : Nat) : Prop where
  early : stop ≤ maxTimeNs
  some : 0 < gap c k
  mtu : 0 < c.sender.mtuBytes
  room : 4 * ((1 + stop / gap c k) * min c.sender.mtuBytes c.sender.totalBytes) + 255 < mostEvents

/-! ## Packets on their way, while more frames leave -/

variable {c : SelectiveSpec.Config} {k : NsccSpec.Config} {stop budget at_ : Nat} {H H' : Sent} {q q' : Sender}

theorem Copy.later {o t : Nat} {again : Bool} (h : Copy H o t again) (more : H <:+ H') : Copy H' o t again := by
  obtain ⟨before, is, first⟩ := h
  exact ⟨before, is.trans more, first⟩

theorem Names.later {psn t : Nat} {again : Bool} (h : Names c H psn t again) (more : H <:+ H') : Names c H' psn t again := by
  obtain ⟨o, is, copy⟩ := h
  exact ⟨o, is, copy.later more⟩

theorem sent_later (more : H <:+ H') : sentBytes c H ≤ sentBytes c H' := by
  obtain ⟨l, rfl⟩ := more
  simp only [sentBytes, NsccSpec.sizesOf, List.map_append, List.sum_append]
  omega

theorem Trip.Of.later {t : Trip} (h : t.Of c H) (more : H <:+ H') : t.Of c H' :=
  ⟨h.copy.later more, h.sent.trans (sent_later more), h.total⟩

theorem times_cons (o t : Nat) (H : Sent) (x : Nat) : times ((o, t) :: H) x = if o = x then t :: times H x else times H x := by
  unfold times
  by_cases same : o = x
  · simp [same]
  · simp [same]

theorem times_some (H : Sent) (o : Nat) : times H o ≠ [] ↔ o ∈ H.map (·.1) := by
  unfold times
  rw [Ne, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  simp

/-- **The time of an answer is that of the last copy, if the round trip counts.** An answer repeats the flag of its copy. The record has
the time of the last copy and tells how often the packet was sent again. If the two agree, no other copy can be meant. -/
theorem Copy.meant {o t : Nat} {again : Bool} (h : Copy H o t again) {x : SendRecord} (is : recordOf (times H o) = some x)
    (counts : x.resends = again.toNat) : x.sentNs = t := by
  obtain ⟨before, ⟨after, rfl⟩, first⟩ := h
  have split : times (after ++ (o, t) :: before) o = times after o ++ t :: times before o := by
    simp [times, List.filter_append]
  rw [split] at is
  refine NsccProof.last_copy _ _ t x is ?_
  rw [counts, first]
  congr 1
  exact decide_eq_decide.mpr (times_some before o).symm

/-! ## Sums of the bytes of packets -/

/-- The bytes of the packets below `n` that `p` chooses. -/
def mass (c : SelectiveSpec.Config) (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => mass c p n + if p n then sizeOfOrd c.sender.mtuBytes c.sender.totalBytes n else 0

theorem mass_filter (p : Nat → Bool) : ∀ n, bytesOf c ((List.range n).filter p) = mass c p n
  | 0 => rfl
  | n + 1 => by
    have ih := mass_filter p n
    simp only [bytesOf, NsccSpec.sizesOf] at ih ⊢
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, mass]
    by_cases h : p n = true <;> simp [h]

theorem range_sorted (n : Nat) : SelectiveSpec.isSortedNodup (List.range n) = true := by
  rw [SelectiveProof.isSortedNodup_iff_pairwise]
  exact List.pairwise_lt_range

theorem mass_of {l : List Nat} {n : Nat} (sorted : SelectiveSpec.isSortedNodup l = true) (below : ∀ x, mem x l = true → x < n) :
    bytesOf c l = mass c (mem · l) n := by
  rw [← mass_filter]
  congr 1
  apply SelectiveProof.sortedNodup_ext sorted (NsccProof.filter_sorted _ (range_sorted n))
  intro x
  rw [Bool.eq_iff_iff, SelectiveProof.mem_iff_in x (List.filter _ _), List.mem_filter, List.mem_range]
  exact ⟨fun h => ⟨below x h, h⟩, fun h => h.2⟩

theorem mass_same {p p' : Nat → Bool} : ∀ n, (∀ x, x < n → p x = p' x) → mass c p n = mass c p' n
  | 0, _ => rfl
  | n + 1, h => by rw [mass, mass, mass_same n fun x hx => h x (by omega), h n (by omega)]

/-- A packet of `p` or `p'` is one of `r`, and no packet is in both. -/
theorem mass_apart {p p' r : Nat → Bool} : ∀ n, (∀ x, x < n → (p x = true → r x = true) ∧ (p' x = true → r x = true) ∧
    ¬(p x = true ∧ p' x = true)) → mass c p n + mass c p' n ≤ mass c r n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have ih := mass_apart n fun x hx => h x (by omega)
    have := h n (by omega)
    simp only [mass]
    cases h1 : p n <;> cases h2 : p' n <;> cases h3 : r n <;> simp [h1, h2, h3] at this ⊢ <;> omega

/-- A packet of `r` is one of `p` or `p'`. -/
theorem mass_covers {p p' r : Nat → Bool} : ∀ n, (∀ x, x < n → r x = true → p x = true ∨ p' x = true) →
    mass c r n ≤ mass c p n + mass c p' n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have ih := mass_covers n fun x hx => h x (by omega)
    have := h n (by omega)
    simp only [mass]
    cases h1 : p n <;> cases h2 : p' n <;> cases h3 : r n <;> simp [h1, h2, h3] at this ⊢ <;> omega

theorem mass_le {p r : Nat → Bool} (n : Nat) (h : ∀ x, x < n → p x = true → r x = true) : mass c p n ≤ mass c r n := by
  have := mass_apart (c := c) (p := p) (p' := fun _ => false) (r := r) n fun x hx => ⟨h x hx, by simp, by simp⟩
  omega

/-- One packet more. -/
theorem mass_add {p r : Nat → Bool} {o : Nat} (new : p o = false) : ∀ n, (∀ x, x < n → r x = (p x || decide (x = o))) →
    mass c r n = mass c p n + if o < n then sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o else 0
  | 0, _ => rfl
  | n + 1, h => by
    have ih := mass_add new n fun x hx => h x (by omega)
    have here := h n (by omega)
    simp only [mass, ih, here]
    by_cases same : n = o
    · subst same; simp [new]
    · have : (o < n + 1) = (o < n) := by simp; omega
      simp only [same, decide_false, Bool.or_false, this]
      omega

/-! ## The bytes of a sender -/

theorem on_way (x : SelectiveSenderState) (o : Nat) : mem o (onWay x) =
    (!x.exhausted && decide (x.unaOrd ≤ o ∧ o < x.highOrd) && !mem o x.acked && !mem o x.pendingRepairs) := by
  unfold onWay
  cases x.exhausted
  · rw [ite_eq_right (by simp), Bool.eq_iff_iff, SelectiveProof.mem_iff_in, List.mem_filter, ← SelectiveProof.mem_iff_in,
      SelectiveProof.mem_rangeOrd]
    simp [and_assoc]
  · simp [mem]

theorem on_way_mass (x : SelectiveSenderState) {n : Nat} (most : x.highOrd ≤ n) :
    bytesOf c (onWay x) = mass c (mem · (onWay x)) n := by
  refine mass_of ?_ fun o h => ?_
  · unfold onWay
    split
    · rfl
    · exact NsccProof.filter_sorted _ (SelectiveProof.rangeOrd_sorted _ _)
  · rw [on_way] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- What `Holds` says about the recovery and the records, before a step: the state is valid, and each packet that is neither
acknowledged nor new has a record. -/
structure Sound (c : SelectiveSpec.Config) (q : Sender) : Prop where
  valid : SelectiveSpec.validSenderState c q.recovery = true
  recorded : ∀ o, q.recovery.unaOrd ≤ o → o < q.recovery.highOrd → mem o q.recovery.acked = false → q.record o ≠ none

theorem Sound.repairs_mass (h : Sound c q) {n : Nat} (most : q.recovery.highOrd ≤ n) :
    bytesOf c q.recovery.pendingRepairs = mass c (mem · q.recovery.pendingRepairs) n := by
  obtain ⟨-, -, sorted, inside⟩ := SelectiveProof.valid_parts h.valid
  exact mass_of sorted fun x hx => by have := inside x hx; omega

/-! ## The room of the counters -/

theorem size_le (c : SelectiveSpec.Config) (o : Nat) :
    sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o ≤ min c.sender.mtuBytes c.sender.totalBytes := by
  unfold sizeOfOrd; omega

theorem sent_le (c : SelectiveSpec.Config) : ∀ H : Sent, sentBytes c H ≤ H.length * min c.sender.mtuBytes c.sender.totalBytes
  | [] => Nat.zero_le _
  | (o, t) :: before => by
    have ih := sent_le c before
    have := size_le c o
    simp only [sentBytes, NsccSpec.sizesOf, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

/-- **The frames until the end of the run** are at least a gap apart, so their bytes are bounded. -/
theorem Story.bytes (h : Story c k stop H budget at_ q) (limits : Limits c k stop) :
    sentBytes c H ≤ (1 + stop / gap c k) * min c.sender.mtuBytes c.sender.totalBytes := by
  refine (sent_le c H).trans (Nat.mul_le_mul_right _ ?_)
  cases H with
  | nil => exact Nat.zero_le _
  | cons f before =>
    obtain ⟨-, -, early, apart⟩ := h.last f.1 f.2 before rfl
    have := (Nat.le_div_iff_mul_le limits.some).mpr (apart.trans early)
    simp only [List.length_cons]
    omega

/-- **The counters have room**, whatever has been charged for these frames. -/
theorem Story.room (h : Story c k stop H budget at_ q) (limits : Limits c k stop) {live pending units budget' : Nat}
    (charges : Charges (sentBytes c H) live pending units budget') (reported : units ≤ rcvdUnits (sentBytes c H)) :
    budget' < mostEvents := by
  have bound := ((NsccProof.charges_bound charges).2.2 reported).1
  have bytes := h.bytes limits
  have room := limits.room
  omega

/-- The next frame has room too. The pair has sent no more than one frame in each gap before `now`. -/
theorem Story.frame_room (h : Story c k stop H budget at_ q) (limits : Limits c k stop) (waits : q.recovery.pacer = .waiting)
    {now : Nat} (free : at_ ≤ now) (early : now ≤ stop) :
    budget + min c.sender.mtuBytes c.sender.totalBytes < mostEvents := by
  have bound := ((NsccProof.charges_bound h.charges).2.2 h.reported).1
  have bytes : sentBytes c H ≤ stop / gap c k * min c.sender.mtuBytes c.sender.totalBytes := by
    refine (sent_le c H).trans (Nat.mul_le_mul_right _ ?_)
    cases H with
    | nil => exact Nat.zero_le _
    | cons f before =>
      obtain ⟨-, -, -, apart⟩ := h.last f.1 f.2 before rfl
      have turn := h.turn waits f.1 f.2 before rfl
      refine (Nat.le_div_iff_mul_le limits.some).mpr ?_
      rw [List.length_cons, Nat.succ_mul]
      omega
  have room := limits.room
  rw [Nat.add_mul, Nat.one_mul] at room
  omega

/-! ## The first sender -/

/-- **A pair that has sent nothing has the empty history.** -/
theorem Story.start (c : SelectiveSpec.Config) (k : NsccSpec.Config) (stop at_ : Nat) (high : q.recovery.highOrd = 0)
    (repairs : q.recovery.pendingRepairs = []) (silent : q.records = []) (units : q.control.prevRcvdUnits = 0) :
    Story c k stop [] 0 at_ q where
  seen o := by simp [times, high]
  records o x h := by simp [NsccSpec.Sender.record, silent] at h
  charges := by
    have live : onWay q.recovery = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro o h
      rw [← SelectiveProof.mem_iff_in, on_way, high] at h
      simp at h
    rw [live, repairs, units]
    exact .start
  reported := by simp [units]
  last o t before h := by cases h
  turn _ o t before h := by cases h

/-! ## The steps -/

/-- What a step that sends nothing does to the history: the sender looks at its turn, and `at_` moves on. -/
theorem Story.next {q₁ : Sender} {budget' : Nat} (h : Story c k stop H budget at_ q) (now : Nat)
    (high : q₁.recovery.highOrd = q.recovery.highOrd) (last : q₁.recovery.lastFrameNs = q.recovery.lastFrameNs)
    (pacer : q₁.recovery.pacer = q.recovery.pacer ∨ q₁.recovery.pacer = .resting)
    (records : ∀ o x, q₁.record o = some x → q.record o = some x)
    (charges : Charges (sentBytes c H) (bytesOf c (onWay q₁.recovery)) (bytesOf c q₁.recovery.pendingRepairs)
      q₁.control.prevRcvdUnits budget')
    (reported : q₁.control.prevRcvdUnits ≤ rcvdUnits (sentBytes c H)) :
    Story c k stop H budget' (max at_ now) (NsccSpec.settle c k now stop q₁) where
  seen o := by rw [h.seen o, ← high]; rfl
  records o x is := h.records o x (records o x is)
  charges := charges
  reported := reported
  last o t before is := by
    obtain ⟨l1, l2, l3, l4⟩ := h.last o t before is
    exact ⟨last.trans l1, by omega, l3, l4⟩
  turn waits o t before is := by
    obtain ⟨l1, -, -, -⟩ := h.last o t before is
    have sent : q₁.recovery.highOrd ≠ 0 := by
      have := (h.seen o).mp (by rw [is, times_cons, ite_eq_left rfl]; simp)
      omega
    have waits : q₁.recovery.pacer.next (NsccSpec.need c k q₁) (SelectiveSpec.turnNs c k.linkBps q₁.recovery)
      (SelectiveSpec.turnNs c k.linkBps q₁.recovery) now stop = .waiting := waits
    have turn : SelectiveSpec.turnNs c k.linkBps q₁.recovery = t + gap c k := by
      simp [SelectiveSpec.turnNs, Turn.turnNs, sent, last, l1, gap]
    rw [turn] at waits
    by_cases was : q₁.recovery.pacer = .waiting
    · rcases pacer with same | rest
      · have := h.turn (same.symm.trans was) o t before is
        omega
      · rw [rest] at was; cases was
    · cases at_' : q₁.recovery.pacer with
      | armed => rw [at_'] at waits; cases waits
      | waiting => exact absurd at_' was
      | resting =>
        rw [at_'] at waits
        simp only [Turn.Pacer.next, Turn.schedule] at waits
        split at waits
        · split at waits
          · omega
          · split at waits <;> cases waits
        · cases waits
      | stopped => rw [at_'] at waits; simp only [Turn.Pacer.next] at waits; split at waits <;> cases waits

/-- **The tick keeps the history.** -/
theorem Story.tick (h : Story c k stop H budget at_ q) (now : Nat) :
    Story c k stop H budget (max at_ now) (NsccSpec.tick c k now stop q) :=
  h.next (q₁ := { q with recovery.pacer := .resting }) now rfl rfl (.inr rfl) (fun _ _ is => is) h.charges h.reported

/-! ### An ACK -/

/-- An ACK takes a repair off the list only if it acknowledges the packet (`applyAck_adds` has the other direction). -/
theorem ack_leaves {now : Nat} {a : SelectiveSpec.SelectiveAck} {x y : SelectiveSenderState} {timers : SelectiveSpec.TimerChange}
    (valid : SelectiveSpec.validSenderState c x = true) (step : SelectiveSpec.applyAck c now a x = some (y, timers)) :
    SelectiveSpec.isSortedNodup y.pendingRepairs = true ∧ y.lastFrameNs = x.lastFrameNs ∧ y.pacer = x.pacer ∧
      ∀ o, mem o x.pendingRepairs = true → y.unaOrd ≤ o → mem o y.acked = false → mem o y.pendingRepairs = true := by
  obtain ⟨order, ackS, repS, -⟩ := SelectiveProof.valid_parts valid
  unfold SelectiveSpec.applyAck at step
  dsimp only at step
  split at step
  · simp at step
  rename_i good
  split at step
  · simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, -⟩ := step
    exact ⟨repS, rfl, rfl, fun _ is _ _ => is⟩
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', SelectiveSpec.legalAckAnchor, Bool.and_eq_true,
      decide_eq_true_eq] at good
    have base : max x.unaOrd a.cackOrd ≤ x.highOrd := Nat.max_le.mpr ⟨order, good.2.1.1.1.1.1⟩
    have mergedS := SelectiveProof.unionOrd_sorted (SelectiveProof.filterGe_sorted (max x.unaOrd a.cackOrd) ackS)
      (NsccProof.filter_sorted (fun o => decide (max x.unaOrd a.cackOrd ≤ o ∧ o < x.highOrd))
        (SelectiveProof.insertOrd_sorted a.triggerOrd (SelectiveProof.decodeSackBits_sorted a.sackBaseOrd a.sackBitmap)))
    obtain ⟨-, -, -, -, closedS, -⟩ := SelectiveProof.closePrefix_spec _ x.highOrd _ mergedS base
    generalize SelectiveSpec.closePrefix (max x.unaOrd a.cackOrd) x.highOrd _ = p at step closedS
    obtain ⟨una, acked⟩ := p
    simp only at step closedS
    simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, -⟩ := step
    have filtered := SelectiveProof.filterGe_sorted una repS
    refine ⟨SelectiveProof.diffOrd_sorted filtered closedS, rfl, rfl, fun o is up new => ?_⟩
    simp only at up new ⊢
    rw [SelectiveProof.mem_diffOrd o filtered closedS, SelectiveProof.mem_filterGe]
    simp [is, up, new]

theorem onAck_units (k : NsccSpec.Config) (now : Nat) (a : NsccSpec.Ack) (s : State) :
    (NsccSpec.onAck k now a s).prevRcvdUnits = max s.prevRcvdUnits a.rcvdUnits := by
  rw [NsccProof.onAck_eq]
  cases a.record.bind fun r => NsccSpec.calculateRtt r now a.serviceNs a.retx with
  | none => rfl
  | some rtt =>
    have base : ∀ s, (NsccSpec.updateBaseRtt k rtt s).prevRcvdUnits = s.prevRcvdUnits := fun s => by
      unfold NsccSpec.updateBaseRtt; split <;> rfl
    have quick : ∀ l m d s, (NsccSpec.quickAdapt k now l m d s).2.prevRcvdUnits = s.prevRcvdUnits := fun l m d s => by
      unfold NsccSpec.quickAdapt; dsimp only; repeat' split
      all_goals rfl
    have react : ∀ n d m s, (NsccProof.react k now n d m s).prevRcvdUnits = s.prevRcvdUnits := fun n d m s => by
      unfold NsccProof.react NsccSpec.fairIncrease NsccSpec.proportionalIncrease NsccSpec.multiplicativeDecrease NsccSpec.fastIncrease
      dsimp only; repeat' split
      all_goals rfl
    have done : ∀ s, (NsccProof.fulfillDue k now s).prevRcvdUnits = s.prevRcvdUnits := fun s => by
      unfold NsccProof.fulfillDue; split <;> rfl
    simp only [NsccProof.answer]
    split
    · rw [quick]; exact base _
    · rw [done, react, quick]; exact base _

/-- What an ACK does to the bytes of the sender, for whatever recovery the ACK leaves. -/
theorem Story.ack_charges {now units : Nat} {a : SelectiveSpec.SelectiveAck} {y : SelectiveSenderState}
    {timers : SelectiveSpec.TimerChange} (h : Story c k stop H budget at_ q) (sound : Sound c q)
    (step : SelectiveSpec.applyAck c now a q.recovery = some (y, timers)) :
    Charges (sentBytes c H) (bytesOf c (onWay y)) (bytesOf c y.pendingRepairs)
      (if q.recovery.exhausted then q.control.prevRcvdUnits else max q.control.prevRcvdUnits units)
      (budget + ackCharge q.recovery.exhausted (bytesOf c q.recovery.pendingRepairs) (bytesOf c y.pendingRepairs) units
        q.control.prevRcvdUnits) := by
  obtain ⟨same, gone⟩ := NsccProof.exhausted_kept step
  cases up : q.recovery.exhausted
  · obtain ⟨una, high, knows, fewer, -⟩ := SelectiveProof.applyAck_adds sound.valid step
    obtain ⟨sorted, -, -, leaves⟩ := ack_leaves sound.valid step
    refine Charges.ack h.charges ?_ ?_
    · rw [on_way_mass (n := q.recovery.highOrd) _ (Nat.le_of_eq high), on_way_mass (n := q.recovery.highOrd) _ (Nat.le_refl _)]
      refine mass_le _ fun o _ is => ?_
      simp only [on_way, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at is ⊢
      obtain ⟨⟨⟨-, low, below⟩, new⟩, free⟩ := is
      refine ⟨⟨⟨up, by omega, by omega⟩, ?_⟩, ?_⟩
      · cases old : mem o q.recovery.acked
        · rfl
        · rcases knows o (.inr old) with z | z
          · omega
          · rw [new] at z; cases z
      · cases old : mem o q.recovery.pendingRepairs
        · rfl
        · rw [leaves o old low new] at free; cases free
    · obtain ⟨-, -, -, inside⟩ := SelectiveProof.valid_parts sound.valid
      rw [mass_of (n := q.recovery.highOrd) sorted fun o is => (inside o (fewer o is).1).2.1, sound.repairs_mass (Nat.le_refl _)]
      exact mass_le _ fun o _ is => (fewer o is).1
  · obtain rfl := gone up
    simpa [ackCharge] using h.charges

/-- **An ACK keeps the history.** `reported`: the receiver has not counted more than what has left (`Trip.Of`). -/
theorem Story.ack {now : Nat} {a : NsccSpec.AckPacket} {timers : SelectiveSpec.TimerChange} (h : Story c k stop H budget at_ q)
    (sound : Sound c q) (reported : a.rcvdUnits ≤ rcvdUnits (sentBytes c H)) (step : NsccSpec.ack c k now stop a q = some (q', timers)) :
    Story c k stop H (budget + ackCharge q.recovery.exhausted (bytesOf c q.recovery.pendingRepairs) (bytesOf c q'.recovery.pendingRepairs)
      a.rcvdUnits q.control.prevRcvdUnits) (max at_ now) q' := by
  obtain ⟨⟨y, t⟩, applied, is⟩ := Option.map_eq_some_iff.mp step
  simp only [Prod.mk.injEq] at is
  obtain ⟨rfl, rfl⟩ := is
  obtain ⟨-, high, -, -, -⟩ := SelectiveProof.applyAck_adds sound.valid applied
  obtain ⟨-, last, pacer, -⟩ := ack_leaves sound.valid applied
  have units : (NsccSpec.controlAck c k now a y q).prevRcvdUnits =
      if q.recovery.exhausted then q.control.prevRcvdUnits else max q.control.prevRcvdUnits a.rcvdUnits := by
    unfold NsccSpec.controlAck
    split
    · rfl
    · rw [onAck_units]; rfl
  refine h.next now high last (.inl pacer) (fun o x is => ?_) ?_ ?_
  · rw [NsccProof.record_kept q (fun o => y.unaOrd ≤ o && !mem o y.acked)] at is
    split at is
    · exact is
    · cases is
  · show Charges _ _ _ (NsccSpec.controlAck c k now a y q).prevRcvdUnits _
    rw [units]
    exact h.ack_charges sound applied
  · show (NsccSpec.controlAck c k now a y q).prevRcvdUnits ≤ _
    rw [units]
    have := h.reported
    split <;> omega

/-! ### A NACK -/

/-- A NACK leaves the recovery as it is, except for the timer, or it adds its packet to the repairs. -/
theorem nack_adds {now : Nat} {a : SelectiveSpec.SelectiveNack} {x y : SelectiveSenderState} {timers : SelectiveSpec.TimerChange}
    (step : SelectiveSpec.applyNack c now a x = some (y, timers)) :
    y = x ∨ (y = { x with pendingRepairs := SelectiveSpec.insertOrd a.targetOrd x.pendingRepairs, timerGeneration := y.timerGeneration,
                            activeTimer := y.activeTimer } ∧ x.exhausted = false ∧ x.unaOrd ≤ a.targetOrd ∧ a.targetOrd < x.highOrd ∧
      mem a.targetOrd x.acked = false ∧ mem a.targetOrd x.pendingRepairs = false) := by
  unfold SelectiveSpec.applyNack at step
  dsimp only at step
  split at step
  · simp at step
  rename_i good
  split at step
  · simp only [Option.some.injEq, Prod.mk.injEq] at step
    exact .inl step.1.symm
  · rename_i new
    simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, -⟩ := step
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq] at good new
    exact .inr ⟨rfl, new.1.1.1.1, by omega, by omega, new.1.2, new.2⟩

theorem onNack_units (k : NsccSpec.Config) (now : Nat) (n : NsccSpec.Nack) (s : State) :
    (NsccSpec.onNack k now n s).prevRcvdUnits = s.prevRcvdUnits := by
  have quick : ∀ l m d s, (NsccSpec.quickAdapt k now l m d s).2.prevRcvdUnits = s.prevRcvdUnits := fun l m d s => by
    unfold NsccSpec.quickAdapt; dsimp only; repeat' split
    all_goals rfl
  have first : ∀ rtt, (NsccProof.nacked k n.bytes rtt s).prevRcvdUnits = s.prevRcvdUnits := fun rtt => by
    unfold NsccProof.nacked NsccSpec.updateDelay
    cases rtt with
    | none => rfl
    | some r => simp only [Option.elim, NsccSpec.updateBaseRtt]; split <;> rfl
  rw [NsccProof.onNack_eq]
  dsimp only
  split
  · rw [quick, first]
  · show (NsccSpec.quickAdapt k now true true 0 _).2.prevRcvdUnits = _
    rw [quick, first]

theorem controlNack_units (now : Nat) (reason : NsccSpec.TrimReason) (retx : Bool) (target : Nat) (y : SelectiveSenderState) :
    (NsccSpec.controlNack c k now reason retx target y q).prevRcvdUnits = q.control.prevRcvdUnits := by
  unfold NsccSpec.controlNack
  split
  · exact onNack_units ..
  · rfl

/-- The bytes that a NACK moves: those of its packet, if the packet now newly waits to be sent again. -/
def nackBytes (c : SelectiveSpec.Config) (target : Nat) (x y : SelectiveSenderState) : Nat :=
  if mem target y.pendingRepairs = true ∧ mem target x.pendingRepairs = false then sizeOfOrd c.sender.mtuBytes c.sender.totalBytes target
  else 0

/-- What a NACK does to the bytes of the sender, for whatever recovery the NACK leaves. -/
theorem Story.nack_charges {now : Nat} {a : SelectiveSpec.SelectiveNack} {y : SelectiveSenderState}
    {timers : SelectiveSpec.TimerChange} (h : Story c k stop H budget at_ q) (sound : Sound c q)
    (step : SelectiveSpec.applyNack c now a q.recovery = some (y, timers)) :
    Charges (sentBytes c H) (bytesOf c (onWay y)) (bytesOf c y.pendingRepairs) q.control.prevRcvdUnits
      (budget + nackBytes c a.targetOrd q.recovery y) := by
  rcases nack_adds step with rfl | ⟨is, up, low, below, known, free⟩
  · have : nackBytes c a.targetOrd q.recovery q.recovery = 0 := ite_eq_right (by rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2)
    rw [this]
    exact h.charges
  obtain ⟨-, -, sorted, inside⟩ := SelectiveProof.valid_parts sound.valid
  have pending : ∀ o, mem o y.pendingRepairs = (decide (o = a.targetOrd) || mem o q.recovery.pendingRepairs) := fun o => by
    rw [is]; exact SelectiveProof.mem_insertOrd ..
  have more : bytesOf c y.pendingRepairs = bytesOf c q.recovery.pendingRepairs +
      sizeOfOrd c.sender.mtuBytes c.sender.totalBytes a.targetOrd := by
    rw [sound.repairs_mass (Nat.le_refl _), mass_of (n := q.recovery.highOrd) (by rw [is]; exact SelectiveProof.insertOrd_sorted _ sorted)
      fun o hx => ?_, mass_add (p := (mem · q.recovery.pendingRepairs)) free _ fun o _ => by rw [pending, Bool.or_comm], ite_eq_left below]
    rw [pending] at hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with rfl | old
    · exact below
    · exact (inside o old).2.1
  have less : bytesOf c (onWay q.recovery) = bytesOf c (onWay y) + sizeOfOrd c.sender.mtuBytes c.sender.totalBytes a.targetOrd := by
    have high : y.highOrd = q.recovery.highOrd := by rw [is]
    rw [on_way_mass (n := q.recovery.highOrd) _ (Nat.le_refl _), on_way_mass (n := q.recovery.highOrd) _ (Nat.le_of_eq high),
      mass_add (p := (mem · (onWay y))) (o := a.targetOrd) (by rw [on_way, pending]; simp) _ fun o _ => ?_, ite_eq_left below]
    rw [on_way, on_way, pending]
    rw [is]
    by_cases same : o = a.targetOrd
    · subst same; simp [up, low, below, known, free]
    · simp [same]
  have spend : nackBytes c a.targetOrd q.recovery y = bytesOf c y.pendingRepairs - bytesOf c q.recovery.pendingRepairs := by
    rw [nackBytes, ite_eq_left ⟨by rw [pending]; simp, free⟩, more]
    omega
  rw [spend]
  exact Charges.loss h.charges (by omega)

/-- **A NACK keeps the history.** -/
theorem Story.nack {now : Nat} {reason : NsccSpec.TrimReason} {retx : Bool} {a : SelectiveSpec.SelectiveNack}
    {timers : SelectiveSpec.TimerChange} (h : Story c k stop H budget at_ q) (sound : Sound c q)
    (step : NsccSpec.nack c k now stop reason retx a q = some (q', timers)) :
    Story c k stop H (budget + nackBytes c a.targetOrd q.recovery q'.recovery) (max at_ now) q' := by
  obtain ⟨⟨y, t⟩, applied, is⟩ := Option.map_eq_some_iff.mp step
  simp only [Prod.mk.injEq] at is
  obtain ⟨rfl, rfl⟩ := is
  have keeps : y.highOrd = q.recovery.highOrd ∧ y.lastFrameNs = q.recovery.lastFrameNs ∧ y.pacer = q.recovery.pacer := by
    rcases nack_adds applied with rfl | ⟨is, -⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rw [is]; exact ⟨rfl, rfl, rfl⟩
  refine h.next now keeps.1 keeps.2.1 (.inl keeps.2.2) (fun _ _ is => is) ?_ ?_
  · show Charges _ _ _ (NsccSpec.controlNack c k now reason retx a.targetOrd y q).prevRcvdUnits _
    rw [controlNack_units]
    exact h.nack_charges sound applied
  · show (NsccSpec.controlNack c k now reason retx a.targetOrd y q).prevRcvdUnits ≤ _
    rw [controlNack_units]
    exact h.reported

/-! ### The timeout -/

/-- A timeout takes all packets on their way for lost, or the pair gives up. -/
theorem Story.timeout_charges (now : Nat) (h : Story c k stop H budget at_ q) (sound : Sound c q) (up : q.recovery.exhausted = false) :
    let y := (SelectiveSpec.applyTimeout c now q.recovery).1
    Charges (sentBytes c H) (bytesOf c (onWay y)) (bytesOf c y.pendingRepairs) q.control.prevRcvdUnits
      (budget + (bytesOf c y.pendingRepairs - bytesOf c q.recovery.pendingRepairs)) := by
  refine Charges.loss h.charges ?_
  by_cases limit : c.retryLimit ≤ q.recovery.retryCount
  · obtain ⟨gone, none_, -⟩ := SelectiveProof.applyTimeout_exhausts c now q.recovery limit
    have nobody : onWay (SelectiveSpec.applyTimeout c now q.recovery).1 = [] := by rw [onWay, ite_eq_left gone]
    rw [none_, nobody]
    simp [bytesOf, NsccSpec.sizesOf]
  · obtain ⟨sorted, -, -, all⟩ := SelectiveProof.applyTimeout_repairs c now q.recovery sound.valid (Nat.lt_of_not_le limit)
    have keeps : (SelectiveSpec.applyTimeout c now q.recovery).1.highOrd = q.recovery.highOrd ∧
        (SelectiveSpec.applyTimeout c now q.recovery).1.unaOrd = q.recovery.unaOrd ∧
        (SelectiveSpec.applyTimeout c now q.recovery).1.acked = q.recovery.acked := by
      unfold SelectiveSpec.applyTimeout; split <;> exact ⟨rfl, rfl, rfl⟩
    generalize (SelectiveSpec.applyTimeout c now q.recovery).1 = y at sorted all keeps ⊢
    obtain ⟨high, una, acked⟩ := keeps
    have nobody : bytesOf c (onWay y) = 0 := by
      have : onWay y = [] := List.eq_nil_iff_forall_not_mem.mpr fun o is => by
        rw [← SelectiveProof.mem_iff_in, on_way, all, high, una, acked] at is
        revert is
        cases decide (q.recovery.unaOrd ≤ o ∧ o < q.recovery.highOrd) <;> cases mem o q.recovery.acked <;> simp
      rw [this]; rfl
    have cover : bytesOf c y.pendingRepairs ≤ bytesOf c q.recovery.pendingRepairs + bytesOf c (onWay q.recovery) := by
      rw [mass_of (n := q.recovery.highOrd) sorted fun o is => ?_, sound.repairs_mass (Nat.le_refl _),
        on_way_mass (n := q.recovery.highOrd) _ (Nat.le_refl _)]
      · refine mass_covers _ fun o _ is => ?_
        rw [all] at is
        rw [on_way, up]
        cases mem o q.recovery.pendingRepairs
        · right; simpa using is
        · left; rfl
      · rw [all] at is
        simp only [Bool.and_eq_true, decide_eq_true_eq] at is
        exact is.1.2
    omega

/-- **The timeout keeps the history.** A stale one changes nothing. -/
theorem Story.timeout {now generation : Nat} {timers : SelectiveSpec.TimerChange} (h : Story c k stop H budget at_ q) (sound : Sound c q)
    (live : SelectiveSpec.liveTimeout q.recovery now generation = true)
    (step : NsccSpec.timeout c k now stop generation q = (q', timers)) :
    Story c k stop H (budget + (bytesOf c q'.recovery.pendingRepairs - bytesOf c q.recovery.pendingRepairs)) (max at_ now) q' := by
  unfold NsccSpec.timeout at step
  rw [ite_eq_left live] at step
  simp only [Prod.mk.injEq] at step
  obtain ⟨rfl, -⟩ := step
  simp only [SelectiveSpec.liveTimeout, Bool.and_eq_true, Bool.not_eq_true'] at live
  have keeps : (SelectiveSpec.applyTimeout c now q.recovery).1.highOrd = q.recovery.highOrd ∧
      (SelectiveSpec.applyTimeout c now q.recovery).1.lastFrameNs = q.recovery.lastFrameNs ∧
      (SelectiveSpec.applyTimeout c now q.recovery).1.pacer = q.recovery.pacer := by
    unfold SelectiveSpec.applyTimeout; split <;> exact ⟨rfl, rfl, rfl⟩
  have units : ∀ (l : List Nat) (s : State), (l.foldl (fun q bytes => NsccSpec.onInferredLoss k bytes q) s).prevRcvdUnits =
      s.prevRcvdUnits := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih => intro s; rw [List.foldl_cons, ih]; rfl
  refine h.next now keeps.1 keeps.2.1 (.inl keeps.2.2) (fun _ _ is => is) ?_ ?_
  · show Charges _ _ _ (NsccSpec.controlTimeout c k _ q).prevRcvdUnits _
    rw [NsccSpec.controlTimeout, units]
    exact h.timeout_charges now sound live.1.1.1
  · show (NsccSpec.controlTimeout c k _ q).prevRcvdUnits ≤ _
    rw [NsccSpec.controlTimeout, units]
    exact h.reported

/-- A deadline beyond the clock is stored as the last one that the clock has. The history does not look at the deadline. -/
theorem Story.clocked {t : SelectiveSpec.TimerChange} (h : Story c k stop H budget at_ q) :
    Story c k stop H budget at_ (NsccProof.onClock (q, t)).1 :=
  ⟨h.seen, h.records, h.charges, h.reported, h.last, h.turn⟩

/-! ### A frame -/

/-- **A frame adds one copy to the history.** `waits`, `free` and `early`: the card has chosen the pair, it serves no two frames at once,
and it starts none after the end of the run. -/
theorem Story.frame {now end_ : Nat} {e : LeanGuard.Days.Roce.Emission} {timer : Option Nat} (h : Story c k stop H budget at_ q)
    (sound : Sound c q) (waits : q.recovery.pacer = .waiting) (free : at_ ≤ now) (early : now ≤ stop) (order : now ≤ end_)
    (step : NsccSpec.frame c k now end_ stop q = some (q', e, timer)) :
    ∃ o, e.psn = SelectiveSpec.psnOfOrd c.sender.mtuBytes o ∧ e.bytes = sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o ∧
      Copy ((o, now) :: H) o now e.retransmission ∧ Story c k stop ((o, now) :: H) (budget + e.bytes) end_ q' := by
  obtain ⟨order', -, sorted, inside⟩ := SelectiveProof.valid_parts sound.valid
  unfold NsccSpec.frame at step
  cases next : SelectiveSpec.nextOrdinal c q.recovery with
  | none => rw [next] at step; cases step
  | some o =>
  simp only [next, SelectiveSpec.send, Option.map_some, Option.some.injEq, Prod.mk.injEq] at step
  have up : q.recovery.exhausted = false := by
    unfold SelectiveSpec.nextOrdinal at next
    cases on : q.recovery.exhausted
    · rfl
    · simp [on] at next
  -- Is it a repair or a new packet? Both ways: what leaves is on its way after, and was not before.
  have which : (q.recovery.pendingRepairs ≠ [] ∧ mem o q.recovery.pendingRepairs = true) ∨
      (q.recovery.pendingRepairs = [] ∧ o = q.recovery.highOrd) := by
    by_cases repairs : q.recovery.pendingRepairs = []
    · right
      refine ⟨repairs, ?_⟩
      unfold SelectiveSpec.nextOrdinal at next
      rw [repairs] at next
      split at next
      · cases next
      · dsimp only at next
        split at next
        · exact (Option.some.inj next).symm
        · cases next
    · exact .inl ⟨repairs, (SelectiveProof.nextOrdinal_min_repair sound.valid next repairs).1⟩
  -- The record is that of all copies, with the new one.
  have fresh : q.record o = none → times H o = [] := fun none_ => by
    rcases which with ⟨-, is⟩ | ⟨-, is⟩
    · obtain ⟨low, below, known⟩ := inside o is
      exact absurd none_ (sound.recorded o low below known)
    · by_contra some_
      have := (h.seen o).mp some_
      omega
  have record : some (SendRecord.sentAgain (q.record o) now) = recordOf (now :: times H o) := by
    rw [recordOf]
    cases old : q.record o with
    | none => rw [fresh old]; rfl
    | some x => rw [h.records o x old]
  have records : ∀ (y : SelectiveSenderState) (s : State) (o' : Nat) (x : SendRecord),
      NsccSpec.Sender.record ⟨y, s, (o, SendRecord.sentAgain (q.record o) now) :: q.records.filter (·.1 ≠ o)⟩ o' = some x →
      recordOf (times ((o, now) :: H) o') = some x := by
    intro y s o' x is
    rw [times_cons]
    by_cases same : o = o'
    · subst same
      rw [ite_eq_left rfl, ← record]
      simpa [NsccSpec.Sender.record] using is
    · rw [ite_eq_right same]
      apply h.records o' x
      have kept := NsccProof.record_kept q (fun p => decide (p ≠ o)) y s o'
      rw [ite_eq_left (by simpa using Ne.symm same)] at kept
      rw [← kept, ← is]
      simp [NsccSpec.Sender.record, same]
  -- The fields that do not depend on the kind of the packet.
  suffices ∀ y : SelectiveSenderState, y.exhausted = false → y.unaOrd = q.recovery.unaOrd → y.acked = q.recovery.acked →
      y.lastFrameNs = now → y.pacer = .resting →
      ((y.highOrd = q.recovery.highOrd ∧ y.pendingRepairs = SelectiveSpec.eraseOrd o q.recovery.pendingRepairs ∧
          mem o q.recovery.pendingRepairs = true) ∨
        (y.highOrd = q.recovery.highOrd + 1 ∧ y.pendingRepairs = [] ∧ q.recovery.pendingRepairs = [] ∧ o = q.recovery.highOrd)) →
      Story c k stop ((o, now) :: H) (budget + sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o) end_
        (NsccSpec.settle c k end_ stop ⟨y, NsccSpec.onSend (sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o) q.control,
          (o, SendRecord.sentAgain (q.record o) now) :: q.records.filter (·.1 ≠ o)⟩) by
    rcases which with ⟨repairs, is⟩ | ⟨repairs, is⟩
    · have some_ : (!q.recovery.pendingRepairs.isEmpty) = true := by simpa using repairs
      simp only [some_, ite_true] at step
      obtain ⟨rfl, rfl, -⟩ := step
      refine ⟨o, rfl, rfl, ⟨H, List.suffix_refl _, ?_⟩, this _ up rfl rfl rfl rfl (.inl ⟨rfl, rfl, is⟩)⟩
      rw [eq_comm, decide_eq_true_eq, ← times_some, h.seen]
      exact (inside o is).2.1
    · have none_ : (!q.recovery.pendingRepairs.isEmpty) = false := by simp [repairs]
      have copy : Copy ((o, now) :: H) o now false := ⟨H, List.suffix_refl _, by
        rw [eq_comm, decide_eq_false_iff_not, ← times_some, h.seen]; omega⟩
      simp only [none_, Bool.false_eq_true, ite_false] at step
      by_cases some_ : q.recovery.unaOrd < q.recovery.highOrd
      · simp only [some_, ite_true] at step
        obtain ⟨rfl, rfl, -⟩ := step
        exact ⟨o, rfl, rfl, copy, this _ up rfl rfl rfl rfl (.inr ⟨rfl, repairs, repairs, is⟩)⟩
      · simp only [some_, ite_false] at step
        obtain ⟨rfl, rfl, -⟩ := step
        exact ⟨o, rfl, rfl, copy, this _ up rfl rfl rfl rfl (.inr ⟨rfl, repairs, repairs, is⟩)⟩
  intro y up' una acked last pacer kinds
  have high : q.recovery.highOrd ≤ y.highOrd ∧ o < y.highOrd ∧ ∀ x, (x < y.highOrd ↔ x < q.recovery.highOrd ∨ x = o) := by
    rcases kinds with ⟨h1, -, h2⟩ | ⟨h1, -, -, h2⟩
    · have := (inside o h2).2.1
      exact ⟨by omega, by omega, fun x => by omega⟩
    · exact ⟨by omega, by omega, fun x => by omega⟩
  have pending : ∀ x, mem x y.pendingRepairs = (decide (x ≠ o) && mem x q.recovery.pendingRepairs) := fun x => by
    rcases kinds with ⟨-, h1, -⟩ | ⟨-, h1, h2, -⟩
    · rw [h1]; exact SelectiveProof.mem_eraseOrd o x sorted
    · rw [h1, h2]; simp [mem]
  have there : q.recovery.unaOrd ≤ o ∧ mem o q.recovery.acked = false ∧
      (mem o q.recovery.pendingRepairs = true ∨ o = q.recovery.highOrd) := by
    rcases kinds with ⟨-, -, h2⟩ | ⟨-, -, -, h2⟩
    · obtain ⟨a, -, b⟩ := inside o h2
      exact ⟨a, b, .inl h2⟩
    · refine ⟨by omega, ?_, .inr h2⟩
      have all := sound.valid
      simp only [SelectiveSpec.validSenderState, Bool.and_eq_true] at all
      have all := all.1.1.1.1.1.1.1.1.1.2
      cases at_' : mem o q.recovery.acked
      · rfl
      · have := List.all_eq_true.mp all o ((SelectiveProof.mem_iff_in _ _).mp at_')
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        omega
  constructor
  · intro x
    show _ ↔ x < y.highOrd
    rw [times_cons, high.2.2]
    by_cases same : o = x
    · simp [same]
    · rw [ite_eq_right same, h.seen x]
      exact ⟨.inl, fun z => z.resolve_right (Ne.symm same)⟩
  · exact records _ _
  · have sent : sentBytes c ((o, now) :: H) = sentBytes c H + sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o := by
      simp [sentBytes, NsccSpec.sizesOf, Nat.add_comm]
    have live : bytesOf c (onWay y) = bytesOf c (onWay q.recovery) + sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o := by
      rw [on_way_mass (n := y.highOrd) _ (Nat.le_refl _), on_way_mass (n := y.highOrd) q.recovery high.1,
        mass_add (p := (mem · (onWay q.recovery))) (o := o) ?_ _ fun x _ => ?_, ite_eq_left high.2.1]
      · rw [on_way]
        rcases there.2.2 with z | z <;> simp [z]
      · rw [on_way, on_way, pending, up, up', una, acked]
        by_cases same : x = o
        · subst same; simp [there.1, there.2.1, high.2.1]
        · have := high.2.2 x
          simp only [same, or_false] at this
          simp [same, this]
    show Charges _ (bytesOf c (onWay y)) (bytesOf c y.pendingRepairs) q.control.prevRcvdUnits _
    rw [sent, live]
    refine Charges.frame h.charges ?_
    rw [sound.repairs_mass high.1, mass_of (n := y.highOrd) ?_ fun x is => ?_]
    · refine mass_le _ fun x _ is => ?_
      rw [pending] at is
      exact (Bool.and_eq_true _ _ ▸ is).2
    · rcases kinds with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · rw [h1]; exact SelectiveProof.eraseOrd_sorted o sorted
      · rw [h1]; rfl
    · rw [pending] at is
      exact Nat.lt_of_lt_of_le (inside x (Bool.and_eq_true _ _ ▸ is).2).2.1 high.1
  · exact h.reported.trans (units_mono (sent_later ⟨[(o, now)], rfl⟩))
  · intro o' t before is
    cases is
    refine ⟨last, order, early, ?_⟩
    cases H with
    | nil => simp
    | cons f before =>
      obtain ⟨-, -, -, apart⟩ := h.last f.1 f.2 before rfl
      have turn := h.turn waits f.1 f.2 before rfl
      rw [List.length_cons, Nat.succ_mul]
      omega
  · intro waits' o' t before is
    cases is
    have waits' : y.pacer.next (NsccSpec.need c k _) (SelectiveSpec.turnNs c k.linkBps y) (SelectiveSpec.turnNs c k.linkBps y) end_ stop =
      .waiting := waits'
    have turn : SelectiveSpec.turnNs c k.linkBps y = now + gap c k := by
      have : y.highOrd ≠ 0 := by omega
      simp [SelectiveSpec.turnNs, Turn.turnNs, this, last, gap]
    rw [turn, pacer] at waits'
    simp only [Turn.Pacer.next, Turn.schedule] at waits'
    split at waits'
    · split at waits'
      · omega
      · split at waits' <;> cases waits'
    · cases waits'

/-! ## The receiver -/

theorem Receives.later {x : SelectiveSpec.ReceiverState} {count : Nat} (h : Receives c H x count) (more : H <:+ H') :
    Receives c H' x count :=
  ⟨h.count, fun o is => by
    have := h.sent o is
    rw [times_some] at this ⊢
    obtain ⟨l, rfl⟩ := more
    simp only [List.map_append, List.mem_append]
    exact .inr this⟩

/-- A receiver that has nothing has counted nothing. -/
theorem Receives.start {x : SelectiveSpec.ReceiverState} (c : SelectiveSpec.Config) (low : x.expectedOrd = 0) (none_ : x.received = []) :
    Receives c [] x 0 := by
  have nothing : ∀ o, held x o = false := fun o => by simp [held, low, none_, mem]
  refine ⟨?_, fun o is => by rw [nothing] at is; cases is⟩
  rw [heldBytes, List.filter_eq_nil_iff.mpr fun o _ => by simp [nothing]]
  rfl

/-- **The receiver has not counted more than what has left**: each packet that it holds has left at least once. -/
theorem Receives.le_sent {x : SelectiveSpec.ReceiverState} {count : Nat} (h : Receives c H x count) : count ≤ sentBytes c H := by
  rw [h.count, heldBytes, sentBytes, NsccSpec.sizesOf]
  have part : List.Subperm ((List.range (totalPackets c.sender.mtuBytes c.sender.totalBytes)).filter (held x)) (H.map (·.1)) := by
    refine List.Nodup.subperm (List.nodup_range.filter _) fun o is => ?_
    rw [← times_some]
    exact h.sent o (List.mem_filter.mp is).2
  obtain ⟨l, same, sub⟩ := part
  rw [← (same.map _).sum_eq]
  exact (sub.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **A data packet at the receiver.** `names`: it is a copy that has left. The receiver still holds only packets that have left, and the ACK
is about this copy. -/
theorem Receives.data {x : SelectiveSpec.ReceiverState} {count sent arrived : Nat} {again : Bool} {packet : LeanGuard.Days.Roce.DataArrival}
    {out : SelectiveSpec.ReceiverResult} (h : Receives c H x count) (valid : SelectiveSpec.validReceiverState c x = true)
    (names : Names c H packet.psn sent again)
    (step : SelectiveSpec.onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets x packet = some out) :
    Receives c H out.state (NsccSpec.countRcvd count packet.bytes out.action) ∧
      ∀ a, out.reply = some a → Trip.Of c H ⟨a, sent, again, arrived, NsccSpec.countRcvd count packet.bytes out.action⟩ := by
  obtain ⟨psn, -, grows, holds, -, about⟩ := arrives valid step
  obtain ⟨o, named, copy⟩ := names
  have same : packet.psn / c.sender.mtuBytes = o := by
    have pos : 0 < c.sender.mtuBytes := by
      unfold SelectiveSpec.onData at step
      by_cases ok_ : SelectiveSpec.validDataPacket c.sender.mtuBytes c.sender.totalBytes packet.psn packet.bytes = true
      · simp only [SelectiveSpec.validDataPacket, Bool.and_eq_true, decide_eq_true_eq] at ok_
        exact ok_.1.1.1
      · rw [Bool.eq_false_iff.mpr ok_] at step; simp at step
    rw [named, SelectiveSpec.psnOfOrd, Nat.mul_div_cancel _ pos]
  rw [same] at holds about
  have left : times H o ≠ [] := by
    obtain ⟨before, ⟨l, rfl⟩, -⟩ := copy
    rw [times_some]
    simp
  have next : Receives c H out.state (NsccSpec.countRcvd count packet.bytes out.action) := by
    refine ⟨by rw [h.count]; exact grows.symm, fun o' is => ?_⟩
    rcases holds o' is with old | rfl
    · exact h.sent o' old
    · exact left
  refine ⟨next, fun a is => ⟨?_, next.le_sent, ?_⟩⟩
  · show Copy H a.triggerOrd sent again
    rw [(about a is).1]
    exact copy
  · show NsccSpec.countRcvd _ _ _ ≤ _
    rw [next.count]
    exact held_le_total ..

end DispatchProof.OnSpec.Nscc
