import Proof.Horizon.Rounds
import Proof.Round.Merge
import Proof.Round.Swifts

/-! # The rounds of the multicore engine give the state of the serial engine

In a round, `next_horizon` returns a horizon from the least times that the workers report. The worker of each LP handles its events before the
horizon, and then the workers merge all messages of the round. `Rounds` says this with the shipped rule for the horizon, and with `Turns` and
`Merge` for the code of a worker. `Shipped.multicore`: at the end of the rounds, all workers together are the last state of the serial engine. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open HorizonProof (Reports)
open DispatchProof.SwitchArm (packets)
open Model

/-! ## The loop -/

section
variable (m : Mark) (HPCC S : Bool) (nodes : List Node)

open Classical in
/-- **The workers merge these messages**: some messages for one LP, then more, until none is left. -/
inductive Merged : List Mail → (Node → Seat) → (Node → Seat) → Prop
  | done {x} : Merged [] x x
  | more {flight fs rest n x y z} (split : flight.Perm (fs ++ rest)) (member : n ∈ nodes) (own : ∀ f ∈ fs, f.event.target = n.id) (merge : Merge m fs (x n) y)
      (tail : Merged rest (Function.update x n y) z) : Merged flight x z

/-- **The rounds of the multicore engine**, from the workers `x` to the workers at the end. `delay` is the least delay of a channel, and `stop` is one
    after the stop time. Each round starts with the reports of the workers and with the horizon that `next_horizon` returns for them. -/
inductive Rounds (pin : Node → Nat → Prop) (delay : Option U64) (stop : U128) : (Node → Seat) → (Node → Seat) → Prop
  | over {x} {minima : Slice (Option U64)} (reports : Reports minima.val (nodes.flatMap fun n => (x n).events)) (told : cpu.next_horizon minima delay stop = ok none) :
      Rounds pin delay stop x x
  | round {x y z w} {minima : Slice (Option U64)} {first : U64} {horizon : U128} {fs : Node → List Mail}
      (reports : Reports minima.val (nodes.flatMap fun n => (x n).events)) (told : cpu.next_horizon minima delay stop = ok (some (first, horizon)))
      (turns : ∀ n ∈ nodes, Turns m HPCC S (flag S (x n).state) horizon.val (pin n) n (x n) (fs n) (y n)) (merged : Merged m nodes (nodes.flatMap fs) y z)
      (rest : Rounds pin delay stop z w) : Rounds pin delay stop x w

end

/-! ## A merge keeps what the workers together are -/

variable {m : Mark} {S F : Bool} {nodes : List Node} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {g : State} {es : List Event}
  {flight fs : List Mail} {x y z w : Node → Seat} {n : Node}

/-- A merge puts the packets of the messages into the table, and nothing else. -/
theorem Joins.brings {a b : Seat} (merge : Joins m fs a b) (stored : Stored a.state) : swifted b.state = swifted a.state ∧ b.state.image = a.state.image ∧
    ∀ q z, packets b.state q = some z → packets a.state q = some z ∨ ∃ f ∈ fs, f.packet.id.val = q ∧ z.descriptor = f.packet := by
  obtain ⟨cs, l, -, chosen, enters⟩ := merge
  have one : swifted l = swifted a.state ∧ l.image = a.state.image ∧ l.packets = a.state.packets := by
    clear enters
    generalize a.state = k at chosen ⊢
    induction chosen with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons one _ ih => obtain ⟨_, rfl, _⟩ := one; exact ih
  suffices swifted b.state = swifted l ∧ b.state.image = l.image ∧ ∀ q z, packets b.state q = some z → packets l q = some z ∨ ∃ f ∈ fs, f.packet.id.val = q ∧ z.descriptor = f.packet by
    obtain ⟨two, image, all⟩ := this
    refine ⟨two.trans one.1, image.trans one.2.1, fun q z h => (all q z h).imp_left fun h => ?_⟩
    unfold SwitchArm.packets at h ⊢
    rwa [one.2.2] at h
  have stored : Stored l := by unfold Stored; rw [one.2.2]; exact stored
  clear one chosen
  generalize eq : (⟨l, a.events⟩ : Seat) = k at enters
  obtain rfl : k.state = l := eq ▸ rfl
  clear eq
  induction enters with
  | nil => exact ⟨rfl, rfl, fun _ _ h => .inl h⟩
  | @cons f fs x l y one _ ih =>
    obtain ⟨ps, rfl, does⟩ := one
    obtain ⟨inv, view⟩ := does stored
    obtain ⟨two, image, all⟩ := ih inv
    refine ⟨two, image, fun q z h => ?_⟩
    rcases all q z h with old | ⟨f', mem, is⟩
    · have old := (view q).symm.trans old
      split at old
      · next new => cases old; exact .inr ⟨f, List.mem_cons_self, new.1.symm, rfl⟩
      · exact .inl old
    · exact .inr ⟨f', List.mem_cons_of_mem _ mem, is⟩

/-- A message has the packet of its event. -/
theorem Whole.packet (W : Whole m left pin o g es flight x) (member : n ∈ g.image.nodes.val) {f : Mail} (mem : f ∈ flight) : f.packet.id.val = f.event.payload.val := by
  obtain ⟨_, _, z, there, eq, _⟩ := W.flies.2 f mem
  unfold SwitchArm.packets StoreProof.specOf at there
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp there
  rw [← eq]; exact StoreProof.packet_store_ops.keys _ (W.part n member).store _ r i

/-- **The merge of all messages.** Each message has the path choice that its packet needs (`steers`). -/
theorem Merged.whole (merged : Merged m nodes flight x z) (W : Whole m left pin o g es flight x) (settled : Settled left g es) (image : g.image.nodes.val = nodes)
    (ids : ∀ n ∈ g.image.nodes.val, ∀ k ∈ g.image.nodes.val, k ≠ n → k.id ≠ n.id) (steers : ∀ f ∈ flight, Decided g.image g.spray f.event.payload.val f.packet)
    (form : ∀ n ∈ g.image.nodes.val, Formed F n (x n).state) (bare : ∀ f ∈ flight, f.record = none) : Whole m left pin o g es [] z ∧ ∀ n ∈ g.image.nodes.val, Formed F n (z n).state := by
  classical
  induction merged with
  | done => exact ⟨W, form⟩
  | @more flight fs rest n x y z split member own merge _ ih =>
    have member := image ▸ member
    have W := W.of split fun _ _ => rfl
    have joins := (merge_joins m fun f mem => bare f (split.mem_iff.mpr (List.mem_append_left _ mem))).mp merge
    have next := W.merge settled member (ids n member) own joins
    refine ih next (fun f mem => steers f (split.mem_iff.mpr (List.mem_append_right _ mem))) (fun k mem => ?_) fun f mem => bare f (split.mem_iff.mpr (List.mem_append_right _ mem))
    by_cases eq : k = n
    · subst eq
      have after := next.part k mem
      rw [Function.update_self] at after ⊢
      obtain ⟨same, net, all⟩ := Joins.brings joins (W.part k mem).lstore
      refine (form k mem).kept same net fun switch q u here => (Decided.part after (by simp [here])).mpr ?_
      rcases all q u here with old | ⟨f, inside, rfl, is⟩
      · exact (Decided.part (W.part k mem) (by simp [old])).mp ((form k mem).routed switch q u old)
      · have inside := List.mem_append_left rest inside
        rw [is, W.packet mem inside]
        exact steers f (split.mem_iff.mpr inside)
    · rw [Function.update_of_ne eq]; exact form k mem

/-! ## The whole run -/

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {last : Queue HeapT M} {final a : State}
  {before : MachineState Rows} {log : List (Visit HeapT M State)}

/-- The nodes of the image have their own ids and their own places. -/
theorem Shipped.apart (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) : ∀ n ∈ a.image.nodes.val, ∀ k ∈ a.image.nodes.val, k ≠ n → Apart n k := by
  intro n member k member' other
  have one := E.declared sync member
  have two := E.declared sync member'
  have distinct : descriptor k ≠ descriptor n := fun eq => other (descriptor_injective eq)
  refine ⟨fun eq => distinct (List.inj_on_of_nodup_map E.machine.ids two one (congrArg UScalar.val eq.symm)), fun kind' eq => distinct ?_⟩
  refine HostArm.sole E.machine.owned two one ⟨congrArg role kind'.symm, ?_⟩
  have home' : ∀ n : Node, (home n).val = n.state_slot.val := fun n => StoreProof.cast_u32 n.state_slot
  rw [home', home'] at eq
  exact eq.symm

theorem nodup_nodes (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) : (a.image.nodes.val.map descriptor).Nodup := by
  rw [(still_of sync).image, ← deref_val, ← E.nodes, E.machine.nodes]
  exact List.Nodup.of_map _ E.machine.ids

theorem Shipped.unsprayed (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) (off : r.SPRAY = false) : a.spray = none := by
  refine Option.not_isSome_iff_eq_none.mp fun on => ?_
  rw [(still_of sync).sprays] at on
  have := E.machine.mode on
  rw [off] at this; cases this

theorem Shipped.unplanned (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) (off : r.SPRAY = false) : a.image.spray = none := by
  have still := still_of sync
  have none' := still.sprays
  rw [E.unsprayed sync off, ← still.image] at none'
  exact Option.not_isSome_iff_eq_none.mp (by rw [← none']; exact Bool.false_ne_true)

/-- If each pending event is after the stop time, the driver is at its end. -/
theorem Point.over (E : Shipped r t SWIFT) (P : Point r last final a before log) (late : ∀ e ∈ before.pending, r.image.stopTimeNs < e.key.timeNs) : log = [] ∧ a = final := by
  obtain ⟨⟨q, _, _, _, calls, start⟩, _, _⟩ := P
  cases calls with
  | done => exact ⟨rfl, rfl⟩
  | step guard pop =>
    rw [E.machine.stop] at guard
    obtain ⟨_, live, _⟩ := selected r.c start.model start.size guard pop
    have : _ ≤ r.image.stopTimeNs := live.2.1.1
    exact absurd (late _ live.1) (Nat.not_lt.mpr this)

/-- What the workers have pending is what the serial engine has pending. -/
theorem Whole.pending (W : Whole m left pin o g es [] x) (settled : Settled left g es) (e : Event) : e ∈ (g.image.nodes.val.flatMap fun n => (x n).events) ↔ e ∈ es := by
  refine ⟨fun mem => ?_, fun mem => ?_⟩
  · obtain ⟨n, member, inside⟩ := List.mem_flatMap.mp mem
    rw [W.events n member] at inside
    exact (List.mem_filter.mp inside).1
  · obtain ⟨n, member, own⟩ := settled.known e mem
    refine List.mem_flatMap.mpr ⟨n, member, ?_⟩
    rw [W.events n member]
    exact List.mem_filter.mpr ⟨mem, by simp [own]⟩

/-- **The multicore engine reaches the state of the serial engine**, for a run without HPCC. At any point of the serial run all workers together are its
    state, and no message is on the way. After the rounds, they are its last state. -/
theorem Shipped.multicore (E : Shipped r t SWIFT) (off : r.HPCC = false) (full : ∀ t ∈ r.d.cut, r.image.stopTimeNs < t) (pinned : Pinned r pin)
    {delay : Option U64} {stop : U128} (least : delay.map (·.val) = minimumChannelDelay r.image) (ends : stop.val = r.image.stopTimeNs + 1)
    (rounds : Rounds r.c.marks r.HPCC r.SPRAY r.net.nodes.val pin delay stop x w) (P : Point r last final a before log) (W : Whole r.c.marks (Left r) pin o a before.pending [] x)
    (form : ∀ n ∈ a.image.nodes.val, Formed SWIFT n (x n).state)
    (ended : SWIFT = true → HostArm.SwiftEnds r.net := by nofun) : ∃ after, Point r last final final after [] ∧ Whole r.c.marks (Left r) pin o final after.pending [] w := by
  rw [off] at rounds
  induction rounds generalizing a before log with
  | @over x minima reports told =>
    obtain ⟨⟨_, _, _, _, _, start⟩, _, sync⟩ := id P
    have same := W.pending (E.settled sync start.machine)
    rw [(still_of sync).image] at same
    obtain ⟨_, run, over, _⟩ := HorizonProof.next_horizon_refines minima delay stop
    cases Completion.same (told.symm.trans run)
    obtain ⟨rfl, rfl⟩ := P.over E fun e mem => by
      obtain ⟨t, there, le⟩ := reports.all e ((same e).mpr mem)
      have := over.mp rfl t there
      omega
    exact ⟨before, P, W⟩
  | @round x y z w minima first horizon fs reports told turns merged rest ih =>
    obtain ⟨⟨_, _, _, _, _, start⟩, _, sync⟩ := id P
    have image := (still_of sync).image
    have settled := E.settled sync start.machine
    have same := W.pending settled
    rw [image] at same
    have reports : Reports minima.val before.pending := ⟨fun t mem => (reports.real t mem).imp fun e h => ⟨(same e).mp h.1, h.2⟩, fun e mem => reports.all e ((same e).mpr mem)⟩
    obtain ⟨_, run, _, goes⟩ := HorizonProof.next_horizon_refines minima delay stop
    cases Completion.same (told.symm.trans run)
    obtain ⟨least', is⟩ := goes first horizon rfl
    have bound : horizon.val ≤ globalHorizon r.image before := by
      rw [is]
      simp only [globalHorizon, reports.frontier start.machine least', ← least, stopExclusive, HorizonProof.horizonFrom]
      cases delay with
      | none => simp only [Option.map_none, frontierPlusLookahead]; omega
      | some d => simp only [Option.map_some, frontierPlusLookahead]; change _ ≤ min _ _; omega
    have stops : horizon.val ≤ r.image.stopTimeNs + 1 := by rw [is]; simp only [HorizonProof.horizonFrom]; cases delay <;> simp only <;> omega
    obtain ⟨_, _, steps, a', after, _, serial, course, P'⟩ := E.course P (horizon := horizon.val) (fun t cut => stops.trans (full t cut)) bound
    rw [off] at serial
    obtain ⟨⟨_, _, _, _, _, start'⟩, _, sync'⟩ := id P'
    have image' := (still_of sync').image
    have apart := E.apart sync
    obtain ⟨W', form'⟩ := W.round (E.agree off pinned ended) apart (List.Nodup.of_map _ (nodup_nodes E sync)) (by simp) (E.unsprayed sync) form (fun n mem q pins switch => E.unplanned sync (Bool.eq_false_iff.mpr fun on => by rw [pinned.hosts on n (image ▸ mem) q pins] at switch; cases switch)) serial course (image ▸ turns)
    rw [List.nil_append, image] at W'
    have steers : ∀ f ∈ r.net.nodes.val.flatMap fs, Decided a'.image a'.spray f.event.payload.val f.packet := fun f mem => by
      cases on : r.SPRAY with
      | true =>
        obtain ⟨pending, kind', u, there, eq, _⟩ := W'.flies.2 f mem
        exact eq ▸ E.comes sync' on pending (congrArg kind kind') there
      | false =>
        intro no
        simp [HostArm.sprays, E.unplanned sync' on] at no
    obtain ⟨W'', form''⟩ := merged.whole W' (E.settled sync' start'.machine) (congrArg (·.nodes.val) image') (fun n mem k mem' other eq => (E.apart sync' n mem k mem' other).1 eq.symm) steers form' fun f mem => by
      obtain ⟨n, member, inside⟩ := List.mem_flatMap.mp mem
      exact Turns.bare (turns n member) f inside
    exact ih P' W'' form''

end RoundProof
