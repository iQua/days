import Proof.Dispatch.OnSpec.StageHost

/-! # The packets of the stages and the packets of the constant sources are different

A stage and a constant source store their next packet in the same field of the sender. The packet of a stage is on a timer (`OnTimer`),
and the packet of a constant source arrives at its own host. The host numbers all of them with one counter, so no packet that arrives
is the one of a stage. `Numbering` says this for each host. `Advances` is what each step says of the counter and of the timers, and
[HostSteps.lean](HostSteps.lean) proves it for each call of a host. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The sender waits for its own packet `p`. -/
def Awaits (g : image.FlowGeneratorState) (p : Nat) : Prop := g.next_emission.status = .Scheduled ∧ g.next_emission.payload.val = p

/-- `p` is a packet of the LP `node` with a number from `low` to below `high`. `nodes` is the number of LPs. -/
def Numbers (node nodes low high p : Nat) : Prop := ∃ q, low ≤ q ∧ q < high ∧ p = node + nodes * q

/-- The LP `node` does not give `p` to a packet from the number `next` on. -/
def Spent (node nodes next p : Nat) : Prop := ∀ q, next ≤ q → p ≠ node + nodes * q

/-- **A stage of the host waits for the timer of the packet `p`**: its sender is a constant source, and `p` is the next packet of it. -/
def OnTimer (gens : List image.FlowGeneratorState) (stages : Records) (p : Nat) : Prop :=
  ∃ (i : Nat) (g : image.FlowGeneratorState) (c : image.ConstantGenerator), gens[i]? = some g ∧ g.kind = .Constant c ∧ ¬Ungated stages i ∧ Awaits g p

/-- **One step for the timers of the stages and for the counter of packets.** The counter does not go back, and a stage waits for a packet that
    it waited for before, or for a new one. -/
structure Advances (node nodes : Nat) (gens : List image.FlowGeneratorState) (stages : Records) (n : U64) (gens' : List image.FlowGeneratorState)
    (stages' : Records) (n' : U64) : Prop where
  grows : n.val ≤ n'.val
  timers : ∀ p, OnTimer gens' stages' p → OnTimer gens stages p ∨ Numbers node nodes n.val n'.val p

variable {node nodes : Nat} {l l' l'' : List image.FlowGeneratorState} {s s' s'' : Records} {n n' n'' : U64}

theorem Numbers.widen {low high low' high' p : Nat} (is : Numbers node nodes low high p) (down : low' ≤ low) (up : high ≤ high') :
    Numbers node nodes low' high' p := by
  obtain ⟨q, a, b, rfl⟩ := is
  exact ⟨q, down.trans a, b.trans_le up, rfl⟩

theorem Numbers.spent {low high p : Nat} (some' : 0 < nodes) (is : Numbers node nodes low high p) : Spent node nodes high p := by
  rintro q above same
  obtain ⟨u, _, below, eq⟩ := is
  have := Nat.eq_of_mul_eq_mul_left some' (Nat.add_left_cancel (eq.symm.trans same))
  omega

theorem Spent.refuses {low high p : Nat} (spent : Spent node nodes low p) (is : Numbers node nodes low high p) : False := by
  obtain ⟨u, above, _, eq⟩ := is; exact spent u above eq

theorem Advances.trans (one : Advances node nodes l s n l' s' n') (two : Advances node nodes l' s' n' l'' s'' n'') : Advances node nodes l s n l'' s'' n'' := by
  refine ⟨one.grows.trans two.grows, fun p is => ?_⟩
  rcases two.timers p is with was | new
  · exact (one.timers p was).imp_right fun new => new.widen le_rfl two.grows
  · exact .inr (new.widen one.grows le_rfl)

/-- A step that sets no timer of a stage. -/
theorem Advances.still (grows : n.val ≤ n'.val) (less : ∀ p, OnTimer l' s' p → OnTimer l s p) : Advances node nodes l s n l' s' n' :=
  ⟨grows, fun p is => .inl (less p is)⟩

/-- A step of the sender at `p`, which leaves this sender without a new timer. -/
theorem OnTimer.set {p u : Nat} {g : image.FlowGeneratorState} (is : OnTimer (l.set p g) s u) (none' : ∀ c, g.kind = .Constant c → ¬Awaits g u) :
    OnTimer l s u := by
  obtain ⟨i, h, c, at', kind, gate, waits⟩ := is
  by_cases here : p = i
  · subst here
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at').1)] at at'
    cases at'
    exact absurd waits (none' c kind)
  · rw [List.getElem?_set_ne here] at at'
    exact ⟨i, h, c, at', kind, gate, waits⟩

/-! ## The starts -/

variable {net : image.SimulationImage} {id : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState}

/-- **The start of a stage takes its packet from the counter.** A start sends no packet to its own host. -/
theorem Launches.numbered {g : image.FlowGeneratorState} {s : image.CollectiveStage} {next : U64} {port port' : TcpBurst.Port} {m : Begun}
    (launch : Launches net id now sel g s next port m port') :
    next.val ≤ m.next.val ∧ (∀ c, m.sender.kind = .Constant c → ∀ p, Awaits m.sender p → Numbers id.val net.nodes.val.length next m.next p) ∧
      ∀ o ∈ m.ops, o.kind ≠ .PacketArrival := by
  cases launch with
  | @timer t r start next' is spec does =>
    obtain ⟨x, eq, cursor, status, due, token, asks⟩ := does
    cases eq
    unfold StageSpec.start at spec
    simp only at spec
    split at spec
    · cases spec
    split at spec
    · cases spec
    cases spec
    unfold StageSpec.release at cursor status token asks
    simp only at cursor status token asks
    refine ⟨?_, fun c kind u is => ?_, ?_⟩
    · change next.val ≤ next'.val
      by_cases early : now.val + (StageProof.timer t).waitNs ≤ net.stop_time_ns.val <;> simp only [early, ite_true, ite_false] at cursor <;> omega
    · obtain ⟨sched, rfl⟩ := is
      simp only at sched
      by_cases early : now.val + (StageProof.timer t).waitNs ≤ net.stop_time_ns.val <;> simp only [early, ite_true, ite_false] at cursor status token
      · exact ⟨next.val, le_rfl, by change _ < next'.val; omega, token⟩
      · rw [sched] at status; cases status
    · intro o mem
      unfold Begun.ops Begun.op at mem
      cases ask : start.request with
      | none => rw [ask] at mem; simp at mem
      | some p =>
        obtain ⟨p, child⟩ := p
        rw [ask] at mem asks
        simp at mem
        subst mem
        rw [asks.2.1]; simp
  | falcon => exact ⟨le_rfl, fun _ is => (by cases is), by simp [Begun.ops, Begun.op]⟩
  | pair _ stands =>
    refine ⟨le_rfl, fun c is => ?_, by simp [Begun.ops, Begun.op]⟩
    rcases stands.pair with ⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩ <;> cases is.symm.trans is'
  | @window q u nodes next' emitted timer ps ready port'' kind _ batch =>
    refine ⟨batch.used ▸ Nat.le_add_right _ _, fun c is => (by cases is), ?_⟩
    cases timer <;> cases ready <;> simp [Begun.ops, Begun.op, windowOf, ringing]
  | @sack nodes next' g' q mid u zs step ready port'' _ _ _ began =>
    have used : next'.val = next.val + zs.length := began.used
    refine ⟨used ▸ Nat.le_add_right _ _, fun _ is => (by cases began.kind'.symm.trans is), ?_⟩
    cases step.plan.timer <;> cases ready <;> simp [Begun.ops, Begun.op, windowOf, ringing]
  | @paced q u nodes next' g' step ready tick port'' _ kind' _ _ _ steps =>
    refine ⟨(BbrCall.start_tables rfl steps).2.2.2.1, fun _ is => (by cases kind'.symm.trans is), ?_⟩
    cases step.plan.timer <;> cases ready <;> cases tick <;> simp [Begun.ops, Begun.op, windowOf, ringing, TcpBurst.ticking]

/-- **The counts and the starts of one event.** No start sends a packet to the host itself. -/
theorem Feeds.numbered {side flow step} {t t' : Tables} {ms : List Begun} (all : Feeds net id now sel side flow step t ms t') :
    Advances id.val net.nodes.val.length t.senders t.stages t.next t'.senders t'.stages t'.next ∧
      ∀ o ∈ ms.flatMap Begun.ops, o.kind ≠ .PacketArrival := by
  obtain ⟨stages, counts, starts⟩ := all
  have first : ∀ p, OnTimer t.senders stages p → OnTimer t.senders t.stages p := by
    rintro p ⟨i, g, c, at', kind, gate, waits⟩
    refine ⟨i, g, c, at', kind, fun free => gate fun w is => ?_, waits⟩
    obtain ⟨w₀, was, _⟩ := planned_back counts.planned is
    exact free w₀ was
  rcases starts with ⟨_, rfl, rfl⟩ | starts
  · exact ⟨.still le_rfl first, by simp⟩
  have loop : ∀ {t t' : Tables} {ms}, Launched net id now sel t ms t' →
      Advances id.val net.nodes.val.length t.senders t.stages t.next t'.senders t'.stages t'.next ∧
        ∀ o ∈ ms.flatMap Begun.ops, o.kind ≠ .PacketArrival := by
    intro t t' ms all
    induction all with
    | done => exact ⟨.still le_rfl fun _ => _root_.id, by simp⟩
    | @more t t' m ms p g s port _ _ sender stage launch _ rest ih =>
      obtain ⟨grows, new, quiet⟩ := launch.numbered
      refine ⟨Advances.trans ⟨grows, ?_⟩ ih.1, fun o mem => ?_⟩
      · rintro u ⟨i, h, c, at', kind, gate, waits⟩
        by_cases here : p = i
        · subst here
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1] at at'
          cases at'
          exact .inr (new c kind u waits)
        · rw [List.getElem?_set_ne here] at at'
          refine .inl ⟨i, h, c, at', kind, fun free => gate fun w => ?_, waits⟩
          rw [List.getElem?_set_ne here]; exact free w
      · rw [List.flatMap_cons] at mem
        exact (List.mem_append.mp mem).elim (quiet o) (ih.2 o)
  have := loop starts
  exact ⟨.trans (.still le_rfl first) this.1, this.2⟩

/-! ## The state of a run -/

/-- **What each state of the run keeps of the packets of one host.** The counter of the host is past each packet that arrives at its
    source and past each packet on the timer of a stage, and none of them is both. -/
structure Numbering (net : image.SimulationImage) (id : Nat) (k : HostArm.Kept) (pending : List DaysExecutor.Event) : Prop where
  comes : ∀ b ∈ pending, b.kind = .packetArrival → b.target = id → Numbers id net.nodes.val.length 0 k.state.next_payload_seq.val b.payload ∧
    ¬OnTimer k.state.generators.val k.state.stages.val b.payload
  timers : ∀ p, OnTimer k.state.generators.val k.state.stages.val p → Spent id net.nodes.val.length k.state.next_payload_seq.val p

/-- **Each step of a host keeps it.** `sent` says what the step sends to the host itself: nothing, except for the next packet of a source. -/
theorem Numbering.step {k k' : HostArm.Kept} {pending pending' : List DaysExecutor.Event} {id : Nat} (old : Numbering net id k pending)
    (some' : 0 < net.nodes.val.length) (one : Advances id net.nodes.val.length k.state.generators.val k.state.stages.val k.state.next_payload_seq
      k'.state.generators.val k'.state.stages.val k'.state.next_payload_seq)
    (sent : ∀ b ∈ pending', b.kind = .packetArrival → b.target = id → b ∈ pending ∨
      Numbers id net.nodes.val.length k.state.next_payload_seq.val k'.state.next_payload_seq.val b.payload ∧
        ∀ p, OnTimer k'.state.generators.val k'.state.stages.val p → OnTimer k.state.generators.val k.state.stages.val p) :
    Numbering net id k' pending' := by
  refine ⟨fun b mem kind home => ?_, fun p is => ?_⟩
  · rcases sent b mem kind home with was | ⟨new, less⟩
    · obtain ⟨number, free⟩ := old.comes b was kind home
      refine ⟨number.widen le_rfl one.grows, fun is => ?_⟩
      rcases one.timers _ is with is | new
      · exact free is
      · exact (number.spent some').refuses new
    · exact ⟨new.widen (Nat.zero_le _) le_rfl, fun is => (old.timers _ (less _ is)).refuses new⟩
  · rcases one.timers p is with was | new
    · exact fun q above => old.timers p was q (one.grows.trans above)
    · exact new.spent some'

/-! ## The condition on an image -/

/-- The place `i` of the host has a stage, and its sender has a constant rate. -/
def Tokened (s₀ : image.HostState) (i : Nat) : Prop :=
  ¬Ungated s₀.stages.val i ∧ ∃ (g₀ : image.FlowGeneratorState) (c : image.ConstantGenerator), s₀.generators.val[i]? = some g₀ ∧ g₀.kind = .Constant c

/-- **What the run needs of the image**: `Numbering` for its hosts and its events. The validator checks it. A stage that has started has
    a timer for its packet (`validate_compute_stage`, `validate_notify_timer`), and `positions` refuses a packet that has both a timer and an
    arrival at its source. `validate_payload_sequences` checks that no host gives the number of a packet of the image once more. -/
def PacketsApart (im : image.SimulationImage) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s₀, im.host_states.val[d.state_slot.val]? = some s₀ →
    (∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → e.target = d.id →
      Numbers d.id.val im.nodes.val.length 0 s₀.next_payload_seq.val e.payload.val) ∧
    ∀ (i : Nat) g p, Tokened s₀ i → s₀.generators.val[i]? = some g → Awaits g p →
      Spent d.id.val im.nodes.val.length s₀.next_payload_seq.val p ∧
        ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → e.target = d.id → e.payload.val ≠ p

/-! ## The condition on an image, as a computation -/

/-- `p` is a number that the LP `node` has given. -/
def given (im : image.SimulationImage) (node : Nat) (s : image.HostState) (p : Nat) : Bool :=
  p % im.nodes.val.length == node && decide (p / im.nodes.val.length < s.next_payload_seq.val)

/-- The packets that arrive at their source `node` at the start. -/
def arrivals (im : image.SimulationImage) (node : Nat) : List Nat :=
  im.initial_events.val.filterMap fun e => match e.kind with
    | .PacketArrival => if e.target.val = node then some e.payload.val else none
    | _ => none

/-- `PacketsApart`, for an image with known lists. -/
def packetsApart (im : image.SimulationImage) : Bool :=
  im.nodes.val.all fun d => decide (d.id.val < im.nodes.val.length) && match d.kind, im.host_states.val[d.state_slot.val]? with
    | .Host, some s => (arrivals im d.id.val).all (given im d.id.val s) &&
      (s.generators.val.zip s.stages.val).all fun x => match x.1.kind, x.2, x.1.next_emission.status with
        | .Constant _, some _, .Scheduled => (x.1.next_emission.payload.val % im.nodes.val.length != d.id.val ||
              given im d.id.val s x.1.next_emission.payload.val) &&
            (arrivals im d.id.val).all (· != x.1.next_emission.payload.val)
        | _, _, _ => true
    | _, _ => true

theorem given_iff {im : image.SimulationImage} {node p : Nat} {s : image.HostState} (has : given im node s p = true) :
    Numbers node im.nodes.val.length 0 s.next_payload_seq.val p := by
  simp only [given, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at has
  exact ⟨_, Nat.zero_le _, has.2, by have := Nat.mod_add_div p im.nodes.val.length; omega⟩

theorem PacketsApart.of {im : image.SimulationImage} (check : packetsApart im = true) : PacketsApart im := by
  intro d inD role s₀ first
  have ids : ∀ d ∈ im.nodes.val, d.id.val < im.nodes.val.length := fun d inD =>
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check d inD)).1
  have here := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check d inD)).2
  simp only [role, first, Bool.and_eq_true] at here
  have born : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → e.target = d.id → e.payload.val ∈ arrivals im d.id.val :=
    fun e inE kind home => List.mem_filterMap.mpr ⟨e, inE, by simp [kind, home]⟩
  refine ⟨fun e inE kind home => given_iff (List.all_eq_true.mp here.1 _ (born e inE kind home)), fun i g p staged at' waits => ?_⟩
  obtain ⟨some', g₀, c, at₀, kind⟩ := staged
  cases at₀.symm.trans at'
  simp only [Ungated, not_forall, not_not] at some'
  obtain ⟨w, stage⟩ := some'
  have own := List.all_eq_true.mp here.2 (g, some w) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨at', stage⟩))
  obtain ⟨status, rfl⟩ := waits
  simp only [kind, status, Bool.and_eq_true] at own
  refine ⟨fun q above same => ?_, fun e inE is home same => by simpa [same] using List.all_eq_true.mp own.2 _ (born e inE is home)⟩
  have small : d.id.val < im.nodes.val.length := ids d inD
  have mod : (d.id.val + im.nodes.val.length * q) % im.nodes.val.length = d.id.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  rw [same] at own
  rcases Bool.or_eq_true_iff.mp own.1 with other | has
  · simp [mod] at other
  · obtain ⟨u, _, below, eq⟩ := given_iff has
    have := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le _) small) (Nat.add_left_cancel eq)
    omega

end DispatchProof.OnSpec
