import Proof.Dispatch.TcpAckCounts
import Proof.Dispatch.TcpMade
import Proof.Dispatch.Fresh
import Proof.Card.Decide

/-! # The ids of a TCP sender's attempts

A TCP timer carries the id of an attempt. The host issued this id from its counter for packets, so a
packet that the host makes later has another id. `Drawn` says this of one sender. `prepared` says that a
plan keeps it, and that the timer of a sender that had nothing in flight carries the id of a packet of the
same plan. -/

namespace DispatchProof.TcpIssued

open Aeneas Aeneas.Std Result RustTime Sizes HostArm

/-- **The host issued the attempts of the sender**: its last one, if data is in flight, and the one of its
    timer. `nodes` is the number of LPs, and `next` the host's counter for packets. -/
structure Drawn (nodes next : Nat) (t : image.TcpGenerator) : Prop where
  last : t.bytes_in_flight.val ≠ 0 → t.last_attempt.val / nodes < next
  timer : ∀ e, t.active_timer = some e → e.attempt.val / nodes < next

/-- The counter only grows. -/
theorem Drawn.later {nodes next next' : Nat} {t : image.TcpGenerator} (old : Drawn nodes next t) (grows : next ≤ next') :
    Drawn nodes next' t :=
  ⟨fun flight => Nat.lt_of_lt_of_le (old.last flight) grows, fun e at' => Nat.lt_of_lt_of_le (old.timer e at') grows⟩

/-- A sender with no more data in flight, the same last attempt, and the same timer or none. -/
theorem Drawn.eased {nodes next : Nat} {t t' : image.TcpGenerator} (old : Drawn nodes next t)
    (last : t'.last_attempt = t.last_attempt) (flight : t'.bytes_in_flight.val ≤ t.bytes_in_flight.val)
    (timer : ∀ e, t'.active_timer = some e → t.active_timer = some e) : Drawn nodes next t' :=
  ⟨fun some' => by rw [last]; exact old.last (by omega), fun e at' => old.timer e (timer e at')⟩

private theorem went {α E : Type} {r : core.result.Result α E} {v : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  rw [run]

/-- An active attempt and the attempt from which an ACK may rearm. -/
def Reserves (t : image.TcpGenerator) (p : event.PayloadId) : Prop :=
  (t.bytes_in_flight.val ≠ 0 ∧ t.last_attempt = p) ∨
    ∃ e, t.active_timer = some e ∧ e.attempt = p

/-- No plan acquires another flow's attempt. -/
def Inherits (s t : image.TcpGenerator) (ps : List image.PacketDescriptor) : Prop :=
  ∀ p, Reserves t p → Reserves s p ∨ ∃ q ∈ ps, q.id = p

private structure Track (x : scalar.tcp.Source) (s : image.TcpGenerator) (start : U64)
    (t : image.TcpGenerator) (c : U64) (ps : List image.PacketDescriptor) : Prop where
  drawn : x.node.val < x.nodes.val → Drawn x.nodes.val start.val s → Drawn x.nodes.val c.val t
  timer : t.active_timer = s.active_timer
  last : t.bytes_in_flight.val ≠ 0 →
    (s.bytes_in_flight.val ≠ 0 ∧ s.last_attempt = t.last_attempt) ∨ ∃ q ∈ ps, q.id = t.last_attempt

private theorem Track.inherits {x : scalar.tcp.Source} {s t : image.TcpGenerator} {start c : U64}
    {ps : List image.PacketDescriptor} (was : Track x s start t c ps) : Inherits s t ps := by
  rintro p (⟨flight, rfl⟩ | ⟨e, time, rfl⟩)
  · exact (was.last flight).imp_left Or.inl
  · exact .inl (.inr ⟨e, was.timer.symm.trans time, rfl⟩)

/-- One more packet, with the next id. -/
private theorem Track.sent {x : scalar.tcp.Source} {s : image.TcpGenerator} {start : U64} {t t' : image.TcpGenerator} {c : U64}
    {ps qs : alloc.vec.Vec image.PacketDescriptor} {id : event.PayloadId} {sequence size : U64} {again : Bool}
    {p : image.PacketDescriptor} {z : core.result.Result event.PayloadId scalar.ExecutionError × U64}
    (was : Track x s start t c ps.val)
    (next : scalar.tcp.allocate x.node x.nodes c = ok z)
    (went' : core.result.Result.Insts.CoreOpsTry.branch z.1 = ok (.Continue id))
    (data : x.data id sequence size again = ok p) (run : alloc.vec.Vec.push ps p = ok qs)
    (last : t'.last_attempt = id) (timer : t'.active_timer = t.active_timer) : Track x s start t' z.2 qs.val := by
  cases Completion.same data
  obtain ⟨r, c'⟩ := z
  obtain rfl := went went'
  obtain ⟨issue, grown⟩ := TcpMade.allocated next
  rw [CollectiveProof.push_inv _ _ _ run]
  dsimp only
  refine ⟨fun low old => ?_, timer.trans was.timer, fun _ => .inr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), last.symm⟩⟩
  have number : id.val / x.nodes.val = c.val := by rw [made issue, idOf_div low]
  refine ⟨fun _ => by rw [last, number]; omega, fun e at' => ?_⟩
  have := (was.drawn low old).timer e (timer ▸ at')
  omega

private theorem filled (x : scalar.tcp.Source) (s : image.TcpGenerator) (start : U64) :
    ∀ sender cursor count bytes packets, Track x s start sender cursor packets.val →
      Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res =>
        res.1 = .Ok () → Track x s start res.2.1 res.2.2.1 res.2.2.2.2.2.val := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets, Track x s start sender cursor packets.val →
      Holds (loop sender cursor count bytes packets) fun res =>
        res.1 = .Ok () → Track x s start res.2.1 res.2.2.1 res.2.2.2.2.2.val) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets was
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | exact fun _ => was
      | exact fun _ => was.sent ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl
      | exact ih _ _ _ _ _ (was.sent ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl)

/-- A timer that starts carries the last attempt. -/
private theorem armed {x : scalar.tcp.Source} {s t : image.TcpGenerator} {start c : U64}
    {ps : List image.PacketDescriptor} {reserved : Bool} (was : Track x s start t c ps) :
    Holds (scalar.tcp.arm x t reserved) fun res => ∀ o, res.1 = .Ok o →
      (x.node.val < x.nodes.val → Drawn x.nodes.val start.val s → Drawn x.nodes.val c.val res.2) ∧
      (s.bytes_in_flight.val = 0 → ∀ e, o = some e → ∃ q ∈ ps, q.id = e.attempt) ∧ Inherits s res.2 ps := by
  unfold scalar.tcp.arm
  dsimp only
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨was.drawn, (fun _ _ is => nomatch is), was.inherits⟩)
    | (have some' : ¬t.bytes_in_flight = 0#u64 := ‹_›
       have some' : t.bytes_in_flight.val ≠ 0 := fun none' => some' (UScalar.eq_of_val_eq none')
       cases eq
       refine ⟨fun low old => ⟨(was.drawn low old).last, fun e at' => ?_⟩, fun yes e is => ?_, ?_⟩
       · cases at'; exact (was.drawn low old).last some'
       · cases is; exact (was.last some').resolve_left (fun h => h.1 yes)
       · rintro p (⟨flight, rfl⟩ | ⟨e, time, rfl⟩)
         · exact (was.last flight).imp_left Or.inl
         · cases time; exact (was.last some').imp_left Or.inl)

/-- How `prepare` ends: it may set the status of the sender. -/
private theorem kept6 {A B C D F G : Type} {reserved : Bool} {f : image.GeneratorStatus → D} {e : D} {a : A} {b : B} {c : C}
    {t : G} {ps : F} {status : Result image.GeneratorStatus} {x : A × B × D × C × G × F}
    (run : (if reserved = true then ok (a, b, e, c, t, ps) else do let gs ← status; ok (a, b, f gs, c, t, ps)) = ok x) :
    x.2.2.2.1 = c ∧ x.2.2.2.2.1 = t ∧ x.2.2.2.2.2 = ps := by
  split at run
  · cases Completion.same run; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; exact ⟨rfl, rfl, rfl⟩

private theorem kept2 {A B : Type} {reserved : Bool} {f : image.GeneratorStatus → A} {e : A} {b : B}
    {status : Result image.GeneratorStatus} {x : A × B}
    (run : (if reserved = true then ok (e, b) else do let gs ← status; ok (f gs, b)) = ok x) : x.2 = b := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

/-- **A plan keeps `Drawn`.** If nothing was in flight, then the plan's timer carries the id of a packet of
    the plan. -/
theorem prepares {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator}
    (kind : g.kind = .Tcp s)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    g'.flow = g.flow ∧ ∃ t, g'.kind = .Tcp t ∧
      (x.node.val < x.nodes.val → Drawn x.nodes.val cursor.val s → Drawn x.nodes.val cursor'.val t) ∧
      (s.bytes_in_flight.val = 0 → ∀ e, plan.timer = some e → ∃ q ∈ plan.packets.val, q.id = e.attempt) ∧ Inherits s t plan.packets.val := by
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → res.2.1.flow = g.flow ∧ ∃ t, res.2.1.kind = .Tcp t ∧
        (x.node.val < x.nodes.val → Drawn x.nodes.val cursor.val s → Drawn x.nodes.val res.2.2.1.val t) ∧
        (s.bytes_in_flight.val = 0 → ∀ e, plan.timer = some e → ∃ q ∈ plan.packets.val, q.id = e.attempt) ∧ Inherits s t plan.packets.val := by
    have first' : ∀ ps, Track x s cursor s cursor ps := fun ps => ⟨fun _ old => old, rfl, fun flight => .inl ⟨flight, rfl⟩⟩
    unfold scalar.tcp.prepare scalar.tcp.fill
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         have kind' : g.kind = .Tcp _ := ‹_›
         cases kind.symm.trans kind'
         have stored := ‹scalar.tcp.store _ _ = _›
         unfold scalar.tcp.store at stored
         cases Completion.same stored
         refine ⟨rfl, _, rfl, ?_⟩
         first
           | (obtain ⟨c, b, p⟩ := kept6 ‹_›
              have made := fun was => filled x s cursor _ _ _ _ _ was _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _› (went ‹_›)
              have now := fun was => armed (made was) _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [c, b, p]
              first
                | exact now (first' _)
                | exact now ((first' _).sent ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl))
           | (have b := kept2 ‹_›
              have now := fun ps c (was : Track x s cursor _ c ps) => armed was _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              have c := congrArg Prod.fst b
              have b := congrArg Prod.snd b
              dsimp only at b c
              rw [b, c]
              exact now _ _ ((first' _).sent ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl))
           | (have b := kept2 ‹_›
              have now := fun ps c (was : Track x s cursor _ c ps) => armed was _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [b]
              exact now _ _ (first' _)))
  exact all _ run _ rfl

theorem prepared {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator}
    (low : x.node.val < x.nodes.val) (kind : g.kind = .Tcp s) (old : Drawn x.nodes.val cursor.val s)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    ∃ t, g'.kind = .Tcp t ∧ Drawn x.nodes.val cursor'.val t ∧
      (s.bytes_in_flight.val = 0 → ∀ e, plan.timer = some e → ∃ q ∈ plan.packets.val, q.id = e.attempt) := by
  obtain ⟨_, t, is, drawn, fresh, _⟩ := prepares kind run
  exact ⟨t, is, drawn low old, fresh⟩

/-- **An acknowledgment keeps `Drawn`**: it only takes data out of flight, and it keeps the timer or releases it. -/
theorem heeded {nodes next : Nat} {node : event.NodeId} {key : TcpProof.Host.Key} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {g g' : TcpProof.Host.Gen} {note : TcpProof.Host.Note} {s t : TcpProof.Host.Sender} {a : TcpProof.Host.Action}
    {n : U64} (H : TcpCounts.Heeded node key flow h stage g g' note s t a n) (valid : TcpProof.Host.Valid s)
    (old : Drawn nodes next s) : Drawn nodes next t := by
  refine old.eased H.step.frame.last ?_ fun e at' => ?_
  · have one := valid.flight
    have two := H.step.state.flight
    have grows := H.grows
    have frame := H.step.frame.next
    rw [frame] at two
    omega
  · rcases H.timer with ⟨same', _, _⟩ | ⟨none', _⟩
    · rw [← same']; exact at'
    · rw [none'] at at'; cases at'

/-- **A timeout keeps `Drawn`.** It releases the timer. -/
theorem expired {nodes next : Nat} {g g' : TcpProof.Host.Gen} {node : event.NodeId} {a : event.Event} {hit : TcpProof.Host.Hit}
    (L : TcpProof.Host.LossResult g node a hit g') {s t : image.TcpGenerator} (kind : g.kind = .Tcp s) (kind' : g'.kind = .Tcp t)
    (old : Drawn nodes next s) : Drawn nodes next t := by
  obtain ⟨s0, _, c, rto, kind0, _, _, _, _, rfl, _⟩ := L.effect
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind.symm.trans kind0)
  obtain rfl := image.FlowGeneratorKind.Tcp.inj kind'
  exact old.eased rfl (Nat.le_refl _) fun _ at' => nomatch at'

/-! ## The ids of one sender -/

/-- The loop of a window writes neither the timer nor anything outside the sender. -/
private theorem filled_timer (x : scalar.tcp.Source) (o : Option image.TcpTimerState) :
    ∀ sender cursor count bytes packets, sender.active_timer = o →
      Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res => res.2.1.active_timer = o := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets, sender.active_timer = o →
      Holds (loop sender cursor count bytes packets) fun res => res.2.1.active_timer = o) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets was
    unwind
    all_goals first
      | exact was
      | exact ih _ _ _ _ _ was

/-- **A plan for a sender whose first packet still waits for its event** changes neither its status nor its timer. -/
theorem waiting {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill : Bool} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator}
    (kind : g.kind = .Tcp s)
    (run : scalar.tcp.prepare x g cursor sourced retry fill true = ok (.Ok plan, g', cursor', sourced')) :
    ∃ t, g'.kind = .Tcp t ∧ g'.next_emission = g.next_emission ∧ t.active_timer = s.active_timer := by
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill true) fun res =>
      ∀ plan, res.1 = .Ok plan → ∃ t, res.2.1.kind = .Tcp t ∧ res.2.1.next_emission = g.next_emission ∧
        t.active_timer = s.active_timer := by
    unfold scalar.tcp.prepare scalar.tcp.fill scalar.tcp.arm
    simp only [ite_true]
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         have kind' : g.kind = .Tcp _ := ‹_›
         cases kind.symm.trans kind'
         have stored := ‹scalar.tcp.store _ _ = _›
         unfold scalar.tcp.store at stored
         cases Completion.same stored
         first
           | (cases Completion.same ‹ok (g.next_emission, _) = ok _›
              cases Completion.same ‹ok ((core.result.Result.Ok none : core.result.Result (Option image.TcpTimerState) scalar.ExecutionError), _) = ok _›
              exact ⟨_, rfl, rfl, rfl⟩)
           | (cases Completion.same ‹ok (g.next_emission, _, _) = ok _›
              cases Completion.same ‹ok ((core.result.Result.Ok none : core.result.Result (Option image.TcpTimerState) scalar.ExecutionError), _) = ok _›
              exact ⟨_, rfl, rfl, rfl⟩)
           | (cases Completion.same ‹ok (_, _, g.next_emission, _, _, _) = ok _›
              cases Completion.same ‹ok ((core.result.Result.Ok none : core.result.Result (Option image.TcpTimerState) scalar.ExecutionError), _) = ok _›
              refine ⟨_, rfl, rfl, ?_⟩
              have made := ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _›
              exact filled_timer x s.active_timer _ _ _ _ _ (by rfl) _ made))
  exact all _ run _ rfl

private theorem ended {t : image.TcpGenerator} {gs : image.GeneratorStatus}
    (run : (if t.highest_ack ≥ t.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked) = ok gs) :
    gs ≠ .Scheduled := by
  split at run <;> cases Completion.same run <;> simp

private theorem ended6 {A B C D F : Type} {t : image.TcpGenerator} {a : A} {b : B} {c : C} {d : D} {ps : F} {time payload}
    {x : A × B × image.ScheduledEmission × C × D × F}
    (run : (do
      let gs ← if t.highest_ack ≥ t.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked
      ok (a, b, ({ status := gs, departure_time_ns := time, payload := payload } : image.ScheduledEmission), c, d, ps)) = ok x) :
    x.2.2.1.status ≠ .Scheduled := by
  obtain ⟨_, status, run⟩ := Completion.bound run
  cases Completion.same run
  exact ended status

private theorem ended2 {D : Type} {t : image.TcpGenerator} {d : D} {time payload} {x : image.ScheduledEmission × D}
    (run : (do
      let gs ← if t.highest_ack ≥ t.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked
      ok (({ status := gs, departure_time_ns := time, payload := payload } : image.ScheduledEmission), d)) = ok x) :
    x.1.status ≠ .Scheduled := by
  obtain ⟨_, status, run⟩ := Completion.bound run
  cases Completion.same run
  exact ended status

/-- **After any other plan the sender has no event of its own.** -/
theorem unscheduled {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill : Bool} {plan : scalar.TcpSendPlan}
    (run : scalar.tcp.prepare x g cursor sourced retry fill false = ok (.Ok plan, g', cursor', sourced')) :
    g'.next_emission.status ≠ .Scheduled := by
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill false) fun res =>
      ∀ plan, res.1 = .Ok plan → res.2.1.next_emission.status ≠ .Scheduled := by
    unfold scalar.tcp.prepare scalar.tcp.fill
    simp only [Bool.false_eq_true, ite_false]
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         have stored := ‹scalar.tcp.store _ _ = _›
         unfold scalar.tcp.store at stored
         cases Completion.same stored
         first
           | exact ended6 ‹_›
           | exact ended2 ‹_›)
  exact all _ run _ rfl

/-- A sender whose event has come holds the ids of `Drawn`. -/
theorem drawn {nodes next : Nat} {g : image.FlowGeneratorState} {t : image.TcpGenerator} (old : IdsIssued nodes next g)
    (kind : g.kind = .Tcp t) (over : g.next_emission.status ≠ .Scheduled) : Drawn nodes next t :=
  ⟨(old t kind).2.1 over, fun e is => ((old t kind).2.2 e is).2⟩

theorem Drawn.issued {nodes next : Nat} {g : image.FlowGeneratorState} {t : image.TcpGenerator} (old : Drawn nodes next t)
    (kind : g.kind = .Tcp t) (over : g.next_emission.status ≠ .Scheduled) : IdsIssued nodes next g := by
  intro t' kind'
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind.symm.trans kind')
  exact ⟨fun is => absurd is over, fun _ => old.last, fun e is => ⟨over, old.timer e is⟩⟩

/-- The premise `status` of `planned`, once the event of the first packet has come. -/
theorem unreserved {g : image.FlowGeneratorState} (over : g.next_emission.status ≠ .Scheduled) :
    false = true ↔ g.next_emission.status = .Scheduled := ⟨fun no => (nomatch no), fun is => absurd is over⟩

/-- **A plan keeps the ids of its sender issued.** `reserved` says that the first packet still waits for its event. -/
theorem planned {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator}
    (low : x.node.val < x.nodes.val) (kind : g.kind = .Tcp s) (status : reserved = true ↔ g.next_emission.status = .Scheduled)
    (grows : cursor.val ≤ cursor'.val) (old : IdsIssued x.nodes.val cursor.val g)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    IdsIssued x.nodes.val cursor'.val g' := by
  cases reserved with
  | true =>
    obtain ⟨t, kind', same', timer⟩ := waiting kind run
    have now := status.mp rfl
    intro t' other
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind'.symm.trans other)
    rw [same']
    exact ⟨fun _ => ((old s kind).1 now).trans_le grows, fun over => absurd now over,
      fun e is => absurd now ((old s kind).2.2 e (timer ▸ is)).1⟩
  | false =>
    have over : g.next_emission.status ≠ .Scheduled := fun is => nomatch status.mpr is
    obtain ⟨t, kind', now, _⟩ := prepared low kind (drawn old kind over) run
    exact now.issued kind' (unscheduled run)

/-- **An acknowledgment keeps the ids of its sender issued**, and it asks for a plan that knows whether the first packet
    still waits for its event. -/
theorem acked {nodes next : Nat} {node : event.NodeId} {key : TcpProof.Host.Key} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {g g' : TcpProof.Host.Gen} {note : TcpProof.Host.Note} {s t : TcpProof.Host.Sender} {a : TcpProof.Host.Action}
    {n : U64} (H : TcpCounts.Heeded node key flow h stage g g' note s t a n) (valid : TcpProof.Host.Valid s)
    (old : IdsIssued nodes next g) :
    IdsIssued nodes next g' ∧ ∀ r, note.request = some r → (r.reserved = true ↔ g'.next_emission.status = .Scheduled) := by
  have status : g'.next_emission = g.next_emission := by rw [H.after]; rfl
  have kind' : g'.kind = .Tcp t := by rw [H.after]; rfl
  refine ⟨?_, fun r is => ?_⟩
  · by_cases now : g.next_emission.status = .Scheduled
    · intro t' other
      obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind'.symm.trans other)
      rw [status]
      refine ⟨(old s H.kind).1, fun over => absurd now over, fun e is => ?_⟩
      rcases H.timer with ⟨same', _, _⟩ | ⟨none', _⟩
      · exact absurd now ((old s H.kind).2.2 e (same' ▸ is)).1
      · rw [none'] at is; cases is
    · exact (heeded H valid (drawn old H.kind now)).issued kind' (by rw [status]; exact now)
  · rw [H.told] at is
    have := (TcpProof.Host.request_eq a (TcpProof.Admit.scheduled g.next_emission.status) _
      ⟨none, false, a.retry.map UScalar.val, a.fill⟩ rfl rfl rfl).2 r is
    rw [this, status]
    cases g.next_emission.status <;> simp [TcpProof.Admit.scheduled]

/-- **A timeout keeps the ids of its sender issued.** The event of its first packet has come. -/
theorem lapsed {nodes next : Nat} {g g' : TcpProof.Host.Gen} {node : event.NodeId} {a : event.Event} {hit : TcpProof.Host.Hit}
    (L : TcpProof.Host.LossResult g node a hit g') (old : IdsIssued nodes next g) :
    IdsIssued nodes next g' ∧ g'.next_emission.status ≠ .Scheduled := by
  obtain ⟨s, e, c, rto, kind, armed, _, _, _, eq, _⟩ := L.effect
  have over := ((old s kind).2.2 e armed).1
  obtain ⟨t, kind'⟩ : ∃ t, g'.kind = .Tcp t := ⟨_, by rw [eq]⟩
  have same' : g'.next_emission.status = g.next_emission.status := by rw [eq]
  exact ⟨(expired L kind kind' (drawn old kind over)).issued kind' (same' ▸ over), same' ▸ over⟩

theorem status_same {s t : image.GeneratorStatus} {c : Bool}
    (run : core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus s t = ok c) (off : ¬c = true) : s = t := by
  rw [CardProof.status_ne] at run
  have := Completion.same run
  exact CardProof.statusOf_inj.mp (by simpa [← this] using off)

private theorem names_same {a b : event.PayloadId} {c : Bool}
    (run : core.cmp.PartialEq.ne.trait_default event.PayloadId.Insts.CoreCmpPartialEqPayloadId a b = ok c) (off : ¬c = true) : a = b := by
  obtain rfl : c = false := by simpa using off
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.PayloadId.Insts.CoreCmpPartialEqPayloadId, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at run
  simpa using run

/-- **The first packet leaves at its event**: its id was reserved, and it is the last attempt now. -/
theorem started {nodes next : Nat} {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) (old : IdsIssued nodes next g) :
    IdsIssued nodes next g' ∧ g'.next_emission.status ≠ .Scheduled ∧ ∃ t, g'.kind = .Tcp t := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      IdsIssued nodes next res.2.1 ∧ res.2.1.next_emission.status ≠ .Scheduled ∧ ∃ t, res.2.1.kind = .Tcp t := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         have kind : g.kind = .Tcp _ := ‹_›
         have is := status_same ‹core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus _ _ = _› ‹¬_›
         have named := names_same ‹core.cmp.PartialEq.ne.trait_default event.PayloadId.Insts.CoreCmpPartialEqPayloadId _ _ = _› ‹¬_›
         have stored := ‹scalar.tcp.store _ _ = _›
         unfold scalar.tcp.store at stored
         cases Completion.same stored
         refine ⟨Drawn.issued ⟨fun _ => ?_, fun e at' => ?_⟩ rfl (by simp), by simp, _, rfl⟩
         · rw [← named]; exact (old _ kind).1 is
         · exact absurd is ((old _ kind).2.2 e at').1)
  exact all _ run rfl

end DispatchProof.TcpIssued
