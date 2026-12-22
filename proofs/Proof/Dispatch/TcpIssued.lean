import Proof.Dispatch.TcpAckCounts
import Proof.Dispatch.TcpMade
import Proof.Dispatch.Fresh

/-! # The ids of a TCP sender's attempts

A TCP timer carries the id of an attempt. The host issued this id from its counter for packets, so a
packet that the host makes later has another id. `Drawn` says this of one sender. `prepared` says that a
plan keeps it, and that the timer of a sender that had nothing in flight carries the id of a packet of the
same plan. -/

namespace DispatchProof.TcpIssued

open Aeneas Aeneas.Std Result RustTime Sizes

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

/-- The sender during a plan. `idle` says that the plan began with nothing in flight. -/
private structure Track (x : scalar.tcp.Source) (idle : Prop) (t : image.TcpGenerator) (c : U64)
    (ps : List image.PacketDescriptor) : Prop where
  drawn : Drawn x.nodes.val c.val t
  new : idle → t.bytes_in_flight.val ≠ 0 → ∃ q ∈ ps, q.id = t.last_attempt

/-- One more packet, with the next id. -/
private theorem Track.sent {x : scalar.tcp.Source} {idle : Prop} {t t' : image.TcpGenerator} {c : U64}
    {ps qs : alloc.vec.Vec image.PacketDescriptor} {id : event.PayloadId} {sequence size : U64} {again : Bool}
    {p : image.PacketDescriptor} {z : core.result.Result event.PayloadId scalar.ExecutionError × U64}
    (low : x.node.val < x.nodes.val) (was : Track x idle t c ps.val)
    (next : scalar.tcp.allocate x.node x.nodes c = ok z)
    (went' : core.result.Result.Insts.CoreOpsTry.branch z.1 = ok (.Continue id))
    (data : x.data id sequence size again = ok p) (run : alloc.vec.Vec.push ps p = ok qs)
    (last : t'.last_attempt = id) (timer : t'.active_timer = t.active_timer) : Track x idle t' z.2 qs.val := by
  cases Completion.same data
  obtain ⟨r, c'⟩ := z
  obtain rfl := went went'
  obtain ⟨issue, grown⟩ := TcpMade.allocated next
  have number : id.val / x.nodes.val = c.val := by rw [made issue, idOf_div low]
  rw [CollectiveProof.push_inv _ _ _ run]
  dsimp only
  refine ⟨⟨fun _ => by rw [last, number]; omega, fun e at' => ?_⟩, fun _ _ => ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), last.symm⟩⟩
  have := was.drawn.timer e (timer ▸ at')
  omega

private theorem filled (x : scalar.tcp.Source) (low : x.node.val < x.nodes.val) (idle : Prop) :
    ∀ sender cursor count bytes packets, Track x idle sender cursor packets.val →
      Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res =>
        res.1 = .Ok () → Track x idle res.2.1 res.2.2.1 res.2.2.2.2.2.val := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets, Track x idle sender cursor packets.val →
      Holds (loop sender cursor count bytes packets) fun res =>
        res.1 = .Ok () → Track x idle res.2.1 res.2.2.1 res.2.2.2.2.2.val) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets was
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | exact fun _ => was
      | exact fun _ => was.sent low ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl
      | exact ih _ _ _ _ _ (was.sent low ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl)

/-- A timer that starts carries the last attempt. -/
private theorem armed {x : scalar.tcp.Source} {idle : Prop} {t : image.TcpGenerator} {c : U64}
    {ps : List image.PacketDescriptor} {reserved : Bool} (was : Track x idle t c ps) :
    Holds (scalar.tcp.arm x t reserved) fun res => ∀ o, res.1 = .Ok o →
      Drawn x.nodes.val c.val res.2 ∧ (idle → ∀ e, o = some e → ∃ q ∈ ps, q.id = e.attempt) := by
  unfold scalar.tcp.arm
  dsimp only
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨was.drawn, fun _ _ is => nomatch is⟩)
    | (have some' : ¬t.bytes_in_flight = 0#u64 := ‹_›
       have some' : t.bytes_in_flight.val ≠ 0 := fun none' => some' (UScalar.eq_of_val_eq none')
       cases eq
       refine ⟨⟨was.drawn.last, fun e at' => ?_⟩, fun yes e is => ?_⟩
       · cases at'; exact was.drawn.last some'
       · cases is; exact was.new yes some')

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
theorem prepared {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator}
    (low : x.node.val < x.nodes.val) (kind : g.kind = .Tcp s) (old : Drawn x.nodes.val cursor.val s)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    ∃ t, g'.kind = .Tcp t ∧ Drawn x.nodes.val cursor'.val t ∧
      (s.bytes_in_flight.val = 0 → ∀ e, plan.timer = some e → ∃ q ∈ plan.packets.val, q.id = e.attempt) := by
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → ∃ t, res.2.1.kind = .Tcp t ∧ Drawn x.nodes.val res.2.2.1.val t ∧
        (s.bytes_in_flight.val = 0 → ∀ e, plan.timer = some e → ∃ q ∈ plan.packets.val, q.id = e.attempt) := by
    have first' : ∀ ps, Track x (s.bytes_in_flight.val = 0) s cursor ps := fun ps => ⟨old, fun none' some' => absurd none' some'⟩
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
         refine ⟨_, rfl, ?_⟩
         first
           | (obtain ⟨c, b, p⟩ := kept6 ‹_›
              have made := fun was => filled x low (s.bytes_in_flight.val = 0) _ _ _ _ _ was _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _› (went ‹_›)
              have now := fun was => armed (made was) _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [c, b, p]
              first
                | exact now (first' _)
                | exact now ((first' _).sent low ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl))
           | (have b := kept2 ‹_›
              have now := fun ps c (was : Track x (s.bytes_in_flight.val = 0) _ c ps) => armed was _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              have c := congrArg Prod.fst b
              have b := congrArg Prod.snd b
              dsimp only at b c
              rw [b, c]
              exact now _ _ ((first' _).sent low ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_› rfl rfl))
           | (have b := kept2 ‹_›
              have now := fun ps c (was : Track x (s.bytes_in_flight.val = 0) _ c ps) => armed was _ ‹scalar.tcp.arm _ _ _ = _› _ (went ‹_›)
              rw [b]
              exact now _ _ (first' _)))
  exact all _ run _ rfl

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

end DispatchProof.TcpIssued
