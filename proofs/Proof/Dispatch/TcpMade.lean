import Proof.Dispatch.Sizes
import Proof.Collective.Admission
import Proof.Dispatch.Arrival

/-! # The packets of a TCP plan, from the success of the shipped call

`prepare` numbers its packets with the host's counter, one after the other. This
holds for every successful call, so an arm needs no bound on the counters. -/

namespace DispatchProof.TcpMade

open Aeneas Aeneas.Std Result RustTime Sizes

/-- `ps` are data packets of the source's flow, unmarked, and their ids are the
    counter's values from `first` to `last`. -/
structure Made (x : scalar.tcp.Source) (first last : U64) (ps : List image.PacketDescriptor) : Prop where
  used : last.val = first.val + ps.length
  each : ∀ i p, ps[i]? = some p →
    (∃ c : U64, c.val = first.val + i ∧ event.PayloadId.from_node_sequence x.node x.nodes c = ok (some p.id)) ∧
      p.flow = x.flow ∧ (∃ h, p.kind = .TcpData h) ∧ p.ecn_marked = false

private theorem went {α E : Type} {r : core.result.Result α E} {v : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  rw [run]

private theorem allocated {node : event.NodeId} {nodes c c' : U64} {id : event.PayloadId}
    (run : scalar.tcp.allocate node nodes c = ok (.Ok id, c')) :
    event.PayloadId.from_node_sequence node nodes c = ok (some id) ∧ c'.val = c.val + 1 := by
  have all : Holds (scalar.tcp.allocate node nodes c) fun res => ∀ id, res.1 = .Ok id →
      event.PayloadId.from_node_sequence node nodes c = ok (some id) ∧ res.2.val = c.val + 1 := by
    unfold scalar.tcp.allocate
    unwind
    all_goals intro id eq
    all_goals try (simp at eq; done)
    cases eq
    rename_i o alloc r named _ _ first' o' grown r' room _ _ second
    obtain rfl := went first'
    obtain rfl := went second
    cases o with
    | none => simp [core.option.Option.ok_or] at named
    | some i =>
    cases o' with
    | none => simp [core.option.Option.ok_or] at room
    | some n =>
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at named room
    subst named room
    refine ⟨alloc, ?_⟩
    have spec := U64.checked_add_bv_spec c 1#u64
    simp only [lift, ok.injEq] at grown
    rw [grown] at spec
    exact spec.2.1
  exact all _ run _ rfl

private theorem more {x : scalar.tcp.Source} {first c : U64} {ps qs : alloc.vec.Vec image.PacketDescriptor}
    {id : event.PayloadId} {sequence size : U64} {again : Bool} {p : image.PacketDescriptor}
    {z : core.result.Result event.PayloadId scalar.ExecutionError × U64}
    (made : Made x first c ps.val) (next : scalar.tcp.allocate x.node x.nodes c = ok z)
    (went' : core.result.Result.Insts.CoreOpsTry.branch z.1 = ok (.Continue id))
    (data : x.data id sequence size again = ok p) (run : alloc.vec.Vec.push ps p = ok qs) :
    Made x first z.2 qs.val := by
  cases Completion.same data
  obtain ⟨r, c'⟩ := z
  obtain rfl := went went'
  obtain ⟨issue, grown⟩ := allocated next
  have used := made.used
  rw [CollectiveProof.push_inv _ _ _ run]
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun i q at' => ?_⟩
  rcases Nat.lt_trichotomy i ps.val.length with less | rfl | over
  · rw [List.getElem?_append_left less] at at'
    exact made.each i q at'
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at'
    obtain rfl := Option.some.inj at'
    exact ⟨⟨c, used, issue⟩, rfl, ⟨_, rfl⟩, rfl⟩
  · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)] at at'
    cases at'

theorem filled (x : scalar.tcp.Source) (first : U64) : ∀ sender cursor count bytes packets,
    Made x first cursor packets.val →
    Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res =>
      res.1 = .Ok () → Made x first res.2.2.1 res.2.2.2.2.2.val := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets, Made x first cursor packets.val →
      Holds (loop sender cursor count bytes packets) fun res =>
        res.1 = .Ok () → Made x first res.2.2.1 res.2.2.2.2.2.val) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets made
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | exact fun _ => made
      | exact fun _ => more made ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_›
      | exact ih _ _ _ _ _ (more made ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_›)

private theorem kept {reserved : Bool} {a b c : U64} {e : image.ScheduledEmission} {t : image.TcpGenerator}
    {ps : alloc.vec.Vec image.PacketDescriptor} {status : Result image.GeneratorStatus}
    {f : image.GeneratorStatus → image.ScheduledEmission} {x}
    (run : (if reserved = true then ok (a, b, e, c, t, ps)
      else do let gs ← status; ok (a, b, f gs, c, t, ps)) = ok x) : x.2.2.2.1 = c ∧ x.2.2.2.2.2 = ps := by
  split at run
  · cases Completion.same run; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; exact ⟨rfl, rfl⟩

private theorem kept' {reserved : Bool} {c : U64} {e : image.ScheduledEmission} {t : image.TcpGenerator}
    {status : Result image.GeneratorStatus} {f : image.GeneratorStatus → image.ScheduledEmission} {x}
    (run : (if reserved = true then ok (e, c, t) else do let gs ← status; ok (f gs, c, t)) = ok x) :
    x.2.1 = c := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

private theorem flowed {g g' : image.FlowGeneratorState} {t : image.TcpGenerator}
    (run : scalar.tcp.store g t = ok g') : g'.flow = g.flow := by
  unfold scalar.tcp.store at run
  cases Completion.same run; rfl

theorem prepared {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState}
    {cursor sourced cursor' sourced' : U64} {retry : Option (U64 × U64)} {fill reserved : Bool}
    {plan : scalar.TcpSendPlan}
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved =
      ok (.Ok plan, g', cursor', sourced')) :
    Made x cursor cursor' plan.packets.val ∧ g'.flow = g.flow := by
  have none' : Made x cursor cursor (alloc.vec.Vec.new image.PacketDescriptor).val := ⟨by simp, by simp⟩
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → Made x cursor res.2.2.1 plan.packets.val ∧ res.2.1.flow = g.flow := by
    unfold scalar.tcp.prepare scalar.tcp.fill
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         have flow := flowed ‹scalar.tcp.store _ _ = _›
         refine ⟨?_, flow⟩
         first
           | exact none'
           | (have c := kept' ‹_›
              exact cast (congrArg (Made x cursor · _) c.symm)
                (more none' ‹scalar.tcp.allocate _ _ _ = _› ‹_› ‹x.data _ _ _ _ = _› ‹_›))
           | (obtain ⟨c, p⟩ := kept ‹_›
              have full := filled x cursor _ _ _ _ _ none' _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _› (went ‹_›)
              exact cast (by rw [c, p]) full)
           | (obtain ⟨c, p⟩ := kept ‹_›
              have full := filled x cursor _ _ _ _ _ (more none' ‹scalar.tcp.allocate _ _ _ = _› ‹_›
                ‹x.data _ _ _ _ = _› ‹_›) _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _› (went ‹_›)
              exact cast (by rw [c, p]) full))
  exact all _ run _ rfl

/-- A first segment leaves only from a due sender, which keeps its flow. -/
theorem started {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) :
    g.next_emission.status = .Scheduled ∧ g'.flow = g.flow := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      g.next_emission.status = .Scheduled ∧ res.2.1.flow = g.flow := by
    unfold scalar.tcp.initial
    simp only [SourceProof.ne_status, bind_ok]
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         have flow := flowed ‹scalar.tcp.store _ _ = _›
         refine ⟨?_, flow⟩
         have due : ¬decide (SourceProof.status _ ≠ SourceProof.status _) = true := ‹_›
         revert due
         cases g.next_emission.status <;> simp [SourceProof.status])
  exact all _ run rfl

end DispatchProof.TcpMade
