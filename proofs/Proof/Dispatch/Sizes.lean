import Proof.Dispatch.Covered
import Proof.Roce.Packets
import Proof.Hpcc.Arith
import Proof.Collective.Admission

/-! # The size of each new packet

`Covered` needs a packet to be at least as large as the size with which the
validator walked its route. For a packet that the run creates, this file proves
the size from the shipped function that builds it. Each theorem reads a
successful call and needs no other premise, so an arm can use it directly.

The validator walks the forward route for `least_packet_bytes`: the short last
packet of the flow, if there is one, and otherwise a full packet. It walks the
reverse route for the receiver's fixed feedback size. -/

namespace DispatchProof.Sizes

open Aeneas Aeneas.Std Result RustTime

/-- Whatever a call returns satisfies `P`. -/
def Holds {α : Type} (run : Result α) (P : α → Prop) : Prop := ∀ a, run = ok a → P a

section Admissible
unseal Result
private theorem returns {β : Type} (P : β → Prop) :
    Lean.Order.admissible fun m : Result β => Holds m P := by
  intro c chain ih b eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chain eq) b rfl
end Admissible

section Rules

variable {α β γ : Type} {P : β → Prop}

theorem Holds.pure {b : β} (h : P b) : Holds (ok b) P := fun _ eq => Completion.same eq ▸ h

theorem Holds.fail {e : Error} : Holds (fail e : Result β) P := fun _ eq => by simp at eq

theorem Holds.bind {m : Result α} {f : α → Result β} (h : ∀ a, m = ok a → Holds (f a) P) :
    Holds (m >>= f) P := fun _ eq => by
  obtain ⟨a, one, two⟩ := Completion.bound eq
  exact h a one _ two

theorem Holds.pair {f : α → γ → Result β} {x : α × γ} (h : Holds (f x.1 x.2) P) :
    Holds (uncurry f x) P := h

/-- A refused call returns an error. -/
theorem Holds.back {T E F : Type} {from' : core.convert.From F E} {r : core.result.Result Never E}
    {f : core.result.Result T F → Result β} (h : ∀ e, Holds (f (.Err e)) P) :
    Holds (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T from' r >>= f) P :=
  Holds.bind fun a eq => by
    cases r with
    | Ok x => cases x
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eq
      obtain ⟨v, _, eq⟩ := Completion.bound eq
      exact Completion.same eq ▸ h v

theorem Holds.back' {T E F : Type} {from' : core.convert.From F E} {r : core.result.Result Never E}
    {P : core.result.Result T F → Prop} (h : ∀ e, P (.Err e)) :
    Holds (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T from' r) P := by
  intro a eq
  cases r with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eq
    obtain ⟨v, _, eq⟩ := Completion.bound eq
    exact Completion.same eq ▸ h v

theorem Holds.call {δ : Type} (x : δ) : Lean.Order.admissible fun f : δ → Result β => Holds (f x) P :=
  Lean.Order.admissible_apply (fun _ m => Holds m P) x (returns P)

end Rules

/-- Follow every path of a call to what it returns. -/
macro "unwind" : tactic => `(tactic| repeat' first
  | refine Holds.back fun _ => ?_
  | refine Holds.back' fun _ => ?_
  | refine Holds.bind fun _ _ => ?_
  | refine Holds.pair ?_
  | exact Holds.fail
  | refine Holds.pure ?_
  | split)

theorem minus {x y z : U64} (run : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have value := UScalar.sub_equiv x y
  rw [run] at value
  simp only [Result.match.ok] at value
  omega

theorem plus {x y z : U64} (run : U64.checked_add x y = some z) : z.val = x.val + y.val := by
  have value := U64.checked_add_bv_spec x y
  rw [run] at value
  exact value.2.1

theorem lesser {a b n : U64} {v : Nat} (value : b.val = v)
    (run : (if a < b then ok a else ok b) = ok n) : n.val = min a.val v := by
  subst value
  split at run <;> cases Completion.same run <;> rename_i less <;> simp only [UScalar.lt_equiv] at less
  · exact (min_eq_left less.le).symm
  · exact (min_eq_right (by omega)).symm

/-- The value of a call that was not refused. -/
theorem went {α E : Type} {r : core.result.Result α E} {v : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok x => cases Completion.same run; rfl
  | Err e => cases Completion.same run

theorem present {α E : Type} {o : Option α} {e : E} {r : core.result.Result α E} {v : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v))
    (some' : core.option.Option.ok_or o e = ok r) : o = some v := by
  cases went run
  cases o with
  | none => cases Completion.same some'
  | some x => cases Completion.same some'; rfl

theorem carried {α β E : Type} {r : core.result.Result (Option α × β) E} {v : Option α × β} {a : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) (has : v.1 = some a) :
    r = .Ok (some a, v.2) := by
  rw [went run, ← has]

/-! ## The bound -/

/-- The least size of the packets that carry `bytes` bytes, `size` in each. -/
def least (bytes size : Nat) : Nat := if bytes % max size 1 = 0 then size else bytes % max size 1

theorem least_refines (bytes size : U64) :
    ∃ lo, validate.least_packet_bytes bytes size = ok lo ∧ lo.val = least bytes.val size.val :=
  RoceProof.least_refines bytes size

/-- After whole packets, the next packet is full or the short last one. -/
theorem least_le {bytes size left : Nat} (more : 0 < left) (whole : bytes % size = left % size) :
    least bytes size ≤ min size left := by
  unfold least
  by_cases none' : size = 0
  · simp [none', Nat.mod_one]
  rw [max_eq_left (by omega : 1 ≤ size), whole]
  split
  · rename_i full
    refine le_min (Nat.le_refl _) ?_
    by_contra small
    rw [Nat.mod_eq_of_lt (by omega)] at full
    omega
  · exact le_min (Nat.mod_lt _ (by omega)).le (Nat.mod_le _ _)

/-! ## Open-loop sources -/

/-- The senders whose route needs channels: `generator_can_emit` in `validate.rs`. -/
def Able (g : image.FlowGeneratorState) : Prop := g.next_emission.status ≠ .Finished

private theorem status {a b : image.GeneratorStatus} {other : Bool}
    (run : core.cmp.PartialEq.ne.trait_default
      image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus a b = ok other)
    (same : ¬other = true) (left : b ≠ .Finished) : a ≠ .Finished := by
  obtain ⟨equal, test, run⟩ := Completion.bound run
  cases Completion.same run
  cases Completion.same test
  cases a <;> cases b <;> first | exact left | exact absurd rfl same

theorem constant {node : event.NodeId} {nodes stop seq seq' at' : U64} {parent : event.Event}
    {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    (run : scalar.source.constant node nodes stop parent packet g seq =
      ok (.Ok (some (made, at')), g', seq')) :
    Able g ∧ ∃ c, g.kind = .Constant c ∧ made.size_bytes = c.packet_size_bytes ∧ made.kind = .Data := by
  have all : Holds (scalar.source.constant node nodes stop parent packet g seq) fun out =>
      ∀ made at', out.1 = .Ok (some (made, at')) →
        Able g ∧ ∃ c, g.kind = .Constant c ∧ made.size_bytes = c.packet_size_bytes ∧ made.kind = .Data := by
    unfold scalar.source.constant
    unwind
    all_goals intro made at' eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact ⟨status ‹_› ‹_› (by intro h; cases h), _, ‹_›, rfl, rfl⟩)
  exact all _ run _ _ rfl

/-- What a rate source creates once it has sent `g.bytes_emitted` bytes: a full
    packet, or the rest. -/
def Next (r : image.RateGenerator) (sent : Nat) (made : image.PacketDescriptor) : Prop :=
  sent < r.total_bytes.val ∧
    made.size_bytes.val = min r.packet_size_bytes.val (r.total_bytes.val - sent) ∧ made.kind = .Data

private theorem successor {node : event.NodeId} {nodes stop seq : U64} {parent : event.Event}
    {packet : image.PacketDescriptor} {g : image.FlowGeneratorState} {r : image.RateGenerator}
    {scale tick : U128} {emitted : Bool} :
    Holds (scalar.source.successor node nodes stop parent packet g r scale tick emitted seq)
      fun res => ∀ out made, res.1 = .Ok out → out.fresh = some made →
        emitted = true ∧ Next r g.bytes_emitted.val made := by
  unfold scalar.source.successor
  unwind
  all_goals intro out made eq has
  all_goals first
    | (simp at eq; done)
    | (cases eq; simp at has; done)
    | (cases eq; cases has
       have rest := minus ‹r.total_bytes - g.bytes_emitted = ok _›
       have size := Completion.same ‹lift (core.cmp.impls.OrdU64.min _ _) = ok _›
       have more := ‹¬g.bytes_emitted ≥ r.total_bytes›
       simp only [Next, ← size, core.cmp.impls.OrdU64.min_val, rest.2, ge_iff_le,
         UScalar.le_equiv] at more ⊢
       exact ⟨‹_›, by omega, trivial, trivial⟩)

attribute [local irreducible] U64.checked_add in
private theorem count {node : event.NodeId} {g : image.FlowGeneratorState} {size sourced : U64} :
    Holds (scalar.source.count node g size sourced) fun res =>
      ∀ u, res.1 = .Ok u → res.2.1.bytes_emitted.val = g.bytes_emitted.val + size.val := by
  unfold scalar.source.count
  unwind
  all_goals intro u eq
  all_goals first
    | (simp at eq; done)
    | exact plus ((Completion.same ‹lift (U64.checked_add g.bytes_emitted size) = ok _›).trans
        (present ‹_› ‹_›))

/-- Only the trace copies the state of the sender. -/
private theorem untraced {S T : Type} {full : Bool} {s : S} {some' none' : T} {x : S × T}
    (run : (if full then ok (s, some') else ok (s, none')) = ok x) : x.1 = s := by
  split at run <;> (cases Completion.same run; rfl)

/-- Both paced sources count the packet that left and then look for the next. -/
local macro "ticked" : tactic => `(tactic| (
  unwind
  all_goals intro out made eq has
  all_goals try (simp at eq; done)
  all_goals
    cases eq
    obtain ⟨left, next⟩ := successor _ ‹scalar.source.successor _ _ _ _ _ _ _ _ _ _ _ = ok _› _ _
      (went ‹_›) has
    first
      | exact absurd left ‹_›
      | (have sent := count _ ‹scalar.source.count _ _ _ _ = ok _› _ (went ‹_›)
         rw [sent] at next
         refine ⟨?_, _, ‹_›, ?_⟩
         rotate_left
         · first
             | exact next
             | (have same := untraced ‹(if _ then ok (_, _) else ok (_, _)) = ok _›
                rw [← same]
                exact next)
         exact status ‹_› ‹_› (by intro h; cases h))))

/-- **A packet of a rate source** follows the one that just left. -/
theorem rate {node : event.NodeId} {nodes stop seq seq' sourced sourced' : U64} {parent : event.Event}
    {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {out : scalar.source.Tick}
    (run : scalar.source.rate node nodes stop parent packet g seq sourced =
      ok (.Ok out, g', seq', sourced')) (fresh : out.fresh = some made) :
    Able g ∧ ∃ r, g.kind = .Rate r ∧ Next r (g.bytes_emitted.val + packet.size_bytes.val) made := by
  have all : Holds (scalar.source.rate node nodes stop parent packet g seq sourced) fun res =>
      ∀ out made, res.1 = .Ok out → out.fresh = some made →
        Able g ∧ ∃ r, g.kind = .Rate r ∧
          Next r (g.bytes_emitted.val + packet.size_bytes.val) made := by
    unfold scalar.source.rate
    ticked
  exact all _ run _ _ rfl fresh

/-- **A packet of a DCQCN source** follows the one that just left. -/
theorem dcqcn {node : event.NodeId} {nodes stop seq seq' sourced sourced' : U64} {full : Bool}
    {parent : event.Event} {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {out : scalar.dcqcn.Tick} {record record' : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.dcqcn.tick node nodes stop full parent packet g seq sourced record =
      ok (.Ok out, g', seq', sourced', record')) (fresh : out.fresh = some made) :
    Able g ∧ ∃ d, g.kind = .Dcqcn d ∧
      Next d.rate (g.bytes_emitted.val + packet.size_bytes.val) made := by
  have all : Holds (scalar.dcqcn.tick node nodes stop full parent packet g seq sourced record) fun res =>
      ∀ out made, res.1 = .Ok out → out.fresh = some made →
        Able g ∧ ∃ d, g.kind = .Dcqcn d ∧
          Next d.rate (g.bytes_emitted.val + packet.size_bytes.val) made := by
    unfold scalar.dcqcn.tick
    ticked
  exact all _ run _ _ rfl fresh

/-! ## Replies -/

private theorem point {r : image.DcqcnReceiverState} {now : U64} {mark : Bool} :
    Holds (roce.notification_point_sends_cnp r now mark) fun out =>
      out.2.cnp_size_bytes = r.cnp_size_bytes := by
  unfold roce.notification_point_sends_cnp
  unwind
  all_goals rfl

theorem cnp {node : event.NodeId} {nodes received next sourced received' next' sourced' : U64}
    {parent : event.Event} {packet made : image.PacketDescriptor} {r r' : image.DcqcnReceiverState}
    {busy : Option event.PayloadId} {pending pending' ready : Bool}
    (run : scalar.dcqcn.notify node nodes parent packet r received next sourced busy pending =
      ok (.Ok (some (made, ready)), r', received', next', sourced', pending')) :
    made.size_bytes = r.cnp_size_bytes := by
  have all : Holds (scalar.dcqcn.notify node nodes parent packet r received next sourced busy pending)
      fun res => ∀ made ready, res.1 = .Ok (some (made, ready)) →
        made.size_bytes = r.cnp_size_bytes := by
    unfold scalar.dcqcn.notify
    unwind
    all_goals intro made ready eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact point _ ‹roce.notification_point_sends_cnp _ _ _ = _›)
  exact all _ run _ _ rfl

theorem tcp_ack {node : event.NodeId} {nodes sent cursor received sourced cursor' received' sourced' : U64}
    {packet made : image.PacketDescriptor} {dctcp : Bool} {r : image.TcpReceiverState}
    (run : scalar.tcp.reply node nodes packet sent dctcp r cursor received sourced =
      ok (.Ok made, cursor', received', sourced')) : made.size_bytes = r.ack_size_bytes := by
  have all : Holds (scalar.tcp.reply node nodes packet sent dctcp r cursor received sourced)
      fun res => ∀ made, res.1 = .Ok made → made.size_bytes = r.ack_size_bytes := by
    unfold scalar.tcp.reply
    unwind
    all_goals intro made eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; rfl)
  exact all _ run _ rfl

private theorem feedback {ids : Option event.PayloadId} {r : image.RoceReceiverState}
    {action : roce.RoceReceiverAction} {ce : Bool} {f : scalar.qp.Feedback}
    (run : core.option.Option.map
      scalar.qp.answer.closure_2.Insts.CoreOpsFunctionFnOnceTuplePayloadIdFeedback ids (r, action, ce) =
        ok (some f)) : f.bytes = r.ack_size_bytes := by
  cases ids with
  | none => cases Completion.same run
  | some id =>
    obtain ⟨made, call, run⟩ := Completion.bound run
    cases Completion.same run
    obtain ⟨_, _, call⟩ := Completion.bound call
    cases Completion.same call; rfl

theorem roce_answer {node : event.NodeId} {count received next sourced received' next' sourced' : U64}
    {key : event.EventKey} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {r : image.RoceReceiverState} {arrival : scalar.qp.Arrival} {idle pending pending' ready : Bool}
    {f : scalar.qp.Feedback} {record : mechanism_trace.MechanismTransitionRecord}
    (run : scalar.qp.answer node count key packet header r arrival received next sourced idle pending =
      ok (.Ok (some f, ready, record), received', next', sourced', pending')) :
    f.bytes = r.ack_size_bytes := by
  have all : Holds (scalar.qp.answer node count key packet header r arrival received next sourced
      idle pending) fun res => ∀ f ready record, res.1 = .Ok (some f, ready, record) →
        f.bytes = r.ack_size_bytes := by
    unfold scalar.qp.answer
    unwind
    all_goals intro f ready record eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact feedback ‹_›)
  exact all _ run _ _ _ rfl

theorem roce_reply {packet made : image.PacketDescriptor} {d : image.RoceDataHeader}
    {f : scalar.qp.Feedback} (run : scalar.qp.reply packet d f = ok (.Ok made)) :
    made.size_bytes = f.bytes := by
  have all : Holds (scalar.qp.reply packet d f) fun res =>
      ∀ made, res = .Ok made → made.size_bytes = f.bytes := by
    unfold scalar.qp.reply
    unwind
    all_goals intro made eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; rfl)
  exact all _ run _ rfl

/-! ## Go-back-N data -/

theorem packet_size {r : image.RoceGenerator} {psn n : U64} (run : roce.packet_size r psn = ok n) :
    n.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - psn.val) := by
  obtain ⟨rest, sub, run⟩ := Completion.bound run
  exact lesser (minus sub).2 run

theorem roce_send {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {next sourced count now : U64} {node : event.NodeId} {flow : event.FlowId} :
    Holds (scalar.qp.send g r next sourced node count now flow) fun res =>
      ∀ e timer, res.1 = .Ok (some e, timer) → e.psn = r.next_psn ∧
        e.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - e.psn.val) := by
  unfold scalar.qp.send
  unwind
  all_goals intro e timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, packet_size ‹roce.packet_size _ _ = _›⟩)

/-- **A paced RoCE packet** starts below the end of the transfer. -/
theorem roce_pace {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {next sourced next' sourced' count stop : U64} {node : event.NodeId} {flow : event.FlowId}
    {parent : event.Event} {priority : T} {tick : scalar.qp.Tick} {e : roce.RoceEmission}
    (run : scalar.qp.pace cls g r next sourced node count parent flow stop priority =
      ok (.Ok tick, g', r', next', sourced')) (sent : tick.emission = some e) :
    e.psn = r.next_psn ∧ e.psn.val < r.pacer.total_bytes.val ∧
      e.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - e.psn.val) := by
  have all : Holds (scalar.qp.pace cls g r next sourced node count parent flow stop priority) fun res =>
      ∀ tick e, res.1 = .Ok tick → tick.emission = some e → e.psn = r.next_psn ∧
        e.psn.val < r.pacer.total_bytes.val ∧
        e.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - e.psn.val) := by
    unfold scalar.qp.pace
    unwind
    all_goals intro tick e eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq
         have inside := ‹r.next_psn < r.pacer.total_bytes›
         rw [UScalar.lt_equiv] at inside
         obtain ⟨at', size⟩ := roce_send _ ‹scalar.qp.send _ _ _ _ _ _ _ _ = ok _› _ _ (carried ‹_› has)
         exact ⟨at', at' ▸ inside, size⟩)
  exact all _ run _ _ rfl sent

/-! ## TCP data

The validator walks the forward route for one byte, so a segment only needs to
be nonempty. -/

/-- Every packet of a list carries at least one byte. -/
def Full (packets : alloc.vec.Vec image.PacketDescriptor) : Prop :=
  ∀ p ∈ packets.val, 1 ≤ p.size_bytes.val

private theorem pushed {ps qs : alloc.vec.Vec image.PacketDescriptor} {source : scalar.tcp.Source}
    {id : event.PayloadId} {sequence size : U64} {again : Bool} {p : image.PacketDescriptor}
    (full : Full ps) (more : 1 ≤ size.val) (data : source.data id sequence size again = ok p)
    (run : alloc.vec.Vec.push ps p = ok qs) : Full qs := by
  cases Completion.same data
  intro q mem
  rw [CollectiveProof.push_inv _ _ _ run] at mem
  rcases List.mem_append.mp mem with old | new
  · exact full q old
  · cases List.mem_singleton.mp new; exact more

private theorem nonzero {size : U64} (h : ¬size = 0#u64) : 1 ≤ size.val := by
  rcases Nat.eq_zero_or_pos size.val with zero | more
  · exact absurd (UScalar.eq_of_val_eq zero) h
  · exact more

theorem tcp_fill (source : scalar.tcp.Source) : ∀ sender cursor count bytes packets, Full packets →
    Holds (scalar.tcp.fill_loop source sender cursor count bytes packets) fun res =>
      Full res.2.2.2.2.2 := by
  refine scalar.tcp.fill_loop.fixpoint_induct source
    (fun loop => ∀ sender cursor count bytes packets, Full packets →
      Holds (loop sender cursor count bytes packets) fun res => Full res.2.2.2.2.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets full
    unwind
    all_goals first
      | exact full
      | exact ih _ _ _ _ _ (pushed full (nonzero ‹_›) ‹source.data _ _ _ _ = _› ‹_›)
      | exact pushed full (nonzero ‹_›) ‹source.data _ _ _ _ = _› ‹_›

/-- A sender that has sent every byte has no new segment. -/
theorem tcp_done {source : scalar.tcp.Source} {sender : image.TcpGenerator} {cursor count bytes : U64}
    {packets : alloc.vec.Vec image.PacketDescriptor}
    (done : sender.total_bytes.val ≤ sender.next_sequence.val) :
    Holds (scalar.tcp.fill source sender cursor count bytes packets) fun res =>
      res.2.2.2.2.2 = packets := by
  have none' : Holds (scalar.tcp.allowance sender) fun size => size = 0#u64 := by
    unfold scalar.tcp.allowance
    refine Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
    split
    · exact Holds.pure rfl
    · rw [ite_eq_left ((UScalar.le_equiv _ _).mpr done)]
      exact Holds.pure rfl
  unfold scalar.tcp.fill
  rw [scalar.tcp.fill_loop.eq_def]
  refine Holds.bind fun size run => ?_
  rw [ite_eq_left (none' _ run)]
  exact Holds.pure rfl

/-- Setting the status does not change the packets. -/
private theorem kept {reserved : Bool} {a b c : U64} {e : image.ScheduledEmission} {t : image.TcpGenerator}
    {ps : alloc.vec.Vec image.PacketDescriptor} {status : Result image.GeneratorStatus}
    {f : image.GeneratorStatus → image.ScheduledEmission} {x}
    (run : (if reserved = true then ok (a, b, e, c, t, ps)
      else do let gs ← status; ok (a, b, f gs, c, t, ps)) = ok x) : x.2.2.2.2.2 = ps := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

/-- **Every segment that TCP prepares** carries at least one byte, if the
    segment that it repeats did. -/
theorem tcp_prepare {source : scalar.tcp.Source} {g g' : image.FlowGeneratorState}
    {cursor sourced cursor' sourced' : U64} {retry : Option (U64 × U64)} {fill reserved : Bool}
    {plan : scalar.TcpSendPlan} (again : ∀ at' size, retry = some (at', size) → 1 ≤ size.val)
    (run : scalar.tcp.prepare source g cursor sourced retry fill reserved =
      ok (.Ok plan, g', cursor', sourced')) : Full plan.packets := by
  have none' : Full (alloc.vec.Vec.new image.PacketDescriptor) := fun _ mem => by simp at mem
  have all : Holds (scalar.tcp.prepare source g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → Full plan.packets := by
    unfold scalar.tcp.prepare scalar.tcp.fill
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact none')
      | (cases eq; exact pushed none' (again _ _ rfl) ‹source.data _ _ _ _ = _› ‹_›)
      | (cases eq
         have full := tcp_fill _ _ _ _ _ _ none' _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _›
         exact cast (congrArg Full (kept ‹_›)).symm full)
      | (cases eq
         have full := tcp_fill _ _ _ _ _ _ (pushed none' (again _ _ rfl)
           ‹source.data _ _ _ _ = _› ‹_›) _ ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _›
         exact cast (congrArg Full (kept ‹_›)).symm full)
  exact all _ run _ rfl

/-! ## Selective retransmission -/

theorem selective_answer {node : event.NodeId} {count received next sourced received' next' sourced' : U64}
    {key : event.EventKey} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {r : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {idle pending pending' full ready : Bool} {f : scalar.selective.SelectiveFeedback}
    {record : Option mechanism_trace.MechanismTransitionRecord}
    (run : scalar.selective.answer node count key packet header r arrival received next sourced idle
      pending full = ok (.Ok (some f, ready, record), received', next', sourced', pending')) :
    f.bytes = r.ack_size_bytes := by
  have all : Holds (scalar.selective.answer node count key packet header r arrival received next
      sourced idle pending full) fun res => ∀ f ready record, res.1 = .Ok (some f, ready, record) →
        f.bytes = r.ack_size_bytes := by
    unfold scalar.selective.answer
    unwind
    all_goals intro f ready record eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; rfl)
  exact all _ run _ _ _ rfl

theorem selective_reply {packet made : image.PacketDescriptor} {f : scalar.selective.SelectiveFeedback}
    (run : scalar.selective.reply packet f = ok made) : made.size_bytes = f.bytes := by
  cases Completion.same run; rfl

/-- The packet that selective retransmission sends next is the one that
    `next_ordinal` chose, and it has the size of that packet. -/
theorem selective_send {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s s' : roce_selective.RoceSelectiveSenderState} {next sourced next' sourced' count now : U64}
    {node : event.NodeId} {flow : event.FlowId} {e : roce.RoceEmission} {timer : Option U64}
    (run : scalar.selective.send g r s next sourced node count now flow =
      ok (.Ok (some e, timer), g', r', s', next', sourced')) :
    ∃ credit ord, roce_selective.next_ordinal
        { r with pacer := { r.pacer with credit_quanta := credit } } s = ok (some ord) ∧
      roce_selective.psn_of_ord r.pacer.mtu_bytes ord = ok e.psn ∧
      roce_selective.size_of_ord r.pacer.mtu_bytes r.pacer.total_bytes ord = ok e.bytes := by
  have all : Holds (scalar.selective.send g r s next sourced node count now flow) fun res =>
      ∀ e timer, res.1 = .Ok (some e, timer) → ∃ credit ord, roce_selective.next_ordinal
        { r with pacer := { r.pacer with credit_quanta := credit } } s = ok (some ord) ∧
        roce_selective.psn_of_ord r.pacer.mtu_bytes ord = ok e.psn ∧
        roce_selective.size_of_ord r.pacer.mtu_bytes r.pacer.total_bytes ord = ok e.bytes := by
    unfold scalar.selective.send
    unwind
    all_goals intro e timer eq
    all_goals first
      | (simp at eq; done)
      | (cases eq
         exact ⟨_, _, ‹roce_selective.next_ordinal _ _ = _›, ‹roce_selective.psn_of_ord _ _ = _›,
           ‹roce_selective.size_of_ord _ _ _ = _›⟩)
  exact all _ run _ _ rfl

theorem ordinal_size {mtu total ord n : U64} (run : roce_selective.size_of_ord mtu total ord = ok n) :
    n.val = min mtu.val (total.val - ord.val * mtu.val) := by
  unfold roce_selective.size_of_ord at run
  obtain ⟨start, times, run⟩ := Completion.bound run
  obtain ⟨rest, sub, run⟩ := Completion.bound run
  have product := UScalar.mul_equiv ord mtu
  rw [show UScalar.mul ord mtu = ok start from times] at product
  simp only [Result.match.ok] at product
  exact lesser ((minus sub).2.trans (by rw [product.2.1])) run

/-! ## HPCC

An HPCC packet also carries telemetry, so the wire size is at least the
payload, for which the validator walks the route. -/

theorem hpcc_payload {mtu total psn n : U64} (run : hpcc.packet_payload_bytes mtu total psn = ok n) :
    n.val = min mtu.val (total.val - psn.val) := by
  unfold hpcc.packet_payload_bytes at run
  obtain ⟨rest, sub, run⟩ := Completion.bound run
  have value : rest.val = total.val - psn.val := by
    cases Completion.same sub; exact HpccProof.u64_saturating_sub_val _ _
  exact (lesser rfl run).trans (by rw [value, Nat.min_comm])

/-- A tick sends a packet only if there is data left. -/
theorem hpcc_ready {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator} {now : U64} :
    Holds (scalar.hpcc.ready g r now) fun b => b = true → r.next_psn.val < r.pacer.total_bytes.val := by
  intro b run yes
  unfold scalar.hpcc.ready at run
  split at run
  · rename_i more; exact (UScalar.lt_equiv _ _).mp more
  · cases Completion.same run; cases yes

/-- **What `restart_pacer` changes**: the status, the time of the next tick, and whether the sender has a tick or a closed window. A sender
is `Finished` afterwards only if it was so before and still has its tick. -/
theorem hpcc_restarts {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator} {now stop : U64} :
    Holds (scalar.hpcc.restart_pacer g r now stop) fun v => ∃ status time armed parked,
      v.2.1 = { g with next_emission := { g.next_emission with status := status, departure_time_ns := time } } ∧
      v.2.2 = { r with pacer_armed := armed, window_parked := parked } ∧
      (status = .Finished → armed = true ∧ g.next_emission.status = .Finished) := by
  unfold scalar.hpcc.restart_pacer
  unwind
  all_goals first
    | exact ⟨g.next_emission.status, _, r.pacer_armed, r.window_parked, rfl, rfl, fun h => ⟨‹_›, h⟩⟩
    | exact ⟨_, _, _, _, rfl, rfl, fun h => by cases h⟩
    | (refine ⟨_, _, _, _, rfl, rfl, fun done => ?_⟩
       have read := ‹_ = ok (_ : image.GeneratorStatus × Bool)›
       split at read <;> obtain rfl := Completion.same read <;> simp at *)

theorem hpcc_emit {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator}
    {next sourced count now : U64} {node : event.NodeId} {flow : event.FlowId} :
    Holds (scalar.hpcc.pace_emit g r next sourced node count now flow) fun res =>
      ∀ sent timer, res.1 = .Ok (sent, timer) → sent.1.psn = r.next_psn ∧
        sent.2.val = sent.1.bytes.val + r.int_wire_bytes.val ∧
        sent.1.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.next_psn.val) := by
  unfold scalar.hpcc.pace_emit
  refine Holds.bind fun body size => Holds.bind fun _ add => Holds.bind fun _ some' =>
    Holds.bind fun _ run => ?_
  split; swap
  · exact Holds.back fun _ => Holds.pure fun _ _ eq => by simp at eq
  have wire := plus ((Completion.same add).trans (present run some'))
  clear add some' run
  unwind
  all_goals intro sent timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, wire, hpcc_payload size⟩)

/-- **A paced HPCC packet** starts below the end of the transfer. -/
theorem hpcc_pace {g g' : image.FlowGeneratorState} {r r' : hpcc.HpccGenerator}
    {next sourced next' sourced' count stop : U64} {node : event.NodeId} {flow : event.FlowId}
    {parent : event.Event} {tick : scalar.hpcc.TickOutcome} {sent : roce.RoceEmission × U64}
    (run : scalar.hpcc.pace g r next sourced node count parent flow stop =
      ok (.Ok tick, g', r', next', sourced')) (some' : tick.emission = some sent) :
    sent.1.psn = r.next_psn ∧ r.next_psn.val < r.pacer.total_bytes.val ∧ sent.2.val = sent.1.bytes.val + r.int_wire_bytes.val ∧
      sent.1.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.next_psn.val) := by
  have all : Holds (scalar.hpcc.pace g r next sourced node count parent flow stop) fun res =>
      ∀ tick sent, res.1 = .Ok tick → tick.emission = some sent → sent.1.psn = r.next_psn ∧
        r.next_psn.val < r.pacer.total_bytes.val ∧ sent.2.val = sent.1.bytes.val + r.int_wire_bytes.val ∧
        sent.1.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.next_psn.val) := by
    unfold scalar.hpcc.pace
    unwind
    all_goals intro tick sent eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq
         cases has
         obtain ⟨psn, wire, size⟩ := hpcc_emit _ ‹scalar.hpcc.pace_emit _ _ _ _ _ _ _ _ = ok _› _ _ (went ‹_›)
         exact ⟨psn, hpcc_ready _ ‹scalar.hpcc.ready _ _ _ = ok _› ‹_ = true›, wire, size⟩)
  exact all _ run _ _ rfl some'

theorem hpcc_data {flow : event.FlowId} {now wire : U64} {e : roce.RoceEmission}
    {made : image.PacketDescriptor} (run : scalar.hpcc.data_packet flow now e wire = ok (.Ok made)) :
    made.size_bytes = wire := by
  have all : Holds (scalar.hpcc.data_packet flow now e wire) fun res =>
      ∀ made, res = .Ok made → made.size_bytes = wire := by
    unfold scalar.hpcc.data_packet
    unwind
    all_goals intro made eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; rfl)
  exact all _ run _ rfl

private theorem received {r : image.RoceReceiverState} {psn bytes now : U64} :
    Holds (roce.receive r psn bytes now) fun out => out.2.ack_size_bytes = r.ack_size_bytes := by
  unfold roce.receive
  unwind
  all_goals rfl

theorem hpcc_answer {node : event.NodeId} {count now received' next sourced received'' next' sourced' : U64}
    {r r' : image.RoceReceiverState} {packet made : image.PacketDescriptor} {header : hpcc.HpccDataHeader}
    {idle pending pending' : Bool} {step : scalar.hpcc.ReceiverStep}
    (run : scalar.hpcc.receive_data node count r packet header now received' next sourced idle pending =
      ok (.Ok step, r', received'', next', sourced', pending')) (reply : step.feedback = some made) :
    made.size_bytes = r.ack_size_bytes := by
  have all : Holds (scalar.hpcc.receive_data node count r packet header now received' next sourced
      idle pending) fun res => ∀ step made, res.1 = .Ok step → step.feedback = some made →
        made.size_bytes = r.ack_size_bytes := by
    unfold scalar.hpcc.receive_data
    unwind
    all_goals intro step made eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq; cases has; exact received _ ‹roce.receive _ _ _ _ = _›)
  exact all _ run _ _ rfl reply

/-! ## Swift

A Swift packet starts at `next_psn`. Repeating goes back to `snd_una`. -/

theorem swift_size {mtu total psn n : U64} (run : swift.packet_size mtu total psn = ok n) :
    n.val = min mtu.val (total.val - psn.val) := by
  unfold swift.packet_size at run
  obtain ⟨rest, sub, run⟩ := Completion.bound run
  exact lesser (minus sub).2 run

private theorem swift_emit {s : image.SwiftGenerator} {bytes count next stop now : U64}
    {st : image.GeneratorStatus} :
    Holds (swift.emit_paced_packet s bytes count next st stop now) fun res =>
      ∀ out e, res.1 = .Ok out → out.emitted = some e → e.psn = s.next_psn ∧
        e.bytes.val = min s.mtu_bytes.val (s.total_bytes.val - s.next_psn.val) := by
  unfold swift.emit_paced_packet
  refine Holds.bind fun size eq => ?_
  have value := swift_size eq
  unwind
  all_goals intro out e eq has
  all_goals first
    | (simp at eq; done)
    | (cases eq; cases has; exact ⟨rfl, value⟩)

attribute [local irreducible] swift.emit_paced_packet in
private theorem swift_pace {s : image.SwiftGenerator} {bytes count next stop now : U64}
    {st : image.GeneratorStatus} {blocked : Bool} :
    Holds (swift.on_pace s bytes count next st stop now blocked) fun res =>
      ∀ out e, res.1 = .Ok out → out.emitted = some e → e.psn = s.next_psn ∧
        s.next_psn.val < s.total_bytes.val ∧
        e.bytes.val = min s.mtu_bytes.val (s.total_bytes.val - s.next_psn.val) := by
  unfold swift.on_pace
  unwind
  all_goals first
    | (have more := ‹¬s.next_psn ≥ s.total_bytes›
       rw [ge_iff_le, UScalar.le_equiv] at more
       exact fun _ run out e eq has =>
         have sent := swift_emit _ run out e eq has
         ⟨sent.1, by omega, sent.2⟩)
    | (intro out e eq has
       first
         | (simp at eq; done)
         | (cases eq; simp at has))

/-- What a refused call maps to does not matter to a call that was not refused. -/
private theorem unmapped {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E}
    {f : O} {v : T} {m : core.result.Result T F} (run : core.result.Result.map_err inst r f = ok m)
    (some' : m = .Ok v) : r = .Ok v := by
  cases some'
  cases r with
  | Ok x => cases Completion.same run; rfl
  | Err e =>
    obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run

/-- **A Swift packet** starts below the end of the transfer. -/
theorem swift_data {node : event.NodeId} {nodes stop seq seq' sourced sourced' : U64} {parent : event.Event}
    {flow : event.FlowId} {full blocked : Bool} {g g' : image.FlowGeneratorState}
    {s s' : image.SwiftGenerator} {out : scalar.swift.PaceOut} {made : image.PacketDescriptor}
    (run : scalar.swift.pace node nodes parent flow stop full blocked g s seq sourced =
      ok (.Ok out, g', s', seq', sourced')) (fresh : out.data = some made) :
    s.next_psn.val < s.total_bytes.val ∧
      made.size_bytes.val = min s.mtu_bytes.val (s.total_bytes.val - s.next_psn.val) ∧
      ∃ h, made.kind = .SwiftData h := by
  have all : Holds (scalar.swift.pace node nodes parent flow stop full blocked g s seq sourced) fun res =>
      ∀ out made, res.1 = .Ok out → out.data = some made → s.next_psn.val < s.total_bytes.val ∧
        made.size_bytes.val = min s.mtu_bytes.val (s.total_bytes.val - s.next_psn.val) ∧
        ∃ h, made.kind = .SwiftData h := by
    unfold scalar.swift.pace
    refine Holds.bind fun res step => ?_
    have paced := swift_pace _ step
    unwind
    all_goals intro out made eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq; cases has
         have made' := ‹scalar.swift.data_packet _ _ _ _ = ok _›
         cases Completion.same made'
         have sent := (paced _ _ (unmapped ‹core.result.Result.map_err _ _ _ = ok _› (went ‹_›)) ‹_›).2
         exact ⟨sent.1, sent.2, _, rfl⟩)
  exact all _ run _ _ rfl fresh

private theorem swift_reserve {r : image.SwiftReceiverState} {stop now bytes : U64} :
    Holds (swift.reserve_rx_pool r stop now bytes) fun out => out.2.ack_size_bytes = r.ack_size_bytes := by
  unfold swift.reserve_rx_pool
  unwind
  all_goals first
    | rfl
    | (dsimp only
       unwind
       all_goals rfl)

private theorem swift_settled {b : Bool} {r t : image.SwiftReceiverState} {none' : U64}
    (run : (if b then ok { r with packets_since_ack := none' } else ok r) = ok t) :
    t.ack_size_bytes = r.ack_size_bytes := by
  split at run <;> (cases Completion.same run; rfl)

private theorem swift_advance {r : image.SwiftReceiverState} {now psn bytes : U64} :
    Holds (swift.apply_gbn_receive r now psn bytes) fun out => out.2.ack_size_bytes = r.ack_size_bytes := by
  unfold swift.apply_gbn_receive
  unwind
  all_goals rfl

private theorem swift_receive {r : image.SwiftReceiverState} {stop now bytes : U64}
    {header : image.SwiftDataHeader} :
    Holds (swift.on_data r stop now bytes header) fun out => out.2.ack_size_bytes = r.ack_size_bytes := by
  unfold swift.on_data
  unwind
  all_goals first
    | rfl
    | exact swift_reserve _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›
    | (have settled := swift_settled ‹(if _ then ok _ else ok _) = ok _›
       exact settled.trans ((swift_advance _ ‹swift.apply_gbn_receive _ _ _ _ = ok _›).trans
         (swift_reserve _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›)))

/-- **A Swift ACK or NACK** has the size that the receiver declares. -/
theorem swift_answer {node : event.NodeId} {nodes stop received received' seq seq' sourced sourced' : U64}
    {parent : event.Event} {packet made : image.PacketDescriptor} {header : image.SwiftDataHeader}
    {full idle pending pending' : Bool} {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node nodes parent packet header stop full r received seq sourced idle
      pending = ok (.Ok out, r', received', seq', sourced', pending')) (reply : out.reply = some made) :
    made.size_bytes = r.ack_size_bytes := by
  have all : Holds (scalar.swift.receive_data node nodes parent packet header stop full r received seq
      sourced idle pending) fun res => ∀ out made, res.1 = .Ok out → out.reply = some made →
        made.size_bytes = r.ack_size_bytes := by
    unfold scalar.swift.receive_data
    refine Holds.bind fun res step => ?_
    have same := swift_receive _ step
    unwind
    all_goals intro out made eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq; cases has
         have made' := ‹scalar.swift.feedback_packet _ _ _ _ _ = ok _›
         unfold scalar.swift.feedback_packet at made'
         split at made' <;> (cases Completion.same made'; exact same))
  exact all _ run _ _ rfl reply

/-! ## The bounds

`least` of the transfer is what the validator uses for the forward route. -/

/-- A rate or DCQCN source that has sent whole packets since the image was
    admitted, at which point it had sent `start` bytes. -/
theorem rate_least {total size start sent bytes : Nat} (more : sent < total) (later : start ≤ sent)
    (whole : (sent - start) % size = 0) (value : bytes = min size (total - sent)) :
    least (total - start) size ≤ bytes := by
  refine value ▸ least_le (by omega) ?_
  rw [show total - start = (sent - start) + (total - sent) by omega, Nat.add_mod, whole, Nat.zero_add,
    Nat.mod_mod]

/-- A RoCE or HPCC packet that starts at a packet boundary. -/
theorem roce_least {total mtu psn bytes : Nat} (inside : psn < total) (boundary : psn % mtu = 0)
    (value : bytes = min mtu (total - psn)) : least total mtu ≤ bytes :=
  rate_least inside (Nat.zero_le _) boundary value

/-- A packet of selective retransmission always starts at one. -/
theorem ordinal_least {mtu total ord n : U64} (inside : ord.val * mtu.val < total.val)
    (run : roce_selective.size_of_ord mtu total ord = ok n) : least total.val mtu.val ≤ n.val :=
  roce_least inside (Nat.mul_mod_left _ _) (ordinal_size run)

end DispatchProof.Sizes
