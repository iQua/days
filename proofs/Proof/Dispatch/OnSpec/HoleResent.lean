import Proof.Dispatch.OnSpec.SwiftRun
import Proof.Dispatch.OnSpec.WrongSteps

/-! # Below the recovery point, a hole is sent again at once

A TCP sender that finds a loss, by three duplicates or by its timer, notes the end of the data that it has sent: the recovery point.
An acknowledgment of new data that ends below this point uncovers the next hole. RFC 6582 section 3.2, step 3, asks the sender to send the
segment at that hole again, and `TcpHost.again` ([Host.lean](../../Tcp/Host.lean)) is this rule, also after a timeout. `HoleResent` says
it of one step of a run: the segment is in the queue of the host after the step of the acknowledgment. `accepted_hole_resent` and
`accepted_swift_hole_resent` ([Run.lean](../../Accept/Run.lean)) prove it for each step of a run of an accepted image. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm HostArm Assembly
open TcpSpec TcpHost

/-- The packet `p` is a TCP segment of `flow` that is sent again at `now`, from byte `k`. -/
def SentAgain (flow : event.FlowId) (now : U64) (k : Nat) (p : image.PacketDescriptor) : Prop :=
  ∃ h, p.kind = .TcpData h ∧ p.flow = flow ∧ h.sequence.val = k ∧ h.sent_time_ns = now ∧ h.retransmission = true

/-- **Below the recovery point, the hole that an acknowledgment uncovers is sent again in the step of that acknowledgment.**
    The event brings an acknowledgment to the host of the TCP sender `s`. It covers new data (`new`) and ends below the recovery point
    (`below`): the end of the data that was sent when the sender last found a loss, by three duplicates or by its timer. Then the
    segment that begins at the first missing byte is in the queue of the host after the step. -/
def HoleResent (content : Nat → Nat → Option Content) (f : Frame Rows) : Prop :=
  ∀ {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {g : image.FlowGeneratorState} {s : image.TcpGenerator},
    f = ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ → a.kind = .RemoteArrival → Brings content a packet → packet.kind = .TcpAck header →
    g ∈ input.privateState.rest.state.generators.val → g.flow = packet.flow → g.kind = .Tcp s →
    ∀ (_new : s.highest_ack.val < header.acknowledgment.val)
      (_below : header.acknowledgment.val < (TcpProof.controlOf s.control).recover),
    ∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧
      some (some a.key.time_ns.val, p) ∈ res.nextState.privateState.waiting

/-- All packets of a line are in it, with what the queue shows of them. -/
theorem line_shows {time : U64} : ∀ {ps : List image.PacketDescriptor} {l : List Nat × List Seen} {v : Seen},
    v ∈ l.2 ∨ (∃ p ∈ ps, v = some (some time.val, { p with ecn_marked := false })) → v ∈ (line time l ps).2
  | [], l, v, h => by simpa [line] using h
  | p :: ps, l, v, h => by
    refine line_shows (ps := ps) (l := enter time l p) ?_
    have there : ∀ {w}, w ∈ (enter time l p).2 ↔ w = some (some time.val, { p with ecn_marked := false }) ∨ w ∈ l.2 :=
      fun {_} => List.mem_insertIdx (spot_le p time l.2)
    rcases h with old | ⟨q, mem, rfl⟩
    · exact .inl (there.mpr (.inr old))
    · rcases List.mem_cons.mp mem with rfl | later
      · exact .inl (there.mpr (.inl rfl))
      · exact .inr ⟨q, later, rfl⟩

/-- **The segment that a sender asks for is the first of its batch.** -/
theorem batch_sends {x : TcpProof.Host.Source} {s t : TcpProof.Host.Sender} {cursor count c m k n : U64} {fill : Bool} {ps : TcpProof.Host.Packets}
    (b : TcpProof.Host.BatchResult x s cursor count (some (k, n)) fill t c m ps) :
    ∃ p ∈ ps.val, SentAgain x.flow x.now k.val p ∧ p.ecn_marked = false := by
  have data := b.data
  simp only [TcpProof.Host.batch, TcpProof.Host.retryOf, Option.map_some, TcpHost.burst] at data
  obtain ⟨p, rest, ⟨carried, unmarked⟩, _, eq⟩ := List.forall₂_cons_right_iff.mp data
  refine ⟨p, by rw [eq]; exact List.mem_cons_self, ?_, unmarked⟩
  unfold TcpProof.Host.carries at carried
  split at carried
  case h_2 => cases carried
  case h_1 h kind =>
    simp only [TcpProof.Host.data, Option.some.injEq, Data.mk.injEq] at carried
    obtain ⟨_, flow, _, start, sent, again⟩ := carried
    exact ⟨h, kind, UScalar.eq_of_val_eq flow, start, UScalar.eq_of_val_eq sent, again⟩

variable {input : RoleState Rows .host} {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {note : scalar.tcp.Feedback}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {a : Raw} {content : Nat → Nat → Option Content}
  {net : image.SimulationImage} {slot : Nat}

/-- **The hole below the recovery point is sent again** by a step that is the one of the specification (`AckSpec`). -/
theorem hole_queued (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (row : AckSpec (Brings content) input a packet header note plan timer) {g : image.FlowGeneratorState} {s : image.TcpGenerator}
    (mem : g ∈ input.privateState.rest.state.generators.val) (flow : g.flow = packet.flow) (kind : g.kind = .Tcp s)
    (new : s.highest_ack.val < header.acknowledgment.val) (below : header.acknowledgment.val < (TcpProof.controlOf s.control).recover) :
    lastAck note header = none ∧
    ∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧ some (some a.key.time_ns.val, p) ∈ plan.waiting := by
  obtain ⟨-, -, route, position, g₀, g', s₀, t, act, n, l, -, at', flow', heeded, -, -, does⟩ := row
  -- The sender of the row is the only one of the flow.
  obtain ⟨j, there⟩ := List.getElem?_of_mem mem
  obtain rfl := now.single one _ _ _ _ there at' (flow.trans flow'.symm)
  obtain rfl := Option.some.inj (there.symm.trans at')
  obtain rfl : s = s₀ := by have := kind.symm.trans heeded.kind; injection this
  have valid := (((TcpCounts.counted_tcp kind).mp (now.occurs.counted g mem)).1).valid
  have asks : act.retry.map UScalar.val = some header.acknowledgment.val :=
    heeded.step.retry.trans (TcpProof.Host.hole_asked (h := HostArm.heard route.dctcp packet header) valid new below)
  obtain ⟨k, retry, number⟩ := Option.map_eq_some_iff.mp asks
  -- The acknowledgment does not end the flow.
  have open' : lastAck note header = none := by
    have ends : note.stage_completed = false := by
      have input' := heeded.step.row
      have sent := below.trans_le (valid.control.2.2.trans valid.sent)
      have total := heeded.step.frame.total
      obtain ⟨_, _, _, _, advance⟩ := TcpProof.Host.onAck_new (h := HostArm.heard route.dctcp packet header) (now := a.key.time_ns) new (below.le.trans valid.control.2.2)
      rw [advance, show (HostArm.heard route.dctcp packet header).acknowledgment = header.acknowledgment from rfl] at input'
      obtain ⟨w, eq, is⟩ := Option.map_eq_some_iff.mp input'
      rw [heeded.told]
      simp only [TcpProof.Host.report, eq, Bool.true_and]
      cases w <;> simp only [TcpProof.Host.input, reduceCtorEq, Input.progress.injEq] at is <;>
        · simp only [TcpProof.Host.through, Option.any_some, decide_eq_false_iff_not, ge_iff_le, UScalar.le_equiv, total]
          omega
    unfold lastAck
    rw [ends]; rfl
  refine ⟨open', ?_⟩
  have some' : act.input.isSome := by
    have input' := heeded.step.row
    cases eq : act.input with
    | some _ => rfl
    | none =>
      rw [eq] at input'
      have asks := heeded.step.retry
      rw [← input', retry] at asks
      cases asks
  have request : note.request = some ⟨act.retry, act.fill && !TcpProof.Admit.scheduled g.next_emission.status, TcpProof.Admit.scheduled g.next_emission.status⟩ := by
    rw [heeded.told]
    simp [TcpProof.Host.report, TcpProof.Host.request, some', retry]
  rcases does with ⟨quiet, _⟩ | ⟨r, choice, nodes, emitted, next, sourced, u, tm, ps, sent, ready, asked, picks, _, batch, _, _, _, _, rfl⟩
  · cases quiet.symm.trans request
  obtain rfl := Option.some.inj (asked.symm.trans request)
  rw [retry] at picks
  obtain ⟨⟨k', n'⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp picks
  obtain ⟨p, inside, again, unmarked⟩ := batch_sends batch
  refine ⟨p, number ▸ again, line_shows (.inr ⟨p, inside, ?_⟩)⟩
  rw [← unmarked]

/-- **A step of the specification sends the hole again.** `one` comes from the validator, and `now` from the run (`occurs_in`). -/
theorem row_resends {HeapT M A Y : Type} {r : Setting HeapT M A Y} {seq : U64} {f : Frame Rows} (row : OnSpec r seq f)
    (one : OneSender r.net) (now : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      f = ⟨⟨id, .host, slot⟩, e, input, res⟩ → OccursAt r.net slot input.privateState.rest) :
    HoleResent r.values.content f := by
  rintro id slot a mark input res packet header g s rfl on brought kind mem flow tcp new below
  have now := now rfl
  have valid := (((TcpCounts.counted_tcp tcp).mp (now.occurs.counted g mem)).1).valid
  have ends {packet' header' note plan timer} (spec : AckSpec (Brings r.values.content) input a packet' header' note plan timer) :
      lastAck note header' = none ∧
      ∃ p, SentAgain packet.flow a.key.time_ns header.acknowledgment.val p ∧ some (some a.key.time_ns.val, p) ∈ plan.waiting := by
    obtain rfl := brought.once spec.1
    obtain rfl : header = header' := by have := kind.symm.trans spec.2.1; injection this
    exact hole_queued now one spec mem flow tcp new below
  cases arrival_rows on brought row with
  | tcpAck _ row =>
    obtain ⟨_, _, _, _, _, _, spec, follows⟩ := row
    obtain ⟨_, p, again, there⟩ := ends spec
    exact ⟨p, again, follows.waiting ▸ there⟩
  | stagedAck _ row =>
    obtain ⟨_, _, _, _, _, _, _, _, last, spec, _⟩ := row
    exact absurd (ends spec).1 last
  | selectiveReply told _ => rename_i said _; rw [kind] at told; cases said <;> cases told
  | roceAck told _ => unfold Says at told; rw [kind] at told; split at told <;> cases told
  | hpccAck told _ _ => unfold HpccSays at told; rw [kind] at told; split at told <;> cases told
  | tally told _ => rw [kind] at told; simp [Tallied] at told
  | delivered told _ _ => rw [kind] at told; exact told.elim
  | _ => simp_all

/-- The same for a run with Swift. The rows of Swift take no TCP acknowledgment. -/
theorem swift_row_resends {HeapT M A Y : Type} {r : Setting HeapT M A Y} {seq : U64} {f : Frame Rows} (row : SwiftOnSpec r seq f)
    (one : OneSender r.net) (now : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      f = ⟨⟨id, .host, slot⟩, e, input, res⟩ → OccursAt r.net slot input.privateState.rest) :
    HoleResent r.values.content f := by
  cases row with
  | common _ row => exact row_resends row one now
  | switch => rintro id slot a mark input res packet header g s eq; cases eq
  | ack _ row | nack _ row | resourceNack _ row =>
    rintro id slot a mark input res packet header g s eq - brought kind
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, came, told, _⟩ := row
    obtain rfl := brought.once came
    rw [kind] at told
    exact told.elim
  | segment _ row =>
    rintro id slot a mark input res packet header g s eq - brought kind
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, told, _⟩ := row
    obtain rfl := brought.once came
    cases kind.symm.trans told
  | reopened _ row =>
    rintro id slot a mark input res packet header g s eq - brought kind
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, came, told, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, came, told, _⟩, _⟩ := row
    all_goals
      obtain rfl := brought.once came
      cases kind.symm.trans told
  | tick on _ | expires on _ | stale on _ | unpaired on _ _ _ | drained on _ | sends on _ | pays on _ =>
    rintro id slot a mark input res packet header g s eq arrives
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same_step eq
    cases on.symm.trans arrives

/-- The state of a host before one of its steps is a state of the run. -/
theorem occurs_in {HeapT M A Y : Type} {r : Setting HeapT M A Y} {c : Containers HeapT M A} {d : Driver A Rust Y} {q last : Queue HeapT M}
    {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} {B}
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) {f : Frame Rows} (mem : f ∈ frames)
    {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (eq : f = ⟨⟨id, .host, slot⟩, e, input, res⟩) : OccursAt r.net slot input.privateState.rest := by
  obtain ⟨member, _⟩ := run.loop.called f mem
  obtain ⟨_, _, sync, _, same⟩ := run.shown f mem
  subst eq
  simp only at member same
  rw [same]
  exact occurs sync member

end DispatchProof.OnSpec
