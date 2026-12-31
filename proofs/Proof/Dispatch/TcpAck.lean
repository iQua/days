import Proof.Dispatch.Attempts
import Proof.Dispatch.FeedbackArrival
import Proof.Dispatch.HostRecords
import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.StagePair

/-! # A TCP acknowledgment at its sender, on the shipped code

`host_tcp_ack_arrival` ends the acknowledgment, gives it to the first pair of its flow, writes
the ledger and the superseded timer, and sends what the pair asks for. `credited` reads one
successful call, for every form of the host store, with or without DCTCP and per-packet
spraying, at a host with or without stage records. The last byte of a stage ends it; the
release of the stages that waited for it stays the last call of the result. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpSend (ledger)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What an acknowledgment does to the ledger. -/
def Cleared (l l' : TcpLedger.Table) (flow : event.FlowId) : Option U64 → Prop
  | none => l' = l
  | some k => tcp_ledger.acknowledge_segments ledger l flow k = ok (.Ok (), l')

/-- The row of a timer that an acknowledgment cancels. -/
def cancelled (node : event.NodeId) (t : image.TcpTimerState) : scalar.SupersededTimer :=
  { target := node, payload := t.attempt, deadline_ns := t.deadline_ns }

/-- **A successful `commit`** clears the ledger and records the cancelled timer. -/
theorem committed {l l' : TcpLedger.Table} {cs cs' : alloc.vec.Vec scalar.SupersededTimer}
    {rs rs' : alloc.vec.Vec scalar.TcpTransitionRecord} {node : event.NodeId} {flow : event.FlowId} {full : Bool}
    {note : scalar.tcp.Feedback}
    (run : scalar.tcp.commit ledger l cs rs node flow full note = ok (.Ok (), l', cs', rs')) :
    Cleared l l' flow note.through ∧ cs'.val = cs.val ++ (note.superseded.map (cancelled node)).toList := by
  unfold scalar.tcp.commit at run
  obtain ⟨cs1, push, run⟩ := bound run
  have pushed : cs1.val = cs.val ++ (note.superseded.map (cancelled node)).toList := by
    cases sup : note.superseded with
    | none => rw [sup] at push; cases same push; simp
    | some t =>
      rw [sup] at push
      dsimp only at push
      rw [DispatchProof.Route.pushed push]; rfl
  cases thr : note.through with
  | none =>
    rw [thr] at run
    dsimp only at run
    split at run
    · split at run
      · cases same run; exact ⟨rfl, pushed⟩
      · obtain ⟨_, _, run⟩ := bound run
        cases same run; exact ⟨rfl, pushed⟩
    · cases same run; exact ⟨rfl, pushed⟩
  | some k =>
    rw [thr] at run
    dsimp only at run
    obtain ⟨⟨r, l1⟩, clear', run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    split at run
    · split at run
      · cases same run; exact ⟨clear', pushed⟩
      · obtain ⟨_, _, run⟩ := bound run
        cases same run; exact ⟨clear', pushed⟩
    · cases same run; exact ⟨clear', pushed⟩

/-- The acknowledgment as the sender reads it. -/
def heard (dctcp : Bool) (packet : image.PacketDescriptor) (header : image.TcpAckHeader) : scalar.tcp.Ack :=
  { acknowledgment := header.acknowledgment, echoed_sent_time_ns := header.echoed_sent_time_ns
    ece := dctcp && packet.ecn_marked }

/-- The end of a pair, if the acknowledgment covers the last byte of the flow. -/
def lastAck (note : scalar.tcp.Feedback) (header : image.TcpAckHeader) : Option (U64 × U64 × U64) :=
  if note.stage_completed then note.through.map (·, header.echoed_sent_time_ns, header.acknowledged_bytes) else none

/-- The tables of a host after its feedback: those of `PairEnds` if a pair has `ended`. -/
def PairStep (net : image.SimulationImage) (ack : image.PacketDescriptor) (ended : Option (U64 × U64 × U64)) (b c : Board) : Prop :=
  match ended with
  | none => c = b
  | some (number, origin, bytes) => PairEnds net ack number origin bytes b c

theorem PairStep.once {net : image.SimulationImage} {ack : image.PacketDescriptor} {ended : Option (U64 × U64 × U64)} {b c c' : Board}
    (one : PairStep net ack ended b c) (two : PairStep net ack ended b c') : c' = c := by
  cases ended with
  | none => exact Eq.trans two (Eq.symm one)
  | some t => exact PairEnds.once one two

theorem PairStep.port {net : image.SimulationImage} {ack : image.PacketDescriptor} {ended : Option (U64 × U64 × U64)} {b c : Board}
    (one : PairStep net ack ended b c) (p : TcpBurst.Port) : PairStep net ack ended { b with port := p } { c with port := p } := by
  cases ended with
  | none => obtain rfl : c = b := one; rfl
  | some t => exact PairEnds.port one p

theorem PairStep.senders {net : image.SimulationImage} {ack : image.PacketDescriptor} {ended : Option (U64 × U64 × U64)} {b c : Board}
    (one : PairStep net ack ended b c) : c.senders = b.senders := by
  cases ended with
  | none => rw [show c = b from one]
  | some t => exact (PairEnds.senders one).1

/-- **The sender has read the acknowledgment.** The packet has ended in `w`. In `z` the pair is
    `g'`, the ledger is cleared, and the superseded timer is recorded. If the pair was a stage and
    has now finished, the stages that wait for it have counted this: `b` has their records, the stage
    index and the causes. -/
structure Credited (dctcp : Bool) (x w z : Rust) (node : image.NodeDescriptor) (a : Raw)
    (packet : image.PacketDescriptor) (header : image.TcpAckHeader) (s : image.HostState)
    (i : stage_index.HostStageSlot) (b : Board) (position : Usize) (g g' : image.FlowGeneratorState)
    (note : scalar.tcp.Feedback) : Prop where
  taken : Taken x w node.state_slot.val packet s s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  step : scalar.tcp.feedback dctcp node.id a.key packet.flow (heard dctcp packet header) true g = ok (.Ok note, g')
  state : ∃ hs rs cs l, z = { w with
      hosts := hs, tcp_transitions := rs, tcp_sent_segments := l, superseded_timers := cs } ∧
    states hs = (states x.hosts).set node.state_slot.val
      { s with generators := s.generators.set position g', stages := b.stages } ∧
    indices hs = (indices x.hosts).set node.state_slot.val { i with index := b.index } ∧
    tabled hs = tabled x.hosts
  /-- The end of the pair, on the tables of the host. -/
  ended : PairStep x.image packet (lastAck note header)
    { boardOf x s i noCauses with senders := s.generators.set position g' } b
  keyed : Keyed b.causes
  keeps : Keeps' s.roce_selective { boardOf x s i noCauses with senders := s.generators.set position g' } b
  cleared : Cleared x.tcp_sent_segments z.tcp_sent_segments packet.flow note.through
  cancels : z.superseded_timers.val = x.superseded_timers.val ++ (note.superseded.map (cancelled node.id)).toList
  /-- So far only the arrival of the packet is recorded. -/
  books : Completion.Wrote [.arrived packet a.key .Feedback] x w

/-- What the sender's answer to the acknowledgment sends, up to the state `y`. -/
def Refills (SPRAY : Bool) (z y : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId)
    (note : scalar.tcp.Feedback) (blank out : Children) : Prop :=
  match note.request with
  | none => y = z ∧ out = blank
  | some r => ∃ plan v,
      scalar.host.TransitionState.prepare_tcp_attempts z node flow a.key.time_ns r = ok (.Ok plan, v) ∧
      scalar.host.TransitionState.install_tcp_attempts SPRAY v node a plan blank = ok (.Ok (), y, out)

/-- What follows: the sender's answer, and then the release of the stages that `causes` made
    ready. -/
def Follows (SPRAY : Bool) (z y : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId)
    (note : scalar.tcp.Feedback) (causes : scalar.PendingCauses) (blank out : Children) : Prop :=
  ∃ y1 out1, Refills SPRAY z y1 node a flow note blank out1 ∧
    scalar.host.TransitionState.activate_causes SPRAY y1 node a causes out1 = ok (.Ok (), y, out)

/-- What is left after the sender is written back, in the state `z0`. -/
theorem ends {SPRAY : Bool} {z0 y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {blank out : Children} {note : scalar.tcp.Feedback} {causes : scalar.PendingCauses}
    (run : (do
      let b ← scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq z0.observation_mode
        scalar.ObservationMode.Full
      let (r4, bm, v, v1) ← scalar.tcp.commit ledger z0.tcp_sent_segments z0.superseded_timers z0.tcp_transitions
        node.id flow b note
      match r4 with
      | core.result.Result.Ok _ =>
        match note.request with
        | none =>
          scalar.host.TransitionState.activate_causes SPRAY
            { z0 with tcp_transitions := v1, tcp_sent_segments := bm, superseded_timers := v } node a causes blank
        | some request =>
          let (r5, self4) ← scalar.host.TransitionState.prepare_tcp_attempts
            { z0 with tcp_transitions := v1, tcp_sent_segments := bm, superseded_timers := v }
            node flow a.key.time_ns request
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r6, self5, children1) ← scalar.host.TransitionState.install_tcp_attempts SPRAY self4 node a val1 blank
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              scalar.host.TransitionState.activate_causes SPRAY self5 node a causes children1
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame scalar.ExecutionError) residual
              ok (r7, self5, children1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame scalar.ExecutionError) residual
            ok (r6, self4, blank)
      | core.result.Result.Err conflict =>
        let ee ← scalar.tcp_segment_conflict_error conflict
        ok (core.result.Result.Err ee,
          { z0 with tcp_transitions := v1, tcp_sent_segments := bm, superseded_timers := v }, blank)) =
      ok (.Ok (), y, out)) :
    ∃ l cs rs, Cleared z0.tcp_sent_segments l flow note.through ∧
      cs.val = z0.superseded_timers.val ++ (note.superseded.map (cancelled node.id)).toList ∧
      Follows SPRAY { z0 with tcp_transitions := rs, tcp_sent_segments := l, superseded_timers := cs } y node a flow
        note causes blank out := by
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨⟨r4, l, cs, rs⟩, commit, run⟩ := bound run
  cases r4 with
  | Err e => obtain ⟨_, _, run⟩ := bound run; cases same run
  | Ok _ =>
  obtain ⟨cleared, cancels⟩ := committed commit
  refine ⟨l, cs, rs, cleared, cancels, ?_⟩
  unfold Follows Refills
  cases asks : note.request with
  | none => rw [asks] at run; exact ⟨_, _, ⟨rfl, rfl⟩, run⟩
  | some r =>
    rw [asks] at run
    dsimp only at run ⊢
    obtain ⟨⟨r5, v⟩, prepare, run⟩ := bound run
    cases r5 with
    | Err e => simp at run
    | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨r6, v', out'⟩, install, run⟩ := bound run
    cases r6 with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    exact ⟨v', out', ⟨plan, v, prepare, install⟩, run⟩

/-- The delivery of the acknowledgment, after its path was noted. -/
theorem ended {SPRAY : Bool} {x x0 w : Rust} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (sees : ∃ sp, x0 = { x with spray := sp })
    (keeps : KeepsPaths x x0)
    (run : scalar.host.TransitionState.deliver SPRAY x0 node a packet .Feedback = ok (.Ok (), w)) :
    w.hosts = x.hosts ∧ w.local_node = x.local_node ∧ Completion.Wrote [.arrived packet a.key .Feedback] x w ∧
      ∀ {slot s}, (states x.hosts)[slot]? = some s → Taken x w slot packet s s := by
  obtain ⟨sp, rfl⟩ := sees
  have log := HostReply.delivered_wrote (x := { x with spray := sp }) store (.inr rfl) run
  obtain ⟨settled, _⟩ := HostReply.delivered (x := { x with spray := sp }) (.inr rfl) store run
  obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
  refine ⟨rfl, rfl, log.frame rfl rfl, fun {slot s} host => quiet (x := x) (w := { x with spray := sp }) store (.inr rfl) host
    ⟨x.hosts, sp, x.mechanism_transitions, rfl⟩ rfl ?_ keeps run⟩
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp host
  exact (eq ▸ List.set_getElem_self fits).symm

/-- The common steps of the body: the delivery, the sender's step and the end of its stage. -/
macro "ack_tail" run:ident mid:ident x:ident store:ident whole:ident node:ident packet:ident : tactic => `(tactic| (
  obtain ⟨⟨r1, w⟩, ends', $run⟩ := bound $run
  cases r1 with
  | Err e => simp at $run:ident
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at $run:ident
  obtain ⟨sees, keeps⟩ := $mid
  obtain ⟨⟨r2, back⟩, borrow, $run⟩ := bound $run
  try dsimp only at $run:ident
  cases r2 with
  | Err e => cases same $run
  | Ok o =>
  cases o with
  | none => cases same $run
  | some p =>
  obtain ⟨position, view⟩ := p
  obtain ⟨hosts0, node0, logged, taken⟩ := ended $store sees keeps ends'
  obtain ⟨s, i, g, L, viewed⟩ := lent (node0.trans $whole) borrow
  subst viewed
  have host := L.state
  rw [hosts0] at host
  obtain ⟨⟨r3, g'⟩, step, $run⟩ := bound $run
  cases r3 with
  | Err e => simp at $run:ident
  | Ok note =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at $run:ident
  obtain ⟨causes, fresh, $run⟩ := bound $run
  obtain ⟨hs, eq, slots, state⟩ := L.back { SourceTick.view s g w.packets with generator := g' }
  rw [hosts0] at slots state
  have T := taken host
  have rowed := hosts0 ▸ L.index
  have net : w.image = ($x).image := T.net
  let b0 : Board := { boardOf $x s i noCauses with senders := s.generators.set position g' }
  have done : ∀ (b : Board) {hs1 l cs rs},
      states hs1 = (states ($x).hosts).set ($node).state_slot.val
        { s with generators := s.generators.set position g', stages := b.stages } →
      indices hs1 = (indices ($x).hosts).set ($node).state_slot.val { i with index := b.index } →
      tabled hs1 = tabled ($x).hosts →
      PairStep ($x).image $packet (lastAck note _) b0 b → Keyed b.causes → Keeps' s.roce_selective b0 b →
      Cleared w.tcp_sent_segments l ($packet).flow note.through →
      cs.val = w.superseded_timers.val ++ (note.superseded.map (cancelled ($node).id)).toList →
      Credited _ $x w { w with hosts := hs1, tcp_transitions := rs, tcp_sent_segments := l, superseded_timers := cs }
        $node _ $packet _ s i b position g g' note := fun b _ _ _ _ state slots form step' keyed keeps cleared cancels =>
    { taken := T
      slot := rowed
      first := L.first
      generator := L.generator
      step := step
      state := ⟨_, _, _, _, rfl, state, slots, form⟩
      ended := step'
      keyed := keyed
      keeps := keeps
      cleared := T.ledger ▸ cleared
      cancels := T.timers ▸ cancels
      books := logged }
  have form : tabled hs = tabled ($x).hosts := congrArg Prod.snd slots
  have slots : indices hs = (indices ($x).hosts).set ($node).state_slot.val { i with index := i.index } := by
    rw [layout_indices slots]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp rowed
    exact (List.set_getElem_self fits).symm.trans (congrArg _ eq)
  rw [eq] at $run:ident
  rw [no_causes fresh] at $run:ident
  by_cases completed : note.stage_completed = true
  · rw [if_pos completed] at $run:ident
    cases some' : note.through with
    | none =>
      rw [some'] at $run:ident
      obtain ⟨l, cs, rs, cleared, cancels, after⟩ := ends $run
      exact ⟨w, _, s, i, b0, position, g, g', note,
        done b0 state slots form (by simp [lastAck, some', PairStep]) keyed_none (.refl _) cleared cancels, after⟩
    | some number =>
      rw [some'] at $run:ident
      dsimp only at $run:ident
      obtain ⟨⟨r4, z1, causes'⟩, complete, $run⟩ := bound $run
      cases r4 with
      | Err e => simp at $run:ident
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at $run:ident
      obtain ⟨s1, i1, b, at1, slot1, step', named, keys, K, _, _, R, hs1, stay⟩ :=
        pair_ended (x := { w with hosts := hs }) (node0.trans $whole) complete
      subst named stay
      have at1 : (states hs)[($node).state_slot.val]? = some s1 := at1
      have slot1 : (indices hs)[($node).state_slot.val]? = some i1 := slot1
      rw [state, List.getElem?_set_self (List.getElem?_eq_some_iff.mp host).1] at at1
      rw [slots, List.getElem?_set_self (List.getElem?_eq_some_iff.mp rowed).1] at slot1
      cases at1
      cases slot1
      have state1 : states hs1 = (states hs).set ($node).state_slot.val _ := R.hosts
      have slots1 : indices hs1 = (indices hs).set ($node).state_slot.val _ := R.slots
      rw [state, List.set_set] at state1
      rw [slots, List.set_set] at slots1
      obtain ⟨l, cs, rs, cleared, cancels, after⟩ := ends $run
      refine ⟨w, _, s, i, { b with port := b0.port }, position, g, g', note,
        done { b with port := b0.port } state1 slots1 (Eq.trans R.form form) ?_ (keys keyed_none) (K.port _ _ rfl K.tickers.symm) cleared cancels, after⟩
      have ended := PairEnds.port step' b0.port
      simp only [lastAck, completed, some', if_true, Option.map_some, PairStep]
      rw [← net]
      exact ended
  · have open' := completed
    rw [if_neg completed] at $run:ident
    obtain ⟨l, cs, rs, cleared, cancels, after⟩ := ends $run
    exact ⟨w, _, s, i, b0, position, g, g', note,
        done b0 state slots form (by simp [lastAck, open', PairStep]) keyed_none (.refl _) cleared cancels, after⟩))

-- A wrong argument of the sender's step is then a mismatch, and not a long search.
attribute [local irreducible] scalar.tcp.feedback in
/-- **`host_tcp_ack_arrival` on the shipped code.** -/
theorem credited {SPRAY DCTCP : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {blank out : Children}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_tcp_ack_arrival SPRAY DCTCP x node a packet header blank =
      ok (.Ok (), y, out)) :
    ∃ w z s i b position g g' note, Credited DCTCP x w z node a packet header s i b position g g' note ∧
      Follows SPRAY z y node a packet.flow note b.causes blank out := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival at run
  -- The three forms of the body differ only in the marked choice.
  split at run
  · split at run
    · obtain ⟨⟨r0, x0⟩, mark, run⟩ := bound run
      cases r0 with
      | Err e => simp at run
      | Ok _ =>
      have mid := path_noted mark
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      ack_tail run mid x store whole node packet
    · have mid : (∃ sp, x = { x with spray := sp }) ∧ KeepsPaths x x := ⟨⟨x.spray, rfl⟩, .of rfl rfl⟩
      ack_tail run mid x store whole node packet
  · have mid : (∃ sp, x = { x with spray := sp }) ∧ KeepsPaths x x := ⟨⟨x.spray, rfl⟩, .of rfl rfl⟩
    ack_tail run mid x store whole node packet

end DispatchProof.HostArm
