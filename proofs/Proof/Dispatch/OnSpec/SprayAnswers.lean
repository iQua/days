import Proof.Dispatch.OnSpec.SprayEnters

/-! # What the arrival of a packet at a host must do to the sprayer

`arrival_hears` finds the congestion note in the call for a packet that tells of congestion. `arrival_copies` finds the copy of the choice in the
call for a data packet whose receiver replies. After the copy the call forgets no choice and makes no other copy, so the reply keeps its choice. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

variable {asks : Asks} {x y : scalar.TransitionState} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor}
  {value : U32} {old children : alloc.vec.Vec event.Event}

/-! ## Congestion -/

/-- The host has a SACK row for the flow, as its sender or as its receiver: the shipped lookup says so. -/
def SackRow (x : scalar.TransitionState) (node : image.NodeDescriptor) (flow : event.FlowId) (sender : Bool) : Prop :=
  scalar.sack.TransitionState.sack_endpoint x node flow sender = ok (.Ok true)

/-- **The host acts on congestion reported by `packet`.** It reads the CE mark on plain feedback, on TCP acknowledgments
    for DCTCP flows, and on the acknowledgments of each flow with a SACK row. If the run has selective senders, it also reads `ce_echo` on their
    replies. For a NACK in a run with trimming it judges by `trim_blame` instead (`Congested`). -/
def ActsOn (x : scalar.TransitionState) (node : image.NodeDescriptor) (packet : image.PacketDescriptor) : Prop := match packet.kind with
  | .RoceSelectiveAck header => header.ce_echo = true ∧ x.has_selective_roce = true
  | .RoceNsccAck header => header.ce_echo = ok true ∧ x.has_selective_roce = true
  | .RoceSelectiveNack _ => Congested x node packet ∧ x.has_selective_roce = true
  | .TcpAck _ => packet.ecn_marked = true ∧ ((∃ flow, x.flow packet.flow = ok (.Ok flow) ∧ flow.dctcp = true) ∨ SackRow x node packet.flow true)
  | .TcpSackAck _ => packet.ecn_marked = true ∧ SackRow x node packet.flow true
  | .Feedback => packet.ecn_marked = true
  | _ => False

theorem ActsOn.congested (h : ActsOn x node packet) : Congested x node packet := by
  unfold ActsOn at h
  cases kind : packet.kind
  case RoceSelectiveNack => rw [kind] at h; exact h.1
  all_goals
    rw [kind] at h
    unfold Congested
    rw [kind]
    first | exact h.elim | exact h.1 | exact h

/-- The call from `x` to `y` notes congestion once for the flow of `packet` on the path of `value`, from `z` to `w`. Before the note the sprayer does not
    change. -/
def Heard (now : U64) (asks : Asks) (packet : image.PacketDescriptor) (value : U32) (x y : scalar.TransitionState) : Prop :=
  ∃ z w, SprayRests x z ∧ z.spray_record_marked_feedback packet.flow now value = ok (.Ok (), w) ∧ SprayMoves now asks w y

theorem marked_note {r z w} (run : scalar.host.TransitionState.note_marked_choice true z packet parent = ok (r, w))
    (drawn : z.spray_packet_choice packet.id = ok (some value)) : z.spray_record_marked_feedback packet.flow parent.key.time_ns value = ok (r, w) := by
  unfold scalar.host.TransitionState.note_marked_choice at run
  rw [ite_eq_left rfl, drawn, bind_ok] at run
  exact run

/-- The rest of a call after its first step changes the sprayer by `SprayMoves`. -/
local macro "goes_on" w:ident : tactic => `(tactic| (
  have before : SprayMoves parent.key.time_ns asks $w $w := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk $w (parent.key.time_ns) asks))

theorem ack_hears {header} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value)) (mark : packet.ecn_marked = true)
    (run : scalar.host.TransitionState.host_tcp_ack_arrival true true x node parent packet header old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival at run
  rw [ite_eq_left rfl, ite_eq_left mark] at run
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨x, w, ⟨rfl, rfl⟩, Moved.passed went ▸ marked_note first drawn, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  goes_on w

theorem selective_hears (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival true x node parent packet true old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨x, w, ⟨rfl, rfl⟩, Moved.passed went ▸ marked_note first drawn, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  goes_on w

/-- The packet is none of selective recovery. -/
def Common (packet : image.PacketDescriptor) : Prop := match packet.kind with
  | .RoceData _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .RoceNsccAck _ | .RoceTrimmed _ => False
  | _ => True

/-- The handler of selective recovery does nothing with another packet. -/
theorem common_passes (common : Common packet) :
    scalar.host.TransitionState.host_remote_arrival_maybe_selective true x node parent packet old = ok (.Ok false, x, old) := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  unfold Common at common
  split at common
  all_goals first
    | exact common.elim
    | (split <;> first | rfl | (exfalso; simp_all))

theorem marked_hears {b} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (tells : (∃ header, header.ce_echo = true ∧ packet.kind = .RoceSelectiveAck header) ∨
      (∃ header, header.ce_echo = ok true ∧ packet.kind = .RoceNsccAck header) ∨
      ∃ header, Congested x node packet ∧ packet.kind = .RoceSelectiveNack header)
    (run : scalar.host.TransitionState.host_remote_arrival_maybe_selective true x node parent packet old = ok (.Ok b, y, children)) :
    b = true ∧ Heard parent.key.time_ns asks packet value x y := by
  -- After the judgement of the reply its handler notes the choice, in a state with the same sprayer.
  have notes : ∀ z, SprayRests x z →
      Std.bind (scalar.host.TransitionState.host_roce_selective_feedback_arrival true z node parent packet true old) (uncurry fun r => uncurry fun w c =>
        Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => match cf with
          | .Continue _ => ok (.Ok true, w, c)
          | .Break residual => Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool (core.convert.FromSame scalar.ExecutionError) residual)
              fun e => ok (e, w, c)) = ok (.Ok b, y, children) → b = true ∧ Heard parent.key.time_ns asks packet value x y := by
    intro z rests run
    obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    cases Completion.same run
    obtain ⟨z', w, rests', rest⟩ := selective_hears (asks := asks) may
      ((Moved.scalar.host.TransitionState.choice_same rests.2 _).trans drawn) (Moved.passed went ▸ first)
    exact ⟨rfl, z', w, rests.trans rests', rest⟩
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at run
  rcases tells with ⟨header, echo, kind⟩ | ⟨header, echo, kind⟩ | ⟨header, congested, kind⟩
  · rw [kind] at run
    simp only [echo] at run
    exact notes x ⟨rfl, rfl⟩ run
  · rw [kind] at run
    simp only [echo, bind_ok] at run
    exact notes x ⟨rfl, rfl⟩ run
  · unfold Congested at congested
    rw [kind] at run congested
    simp only [↓reduceIte] at run
    obtain ⟨o, found, run⟩ := Completion.bound run
    rcases congested with ⟨⟨config, trims⟩, w, blames⟩ | ⟨off, echo⟩
    · cases Completion.same (found.symm.trans trims)
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
      rw [blames, bind_ok] at run
      dsimp only [uncurry] at run
      obtain ⟨cf, went, run⟩ := Completion.bound run
      cases Completion.same went
      exact notes w (Moved.scalar.host.TransitionState.trim_blame_same _ _ _ _ _ blames) run
    · cases o with
      | some config => exact (off ⟨config, found⟩).elim
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, echo] at run
        exact notes x ⟨rfl, rfl⟩ run

theorem profile_dctcp {n e : event.NodeId} {flow : event.FlowId} {b : Bool} (run : scalar.tcp.arrival_profile n e flow true = ok (.Ok b)) : b = true := by
  unfold scalar.tcp.arrival_profile at run
  obtain ⟨d, _, run⟩ := Completion.bound run
  obtain ⟨one, is, run⟩ := Completion.bound run
  obtain ⟨i, both, run⟩ := Completion.bound run
  cases Completion.same is
  cases Completion.same both
  split at run
  · rename_i zero
    exfalso
    have := congrArg (fun v : U64 => v.bv) zero
    simp only [UScalar.bv_or] at this
    exact absurd (BitVec.or_eq_zero_iff.mp this).2 (by decide)
  · obtain ⟨_, _, run⟩ := Completion.bound run
    split at run <;> cases Completion.same run
    rfl

/-- **The look at a selective packet passes a common packet**, and the state is the same. What follows starts with the flow of the packet. -/
theorem looked {rest : scalar.TransitionState → alloc.vec.Vec event.Event → Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    {a : core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event}
    {broken : _ → scalar.TransitionState → alloc.vec.Vec event.Event → Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    (common : Common packet)
    (run : (if x.has_selective_roce = true then
        Std.bind (scalar.host.TransitionState.host_remote_arrival_maybe_selective true x node parent packet old) (uncurry fun r => uncurry fun z c =>
          Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => match cf with
            | .Continue b => if b = true then ok (.Ok (), z, c) else rest z c
            | .Break residual => broken residual z c)
      else rest x old) = ok a) : rest x old = ok a := by
  split at run
  · rw [common_passes common, bind_ok] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases Completion.same went
    simpa using run
  · exact run

/-- What the shipped code asks first: only a host with a SACK table can have a row. -/
theorem SackRow.host {flow sender} (row : SackRow x node flow sender) : scalar.sack.TransitionState.sack_host x node = ok (.Ok true) := by
  unfold SackRow scalar.sack.TransitionState.sack_endpoint at row
  unfold scalar.sack.TransitionState.sack_host
  obtain ⟨r, host, row⟩ := Completion.bound row
  rw [host, bind_ok]
  cases r with
  | Err => cases Completion.same row
  | Ok host =>
  obtain ⟨o, table, row⟩ := Completion.bound row
  dsimp only
  rw [table, bind_ok]
  cases o with
  | none => cases Completion.same row
  | some => rfl

/-- **The SACK rows of the host take the packet, or the code goes on in the same state.** -/
theorem offered {b : Bool} {rest : scalar.TransitionState → alloc.vec.Vec event.Event → Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    (run : (if b = true then
        Std.bind (scalar.host.TransitionState.try_sack_arrival true x node parent packet old) (uncurry fun r => uncurry fun z c =>
          Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => match cf with
            | .Continue b => if b = true then ok (.Ok (), z, c) else rest z c
            | .Break residual => Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual)
              fun e => ok (e, z, c))
      else rest x old) = ok (.Ok (), y, children)) :
    b = true ∧ scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok true, y, children) ∨
      (b = false ∨ ∃ c, scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok false, x, c)) ∧
        ∃ old', rest x old' = ok (.Ok (), y, children) := by
  cases b with
  | false => exact .inr ⟨.inl rfl, _, by rw [ite_eq_right (by decide)] at run; exact run⟩
  | true =>
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r, z, c⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue took =>
  rw [Moved.passed went] at first
  cases took with
  | true => cases Completion.same run; exact .inl ⟨rfl, first⟩
  | false =>
    have still : z = x := Moved.scalar.host.TransitionState.try_same true x node parent packet old _ first rfl
    rw [still] at first run
    dsimp only at run
    rw [ite_eq_right (by decide)] at run
    exact .inr ⟨.inr ⟨c, first⟩, c, run⟩

/-- Without reply tables the dispatcher continues directly with the packet kind.
    Otherwise it reads the table flag and may offer the packet to the SACK handler. -/
theorem offer_at_host {ports : Bool} {rest : scalar.TransitionState → alloc.vec.Vec event.Event →
    Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    (run : (if ports = true then
        Std.bind (scalar.sack.TransitionState.sack_host x node) fun r =>
          Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => match cf with
            | .Continue table =>
              if table = true then
                Std.bind (scalar.host.TransitionState.try_sack_arrival true x node parent packet old) (uncurry fun r => uncurry fun z c =>
                  Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => match cf with
                    | .Continue b => if b = true then ok (.Ok (), z, c) else rest z c
                    | .Break residual => Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual)
                      fun e => ok (e, z, c))
              else rest x old
            | .Break residual => Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual)
                fun e => ok (e, x, old)
      else rest x old) = ok (.Ok (), y, children)) :
    scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok true, y, children) ∨
      (ports = false ∨ scalar.sack.TransitionState.sack_host x node = ok (.Ok false) ∨
        ∃ c, scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok false, x, c)) ∧
        ∃ old', rest x old' = ok (.Ok (), y, children) := by
  cases ports with
  | false => exact .inr ⟨.inl rfl, _, run⟩
  | true =>
  rw [ite_eq_left rfl] at run
  obtain ⟨r, table, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  rw [Moved.passed went] at table
  rcases offered run with ⟨_, took⟩ | ⟨passes, more⟩
  · exact .inl took
  refine .inr ⟨.inr ?_, more⟩
  rcases passes with rfl | miss
  · exact .inl table
  · exact .inr miss

/-- A host whose row belongs to the packet takes the packet. -/
theorem SackRow.takes {sender} (row : SackRow x node packet.flow sender)
    (fits : match packet.kind with | .TcpData _ => sender = false | .TcpAck _ | .TcpSackAck _ => sender = true | _ => False) :
    Yields (scalar.host.TransitionState.try_sack_arrival true x node parent packet old) fun a => ∀ b, a.1 = .Ok b → b = true := by
  unfold SackRow at row
  unfold scalar.host.TransitionState.try_sack_arrival
  cases kind : packet.kind <;> rw [kind] at fits <;> try exact fits.elim
  all_goals
    subst fits
    dsimp only
    rw [row, bind_ok]
    refine .skipEq fun cf went => ?_
    cases Completion.same went
    dsimp only
    rw [ite_eq_left rfl]
    repeat' (first | (refine .skipEq ?_; intro a run) | refine .ret ?_ | split | dsimp only)
  all_goals first
    | (intro b is; cases is; rfl)
    | exact fun b is => (Moved.failed ‹_› is).elim

/-- **A flow with a SACK row at its source hears of a CE mark on each of its acknowledgments.** -/
theorem sack_hears {b} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value)) (mark : packet.ecn_marked = true)
    (kind : (∃ header, packet.kind = .TcpAck header) ∨ ∃ header, packet.kind = .TcpSackAck header) (row : SackRow x node packet.flow true)
    (run : scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok b, y, children)) :
    b = true ∧ Heard parent.key.time_ns asks packet value x y := by
  have took : b = true := row.takes (by rcases kind with ⟨_, kind⟩ | ⟨_, kind⟩ <;> rw [kind]) _ run b rfl
  unfold scalar.host.TransitionState.try_sack_arrival at run
  rcases kind with ⟨header, kind⟩ | ⟨header, kind⟩ <;>
  · rw [kind] at run
    dsimp only at run
    rw [show scalar.sack.TransitionState.sack_endpoint x node packet.flow true = ok (.Ok true) from row, bind_ok] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases Completion.same went
    dsimp only at run
    rw [ite_eq_left rfl, ite_eq_left mark] at run
    obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    have after : SprayMoves parent.key.time_ns asks w y := by
      refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
      goes_on w
    exact ⟨took, x, w, ⟨rfl, rfl⟩, Moved.passed went ▸ marked_note first drawn, after⟩

/-- A TCP acknowledgment reaches its handler, or that of its SACK row. -/
theorem ack_arrives {HPCC PORTS : Bool} {header} (there : x.packet parent.payload = ok (.Ok packet)) (kind : packet.kind = .TcpAck header)
    (plain : PORTS = false → scalar.sack.TransitionState.sack_host x node ≠ ok (.Ok true))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true PORTS x node parent old = ok (.Ok (), y, children)) :
    scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok true, y, children) ∨
    ∃ f b old', x.flow packet.flow = ok (.Ok f) ∧ scalar.tcp.arrival_profile node.id f.source f.id f.dctcp = ok (.Ok b) ∧ ¬ SackRow x node packet.flow true ∧
      scalar.host.TransitionState.host_tcp_ack_arrival true b x node parent packet header old' = ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  simp only [kind] at run
  have run := looked (by unfold Common; rw [kind]; trivial) run
  obtain ⟨r, flowed, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  rw [Moved.passed went] at flowed
  dsimp only at run
  rcases offer_at_host run with took | ⟨passes, old', run⟩
  · exact .inl took
  have off : ¬ SackRow x node packet.flow true := fun row => by
    rcases passes with off | table | ⟨c, passes⟩
    · exact plain off row.host
    · cases Completion.same (table.symm.trans row.host)
    · cases row.takes (by rw [kind]) _ passes false rfl
  obtain ⟨r, profile, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  rw [Moved.passed went] at profile
  refine .inr ⟨f, b, old', flowed, profile, off, ?_⟩
  cases b <;> simpa using run

/-- Plain feedback with the CE mark notes its choice. -/
theorem feedback_hears {HPCC PORTS : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (kind : packet.kind = .Feedback)
    (mark : packet.ecn_marked = true) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true PORTS x node parent old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  simp only [kind] at run
  have run := looked (by unfold Common; rw [kind]; trivial) run
  obtain ⟨r, flowed, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  rw [Moved.passed went] at flowed
  dsimp only at run
  obtain took | ⟨-, old', run⟩ := offer_at_host run
  · unfold scalar.host.TransitionState.try_sack_arrival at took
    rw [kind] at took
    cases Completion.same took
  obtain ⟨⟨r, z⟩, plain, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  dsimp only at run
  obtain ⟨b, same', run⟩ := Completion.bound run
  cases Completion.same same'
  rw [ite_eq_left rfl, ite_eq_left mark] at run
  have rests := Moved.scalar.host.TransitionState.note_plain_same _ _ _ _ _ plain
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨z, w, rests, Moved.passed went ▸ marked_note first ((Moved.scalar.host.TransitionState.choice_same rests.2 _).trans drawn), ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  goes_on w

/-- A reply of selective recovery that reports congestion notes its choice. -/
theorem echo_hears {HPCC PORTS : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (on : x.has_selective_roce = true)
    (tells : (∃ header, header.ce_echo = true ∧ packet.kind = .RoceSelectiveAck header) ∨
      (∃ header, header.ce_echo = ok true ∧ packet.kind = .RoceNsccAck header) ∨
      ∃ header, Congested x node packet ∧ packet.kind = .RoceSelectiveNack header)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true PORTS x node parent old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  dsimp only at run
  rw [ite_eq_left on] at run
  obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  rw [Moved.passed went] at first
  obtain ⟨rfl, heard⟩ := marked_hears may drawn tells first
  cases Completion.same run
  exact heard

/-- Only a host with a row takes an acknowledgment. -/
theorem row_of_took (kind : (∃ header, packet.kind = .TcpAck header) ∨ ∃ header, packet.kind = .TcpSackAck header)
    (run : scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok true, y, children)) : SackRow x node packet.flow true := by
  unfold scalar.host.TransitionState.try_sack_arrival at run
  rcases kind with ⟨header, kind⟩ | ⟨header, kind⟩ <;>
  · rw [kind] at run
    dsimp only at run
    obtain ⟨r, row, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue b =>
    cases b with
    | true => rw [Moved.passed went] at row; exact row
    | false => cases Completion.same run

/-- A packet whose flow has a row at the host goes to this row. -/
theorem row_arrives {HPCC sender : Bool} (there : x.packet parent.payload = ok (.Ok packet)) (common : Common packet)
    (fits : match packet.kind with | .TcpData _ => sender = false | .TcpAck _ | .TcpSackAck _ => sender = true | _ => False)
    (row : SackRow x node packet.flow sender)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true true x node parent old = ok (.Ok (), y, children)) :
    scalar.host.TransitionState.try_sack_arrival true x node parent packet old = ok (.Ok true, y, children) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  dsimp only at run
  have run := looked common run
  obtain ⟨r, flowed, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  dsimp only at run
  rw [ite_eq_left rfl, row.host, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  dsimp only at run
  rcases offered run with ⟨-, took⟩ | ⟨passes, -⟩
  · exact took
  · rcases passes with is | ⟨c, passes⟩
    · cases is
    · cases row.takes fits _ passes false rfl

/-- **The arrival of a packet that tells of congestion notes this congestion**, for the flow of the packet and the path of its choice. -/
theorem arrival_hears {HPCC PORTS : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (heeds : ActsOn x node packet)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (plain : PORTS = false → scalar.sack.TransitionState.sack_host x node ≠ ok (.Ok true))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true PORTS x node parent old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold ActsOn at heeds
  cases kind : packet.kind <;> rw [kind] at heeds <;> try exact heeds.elim
  case RoceSelectiveAck header => exact echo_hears may there heeds.2 (.inl ⟨header, heeds.1, kind⟩) drawn run
  case RoceNsccAck header => exact echo_hears may there heeds.2 (.inr (.inl ⟨header, heeds.1, kind⟩)) drawn run
  case RoceSelectiveNack header => exact echo_hears may there heeds.2 (.inr (.inr ⟨header, heeds.1, kind⟩)) drawn run
  case Feedback => exact feedback_hears may there kind heeds drawn run
  case TcpAck header =>
    obtain ⟨mark, who⟩ := heeds
    rcases ack_arrives there kind plain run with took | ⟨f, b, old', flowed, profile, off, run⟩
    · exact (sack_hears may drawn mark (.inl ⟨header, kind⟩) (row_of_took (.inl ⟨header, kind⟩) took) took).2
    · obtain ⟨f', there', dctcp⟩ := who.resolve_right off
      cases Completion.same (there'.symm.trans flowed)
      rw [dctcp] at profile
      cases profile_dctcp profile
      exact ack_hears may drawn mark run
  case TcpSackAck header =>
    obtain ⟨mark, row⟩ := heeds
    have on : PORTS = true := by
      cases PORTS with
      | false => exact (plain rfl row.host).elim
      | true => rfl
    subst PORTS
    exact (sack_hears may drawn mark (.inr ⟨header, kind⟩) row (row_arrives there (by unfold Common; rw [kind]; trivial) (by rw [kind]) row run)).2

/-- The probe of the stage scan has no fields in this build, so the dispatcher hands on the same state. -/
theorem probed (probe) : { x with stage_probe := probe } = x := rfl

/-- A remote arrival of a packet that is not Swift goes to the common dispatcher, in a Swift run too. -/
theorem remote_common {HPCC SPRAY SWIFT TRIM_OR_DEPARTURE : Bool} {handler : model.TransitionHandler} (enters : parent.kind = .RemoteArrival)
    (there : x.packet parent.payload = ok (.Ok packet))
    (plain : match packet.kind with
      | .SwiftData _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _
      | .FalconData _ | .FalconAck _ | .FalconNack _ | .FalconExtendedAck _ => False
      | _ => True) {r}
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).dispatch_into x node handler parent old =
      ok (r, y, children)) : ∃ H old' out, scalar.TransitionState.dispatch_selected H SPRAY TRIM_OR_DEPARTURE x node handler parent old' none =
        ok (r, y, children, out) := by
  change Std.bind _ _ = _ at run
  obtain ⟨empty, _, run⟩ := Completion.bound run
  cases SWIFT with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨r', z, c, out⟩, run, eq⟩ := Completion.bound run
    cases Completion.same eq
    exact ⟨_, _, _, run⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨r', z, c⟩, run, eq⟩ := Completion.bound run
    cases Completion.same eq
    unfold scalar.TransitionState.dispatch_swift_selected at run
    obtain ⟨b, _, run⟩ := Completion.bound run
    rw [enters] at run
    split at run
    · dsimp only at run
      rw [there, bind_ok] at run
      obtain ⟨cf, went, run⟩ := Completion.bound run
      cases Completion.same went
      dsimp only at run
      cases kind : packet.kind <;> rw [kind] at plain <;> try exact plain.elim
      all_goals
        simp only [kind, scalar.host.falcon.FalconReplyKind.of, bind_ok] at run
        obtain ⟨⟨r', z, c, out⟩, run, eq⟩ := Completion.bound run
        cases Completion.same eq
        exact ⟨_, _, _, run⟩
    · obtain ⟨⟨r', z, c, out⟩, run, eq⟩ := Completion.bound run
      cases Completion.same eq
      exact ⟨_, _, _, run⟩

/-- The same of the call of the dispatcher. -/
theorem dispatch_hears {HPCC SWIFT TRIM_OR_DEPARTURE : Bool} (may : asks.drop) (enters : parent.kind = .RemoteArrival)
    (there : x.packet parent.payload = ok (.Ok packet)) (heeds : ActsOn x node packet)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (plain : TRIM_OR_DEPARTURE = false → scalar.sack.TransitionState.sack_host x node ≠ ok (.Ok true))
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM_OR_DEPARTURE).dispatch_into x node .HostRemoteArrival parent old =
      ok (.Ok (), y, children)) : Heard parent.key.time_ns asks packet value x y := by
  obtain ⟨_, _, _, run⟩ := remote_common enters there (by unfold ActsOn at heeds; split at heeds <;> simp_all) run
  unfold scalar.TransitionState.dispatch_selected at run
  obtain ⟨probe, _, run⟩ := Completion.bound run
  dsimp only at run
  obtain ⟨⟨r', z', c'⟩, arrived, eq⟩ := Completion.bound run
  cases Completion.same eq
  rw [probed] at arrived
  exact arrival_hears may there heeds drawn plain arrived

/-! ## The choice of a reply -/

/-- Nothing is permitted: no copy, no note, no PLB step and no drop. -/
def silent : Asks := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, False⟩

/-- **The receiver replies to `packet`.** A TCP receiver replies to each segment, with or without a SACK row. A receiver of selective recovery
    replies to a data packet, or to the header of a trimmed one, if its shipped step in state `x` asks for a reply. The same holds for a Swift
    receiver, whose handler belongs to the runs with Swift (`SWIFT`). -/
inductive Replies (SWIFT : Bool) (x : scalar.TransitionState) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor) : Prop
  | tcp {header} (kind : packet.kind = .TcpData header)
  | selective {header state index back receiver receiver' put arrival} (kind : packet.kind = .RoceData header) (on : x.has_selective_roce = true)
      (test : scalar.host.TransitionState.has_selective_receiver x node packet.flow = ok (.Ok true))
      (host : x.host_parts_mut node = ok (.Ok (state, index), back))
      (serves : scalar.selective.find_receiver_mut state.roce_selective packet.flow = ok (some receiver, put))
      (arrives : scalar.selective.arrive receiver.1 packet header = ok (.Ok arrival, receiver')) (wants : arrival.outcome.reply ≠ none)
  | trimmed {header state back state' nack ready} (kind : packet.kind = .RoceTrimmed header) (on : x.has_selective_roce = true)
      (host : x.host_state_mut node = ok (.Ok state, back))
      (answers : scalar.selective.trimmed_reply state node.id (UScalar.cast .U64 (alloc.vec.Vec.len x.image.nodes)) packet header =
        ok (.Ok (some (nack, ready)), state'))
  | swift {header view index back table position receiver put count full} {out : scalar.swift.DataOut} {rest}
      (kind : packet.kind = .SwiftData header) (run : SWIFT = true) (isHost : node.kind = .Host)
      (many : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
      (observes : scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq x.observation_mode scalar.ObservationMode.Full = ok full)
      (host : x.host_parts_mut node = ok (.Ok (view, index), back)) (rows : view.swift_receivers = some table)
      (place : scalar.flow_position image.SwiftReceiverState.Insts.Days_executorScalarOfFlow table.receivers packet.flow = ok (some position))
      (row : Slice.index_mut_usize table.receivers position = ok (receiver, put))
      (receives : scalar.swift.receive_data node.id (core.result.Result.unwrap_or count core.num.U64.MAX) parent packet header x.image.stop_time_ns full
        receiver view.received_packets view.next_payload_seq view.sourced_packets (core.option.Option.is_none view.in_service) view.tx_ready_pending =
          ok (.Ok out, rest))
      (wants : out.reply ≠ none)

/-- The call from `x` to `y` stores a reply to `packet` and gives it the choice `value`. After that it drops no choice and copies none. -/
def Copied (now : U64) (asks : Asks) (node : image.NodeDescriptor) (packet : image.PacketDescriptor) (value : U32) (x y : scalar.TransitionState) : Prop :=
  ∃ reply u z w, ReplyTo packet reply ∧ NextNumber x node reply.id ∧ SprayMoves now asks x u ∧
    u.insert_packet reply (some now) = ok (.Ok (), z) ∧ z.install_spray_choice reply.id value = ok w ∧ SprayMoves now silent w y

theorem reply_sent {reply ready} (run : scalar.host.TransitionState.send_reply true x node parent reply (some value) ready old = ok (.Ok (), y, children)) :
    ∃ z w, x.insert_packet reply (some parent.key.time_ns) = ok (.Ok (), z) ∧ z.install_spray_choice reply.id value = ok w ∧
      SprayMoves parent.key.time_ns silent w y := by
  unfold scalar.host.TransitionState.send_reply at run
  obtain ⟨⟨r, z⟩, insert, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨w, reply'⟩, both, run⟩ := Completion.bound run
  obtain ⟨w', copy, eq⟩ := Completion.bound both
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same eq)
  refine ⟨z, w', Moved.passed went ▸ insert, copy, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns silent w' a.2.1) _ run
  have before : SprayMoves parent.key.time_ns silent w' w' := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk w' (parent.key.time_ns) silent

/-- Both TCP receivers reply to a segment and copy its choice. With a SACK row the reply also carries the blocks of the row. -/
theorem segment_copies {DCTCP SACK : Bool} {header} (may : asks.drop) (drawn : scalar.host.TransitionState.echoed_choice true x packet.id = ok (some value))
    (run : scalar.host.TransitionState.tcp_data_with true DCTCP SACK x node parent packet header old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.tcp_data_with at run
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  rw [drawn] at read
  cases Completion.same read
  dsimp only at run
  obtain ⟨count, many, run⟩ := Completion.bound run
  obtain ⟨nodes, is, run⟩ := Completion.bound run
  obtain ⟨causes, _, run⟩ := Completion.bound run
  cases SACK with
  | true =>
    rw [ite_eq_left rfl] at run
    obtain ⟨⟨r, x1⟩, received, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue got =>
    rw [Moved.passed went] at received
    dsimp only at run
    obtain ⟨⟨r, back⟩, host, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    cases r with
    | Err => cases Completion.same run
    | Ok p =>
    obtain ⟨state, index⟩ := p
    dsimp only [uncurry] at run
    obtain ⟨⟨o, index1⟩, _, run⟩ := Completion.bound run
    cases o with
    | none => cases Completion.same run
    | some position =>
    dsimp only [uncurry] at run
    obtain ⟨⟨receiver, put⟩, _, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨⟨r, pt, pt1, index2, causes1⟩, _, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, _, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v' =>
    dsimp only at run
    obtain ⟨⟨r, i1, i2, i3⟩, replies, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue plain =>
    obtain ⟨answers, number⟩ := tcp_answers _ replies _ (Moved.passed went)
    dsimp only at run
    obtain ⟨⟨ready, b⟩, _, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨⟨r, x2, reply⟩, attached, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨answers, same'⟩ := answers.attached attached
    have number : NextNumber x node reply.id := same' ▸ .received received host many is number
    have moved1 := Moved.scalar.sack.TransitionState.sack_receive x parent.key.time_ns asks x node packet header .refl _ received
    have moved2 := Moved.scalar.sack.TransitionState.attach_sack x parent.key.time_ns asks _ node plain got.2
      (Moved.scalar.TransitionState.host_parts_mut x parent.key.time_ns asks x1 node moved1 _ host _) _ attached
    obtain ⟨cf, _, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    dsimp only at run
    obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may moved2 _ delivered
    obtain ⟨cf, _, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    dsimp only at run
    obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
    exact ⟨reply, u, z, w, answers, number, moved, insert, copy,
      Moved.scalar.host.TransitionState.activate_causes w _ silent _ _ _ _ _ _ after rfl _ run⟩
  | false =>
  rw [ite_eq_right (by decide)] at run
  obtain ⟨⟨r, back⟩, host, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  cases r with
  | Err => cases Completion.same run
  | Ok p =>
  obtain ⟨state, index⟩ := p
  dsimp only [uncurry] at run
  obtain ⟨⟨o, index1⟩, _, run⟩ := Completion.bound run
  cases o with
  | none => cases Completion.same run
  | some position =>
  dsimp only [uncurry] at run
  obtain ⟨⟨receiver, put⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r, receiver1⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨⟨r, pt, pt1, index2, causes1⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v' =>
  dsimp only at run
  obtain ⟨⟨r, i1, i2, i3⟩, replies, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue reply =>
  obtain ⟨answers, number⟩ := tcp_answers _ replies _ (Moved.passed went)
  dsimp only at run
  obtain ⟨⟨ready, b⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_parts_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
  exact ⟨reply, u, z, w, answers, .parts host many is number, moved, insert, copy,
    Moved.scalar.host.TransitionState.activate_causes w _ silent _ _ _ _ _ _ after rfl _ run⟩

/-- The receiver of a trimmed packet answers with a NACK, which gets the choice of that packet. -/
theorem trimmed_copies {header state back state' nack ready} (may : asks.drop) (drawn : scalar.host.TransitionState.echoed_choice true x packet.id = ok (some value))
    (host : x.host_state_mut node = ok (.Ok state, back))
    (replies : scalar.selective.trimmed_reply state node.id (UScalar.cast .U64 (alloc.vec.Vec.len x.image.nodes)) packet header =
      ok (.Ok (some (nack, ready)), state'))
    (run : scalar.host.TransitionState.host_trimmed true x node parent packet header old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_trimmed at run
  obtain ⟨r, _, run⟩ := Completion.bound run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  obtain ⟨r, _, run⟩ := Completion.bound run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue _ =>
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  rw [drawn] at read
  cases Completion.same read
  dsimp only at run
  obtain ⟨nodes, is, run⟩ := Completion.bound run
  rw [host, bind_ok] at run
  dsimp only [uncurry] at run
  cases Completion.same is
  rw [replies, bind_ok] at run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  obtain ⟨answers, number⟩ := trimmed_answers _ replies _ _ rfl
  dsimp only at run
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_state_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  cases Completion.same run
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
  exact ⟨nack, u, z, w, answers, .state host (Moved.scalar.host.TransitionState.counts _) rfl number, moved, insert, copy, after⟩

theorem selective_copies {header state index back receiver receiver' put arrival} (may : asks.drop) (drawn : scalar.host.TransitionState.echoed_choice true x packet.id = ok (some value))
    (host : x.host_parts_mut node = ok (.Ok (state, index), back))
    (serves : scalar.selective.find_receiver_mut state.roce_selective packet.flow = ok (some receiver, put))
    (arrives : scalar.selective.arrive receiver.1 packet header = ok (.Ok arrival, receiver')) (wants : arrival.outcome.reply ≠ none)
    (run : scalar.host.TransitionState.host_roce_selective_data_arrival true x node parent packet header old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_roce_selective_data_arrival at run
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  rw [drawn] at read
  cases Completion.same read
  dsimp only at run
  obtain ⟨count, many, run⟩ := Completion.bound run
  obtain ⟨nodes, is, run⟩ := Completion.bound run
  obtain ⟨full, _, run⟩ := Completion.bound run
  obtain ⟨causes, _, run⟩ := Completion.bound run
  rw [host, bind_ok] at run
  dsimp only [uncurry] at run
  rw [serves, bind_ok] at run
  dsimp only [uncurry] at run
  rw [arrives, bind_ok] at run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain rfl : arrival = v := by have := Moved.passed went; cases this; rfl
  dsimp only at run
  obtain ⟨⟨r, pt, pt1, index2, causes1⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v' =>
  dsimp only at run
  obtain ⟨⟨r, counted, i1, i2, i3, b1⟩, answered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨feedback, ready, record⟩ := v
  dsimp only [uncurry] at run
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_parts_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨u', recorded, run⟩ := Completion.bound run
  have moved : SprayMoves parent.key.time_ns asks x u' := by
    cases record with
    | none => cases Completion.same recorded; exact moved
    | some => obtain ⟨_, _, recorded⟩ := Completion.bound recorded; cases Completion.same recorded; exact moved.still rfl rfl
  cases feedback with
  | none => exact absurd (selective_silent _ answered _ _ (Moved.passed went)) wants
  | some feedback =>
  obtain ⟨number, back⟩ := selective_feedback _ answered _ _ _ (Moved.passed went)
  dsimp only at run
  obtain ⟨reply, made, run⟩ := Completion.bound run
  obtain ⟨answers, own⟩ := selective_answers back _ made
  obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
  exact ⟨reply, u', z, w, answers, .parts host many is (own ▸ number), moved, insert, copy,
    Moved.scalar.host.TransitionState.activate_causes w _ silent _ _ _ _ _ _ after rfl _ run⟩

/-- A Swift receiver that replies copies the choice of its packet. -/
theorem swift_copies {header view index back table position receiver put count full} {out : scalar.swift.DataOut} {rest}
    (may : asks.drop) (drawn : scalar.host.TransitionState.echoed_choice true x packet.id = ok (some value))
    (many : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
    (observes : scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq x.observation_mode scalar.ObservationMode.Full = ok full)
    (host : x.host_parts_mut node = ok (.Ok (view, index), back)) (rows : view.swift_receivers = some table)
    (place : scalar.flow_position image.SwiftReceiverState.Insts.Days_executorScalarOfFlow table.receivers packet.flow = ok (some position))
    (row : Slice.index_mut_usize table.receivers position = ok (receiver, put))
    (receives : scalar.swift.receive_data node.id (core.result.Result.unwrap_or count core.num.U64.MAX) parent packet header x.image.stop_time_ns full
      receiver view.received_packets view.next_payload_seq view.sourced_packets (core.option.Option.is_none view.in_service) view.tx_ready_pending =
        ok (.Ok out, rest))
    (wants : out.reply ≠ none)
    (run : scalar.host.TransitionState.host_swift_data_arrival true x node parent packet header old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_swift_data_arrival at run
  obtain ⟨r, _, run⟩ := Completion.bound run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  obtain ⟨ne, _, run⟩ := Completion.bound run
  split at run
  · cases Completion.same run
  dsimp only at run
  rw [many, bind_ok] at run
  obtain ⟨nodes, is, run⟩ := Completion.bound run
  cases Completion.same is
  rw [observes, bind_ok, host, bind_ok] at run
  dsimp only [uncurry] at run
  simp only [rows] at run
  rw [place, bind_ok] at run
  dsimp only at run
  rw [row, bind_ok] at run
  dsimp only [uncurry] at run
  rw [receives, bind_ok] at run
  obtain ⟨receiver', i1, i2, i3, b2⟩ := rest
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  dsimp only at run
  have same' := Moved.scalar.host.TransitionState.host_parts_same _ host
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  have old (b) : scalar.host.TransitionState.echoed_choice true (back b) packet.id =
      scalar.host.TransitionState.echoed_choice true x packet.id := by
    unfold scalar.host.TransitionState.echoed_choice scalar.TransitionState.spray_packet_choice
    rw [(same' b).1, (same' b).2]
  rw [old, drawn] at read
  cases Completion.same read
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_parts_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨records, _, run⟩ := Completion.bound run
  cases made : out.reply with
  | none => exact (wants made).elim
  | some reply =>
  obtain ⟨answers, number⟩ := swift_answers _ receives _ _ rfl made
  simp only [made] at run
  obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
  refine ⟨reply, { u with mechanism_transitions := records }, z, w, answers, .parts host many rfl number, moved.still rfl rfl, insert, copy, after.trans ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns silent s a.2.1) _ run
  have before : SprayMoves parent.key.time_ns silent s s := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk s (parent.key.time_ns) silent

/-- **The call for a data packet copies the choice of this packet to the reply.** -/
theorem arrival_copies {HPCC PORTS : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (replies : Replies false x node parent packet)
    (drawn : scalar.host.TransitionState.echoed_choice true x packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true PORTS x node parent old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  cases replies with
  | tcp kind =>
    simp only [kind] at run
    have run := looked (by unfold Common; rw [kind]; trivial) run
    obtain ⟨r, flowed, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue f =>
    rcases offer_at_host run with took | ⟨-, old', run⟩
    · unfold scalar.host.TransitionState.try_sack_arrival at took
      simp only [kind] at took
      obtain ⟨r, _, took⟩ := Completion.bound took
      obtain ⟨cf, _, took⟩ := Completion.bound took
      cases cf with
      | Break => obtain ⟨_, err, took⟩ := Completion.bound took; cases Completion.same took; exact absurd rfl (Moved.failed err)
      | Continue b =>
      dsimp only at took
      split at took
      case isFalse => cases Completion.same took
      obtain ⟨r, _, took⟩ := Completion.bound took
      obtain ⟨cf, _, took⟩ := Completion.bound took
      cases cf with
      | Break => obtain ⟨_, err, took⟩ := Completion.bound took; cases Completion.same took; exact absurd rfl (Moved.failed err)
      | Continue f' =>
      dsimp only at took
      split at took <;>
      · obtain ⟨⟨r, w, c⟩, sent, took⟩ := Completion.bound took
        dsimp only [uncurry] at took
        obtain ⟨cf, went, took⟩ := Completion.bound took
        cases cf with
        | Break => obtain ⟨_, err, took⟩ := Completion.bound took; cases Completion.same took; exact absurd rfl (Moved.failed err)
        | Continue v =>
        cases Completion.same took
        exact segment_copies may drawn (Moved.passed went ▸ sent)
    obtain ⟨r, profile, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue b =>
    dsimp only at run
    split at run <;> exact segment_copies may drawn run
  | trimmed kind on host answers =>
    dsimp only at run
    rw [ite_eq_left on] at run
    obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue b =>
    rw [Moved.passed went] at first
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at first
    rw [kind] at first
    dsimp only at first
    obtain ⟨⟨r, w', c'⟩, arrived, first⟩ := Completion.bound first
    dsimp only [uncurry] at first
    obtain ⟨cf, went, first⟩ := Completion.bound first
    cases cf with
    | Break => obtain ⟨_, err, first⟩ := Completion.bound first; cases Completion.same first; exact absurd rfl (Moved.failed err)
    | Continue v =>
    rw [Moved.passed went] at arrived
    cases Completion.same first
    cases Completion.same run
    exact trimmed_copies may drawn host answers arrived
  | swift _ on => cases on
  | selective kind on test host serves arrives wants =>
    dsimp only at run
    rw [ite_eq_left on] at run
    obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue b =>
    rw [Moved.passed went] at first
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at first
    rw [kind] at first
    dsimp only at first
    obtain ⟨r, _, first⟩ := Completion.bound first
    obtain ⟨cf, _, first⟩ := Completion.bound first
    cases cf with
    | Break => obtain ⟨_, err, first⟩ := Completion.bound first; cases Completion.same first; exact absurd rfl (Moved.failed err)
    | Continue f =>
    dsimp only at first
    obtain ⟨ne, _, first⟩ := Completion.bound first
    split at first
    · cases Completion.same first
    rw [test, bind_ok] at first
    obtain ⟨cf, went, first⟩ := Completion.bound first
    cases cf with
    | Break => cases Completion.same went
    | Continue has =>
    cases Completion.same went
    dsimp only at first
    rw [ite_eq_left rfl] at first
    · obtain ⟨⟨r, w', c'⟩, arrived, first⟩ := Completion.bound first
      dsimp only [uncurry] at first
      obtain ⟨cf, went, first⟩ := Completion.bound first
      cases cf with
      | Break => obtain ⟨_, err, first⟩ := Completion.bound first; cases Completion.same first; exact absurd rfl (Moved.failed err)
      | Continue v =>
      rw [Moved.passed went] at arrived
      cases Completion.same first
      cases Completion.same run
      exact selective_copies may drawn host serves arrives wants arrived

/-- The same of the call of the dispatcher. -/
theorem dispatch_copies {HPCC SWIFT TRIM_OR_DEPARTURE : Bool} (may : asks.drop) (enters : parent.kind = .RemoteArrival)
    (there : x.packet parent.payload = ok (.Ok packet)) (replies : Replies SWIFT x node parent packet)
    (drawn : scalar.host.TransitionState.echoed_choice true x packet.id = ok (some value))
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM_OR_DEPARTURE).dispatch_into x node .HostRemoteArrival parent old =
      ok (.Ok (), y, children)) : Copied parent.key.time_ns asks node packet value x y := by
  have common : (match packet.kind with
      | .SwiftData _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _
      | .FalconData _ | .FalconAck _ | .FalconNack _ | .FalconExtendedAck _ => False
      | _ => True) →
      Replies false x node parent packet → Copied parent.key.time_ns asks node packet value x y := fun plain replies => by
    obtain ⟨_, _, _, run⟩ := remote_common enters there plain run
    unfold scalar.TransitionState.dispatch_selected at run
    obtain ⟨probe, _, run⟩ := Completion.bound run
    dsimp only at run
    obtain ⟨⟨r', z', c'⟩, arrived, eq⟩ := Completion.bound run
    cases Completion.same eq
    rw [probed] at arrived
    exact arrival_copies may there replies drawn arrived
  cases replies with
  | tcp kind => exact common (by rw [kind]; trivial) (.tcp kind)
  | selective kind on test host serves arrives wants => exact common (by rw [kind]; trivial) (.selective kind on test host serves arrives wants)
  | trimmed kind on host answers => exact common (by rw [kind]; trivial) (.trimmed kind on host answers)
  | swift kind on isHost many observes host rows place row receives wants =>
    subst on
    change Std.bind _ _ = _ at run
    obtain ⟨empty, _, run⟩ := Completion.bound run
    simp only [↓reduceIte] at run
    obtain ⟨⟨r', z, c⟩, run, eq⟩ := Completion.bound run
    cases Completion.same eq
    unfold scalar.TransitionState.dispatch_swift_selected at run
    rw [isHost] at run
    obtain ⟨b, is, run⟩ := Completion.bound run
    cases Completion.same is
    simp only [enters] at run
    rw [there, bind_ok] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases Completion.same went
    simp only [kind] at run
    obtain ⟨probe, _, run⟩ := Completion.bound run
    rw [probed] at run
    exact swift_copies may drawn many observes host rows place row receives wants run

end DispatchProof.OnSpec
