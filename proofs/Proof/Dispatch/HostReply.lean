import Proof.Dispatch.TcpSend
import Proof.Dispatch.ArrivalRecord

/-! # The two shared steps of an arrival at a host, on the shipped code

Every branch of `host_remote_arrival` (`executor/src/scalar/host.rs`) ends its
packet with `deliver`. Every branch that answers uses `send_reply`. `delivered`
and `replied` say what one successful call of each does. Per-packet spraying may
be on or off. -/

namespace DispatchProof.HostReply

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Recording an arrival changes the observation fields of `Recorded`, and `arrivals`. -/
def Noted (x y : Rust) : Prop := ∃ arrivals, Recorded { x with arrivals := arrivals } y

theorem Noted.of {x y : Rust} (h : Recorded x y) : Noted x y := ⟨x.arrivals, h⟩

theorem Noted.packets {x y : Rust} (h : Noted x y) : y.packets = x.packets := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl

/-- The end of an arrival record: the counts, and in full mode the row. -/
private theorem arrived {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {disposition : scalar.ArrivalDisposition}
    {status : core.result.Result Unit scalar.ExecutionError}
    (ends : disposition = .Delivered ∨ disposition = .Feedback)
    (run : scalar.record.arrived sink x node packet key disposition = ok (status, y)) : Noted x y := by
  unfold scalar.record.arrived at run
  obtain ⟨z, push, run⟩ := bound run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.arrived] at push
  obtain ⟨rows, _, push⟩ := bound push
  cases same push
  rcases ends with rfl | rfl <;> (cases same run; exact ⟨rows, .refl _⟩)

/-- **Recording a delivery or feedback** touches only the observations. -/
theorem noted {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {disposition : scalar.ArrivalDisposition}
    {status : core.result.Result Unit scalar.ExecutionError}
    (ends : disposition = .Delivered ∨ disposition = .Feedback)
    (run : scalar.record.arrival sink x node packet key disposition = ok (status, y)) : Noted x y := by
  obtain ⟨w, ⟨_, _, _, _, rfl⟩, rfl | ⟨_, last⟩⟩ := arrival_recorded run
  · exact .of ⟨_, _, _, _, rfl⟩
  · obtain ⟨rows, _, _, _, _, rfl⟩ := arrived ends last
    exact ⟨rows, _, _, _, _, rfl⟩

/-- `y` is `x` after records, with other packets and path choices. Its hosts are those of `x`. -/
def Settled (x y : Rust) : Prop :=
  ∃ z, Noted x z ∧ ∃ packets choices, y = { z with packets := packets, spray := choices }

theorem Settled.hosts {x y : Rust} (h : Settled x y) : y.hosts = x.hosts := by
  obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := h; rfl

/-- **The arriving packet ends here** (`deliver`). It is recorded and becomes
    terminal. The store drops it unless a transmitter still holds it. With
    spraying, a dropped packet loses its path choice, and no other packet does. -/
theorem delivered {SPRAY : Bool} {x y : Rust} {node : event.NodeId} {parent : event.Event}
    {packet : image.PacketDescriptor} {disposition : scalar.ArrivalDisposition}
    (ends : disposition = .Delivered ∨ disposition = .Feedback) (inv : Inv x.packets)
    (run : scalar.host.TransitionState.deliver SPRAY x node parent packet disposition =
      ok (.Ok (), y)) :
    Settled x y ∧ Inv y.packets ∧
      StoreSpec.drop (entries x) packet.id.val false = .ok (entries y) ∧
      KeepsPaths x y := by
  unfold scalar.host.TransitionState.deliver at run
  obtain ⟨⟨r, z⟩, log, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have log := noted ends log
  have sprayed : z.spray = x.spray ∧ z.image = x.image := by obtain ⟨_, _, _, _, _, rfl⟩ := log; exact ⟨rfl, rfl⟩
  -- The store's step does not depend on spraying.
  have split : ∃ w, scalar.TransitionState.mark_terminal_mode false z packet.id = ok (.Ok (), w) ∧
      (Inv w.packets → KeepsPaths w y) ∧ ∃ choices, y = { w with spray := choices } := by
    unfold scalar.TransitionState.mark_terminal_mode at run ⊢
    obtain ⟨⟨r, w⟩, mark, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine ⟨w, by simp [mark], ?_⟩
    cases SPRAY with
    | false => cases same run; exact ⟨fun _ => .of rfl rfl, _, rfl⟩
    | true =>
    simp only [ite_true] at run
    obtain ⟨o, look, run⟩ := bound (m := packet_store.PacketStore.get _ _ _ _) run
    cases gone : core.option.Option.is_none o with
    | false => simp only [gone] at run; cases same run; exact ⟨fun _ => .of rfl rfl, _, rfl⟩
    | true =>
    simp only [gone, ite_true] at run
    obtain ⟨v, drop, run⟩ := bound run
    cases same run
    exact dropped look gone drop
  obtain ⟨w, mark, keeps, choices, rfl⟩ := split
  obtain ⟨⟨ps, rfl⟩, inv', step⟩ := SourceTick.retired (log.packets ▸ inv) mark
  refine ⟨⟨z, log, ps, choices, rfl⟩, inv', ?_,
    (keeps inv').around sprayed.2 sprayed.1 rfl rfl rfl⟩
  simpa only [entries, log.packets] using step

/-- **The end of a packet saves no length**: what stays in the store keeps its saved length. -/
theorem delivered_saved {SPRAY : Bool} {x y : Rust} {node : event.NodeId} {parent : event.Event}
    {packet : image.PacketDescriptor} {disposition : scalar.ArrivalDisposition}
    (ends : disposition = .Delivered ∨ disposition = .Feedback) (inv : Inv x.packets)
    (run : scalar.host.TransitionState.deliver SPRAY x node parent packet disposition = ok (.Ok (), y)) :
    ∀ p, entries y p ≠ none → SwitchArm.saved y.packets p = SwitchArm.saved x.packets p := by
  unfold scalar.host.TransitionState.deliver at run
  obtain ⟨⟨r, z⟩, log, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have log := noted ends log
  have split : ∃ w, scalar.TransitionState.mark_terminal_mode false z packet.id = ok (.Ok (), w) ∧ w.packets = y.packets := by
    unfold scalar.TransitionState.mark_terminal_mode at run ⊢
    obtain ⟨⟨r, w⟩, mark, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine ⟨w, by simp [mark], ?_⟩
    cases SPRAY with
    | false => cases same run; rfl
    | true =>
    simp only [ite_true] at run
    obtain ⟨o, look, run⟩ := bound (m := packet_store.PacketStore.get _ _ _ _) run
    cases gone : core.option.Option.is_none o with
    | false => simp only [gone] at run; cases same run; rfl
    | true =>
    simp only [gone, ite_true] at run
    obtain ⟨v, drop, run⟩ := bound run
    cases same run
    obtain ⟨_, eq⟩ := (dropped look gone drop).2
    rw [eq]
  obtain ⟨w, mark, same'⟩ := split
  intro p held
  have := SourceTick.retired_saved (log.packets ▸ inv) mark p (by simpa only [entries, same'] using held)
  rwa [same', log.packets] at this

/-- **An answer joins the queue** (`send_reply`). The packet enters the store with
    this instant as its source time and waits at its place in the source order. If
    the transmitter is idle, its `TxReady` is sent. A sprayed answer takes the
    path choice that it echoes. -/
theorem replied {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {reply : image.PacketDescriptor} {echoed : Option U32} {ready : Bool} {before out : Children}
    {t : scalar.HostTables} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (inv : Inv x.packets)
    (run : scalar.host.TransitionState.send_reply SPRAY x node parent reply echoed ready before =
      ok (.Ok (), y, out)) :
    ∃ h q seq w, t.states.val[node.state_slot.val]? = some h ∧
      entries x reply.id.val = none ∧ Inv y.packets ∧
      entries y = (entries x).put reply.id.val ⟨reply, some parent.key.time_ns.val, ⟨0, false⟩⟩ ∧
      q.contents = placed (fun p => StoreProof.storeView y.packets p.val) reply parent.key.time_ns
        h.queue.contents ∧
      Settled x w ∧ Rehosted w y t node.state_slot.val { h with queue := q, next_origin_seq := seq } ∧
      (if ready then
        scalar.switch.ChildEmission.emit ⟨node.id, .TxReady, reply.id, parent.key.time_ns⟩ node.id
          h.next_origin_seq parent before = ok (.Ok (), seq, out)
      else seq = h.next_origin_seq ∧ out = before) := by
  unfold scalar.host.TransitionState.send_reply at run
  obtain ⟨⟨r, v⟩, enter, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨absent, ⟨ps, rfl⟩, inv', table'⟩ := entered inv enter
  obtain ⟨⟨w, reply'⟩, choose, run⟩ := bound run
  have chosen : reply' = reply ∧ ∃ choices, w = { x with packets := ps, spray := choices } := by
    split at choose
    · cases echoed with
      | none => cases same choose; exact ⟨rfl, _, rfl⟩
      | some choice =>
        obtain ⟨w', install, choose⟩ := bound choose
        cases same choose
        refine ⟨rfl, ?_⟩
        unfold scalar.TransitionState.install_spray_choice at install
        dsimp only at install
        cases kind : x.spray with
        | none => simp only [kind] at install; cases same install; exact ⟨_, rfl⟩
        | some spray =>
          simp only [kind] at install
          obtain ⟨⟨_, _⟩, _, install⟩ := bound install
          cases same install; exact ⟨_, rfl⟩
    · cases same choose; exact ⟨rfl, _, rfl⟩
  obtain ⟨rfl, choices, rfl⟩ := chosen
  obtain ⟨⟨r1, l⟩, log, run⟩ := bound run
  have kept := SourceTick.recorded log
  cases r1 with
  | Err e => simp at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  have whole' : l.local_node = none := by obtain ⟨_, _, _, _, rfl⟩ := kept; exact whole
  have table2 : tableOf l.hosts = some t := by obtain ⟨_, _, _, _, rfl⟩ := kept; exact table
  have packets : l.packets = ps := kept.packets
  have settled : Settled x l := by
    obtain ⟨_, _, _, _, rfl⟩ := kept
    exact ⟨_, ⟨x.arrivals, _, _, _, _, rfl⟩, ps, choices, rfl⟩
  obtain ⟨⟨r2, back⟩, port, run⟩ := bound run
  cases r2 with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨h, hostAt, rfl, put⟩ := port_viewed whole' table2 port
  obtain ⟨q, wait, run⟩ := bound run
  have order := SourceTick.enqueued (packets := l.packets) (packets ▸ TcpSend.reads_of inv') wait
  have rest : ∀ {seq}, y = back (.Ok ({ portOf h l.packets with queue := q, next_origin_seq := seq },
      h.sourced_packets)) → y.packets = l.packets := by
    rintro seq rfl
    obtain ⟨_, eq, _⟩ := put { portOf h l.packets with queue := q, next_origin_seq := seq } h.sourced_packets
    rw [eq]
  cases ready with
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨r3, seq, all⟩, send, run⟩ := bound run
    cases same run
    have eq := rest rfl
    exact ⟨h, q, seq, l, hostAt, absent, by rw [eq, packets]; exact inv',
      (congrArg (StoreProof.specOf StoreProof.storeView) (eq.trans packets)).trans table', by rw [order, eq]; rfl,
      settled, put _ _, send⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    cases same run
    have eq := rest (seq := h.next_origin_seq) rfl
    exact ⟨h, q, h.next_origin_seq, l, hostAt, absent, by rw [eq, packets]; exact inv',
      (congrArg (StoreProof.specOf StoreProof.storeView) (eq.trans packets)).trans table', by rw [order, eq]; rfl,
      settled, put _ _, rfl, rfl⟩

end DispatchProof.HostReply
