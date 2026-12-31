import Proof.Accept.OptionRows
import Proof.Accept.SenderRows
import Proof.Accept.BbrInitial
import Proof.Accept.Readers

/-! # What the validator says about the senders with BBR

`BbrRows` lists the calls of `validate::bbr::sender` ([bbr.rs](../../../executor/src/validate/bbr.rs)) for each row of BBR in the image. The
function that makes the calls is not extracted. The comparison of the counted rows with the BBR rows of all hosts (`listed` in `validate.rs`)
is the reason why each row has its TCP sender at the same host.

* `BbrRows.boards`: the row and the scoreboard of each sender with BBR agree with its generator.
* `BbrRows.ticking`: each row names the packet of its departure events, and each such packet is named by the row of its flow.
-/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start

variable {im : Image}

/-- **The extracted checks of `bbr::sender` accepted the sender `g`** with the generator `t`, the scoreboard `b` and the row `row`. `owner` is
    the host. `ticks` are the first two times of its departure events (`pacing_counts`, then `take(2)`). -/
structure BbrRow (im : Image) (owner : event.NodeId) (g : image.FlowGeneratorState) (t : image.TcpGenerator) (b : sack.SackSender) (row : sack.bbr.BbrSender) : Prop where
  accepted : bbr.accept t.mss_bytes t.total_bytes row.initial_rtt_ns = ok (.Ok ())
  joined : validate.bbr.joined t b = ok true
  fresh : t.next_sequence = 0#u64 → validate.bbr.fresh t b row = ok true
  token : ∃ q ∈ im.initial_packets.val, q.id = row.token ∧ validate.bbr.token g.flow q = ok true
  rearmable : validate.bbr.rearmable t row.token = ok true
  whole : validate.bbr.whole t = ok true
  /-- The match on `active_packet` in `validate.rs`: the packet of the timer of a sender that waits is no token of departure events. -/
  apart : ∀ timer, t.active_timer = some timer → g.next_emission.status = .Blocked → ∀ q ∈ im.initial_packets.val, q.id = timer.attempt → q.kind ≠ .TcpPacingTimer
  departs : ∃ ticks : Slice U64, validate.bbr.departs t b row g.next_emission.status ticks = ok (.Ok ()) ∧ ∃ all : List U64,
    all.Perm ((im.initial_events.val.filter fun e => decide (e.kind = .PacingTimer ∧ e.target = owner ∧ e.payload = row.token)).map (·.key.time_ns)) ∧
      ticks.val = all.take 2

/-- `bbr::answers`: the packet is an ACK of TCP. -/
def TcpAnswer : image.PacketKind → Prop
  | .TcpAck _ | .TcpSackAck _ => True
  | _ => False

/-- **The rows of all senders with BBR.** `silent` and `entering` are read from the text of `sack::validate` and `validate_generators`, which are not
    extracted. -/
structure BbrRows (im : Image) : Prop where
  /-- Each row belongs to a TCP sender of the same host, and `bbr::sender` accepted it. -/
  senders : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ rows host, HostArm.scores s.tcp_receivers = some rows →
    rows.bbr = some host → ∀ e ∈ host.senders.entries, ∃ g ∈ s.generators.val, g.flow = e.1 ∧ ∃ t b, g.kind = .Tcp t ∧ (e.1, b) ∈ rows.senders.entries ∧
      BbrRow im d.id g t b e.2
  /-- A `BTreeMap` has each key once. -/
  keys : ∀ s ∈ im.host_states.val, ∀ rows host, HostArm.scores s.tcp_receivers = some rows → rows.bbr = some host → (host.senders.entries.map Prod.fst).Nodup
  /-- **Before the first packet of a flow** (`next_sequence == 0`) its target has the two rows of the flow, and `bbr::unsent` accepted them: nothing
      has arrived, and the image has no ACK of the flow. -/
  silent : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, HostArm.WithBbr (HostArm.scores s.tcp_receivers) g.flow → ∀ t, g.kind = .Tcp t →
    t.next_sequence = 0#u64 → ∀ f, HostArm.flowOf im g.flow = some f → ∃ n ∈ im.nodes.val, n.id = f.target ∧ ∃ u, im.host_states.val[n.state_slot.val]? = some u ∧
      ∃ table held, u.tcp_receivers = .WithSack table ∧ (g.flow, held) ∈ table.receivers.entries ∧ ∃ rx ∈ table.rows.val, rx.flow = g.flow ∧
        ∃ ack, validate.bbr.unsent rx.next_expected_sequence held ack = ok (.Ok ()) ∧
          (ack = false → ∀ q ∈ im.initial_packets.val, q.flow = g.flow → ¬TcpAnswer q.kind)
  /-- The first packet of a sender that starts at once has its event (`matching_events != 1`). -/
  entering : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, HostArm.WithBbr (HostArm.scores s.tcp_receivers) g.flow → g.next_emission.status = .Scheduled →
    ∃ e ∈ im.initial_events.val, e.kind = .PacketArrival ∧ e.payload = g.next_emission.payload

private theorem without {o : HostArm.Scores} {flow : event.FlowId} (none' : ∀ rows, o = some rows → rows.bbr = none) : ¬HostArm.WithBbr o flow := by
  rw [HostArm.paced_row]
  rintro ⟨t, host, _, is, on, _⟩
  exact nomatch (none' t is).symm.trans on

/-- An image without BBR. -/
theorem BbrRows.off (none' : ∀ s ∈ im.host_states.val, ∀ rows, HostArm.scores s.tcp_receivers = some rows → rows.bbr = none) : BbrRows im where
  keys s ms rows host is on := nomatch (none' s ms rows is).symm.trans on
  senders d md _ s at' rows host is on := nomatch (none' s (List.mem_of_getElem? at') rows is).symm.trans on
  silent s ms g _ on := (without (none' s ms) on).elim
  entering s ms g _ on := (without (none' s ms) on).elim

/-! ## What the single checks say -/

theorem token_spec {flow : event.FlowId} {q : Packet} (run : validate.bbr.token flow q = ok true) :
    q.flow = flow ∧ q.kind = .TcpPacingTimer ∧ q.size_bytes.val = 0 ∧ q.ecn_marked = false := by
  unfold validate.bbr.token at run
  obtain ⟨b, one, run⟩ := bound run
  cases b with
  | false => cases same run
  | true =>
  simp only [↓reduceIte] at run
  obtain ⟨b, two, run⟩ := bound run
  cases b with
  | false => cases same run
  | true =>
  simp only [↓reduceIte] at run
  split at run
  · rename_i none'
    refine ⟨by simpa [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] using one, ?_, by rw [none']; rfl, by simpa using run⟩
    cases kind : q.kind <;> rw [kind] at two <;> first | rfl | cases same two
  · cases same run

/-- A flow that `bbr::unsent` accepted has no data at its receiver. -/
theorem unsent_spec {edge : U64} {held : sack.SackReceiver} {ack : Bool} (run : validate.bbr.unsent edge held ack = ok (.Ok ())) :
    edge.val = 0 ∧ held.sorted.len.val = 0 ∧ ack = false := by
  unfold validate.bbr.unsent sack.ring.RangeRing.is_empty at run
  split at run
  · cases same run
  · rename_i first
    simp only [bind_ok] at run
    split at run
    · rename_i second
      split at run
      · cases same run
      · rename_i third
        exact ⟨by simpa using first, by simpa using congrArg UScalar.val (of_decide_eq_true second), by simpa using third⟩
    · cases same run

theorem joined_spec {t : image.TcpGenerator} {b : sack.SackSender} (run : validate.bbr.joined t b = ok true) :
    (∃ r, t.control = .Reno r) ∧ b.limited.val = 0 := by
  unfold validate.bbr.joined at run
  cases kind : t.control with
  | Reno r => simp only [kind, bind_ok, ↓reduceIte] at run; exact ⟨⟨r, rfl⟩, by simpa using congrArg UScalar.val (of_decide_eq_true (same run) : b.limited = 0#u64)⟩
  | Cubic r => simp [kind] at run
  | Dctcp r w => simp [kind] at run

theorem whole_spec {t : image.TcpGenerator} (mss : 0 < t.mss_bytes.val) (run : validate.bbr.whole t = ok true) :
    BbrProof.Edge t.mss_bytes.val t.total_bytes.val t.next_sequence.val := by
  unfold validate.bbr.whole at run
  split at run
  · rename_i all; exact .inr (congrArg UScalar.val all)
  · obtain ⟨r, rem, run⟩ := bound run
    obtain ⟨r', rem', rest⟩ := Protocols.success (UScalar.rem_spec t.next_sequence (y := t.mss_bytes) (by omega))
    cases same (rem.symm.trans rem')
    have zero : r = 0#u64 := by simpa using run
    exact .inl (Nat.dvd_of_mod_eq_zero (by rw [← rest, zero]; rfl))

/-! ## The premises of a run -/

private theorem place {α : Type} {v : alloc.vec.Vec α} {i : Usize} (inside : ¬i ≥ alloc.vec.Vec.len v) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x ∧ v.val[i.val]? = some x := by
  have low : i.val < v.val.length := by simpa [UScalar.le_equiv] using inside
  refine ⟨v.val[i.val], ?_, List.getElem?_eq_getElem low⟩
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem low]

/-- **The host with the row of a flow** (`SimulationImage::bbr_sender`). -/
theorem bbr_sender_spec {flow : event.FlowId} {row : sack.bbr.BbrSender} (run : im.bbr_sender flow = ok (some row)) :
    ∃ s ∈ im.host_states.val, ∃ rows host, HostArm.scores s.tcp_receivers = some rows ∧ rows.bbr = some host ∧ (flow, row) ∈ host.senders.entries := by
  unfold image.SimulationImage.bbr_sender at run
  simp only [lift, bind_ok] at run
  split at run
  · cases same run
  obtain ⟨f, there, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨d, _, run⟩ := bound run
  split at run
  · cases same run
  rename_i inside
  obtain ⟨s, read, at'⟩ := place inside
  rw [read, bind_ok] at run
  obtain ⟨o, table, run⟩ := bound run
  refine ⟨s, List.mem_of_getElem? at', ?_⟩
  cases mode : s.tcp_receivers with
  | Plain _ => simp only [mode, image.TcpReceivers.sack, ok.injEq] at table; subst table; cases same run
  | WithSack rows =>
    simp only [mode, image.TcpReceivers.sack, ok.injEq] at table; subst table
    unfold image.SackHost.bbr_sender at run
    dsimp only at run
    cases bbr : rows.bbr with
    | none => rw [bbr] at run; cases same run
    | some b =>
      rw [bbr] at run
      have found : some row = (b.senders.entries.find? fun e => e.1 = flow).map (·.2) := same (run.symm.trans (HostArm.find_flow _ _))
      obtain ⟨⟨f', row'⟩, look, eq⟩ := Option.map_eq_some_iff.mp found.symm
      obtain rfl : f' = flow := by simpa using List.find?_some look
      cases eq
      exact ⟨_, b, rfl, bbr, List.mem_of_find?_eq_some look⟩

private theorem ticker {o : HostArm.Scores} {e : event.FlowId × event.PayloadId} (mem : e ∈ HostArm.tickersOf o) :
    ∃ rows host row, o = some rows ∧ rows.bbr = some host ∧ (e.1, row) ∈ host.senders.entries ∧ row.token = e.2 := by
  cases o with
  | none => cases mem
  | some rows =>
    cases bbr : rows.bbr with
    | none => simp [HostArm.tickersOf, bbr] at mem
    | some host =>
      simp only [HostArm.tickersOf, Option.bind_some, bbr, Option.map_some, Option.getD_some, List.mem_map] at mem
      obtain ⟨⟨f, row⟩, inside, rfl⟩ := mem
      exact ⟨rows, host, row, rfl, bbr, inside, rfl⟩

private theorem listed {rows : HostArm.SenderTables} {host : image.BbrHost} {flow : event.FlowId} {row : sack.bbr.BbrSender} (bbr : rows.bbr = some host)
    (mem : (flow, row) ∈ host.senders.entries) : (flow, row.token) ∈ HostArm.tickersOf (some rows) := by
  simp only [HostArm.tickersOf, Option.bind_some, bbr, Option.map_some, Option.getD_some]
  exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- The sender of a row (`SimulationImage::bbr_sender`), at the host with the row. -/
theorem BbrRows.owner (B : BbrRows im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) {flow : event.FlowId} {row : sack.bbr.BbrSender}
    (run : im.bbr_sender flow = ok (some row)) : ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ t b d,
      g.kind = .Tcp t ∧ BbrRow im d g t b row := by
  obtain ⟨s, ms, rows, table, is, on, mem⟩ := bbr_sender_spec run
  obtain ⟨d, md, host, at'⟩ := host_of hosts ms
  obtain ⟨g, mg, flow, t, b, kind, _, checked⟩ := B.senders d md host s at' rows table is on _ mem
  exact ⟨s, ms, g, mg, flow, t, b, d.id, kind, checked⟩

/-- A token of departure events is no attempt of the sender that waits for the answer to it. -/
theorem BbrRow.unclaimed {owner : event.NodeId} {g : image.FlowGeneratorState} {t : image.TcpGenerator} {b : sack.SackSender} {row : sack.bbr.BbrSender}
    (R : BbrRow im owner g t b row) {e : image.TcpTimerState} (active : t.active_timer = some e) (status : g.next_emission.status = .Blocked)
    {q : Packet} (mq : q ∈ im.initial_packets.val) (kind : q.kind = .TcpPacingTimer) (token : row.token = q.id) : e.attempt ≠ q.id ∧ t.last_attempt ≠ q.id := by
  refine ⟨fun is => R.apart e active status q mq is.symm kind, fun is => ?_⟩
  have run := R.rearmable
  unfold validate.bbr.rearmable at run
  simp [active, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.PayloadId.Insts.CoreCmpPartialEqPayloadId, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, is, token] at run

/-- **Each row names the packet of its departure events, and each such packet is named by the row of its flow.** `owned` is the check of
    `validate_packets_and_derive_delays` that a token has an owner. -/
theorem BbrRows.ticking (B : BbrRows im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (lone : Start.Lone im)
    (owned : ∀ d ∈ im.initial_packets.val, d.kind = .TcpPacingTimer → ∃ row, im.bbr_sender d.flow = ok (some row) ∧ row.token = d.id) : Start.Ticking im where
  named s ms e me := by
    obtain ⟨d, md, host, at'⟩ := host_of hosts ms
    obtain ⟨rows, table, row, is, on, mem, token⟩ := ticker me
    obtain ⟨g, mg, flow, t, b, kind, board, checked⟩ := B.senders d md host s at' rows table is on _ mem
    obtain ⟨q, mq, id, run⟩ := checked.token
    obtain ⟨own, kind, _⟩ := token_spec run
    exact ⟨q, mq, id.trans token, own.trans flow, kind⟩
  owners q mq kind s ms g mg flow := by
    obtain ⟨row, run, token⟩ := owned q mq kind
    obtain ⟨s', ms', rows, table, is, on, mem⟩ := bbr_sender_spec run
    obtain ⟨d, md, host, at'⟩ := host_of hosts ms'
    obtain ⟨g', mg', flow', _⟩ := B.senders d md host s' at' rows table is on _ mem
    obtain ⟨rfl, _⟩ := sender_once lone ms ms' mg mg' (flow.trans flow'.symm)
    rw [is, ← token]
    exact listed on mem

/-- **The row and the scoreboard of each sender with BBR agree with its generator** (`Boarded`). `settled` says that a sender without a timer
    has nothing in flight, `asked` is the check of the counters and `boards` the one of the scoreboards. -/
theorem BbrRows.boards (B : BbrRows im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (S : Sacked im)
    (good : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, TcpProof.Host.Good g) (lone : Start.Lone im)
    (settled : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t → (g.next_emission.status = .Scheduled → t.next_sequence = 0#u64) →
      t.active_timer = none → t.next_sequence.val ≠ 0 → t.bytes_in_flight.val = 0) :
    ∀ s ∈ im.host_states.val, HostArm.Boarded s.generators.val (HostArm.scores s.tcp_receivers) := by
  intro s ms rows is
  obtain ⟨d, md, host, at'⟩ := host_of hosts ms
  obtain ⟨table, mode, rfl⟩ := HostArm.scores_table.mp is
  obtain ⟨alone, agree⟩ := S.boards good s ms table mode
  refine ⟨alone, agree, fun rows on => ⟨B.keys s ms _ rows is on, fun g mg t row kind mem => ?_⟩⟩
  obtain ⟨g', mg', flow, t', b, kind', board, checked⟩ := B.senders d md host s at' _ rows is on _ mem
  obtain ⟨_, rfl⟩ := sender_once lone ms ms mg' mg flow
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind'.symm.trans kind)
  have valid := good s ms g' mg _ kind
  obtain ⟨_, _, _, start⟩ := SackRows.scoreboard (S.senders s ms table mode g' mg _ b kind board) valid.sent (SackHosts.ready valid.control.1)
    (SackHosts.mss valid.control.2.1) none
  obtain ⟨⟨r, reno⟩, limited⟩ := joined_spec checked.joined
  have unsent : t'.next_sequence.val = 0 → t'.bytes_in_flight.val = 0 := fun zero => by have := valid.flight; omega
  refine ⟨b, board, ⟨fun tm => ?_, ⟨r, reno, ?_⟩, limited, whole_spec valid.mss checked.whole⟩, fun none' => ?_, fun on => unsent (congrArg UScalar.val (start on))⟩
  · exact (SackRows.scoreboard (S.senders s ms table mode g' mg _ b kind board) valid.sent (SackHosts.ready valid.control.1)
      (SackHosts.mss valid.control.2.1) tm).1
  · have := valid.control
    rw [reno] at this
    exact this.2.2
  · by_cases zero : t'.next_sequence.val = 0
    · exact unsent zero
    · exact settled s ms g' mg _ kind start none' zero

end DispatchProof.Accept
