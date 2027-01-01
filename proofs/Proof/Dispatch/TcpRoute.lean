import Proof.Dispatch.ArrivalRoute
import Proof.Tcp.Arrival

/-! # How `host_remote_arrival` reaches the two TCP handlers

The per-flow lookup selects SACK even for a plain ACK. A miss continues to
the TCP profile check for the destination of the segment or the source of
the ACK. Both data paths use the flow's DCTCP bit. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The profile check names the endpoint of the flow and gives its DCTCP flag. -/
private theorem profiled {node endpoint : event.NodeId} {flow : event.FlowId} {dctcp echo : Bool}
    (run : scalar.tcp.arrival_profile node endpoint flow dctcp = ok (.Ok echo)) : node = endpoint ∧ echo = dctcp := by
  rw [TcpProof.Host.arrival_profile] at run
  split at run
  · rename_i eq; cases same run; exact ⟨eq, rfl⟩
  · simp at run


/-- A host without a SACK table has no SACK sender or receiver. -/
theorem sack_absent {x : Rust} {node : image.NodeDescriptor}
    (off : scalar.sack.TransitionState.sack_host x node = ok (.Ok false))
    (flow : event.FlowId) (sender : Bool) :
    scalar.sack.TransitionState.sack_endpoint x node flow sender = ok (.Ok false) := by
  unfold scalar.sack.TransitionState.sack_host at off
  unfold scalar.sack.TransitionState.sack_endpoint
  obtain ⟨host, read, off⟩ := bound off
  rw [read, bind_ok]
  cases host with
  | Err _ => simp at off
  | Ok h =>
    cases rows : h.tcp_receivers <;>
      simp [rows, image.TcpReceivers.sack, core.option.Option.is_some] at off ⊢

/-- A call that completes one of the SACK handlers returns true. -/
private theorem handled {call : ArrivalResult Unit} {y : Rust} {out : Children} {hit : Bool}
    (run : (do
      let (r, w, mid) ← call
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => ok (core.result.Result.Ok true, w, mid)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame scalar.ExecutionError) residual
        ok (err, w, mid)) = ok (.Ok hit, y, out)) :
    hit = true ∧ call = ok (.Ok (), y, out) := by
  obtain ⟨⟨r, w, mid⟩, called, rest⟩ := bound run
  rcases r with _|err
  · simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    cases same rest
    exact ⟨rfl, called⟩
  · simp at rest

/-- The result of the SACK probe is exactly the lookup for this packet's role.
A miss leaves both the host and the event buffer unchanged. -/
theorem sack_probe {SPRAY sender hit : Bool} {x y : Rust} {node : image.NodeDescriptor}
    {a : Raw} {p : image.PacketDescriptor} {blank out : Children}
    (kind : sackRole p.kind = some sender)
    (run : scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok hit, y, out)) :
    scalar.sack.TransitionState.sack_endpoint x node p.flow sender = ok (.Ok hit) ∧
      (hit = false → y = x ∧ out = blank) := by
  unfold scalar.host.TransitionState.try_sack_arrival at run
  cases tag : p.kind <;> rw [tag] at kind run <;> try (cases kind; done)
  all_goals
    cases kind
    arrival_read found lookup at run
    cases found
    · simp only [Bool.false_eq_true, ite_false] at run
      cases same run
      exact ⟨lookup, fun _ => ⟨rfl, rfl⟩⟩
    · suffices hit = true by subst hit; exact ⟨lookup, nofun⟩
      simp only [ite_true] at run
      try arrival_read flow read at run
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at run
      split at run <;>
        repeat' first
        | exact (handled run).1
        | exact run.1
        | obtain ⟨⟨r, w⟩, _, run⟩ := bound run
          cases r <;> simp [uncurry] at run
        | obtain ⟨r, _, run⟩ := bound run
          rcases r with (_ | _) | _ <;> simp [uncurry] at run

/-- The host and per-flow tests together choose ordinary TCP precisely on a miss. -/
theorem ordinary_tcp {SPRAY sender enabled : Bool} {x w : Rust} {node : image.NodeDescriptor}
    {a : Raw} {p : image.PacketDescriptor} {blank mid : Children}
    (kind : sackRole p.kind = some sender)
    (host : scalar.sack.TransitionState.sack_host x node = ok (.Ok enabled))
    (tried : (enabled = false ∧ w = x ∧ mid = blank) ∨ (enabled = true ∧
      scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok false, w, mid))) :
    scalar.sack.TransitionState.sack_endpoint x node p.flow sender = ok (.Ok false) ∧ w = x ∧ mid = blank := by
  rcases tried with ⟨rfl, back⟩ | ⟨_, run⟩
  · exact ⟨sack_absent host _ _, back⟩
  · obtain ⟨miss, back⟩ := sack_probe kind run
    exact ⟨miss, back rfl⟩

/-- Data at a SACK receiver uses the same DCTCP bit and enables SACK. -/
theorem sack_data {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {p : image.PacketDescriptor} {header : image.TcpDataHeader} {flow : image.FlowDescriptor}
    {blank out : Children} (kind : p.kind = .TcpData header)
    (look : scalar.image_flow x.image p.flow = ok (.Ok flow))
    (run : scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok true, y, out)) :
    scalar.host.TransitionState.tcp_data_with SPRAY flow.dctcp true x node a p header blank =
      ok (.Ok (), y, out) := by
  have found := (sack_probe (sender := false) (by rw [kind]; rfl) run).1
  unfold scalar.host.TransitionState.try_sack_arrival at run
  simp only [kind, found, scalar.TransitionState.flow, look, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ite_true] at run
  cases flag : flow.dctcp <;> simp only [flag, Bool.false_eq_true, ite_false, ite_true] at run <;>
    exact (handled run).2

/-- A TCP arrival skips selective RoCE and looks up its flow before the SACK test. -/
local macro "tcp_lookup " store:ident stored:ident kind:ident run:ident sender:term:max last:ident : tactic => `(tactic| (
  unfold scalar.host.TransitionState.host_remote_arrival at $run:ident
  arrival_read packet read at $run:ident
  obtain ⟨entry, stored', got⟩ := packet_read $store read
  subst packet
  have eq := Option.some.inj (stored'.symm.trans $stored)
  subst entry
  obtain hit | ⟨w, mid, tested, more⟩ := probe $run
  · simp [scalar.host.TransitionState.host_remote_arrival_maybe_selective, $kind:ident] at hit
  obtain ⟨back, sameOut⟩ := bypass tested (fun _ => by
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
    rw [$kind:ident])
  subst w mid
  arrival_read flow look at more
  arrival_read enabled host at more
  unfold scalar.TransitionState.flow at look
  refine ⟨flow, look, ?_⟩
  obtain ⟨_, sack⟩ | ⟨w, mid, tried, $last:ident⟩ := probe more
  · left
    exact ⟨(sack_probe (sender := $sender) (by rw [$kind:ident]; rfl) sack).1, sack⟩
  right
  obtain ⟨miss, back', sameOut'⟩ := ordinary_tcp (sender := $sender) (by rw [$kind:ident]; rfl) host tried
  refine ⟨miss, ?_⟩
  subst w mid
  simp only [$kind:ident] at $last:ident))

local macro "tcp_profile " last:ident : tactic => `(tactic| (
  obtain ⟨r, profile, onward⟩ := bound $last
  cases r with
  | Err _ => simp at onward
  | Ok echo =>
    obtain ⟨here, same'⟩ := profiled profile
    refine ⟨here, ?_⟩
    rw [← same']
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at onward
    split at onward
    · rename_i on; rw [on]; exact onward
    · rename_i off; rw [Bool.eq_false_iff.mpr off]; exact onward))

/-- **A TCP segment runs the data handler selected by its receiver.** -/
theorem tcp_data_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.TcpDataHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpData header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out)) :
    ∃ flow, scalar.image_flow x.image e.descriptor.flow = ok (.Ok flow) ∧
      ((scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow false = ok (.Ok true) ∧
        scalar.host.TransitionState.try_sack_arrival SPRAY x node a e.descriptor blank = ok (.Ok true, y, out)) ∨
       (scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow false = ok (.Ok false) ∧
        node.id = flow.target ∧
        scalar.host.TransitionState.host_tcp_data_arrival SPRAY flow.dctcp x node a e.descriptor header blank =
          ok (.Ok (), y, out))) := by
  tcp_lookup store stored kind run false last
  tcp_profile last

/-- **A plain ACK can reach either TCP sender implementation.** -/
theorem tcp_ack_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.TcpAckHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpAck header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out)) :
    ∃ flow, scalar.image_flow x.image e.descriptor.flow = ok (.Ok flow) ∧
      ((scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow true = ok (.Ok true) ∧
        scalar.host.TransitionState.try_sack_arrival SPRAY x node a e.descriptor blank = ok (.Ok true, y, out)) ∨
       (scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow true = ok (.Ok false) ∧
        node.id = flow.source ∧
        scalar.host.TransitionState.host_tcp_ack_arrival SPRAY flow.dctcp x node a e.descriptor header blank =
          ok (.Ok (), y, out))) := by
  tcp_lookup store stored kind run true last
  tcp_profile last

/-- A SACK ACK consults the same sender as a plain ACK. On a lookup miss the
extracted fallback counts and delivers the packet without running either TCP sender. -/
theorem tcp_sack_ack_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.TcpSackAckHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpSackAck header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out)) :
    ∃ flow, scalar.image_flow x.image e.descriptor.flow = ok (.Ok flow) ∧
      ((scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow true = ok (.Ok true) ∧
        scalar.host.TransitionState.try_sack_arrival SPRAY x node a e.descriptor blank = ok (.Ok true, y, out)) ∨
       (scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow true = ok (.Ok false) ∧
        out = blank ∧ ∃ how w,
          scalar.host.TransitionState.note_plain_packet x node flow e.descriptor = ok (.Ok how, w) ∧
          scalar.host.TransitionState.deliver SPRAY w node.id a e.descriptor how = ok (.Ok (), y))) := by
  tcp_lookup store stored kind run true last
  obtain ⟨⟨r, w⟩, count, last⟩ := bound last
  cases r with
  | Err _ => simp at last
  | Ok how =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry,
      image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq, Bool.false_eq_true, ite_false] at last
    obtain ⟨⟨r, z⟩, ends, last⟩ := bound last
    cases same last
    exact ⟨rfl, how, w, count, ends⟩

/-- The host asks whether the sender has BBR, and one of the two handlers completes. -/
local macro "bbr_choice " run:ident : tactic => `(tactic| (
  obtain ⟨r, asked, $run:ident⟩ := bound $run
  cases r with
  | Err _ => simp at $run:ident
  | Ok hit =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $run:ident
    cases hit with
    | false => simp only [Bool.false_eq_true, ite_false] at $run:ident; exact .inl ⟨asked, (handled $run).2⟩
    | true => simp only [ite_true] at $run:ident; exact .inr ⟨asked, (handled $run).2⟩))

/-- The ECN path update, delivery and sender step are the same for both encodings. The host asks for a row of BBR first. -/
theorem sack_ack {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {p : image.PacketDescriptor} {blank out : Children}
    (kind : sackRole p.kind = some true)
    (run : scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok true, y, out)) :
    ∃ w z, (if p.ecn_marked then scalar.host.TransitionState.note_marked_choice SPRAY x p a
            else ok (.Ok (), x)) = ok (.Ok (), w) ∧
      scalar.host.TransitionState.deliver SPRAY w node.id a p .Feedback = ok (.Ok (), z) ∧
      ((scalar.host.bbr.TransitionState.bbr_endpoint z node p.flow = ok (.Ok false) ∧
          scalar.host.TransitionState.host_sack_ack SPRAY z node a p blank = ok (.Ok (), y, out)) ∨
        scalar.host.bbr.TransitionState.bbr_endpoint z node p.flow = ok (.Ok true) ∧
          scalar.host.bbr.TransitionState.host_bbr_ack SPRAY z node a p blank = ok (.Ok (), y, out)) := by
  have found := (sack_probe kind run).1
  unfold scalar.host.TransitionState.try_sack_arrival at run
  cases tag : p.kind <;> rw [tag] at kind run <;> try (cases kind; done)
  all_goals
    simp only [found, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ite_true] at run
    split at run
    · rename_i marked
      obtain ⟨⟨r, w⟩, note, run⟩ := bound run
      rcases r with _ | _
      swap
      · simp at run
      simp only [uncurry, bind_ok] at run
      obtain ⟨⟨r, z⟩, ends, run⟩ := bound run
      cases r with
      | Err _ => simp at run
      | Ok _ =>
        simp only [uncurry, bind_ok] at run
        exact ⟨w, z, by rw [ite_eq_left marked]; exact note, ends, by bbr_choice run⟩
    · rename_i unmarked
      obtain ⟨⟨r, z⟩, ends, run⟩ := bound run
      cases r with
      | Err _ => simp at run
      | Ok _ =>
        simp only [uncurry, bind_ok] at run
        exact ⟨x, z, by rw [ite_eq_right unmarked], ends, by bbr_choice run⟩

end DispatchProof.HostArm
