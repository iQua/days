import Proof.Dispatch.BbrRan
import Proof.Dispatch.SackBoards
import Proof.Dispatch.SackBegin

/-! # The rows of BBR in a host along a run

A step of a sender with BBR finds the rows of its flow, and it keeps `Boarded` (`Facts.lean`). -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open HostArm
open SackProof (segmentOf)
open BbrProof.Host
open RustTime.image (HostState TcpAckHeader)
open RustTime.scalar.host.bbr (Step Input)

/-- In a table without equal flows an entry is the one of its flow. -/
theorem sole {V : Type} {before after : List (event.FlowId × V)} {flow : event.FlowId} {v w : V}
    (alone : ((before ++ (flow, v) :: after).map Prod.fst).Nodup) (mem : (flow, w) ∈ before ++ (flow, v) :: after) : w = v := by
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at alone
  rcases List.mem_append.mp mem with old | row
  · exact absurd rfl (alone.2.2 _ (List.mem_map_of_mem old) _ List.mem_cons_self)
  · rcases List.mem_cons.mp row with eq | old
    · exact congrArg Prod.snd eq
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) old) alone.2.1.1

/-- The keys of a table where one entry changed. -/
private theorem keys {V : Type} {before after : List (event.FlowId × V)} {flow : event.FlowId} {v w : V} :
    (before ++ (flow, w) :: after).map Prod.fst = (before ++ (flow, v) :: after).map Prod.fst := by simp

/-- An entry of another flow stays when one entry changes. -/
private theorem other {V : Type} {before after : List (event.FlowId × V)} {flow f : event.FlowId} {v w x : V} (ne : f ≠ flow)
    (mem : (f, x) ∈ before ++ (flow, v) :: after) : (f, x) ∈ before ++ (flow, w) :: after := by
  rcases List.mem_append.mp mem with old | row
  · exact List.mem_append_left _ old
  · rcases List.mem_cons.mp row with eq | old
    · exact absurd (congrArg Prod.fst eq) ne
    · exact List.mem_append_right _ (.tail _ old)

variable {src : Source} {host host' : HostState} {pos : Usize}

/-- **What a step needs of the rows of its flow.** -/
theorem steady_at {l : List image.FlowGeneratorState} {a : Rows} (boards : Boarded l (scores host.tcp_receivers)) (at' : At src host pos a) (mem : a.gen ∈ l) :
    Steady a.gen a.tcp a.board := by
  obtain ⟨t, bbr, entries⟩ := at'.bbr
  obtain ⟨alone, _, paced⟩ := boards ⟨a.table.senders, a.table.bbr⟩ (by rw [at'.mode]; rfl)
  obtain ⟨_, each⟩ := paced t bbr
  obtain ⟨b, own, steady⟩ := each a.gen mem a.tcp a.row at'.kind (by rw [at'.flow, entries]; simp)
  dsimp only at own alone
  rw [at'.flow, at'.senders] at own
  rw [at'.senders] at alone
  exact sole alone own ▸ steady

variable {a o : Rows} {old : Option Timer} {live : Replies} {arrivals : ℕ}
  {completed : Option TcpAckHeader} {step : Step} {out : List sack.Segment}

/-- **A step of a sender with BBR keeps the agreement.** `lone` says that the flow has one sender among `l`. The step can begin from a sender
    `g0` that already counts its first packet. -/
theorem boarded_from {l : List image.FlowGeneratorState} (boards : Boarded l (scores host.tcp_receivers))
    (W : Went src host pos a old live arrivals completed step host' o out) {i : ℕ} {g0 : Generator} {s0 : Tcp} (at' : l[i]? = some g0)
    (kind0 : g0.kind = .Tcp s0) (flow0 : g0.flow = src.flow) (total0 : s0.total_bytes = a.tcp.total_bytes)
    (lone : ∀ j g, l[j]? = some g → g.flow = src.flow → j = i) : Boarded (l.set i o.gen) (scores host'.tcp_receivers) := by
  obtain ⟨t, bbr, entries⟩ := W.rows.bbr
  obtain ⟨alone, agree, paced⟩ := boards ⟨a.table.senders, a.table.bbr⟩ (by rw [W.rows.mode]; rfl)
  obtain ⟨aloneB, each⟩ := paced t bbr
  dsimp only at alone agree each
  rw [W.rows.senders] at alone agree each
  rw [entries] at aloneB each
  have shape : scores host'.tcp_receivers = some ⟨⟨a.boards.1 ++ (src.flow, o.board) :: a.boards.2⟩, some ⟨⟨a.rows.1 ++ (src.flow, o.row) :: a.rows.2⟩⟩⟩ := by
    rw [W.left.frame]; rfl
  have flowO : o.gen.flow = src.flow := W.flow.trans W.rows.flow
  have inside := (List.getElem?_eq_some_iff.mp at').1
  -- A sender of the new list is the one of the step, or an old one of another flow.
  have cases' : ∀ g ∈ l.set i o.gen, g = o.gen ∨ g ∈ l ∧ g.flow ≠ src.flow := by
    intro g mem
    obtain ⟨j, at2⟩ := List.mem_iff_getElem?.mp mem
    by_cases here : i = j
    · subst here
      rw [List.getElem?_set_self inside] at at2
      exact .inl (Option.some.inj at2).symm
    · rw [List.getElem?_set_ne here] at at2
      exact .inr ⟨List.mem_of_getElem? at2, fun same' => here (lone j g at2 same').symm⟩
  have mine := W.steady
  have aloneO : ((a.boards.1 ++ (src.flow, o.board) :: a.boards.2).map Prod.fst).Nodup := by rw [keys (v := a.board)]; exact alone
  intro rows is
  obtain rfl := Option.some.inj (shape.symm.trans is)
  dsimp only
  refine ⟨aloneO, fun g mem s b kind row => ?_, fun host2 has => ?_⟩
  · rcases cases' g mem with rfl | ⟨mem, ne⟩
    · obtain rfl := image.FlowGeneratorKind.Tcp.inj (W.kind.symm.trans kind)
      rw [flowO] at row
      obtain rfl := sole aloneO row
      refine ⟨mine.kept.rep _, ?_⟩
      obtain ⟨_, room⟩ := agree g0 (List.mem_of_getElem? at') s0 a.board kind0 (by rw [flow0]; simp)
      rw [W.left.tcp.1, ← total0]; exact room
    · exact agree g mem s b kind (other ne row)
  · obtain rfl := Option.some.inj has
    refine ⟨by rw [keys (v := a.row)]; exact aloneB, fun g mem s row kind inB => ?_⟩
    rcases cases' g mem with rfl | ⟨mem, ne⟩
    · obtain rfl := image.FlowGeneratorKind.Tcp.inj (W.kind.symm.trans kind)
      exact ⟨o.board, by rw [flowO]; simp, mine⟩
    · obtain ⟨b, own, steady⟩ := each g mem s row kind (other ne inB)
      exact ⟨b, other ne own, steady⟩

/-- The same for a step that begins from a sender of `l`. -/
theorem boarded {l : List image.FlowGeneratorState} (boards : Boarded l (scores host.tcp_receivers))
    (W : Went src host pos a old live arrivals completed step host' o out) {i : ℕ} (at' : l[i]? = some a.gen)
    (lone : ∀ j g, l[j]? = some g → g.flow = src.flow → j = i) : Boarded (l.set i o.gen) (scores host'.tcp_receivers) :=
  boarded_from boards W at' W.rows.kind W.rows.flow rfl lone

/-! ## The four steps -/

section
variable {gen : Generator} {g : Tcp} (position : host.generators.val[pos.val]? = some gen) (flow : gen.flow = src.flow) (kind : gen.kind = .Tcp g)
  (valid : TcpProof.Host.Valid g) (active : ∀ t, g.active_timer = some t → g.highest_ack.val < g.next_sequence.val)
include position flow kind valid active

/-- **The start of a flow.** -/
theorem start_went (boards : Boarded [gen] (scores host.tcp_receivers)) (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) :
    ∃ a o out, a.gen = gen ∧ a.tcp = g ∧ Steady a.gen a.tcp a.board ∧
      Went src host pos a a.tcp.active_timer a.table.live 0 none step host' o out ∧ o.tcp.highest_ack = a.tcp.highest_ack ∧ step.superseded = none := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran position flow kind run
  have steady := steady_at boards at' (by simp)
  obtain ⟨o, out, L, H, una, none'⟩ := start_held at' steady.kept active run
  exact ⟨a, o, out, rfl, rfl, steady, ⟨at', L, H, fun _ => id, steady.kept⟩, una, none'⟩

/-- **The resend timer.** -/
theorem expiry_went (boards : Boarded [gen] (scores host.tcp_receivers)) (run : scalar.host.bbr.step src host pos .Expiry = ok (.Ok step, host')) :
    ∃ a o out, a.gen = gen ∧ a.tcp = g ∧ Steady a.gen a.tcp a.board ∧
      Went src host pos a none a.table.live 0 none step host' o out ∧ o.tcp.highest_ack = a.tcp.highest_ack := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran position flow kind run
  have steady := steady_at boards at' (by simp)
  obtain ⟨o, out, L, H, una⟩ := expiry_held at' steady.kept run
  exact ⟨a, o, out, rfl, rfl, steady, ⟨at', L, H, (fun _ is => by cases is), steady.kept⟩, una⟩

/-- **A departure event.** -/
theorem tick_went (boards : Boarded [gen] (scores host.tcp_receivers)) (run : scalar.host.bbr.step src host pos .Tick = ok (.Ok step, host')) :
    ∃ a o out, a.gen = gen ∧ a.tcp = g ∧ Steady a.gen a.tcp a.board ∧
      Went src host pos a a.tcp.active_timer a.table.live 0 none step host' o out ∧ o.tcp.highest_ack = a.tcp.highest_ack ∧
      (step.superseded ≠ none → ∃ x ∈ out, x.start = a.tcp.highest_ack) := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran position flow kind run
  have steady := steady_at boards at' (by simp)
  obtain ⟨o, out, L, H, una, resent⟩ := tick_held at' steady.kept valid.flight active run
  exact ⟨a, o, out, rfl, rfl, steady, ⟨at', L, H, fun _ => id, steady.kept⟩, una, resent⟩

/-- **An ACK.** -/
theorem feedback_went {p : Packet} (boards : Boarded [gen] (scores host.tcp_receivers)) (run : scalar.host.bbr.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ a o out header blocks live, a.gen = gen ∧ a.tcp = g ∧ Steady a.gen a.tcp a.board ∧ BbrProof.Host.Decoded p a.table.live live header blocks ∧
      Went src host pos a a.tcp.active_timer live 1
        (if a.tcp.highest_ack < a.tcp.total_bytes ∧ o.tcp.highest_ack = a.tcp.total_bytes then some { header with acknowledgment := a.tcp.total_bytes } else none)
        step host' o out ∧
      o.tcp.highest_ack.val = max a.tcp.highest_ack.val (min header.acknowledgment.val a.tcp.next_sequence.val) := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran position flow kind run
  have steady := steady_at boards at' (by simp)
  obtain ⟨header, blocks, live, o, out, decoded, L, H, una⟩ := feedback_held at' steady.kept run
  exact ⟨a, o, out, header, blocks, live, rfl, rfl, steady, decoded, ⟨at', L, H, fun _ => id, steady.kept⟩, una⟩

end

/-- The senders of a host have what one of them needs. -/
theorem lone_boarded {l : List image.FlowGeneratorState} {o : Scores} (boards : Boarded l o) {g : Generator} (mem : g ∈ l) : Boarded [g] o := by
  intro rows is
  obtain ⟨alone, agree, paced⟩ := boards rows is
  have sub : ∀ k ∈ [g], k ∈ l := fun k inside => List.mem_singleton.mp inside ▸ mem
  exact ⟨alone, fun k inside => agree k (sub k inside), fun host has => ⟨(paced host has).1, fun k inside => (paced host has).2 k (sub k inside)⟩⟩

/-! ## The step reads one sender, two counters and the rows -/

/-- The end of a step on another host with the same two counters. -/
private theorem closing_moved {host2 : HostState} {pos2 : Usize} {a a2 : Rows} {live live2 : Replies} {gen : Generator} {sup : Option scalar.SupersededTimer}
    {completed : Option TcpAckHeader} {g : Tcp} {b : Board} {row : BbrProof.Row} {out : alloc.vec.Vec sack.Segment} {step : Step}
    (run : closing src host pos a live gen sup completed g b row out = ok (.Ok step, host')) (next : host2.next_payload_seq = host.next_payload_seq)
    (sourced : host2.sourced_packets = host.sourced_packets) :
    ∃ gen' row' n m, host' = place src host pos a live gen' b row' n m ∧
      closing src host2 pos2 a2 live2 gen sup completed g b row out = ok (.Ok step, place src host2 pos2 a2 live2 gen' b row' n m) := by
  unfold closing at run ⊢
  rw [next, sourced]
  obtain ⟨⟨o3, row2⟩, e1, run⟩ := Completion.bound run
  rw [e1, bind_ok]
  simp only [uncurry] at run ⊢
  obtain ⟨⟨row3, departure⟩, e2, run⟩ := Completion.bound run
  rw [e2, bind_ok]
  simp only [uncurry] at run ⊢
  obtain ⟨⟨r, gen1, g1, i⟩, e3, run⟩ := Completion.bound run
  rw [e3, bind_ok]
  simp only [uncurry] at run ⊢
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  obtain ⟨⟨r1, g2⟩, e4, run⟩ := Completion.bound run
  rw [e4, bind_ok]
  simp only [uncurry] at run ⊢
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok timer =>
  simp only [bind_ok] at run ⊢
  obtain ⟨gs, e5, run⟩ := Completion.bound run
  rw [e5, bind_ok]
  obtain ⟨gen2, e6, run⟩ := Completion.bound run
  rw [e6, bind_ok]
  obtain ⟨i2, e7, run⟩ := Completion.bound run
  rw [e7, bind_ok]
  obtain ⟨r2, e8, run⟩ := Completion.bound run
  rw [e8, bind_ok]
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sum =>
  simp only [bind_ok] at run ⊢
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (Completion.same run)
  obtain rfl := core.result.Result.Ok.inj eq
  exact ⟨gen2, row3, i, sum, rfl, rfl⟩

/-- **An ACK on another host with the same sender, the same counters, the same rows and the same option for the packet.** -/
theorem feedback_framed {host2 : HostState} {pos : Usize} {a : Rows} {p : Packet} {live : Replies} (at' : At src host pos a)
    (generators : host2.generators = host.generators) (next : host2.next_payload_seq = host.next_payload_seq)
    (sourced : host2.sourced_packets = host.sourced_packets) (table : host2.tcp_receivers = .WithSack { a.table with live })
    (same : readOption live p.id = readOption a.table.live p.id)
    (run : scalar.host.bbr.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ host3, scalar.host.bbr.step src host2 pos (.Feedback p) = ok (.Ok step, host3) ∧ host3.generators = host'.generators ∧
      host3.next_payload_seq = host'.next_payload_seq ∧ host3.sourced_packets = host'.sourced_packets ∧
      HostArm.withoutOptions host3.tcp_receivers = HostArm.withoutOptions host'.tcp_receivers := by
  obtain ⟨header, blocks, live1, gen, read, count, -⟩ := reads at' run
  obtain ⟨live2, read2⟩ := read_ack_moved read same
  have at2 : At src host2 pos { a with table := { a.table with live } } :=
    ⟨by rw [generators]; exact at'.position, at'.flow, at'.kind, table, at'.senders, at'.boards, at'.bbr, at'.rows⟩
  rw [feedback_eq at' read count] at run
  rw [feedback_eq at2 (live := live2) read2 count]
  obtain ⟨⟨action, g, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run ⊢
  rw [rule, bind_ok]
  simp only [uncurry]
  obtain ⟨gen', row', n, m, rfl, moved⟩ := closing_moved (host2 := host2) (pos2 := pos) (a2 := { a with table := { a.table with live } }) (live2 := live2)
    run next sourced
  exact ⟨_, moved, by simp only [BbrProof.Host.place, generators], rfl, rfl, rfl⟩

/-- **A due timer on another host with the same sender, the same counters and the same rows.** -/
theorem expiry_framed {host2 : HostState} {pos : Usize} {a : Rows} {live : Replies} (at' : At src host pos a)
    (generators : host2.generators = host.generators) (next : host2.next_payload_seq = host.next_payload_seq)
    (sourced : host2.sourced_packets = host.sourced_packets) (table : host2.tcp_receivers = .WithSack { a.table with live })
    (run : scalar.host.bbr.step src host pos .Expiry = ok (.Ok step, host')) :
    ∃ gen' row' b n m, host' = place src host pos a a.table.live gen' b row' n m ∧
      scalar.host.bbr.step src host2 pos .Expiry = ok (.Ok step, place src host2 pos { a with table := { a.table with live } } live gen' b row' n m) := by
  have at2 : At src host2 pos { a with table := { a.table with live } } :=
    ⟨by rw [generators]; exact at'.position, at'.flow, at'.kind, table, at'.senders, at'.boards, at'.bbr, at'.rows⟩
  rw [expiry_eq at'] at run
  rw [expiry_eq at2]
  obtain ⟨⟨g, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run ⊢
  rw [rule, bind_ok]
  simp only [uncurry]
  obtain ⟨gen', row', n, m, rfl, moved⟩ := closing_moved (host2 := host2) (pos2 := pos) (a2 := { a with table := { a.table with live } }) (live2 := live)
    run next sourced
  exact ⟨gen', row', b, n, m, rfl, moved⟩

/-- **A departure event on another host with the same sender, the same counters and the same rows.** -/
theorem tick_framed {host2 : HostState} {pos : Usize} {a : Rows} {live : Replies} (at' : At src host pos a)
    (generators : host2.generators = host.generators) (next : host2.next_payload_seq = host.next_payload_seq)
    (sourced : host2.sourced_packets = host.sourced_packets) (table : host2.tcp_receivers = .WithSack { a.table with live })
    (run : scalar.host.bbr.step src host pos .Tick = ok (.Ok step, host')) :
    ∃ gen' row' b n m, host' = place src host pos a a.table.live gen' b row' n m ∧
      scalar.host.bbr.step src host2 pos .Tick = ok (.Ok step, place src host2 pos { a with table := { a.table with live } } live gen' b row' n m) := by
  have at2 : At src host2 pos { a with table := { a.table with live } } :=
    ⟨by rw [generators]; exact at'.position, at'.flow, at'.kind, table, at'.senders, at'.boards, at'.bbr, at'.rows⟩
  rw [tick_eq at'] at run
  rw [tick_eq at2]
  obtain ⟨⟨action, g, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run ⊢
  rw [rule, bind_ok]
  simp only [uncurry]
  obtain ⟨gen', row', n, m, rfl, moved⟩ := closing_moved (host2 := host2) (pos2 := pos) (a2 := { a with table := { a.table with live } }) (live2 := live)
    run next sourced
  exact ⟨gen', row', b, n, m, rfl, moved⟩

/-- **The start on another host with the same sender, the same counters and the same rows.** -/
theorem start_framed {host2 : HostState} {pos : Usize} {a : Rows} {live : Replies} (at' : At src host pos a)
    (generators : host2.generators = host.generators) (next : host2.next_payload_seq = host.next_payload_seq)
    (sourced : host2.sourced_packets = host.sourced_packets) (table : host2.tcp_receivers = .WithSack { a.table with live })
    (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) :
    ∃ gen' row' b n m, host' = place src host pos a a.table.live gen' b row' n m ∧
      scalar.host.bbr.step src host2 pos .Start = ok (.Ok step, place src host2 pos { a with table := { a.table with live } } live gen' b row' n m) := by
  have at2 : At src host2 pos { a with table := { a.table with live } } :=
    ⟨by rw [generators]; exact at'.position, at'.flow, at'.kind, table, at'.senders, at'.boards, at'.bbr, at'.rows⟩
  rw [start_eq at'] at run
  rw [start_eq at2]
  obtain ⟨⟨g, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run ⊢
  rw [rule, bind_ok]
  simp only [uncurry]
  obtain ⟨gen', row', n, m, rfl, moved⟩ := closing_moved (host2 := host2) (pos2 := pos) (a2 := { a with table := { a.table with live } }) (live2 := live)
    run next sourced
  exact ⟨gen', row', b, n, m, rfl, moved⟩

/-- The start writes one sender. -/
theorem start_stores {gen : Generator} (position : host.generators.val[pos.val]? = some gen) (flow : gen.flow = src.flow)
    (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) : ∃ k, host'.generators.val = host.generators.val.set pos.val k := by
  obtain ⟨gen1, g, position1, kind⟩ := ran_sender run
  obtain rfl := Option.some.inj (position.symm.trans position1)
  obtain ⟨a, at', -, -⟩ := at_of_ran position flow kind run
  obtain ⟨gen', _, _, _, _, rfl, -⟩ := start_framed at' (host2 := host) (live := a.table.live) rfl rfl rfl at'.mode run
  exact ⟨gen', alloc.vec.Vec.set_val_eq ..⟩

/-- The rows of the flow in a host with nothing else. -/
private def alone (a : Rows) : Rows := { a with table := ⟨Slice.from [] (by scalar_tac), a.table.senders, ⟨[]⟩, ⟨[]⟩, a.table.bbr⟩ }

/-- **The start of a flow, on the host with this sender alone.** -/
theorem start_alone {a : Rows} (at' : At src host pos a) (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) {o : Rows} (now : At src host' pos o) :
    scalar.host.bbr.step src (TcpTimeout.lone a.gen host.next_payload_seq host.sourced_packets (scores host.tcp_receivers)) 0#usize .Start =
      ok (.Ok step, TcpTimeout.lone o.gen host'.next_payload_seq host'.sourced_packets (scores host'.tcp_receivers)) := by
  obtain ⟨t, bbr, entries⟩ := at'.bbr
  have at2 : At src (TcpTimeout.lone a.gen host.next_payload_seq host.sourced_packets (scores host.tcp_receivers)) 0#usize
      (alone a) :=
    ⟨by simp [TcpTimeout.lone, alone], at'.flow, at'.kind, by rw [at'.mode]; rfl, at'.senders, at'.boards, ⟨t, bbr, entries⟩, at'.rows⟩
  rw [start_eq at'] at run
  rw [start_eq at2]
  obtain ⟨⟨g, b, row, out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run ⊢
  have rule2 : sack.bbr.begin (alone a).tcp (alone a).board (alone a).row src.now (alloc.vec.Vec.new sack.Segment) = ok (g, b, row, out) := rule
  rw [rule2, bind_ok]
  simp only [uncurry]
  obtain ⟨gen', row', n, m, rfl, moved⟩ := closing_moved (host2 := TcpTimeout.lone a.gen host.next_payload_seq host.sourced_packets (scores host.tcp_receivers))
    (pos2 := 0#usize) (a2 := (alone a)) (live2 := ⟨[]⟩) run rfl rfl
  have lt := (List.getElem?_eq_some_iff.mp at'.position).1
  have mine := now.position
  simp only [BbrProof.Host.place, alloc.vec.Vec.set_val_eq, List.getElem?_set_self lt, Option.some.injEq] at mine
  subst mine
  refine moved.trans ?_
  refine congrArg (fun h => ok (core.result.Result.Ok step, h)) ?_
  simp only [BbrProof.Host.place, TcpTimeout.lone, HostState.mk.injEq, true_and, and_true]
  exact ⟨alloc.vec.Vec.ext _ _ (by simp), rfl⟩

end DispatchProof.BbrCall
