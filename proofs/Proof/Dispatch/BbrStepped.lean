import Proof.Dispatch.BbrHeard

/-! # What each step in the host of a BBR sender keeps

`BbrProof.Host.Left` says what a step does around its rule: the packets, their ids, the counters and the timer. `Held` adds what the rule
keeps (`BbrKept.lean`, `BbrHeard.lean`). Both read a successful step and need no limit on the state of BBR. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open SackProof (segmentOf)
open BbrProof.Host
open RustTime.image (HostState TcpAckHeader)
open RustTime.scalar.host.bbr (Step Input)

variable {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {step : Step}

/-! ## The rows of the flow -/

/-- The first entry of a flow in a table, if it has one. -/
theorem split_spec {V : Type} (flow : event.FlowId) (rows : List (event.FlowId × V)) :
    (Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp flow rows = ok none) ∨
      ∃ before v after, rows = before ++ (flow, v) :: after ∧ ∀ e ∈ before, e.1 ≠ flow := by
  by_cases has : ∃ e ∈ rows, e.1 = flow
  · right
    induction rows with
    | nil => obtain ⟨e, mem, _⟩ := has; cases mem
    | cons item tail ih =>
      by_cases first : item.1 = flow
      · exact ⟨[], item.2, tail, by rw [← first]; rfl, by simp⟩
      · obtain ⟨e, mem, is⟩ := has
        obtain ⟨before, v, after, eq, other⟩ := ih ⟨e, (List.mem_cons.mp mem).resolve_left (fun x => first (x ▸ is)), is⟩
        refine ⟨item :: before, v, after, by rw [eq]; rfl, fun e' mem' => ?_⟩
        rcases List.mem_cons.mp mem' with rfl | mem'
        · exact first
        · exact other e' mem'
  · left
    induction rows with
    | nil => rfl
    | cons item tail ih =>
      obtain ⟨k, w⟩ := item
      have h : k ≠ flow := fun e => has ⟨_, List.mem_cons_self, e⟩
      specialize ih fun ⟨e, mem, is⟩ => has ⟨e, List.mem_cons_of_mem _ mem, is⟩
      have ne : core.cmp.impls.OrdU64.cmp flow k ≠ .eq := by
        simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
      simp only [Entries.split, bind_ok, event.FlowId.Insts.CoreCmpOrd.cmp] at ih ⊢
      cases cmp : core.cmp.impls.OrdU64.cmp flow k <;> first | exact absurd cmp ne | simp only [ih, bind_ok]

/-- A table without the flow lends nothing. -/
private theorem get_none {V : Type} {flow : event.FlowId} {m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global}
    (no : Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries = ok none) :
    ∃ back, alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow = ok (none, back) := by
  unfold alloc.collections.btree.map.BTreeMap.get_mut
  rw [show (core.borrow.Borrow.Blanket event.FlowId).borrow = ok from rfl, no, bind_ok]
  exact ⟨_, rfl⟩

/-- A step ran, so there is a TCP sender at the place. -/
theorem ran_sender {input : Input} (run : scalar.host.bbr.step src host pos input = ok (.Ok step, host')) :
    ∃ gen g, host.generators.val[pos.val]? = some gen ∧ gen.kind = .Tcp g := by
  unfold scalar.host.bbr.step at run
  obtain ⟨⟨g, put⟩, read, run⟩ := Completion.bound run
  have lt : pos.val < host.generators.val.length := by
    by_contra off
    simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.le_of_not_lt off)] at read
  rw [StoreProof.vindex_mut host.generators pos lt] at read
  simp only [ok.injEq, Prod.mk.injEq] at read
  obtain ⟨at', _⟩ := read
  cases kind : g.kind with
  | Tcp s => exact ⟨g, s, at' ▸ List.getElem?_eq_getElem lt, kind⟩
  | _ => simp only [uncurry, kind] at run; simp at run

/-- **A step that does not fail finds the rows of its flow.** -/
theorem at_of_ran {gen : Generator} {g : Tcp} {input : Input} (position : host.generators.val[pos.val]? = some gen) (flow : gen.flow = src.flow)
    (kind : gen.kind = .Tcp g) (run : scalar.host.bbr.step src host pos input = ok (.Ok step, host')) :
    ∃ a, At src host pos a ∧ a.gen = gen ∧ a.tcp = g := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp position
  have lent : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Generator) host.generators pos =
      ok (gen, fun x => host.generators.set pos x) := by rw [StoreProof.vindex_mut _ _ lt, eq]
  cases mode : host.tcp_receivers with
  | Plain rows =>
    simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut] at run
    simp at run
  | WithSack table =>
  rcases split_spec src.flow table.senders.entries with no | ⟨before, b, after, entries, first⟩
  · exfalso
    obtain ⟨back, miss⟩ := get_none no
    cases input with
    | Feedback p =>
      simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut] at run
      obtain ⟨⟨r, table'⟩, read, run⟩ := Completion.bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok x =>
      obtain ⟨same, _⟩ := read_ack_spec read
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨r, gen'⟩, count, run⟩ := Completion.bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
      rw [show table'.senders = table.senders by rw [same]] at run
      simp [miss] at run
    | _ =>
      simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut, miss] at run
      simp at run
  obtain ⟨back1, get1, put1⟩ := table_mut entries first
  cases bbr : table.bbr with
  | none =>
    exfalso
    cases input with
    | Feedback p =>
      simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut] at run
      obtain ⟨⟨r, table'⟩, read, run⟩ := Completion.bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok x =>
      obtain ⟨same, _⟩ := read_ack_spec read
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨r, gen'⟩, count, run⟩ := Completion.bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
      rw [show table'.senders = table.senders by rw [same], show table'.bbr = none by rw [same]; exact bbr] at run
      simp [get1] at run
    | _ =>
      simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut, get1, bbr] at run
      simp at run
  | some rows =>
  rcases split_spec src.flow rows.senders.entries with no | ⟨before2, row, after2, entries2, first2⟩
  · exfalso
    obtain ⟨back, miss⟩ := get_none no
    cases input with
    | Feedback p =>
      simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut] at run
      obtain ⟨⟨r, table'⟩, read, run⟩ := Completion.bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok x =>
      obtain ⟨same, _⟩ := read_ack_spec read
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨r, gen'⟩, count, run⟩ := Completion.bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u =>
      rw [show table'.senders = table.senders by rw [same], show table'.bbr = some rows by rw [same]; exact bbr] at run
      simp [get1, miss] at run
    | _ =>
      simp only [scalar.host.bbr.step, lent, bind_ok, uncurry, kind, mode, image.TcpReceivers.sack_mut, get1, bbr, miss] at run
      simp at run
  exact ⟨⟨gen, g, b, row, table, (before, after), (before2, after2)⟩,
    ⟨position, flow, kind, mode, entries, first, ⟨rows, bbr, entries2⟩, first2⟩, rfl, rfl⟩

/-! ## The sender after a step -/

/-- **What the rule leaves in the host.** `out` are the segments that it sends. -/
structure Held (a o : Rows) (out : List sack.Segment) : Prop where
  kept : Kept o.tcp o.board
  flight : o.tcp.bytes_in_flight.val = o.tcp.next_sequence.val - o.tcp.highest_ack.val
  una : a.tcp.highest_ack.val ≤ o.tcp.highest_ack.val
  few : out.length ≤ 1
  fits : ∀ x ∈ out, Fits a.tcp o.tcp.next_sequence.val x
  sent : o.tcp.next_sequence.val = a.tcp.next_sequence.val + freshBytes (out.map segmentOf)
  rto : 0 < a.tcp.rto_ns.val → 0 < o.tcp.rto_ns.val
  /-- The resend timer runs exactly while data is in flight. -/
  timer : o.tcp.active_timer = none ↔ o.tcp.next_sequence.val ≤ o.tcp.highest_ack.val
  runs : out ≠ [] → o.tcp.highest_ack.val < o.tcp.next_sequence.val

/-- The rule, and then the end of the step. -/
private theorem held {g g' : Tcp} {b' : Board} {row' : BbrProof.Row} {live : Replies} {gen : Generator} {sup : Option scalar.SupersededTimer}
    {completed : Option TcpAckHeader} {out : alloc.vec.Vec sack.Segment} {arrivals : ℕ} {old active : Option Timer}
    (A : Acted g a.row g' b' row' out.val) (same : g = { a.tcp with active_timer := g.active_timer })
    (kept : (active = old ∧ sup = none) ∨ (active = none ∧ sup = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩))
    (waits : ∀ t, active = some t → g'.highest_ack.val < g'.next_sequence.val)
    (from' : gen = { a.gen with feedback.arrivals := gen.feedback.arrivals })
    (count : gen.feedback.arrivals.val = a.gen.feedback.arrivals.val + arrivals)
    (run : closing src host pos a live gen sup completed { g' with active_timer := active } b' row' out = ok (.Ok step, host')) :
    ∃ o, Left src host pos a old live arrivals completed (out.val.map segmentOf) step host' o ∧ Held a o out.val ∧
      o.tcp.highest_ack = g'.highest_ack ∧ o.tcp.next_sequence = g'.next_sequence := by
  obtain ⟨kept', ⟨a1, a2, a3, a4, a5, a6, a7⟩, flight, una, few, fits, sent, rto, runs⟩ := A
  have b1 : g.total_bytes = a.tcp.total_bytes := by rw [same]
  have b2 : g.mss_bytes = a.tcp.mss_bytes := by rw [same]
  have b3 : g.ack_size_bytes = a.tcp.ack_size_bytes := by rw [same]
  have b4 : g.last_attempt = a.tcp.last_attempt := by rw [same]
  have b5 : g.timer_generation = a.tcp.timer_generation := by rw [same]
  have b6 : g.next_sequence = a.tcp.next_sequence := by rw [same]
  have b7 : g.highest_ack = a.tcp.highest_ack := by rw [same]
  have b8 : g.rto_ns = a.tcp.rto_ns := by rw [same]
  obtain ⟨o, o3, L, time, shape, rfl, -, -⟩ := closing_left (a := a) (old := old) (g := { g' with active_timer := active }) flight kept ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩ (a4.trans b4)
    (a5.trans b5) a7 from' count run
  have e1 : o.tcp.highest_ack = g'.highest_ack := by rw [shape]
  have e2 : o.tcp.next_sequence = g'.next_sequence := by rw [shape]
  refine ⟨o, L, ⟨?_, ?_, ?_, few, fun x mem => ?_, ?_, fun pos => ?_, ?_, by rw [e1, e2]; exact runs⟩, e1, e2⟩
  · rw [shape]; exact kept'.hosted _ _ _
  · rw [shape]; exact flight
  · rw [e1, ← b7]; exact una
  · obtain ⟨c1, c2, c3, c4⟩ := fits x mem
    rw [b2] at c2
    rw [b6] at c4
    exact ⟨c1, c2, by rw [e2]; exact c3, c4⟩
  · rw [e2, ← b6]; exact sent
  · rw [show o.tcp.rto_ns = g'.rto_ns by rw [shape]]; exact rto (b8 ▸ pos)
  · have none' : o.tcp.active_timer = none ↔ deadline o.tcp = none := by unfold deadline; simp
    rw [none', time, e1, e2]
    unfold requested deadline
    dsimp only
    cases c : active with
    | none => by_cases d : g'.next_sequence.val ≤ g'.highest_ack.val <;> simp [d]
    | some t => have := waits t c; simp; omega

private theorem empty : (alloc.vec.Vec.new sack.Segment).val = [] := rfl

/-- **The flow begins.** A timer that runs goes on. -/
theorem start_held (w : At src host pos a) (k : Kept a.tcp a.board)
    (waits : ∀ t, a.tcp.active_timer = some t → a.tcp.highest_ack.val < a.tcp.next_sequence.val)
    (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) :
    ∃ o out, Left src host pos a a.tcp.active_timer a.table.live 0 none (out.map segmentOf) step host' o ∧ Held a o out ∧
      o.tcp.highest_ack = a.tcp.highest_ack ∧ step.superseded = none := by
  rw [start_eq w] at run
  obtain ⟨⟨g', b', row', out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run
  obtain ⟨A, una⟩ := begin_kept k empty rule
  have active : g'.active_timer = a.tcp.active_timer := A.frame.active
  obtain ⟨o, L, H, e1, -⟩ := held (active := g'.active_timer) (old := a.tcp.active_timer) (arrivals := 0) A rfl (.inl ⟨active, rfl⟩)
    (fun t is => by
      have := waits t (active.symm.trans is)
      have : a.tcp.next_sequence.val ≤ g'.next_sequence.val := by rw [A.sent]; exact Nat.le_add_right _ _
      rw [una]; omega) rfl rfl run
  exact ⟨o, out.val, L, H, e1.trans una, closing_superseded run⟩

/-- **The resend timer runs out.** -/
theorem expiry_held (w : At src host pos a) (k : Kept a.tcp a.board) (run : scalar.host.bbr.step src host pos .Expiry = ok (.Ok step, host')) :
    ∃ o out, Left src host pos a none a.table.live 0 none (out.map segmentOf) step host' o ∧ Held a o out ∧ o.tcp.highest_ack = a.tcp.highest_ack := by
  rw [expiry_eq w] at run
  obtain ⟨⟨g', b', row', out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run
  have k' : Kept { a.tcp with active_timer := none } a.board := k.hosted _ _ _
  obtain ⟨A, una⟩ := timeout_kept k' empty rule
  have active : g'.active_timer = none := A.frame.active
  obtain ⟨o, L, H, e1, -⟩ := held (active := g'.active_timer) (old := none) (arrivals := 0) A rfl (.inl ⟨active, rfl⟩) (fun t is => by rw [active] at is; cases is) rfl rfl run
  exact ⟨o, out.val, L, H, e1.trans una⟩

private theorem kept_or (old : Option Timer) (action : sack.TimerAction) :
    (retained old action = old ∧ cancelled src old action = none) ∨
      (retained old action = none ∧ cancelled src old action = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩) := by
  cases action
  · exact .inr ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

private theorem retained_waits {g : Tcp} {old : Option Timer} {restart : Bool} {out : List sack.Segment} {t : Timer}
    (is : retained old (turned g restart out) = some t) : g.highest_ack.val < g.next_sequence.val := by
  by_contra over
  unfold turned at is
  rw [ite_eq_left (show g.next_sequence ≤ g.highest_ack from Nat.le_of_not_lt over)] at is
  cases is

/-- **A departure event.** It replaces a timer only with one for a packet at SND.UNA. -/
theorem tick_held (w : At src host pos a) (k : Kept a.tcp a.board) (flight : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val)
    (waits : ∀ t, a.tcp.active_timer = some t → a.tcp.highest_ack.val < a.tcp.next_sequence.val)
    (run : scalar.host.bbr.step src host pos .Tick = ok (.Ok step, host')) :
    ∃ o out, Left src host pos a a.tcp.active_timer a.table.live 0 none (out.map segmentOf) step host' o ∧ Held a o out ∧
      o.tcp.highest_ack = a.tcp.highest_ack ∧ (step.superseded ≠ none → ∃ x ∈ out, x.start = a.tcp.highest_ack) := by
  rw [tick_eq w] at run
  obtain ⟨⟨action, g', b', row', out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run
  rcases tick_kept k empty rule with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, A, una⟩
  · have A : Acted a.tcp a.row a.tcp a.board a.row (alloc.vec.Vec.new sack.Segment).val :=
      ⟨k, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, flight, le_rfl, by rw [empty]; simp, by rw [empty]; simp, by rw [empty]; rfl, id, fun some' => absurd empty some'⟩
    obtain ⟨o, L, H, e1, -⟩ := held (active := a.tcp.active_timer) (old := a.tcp.active_timer) (arrivals := 0) A rfl (.inl ⟨rfl, rfl⟩) waits rfl rfl run
    refine ⟨o, [], L, H, e1, fun some' => absurd ?_ some'⟩
    rcases L.timer with ⟨-, -, none'⟩ | ⟨-, sup⟩
    · exact none'
    · have := closing_superseded run
      exact this
  · have active : g'.active_timer = a.tcp.active_timer := A.frame.active
    rw [active] at run
    obtain ⟨o, L, H, e1, e2⟩ := held (active := retained a.tcp.active_timer (turned g' false out.val)) (old := a.tcp.active_timer) (arrivals := 0) A rfl
      (kept_or _ _) (fun t is => retained_waits is) rfl rfl run
    refine ⟨o, out.val, L, H, e1.trans una, fun some' => ?_⟩
    rw [closing_superseded run] at some'
    by_contra none'
    have none' : ¬ ∃ x ∈ out.val, x.start = g'.highest_ack := by rw [una]; exact none'
    unfold turned at some'
    split at some'
    · rename_i over
      cases c : a.tcp.active_timer with
      | none => rw [c] at some'; exact some' rfl
      | some t =>
        have := waits t c
        have grows : a.tcp.next_sequence.val ≤ g'.next_sequence.val := by rw [A.sent]; exact Nat.le_add_right _ _
        have over : g'.next_sequence.val ≤ g'.highest_ack.val := over
        rw [una] at over
        omega
    · rw [ite_eq_right (by simpa using none')] at some'
      exact some' rfl

/-- A step for an ACK reads its header and its blocks and counts it. -/
theorem reads {p : Packet} (w : At src host pos a) (run : scalar.host.bbr.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ header blocks live gen, scalar.host.bbr.read_ack a.table p = ok (.Ok (header, blocks), { a.table with live }) ∧
      scalar.apply_generator_feedback a.gen src.node = ok (.Ok (), gen) ∧ BbrProof.Host.Decoded p a.table.live live header blocks := by
  simp only [scalar.host.bbr.step, generator_mut w, bind_ok, uncurry, w.kind, w.mode, image.TcpReceivers.sack_mut] at run
  obtain ⟨⟨r, table⟩, read, run⟩ := Completion.bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok x =>
  obtain ⟨header, blocks⟩ := x
  obtain ⟨e, decoded⟩ := read_ack_spec read
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, gen⟩, count, run⟩ := Completion.bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u => exact ⟨header, blocks, table.live, gen, by rw [read, ← e], count, decoded⟩

/-- **An ACK.** -/
theorem feedback_held {p : Packet} (w : At src host pos a) (k : Kept a.tcp a.board)
    (run : scalar.host.bbr.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ header blocks live o out, BbrProof.Host.Decoded p a.table.live live header blocks ∧
      Left src host pos a a.tcp.active_timer live 1
        (if a.tcp.highest_ack < a.tcp.total_bytes ∧ o.tcp.highest_ack = a.tcp.total_bytes then some { header with acknowledgment := a.tcp.total_bytes } else none)
        (out.map segmentOf) step host' o ∧ Held a o out ∧
      o.tcp.highest_ack.val = max a.tcp.highest_ack.val (min header.acknowledgment.val a.tcp.next_sequence.val) := by
  obtain ⟨header, blocks, live, gen, read, count, decoded⟩ := reads w run
  obtain ⟨updated, plus⟩ := feedback_count count
  rw [feedback_eq w read count] at run
  obtain ⟨⟨action, g', b', row', out⟩, rule, run⟩ := Completion.bound run
  simp only [uncurry] at run
  obtain ⟨rfl, A, una⟩ := ack_kept k empty rule
  have active : g'.active_timer = a.tcp.active_timer := A.frame.active
  rw [active] at run
  obtain ⟨o, L, H, e1, e2⟩ := held (active := retained a.tcp.active_timer (turned g' _ out.val)) (old := a.tcp.active_timer) (arrivals := 1) A rfl
    (kept_or _ _) (fun t is => retained_waits is) updated plus run
  refine ⟨header, blocks, live, o, out.val, decoded, ?_, H, by rw [e1]; exact una⟩
  have total : g'.total_bytes = a.tcp.total_bytes := A.frame.total
  have e : completion a.tcp { g' with active_timer := retained a.tcp.active_timer (turned g' (decide (a.tcp.highest_ack < g'.highest_ack)) out.val) } header =
      if a.tcp.highest_ack < a.tcp.total_bytes ∧ o.tcp.highest_ack = a.tcp.total_bytes then some { header with acknowledgment := a.tcp.total_bytes } else none := by
    unfold completion
    dsimp only
    rw [total, ← e1]
    by_cases c1 : a.tcp.highest_ack < a.tcp.total_bytes <;> by_cases c2 : o.tcp.highest_ack = a.tcp.total_bytes <;> simp [c1, c2]
  rw [← e]
  exact L

end DispatchProof.BbrCall
