import Proof.Dispatch.Facts
import Proof.Dispatch.SackTimeout

/-! # The scoreboards of a host along a run

`Boarded` (`Facts.lean`) says that each TCP sender with a SACK row agrees with its scoreboard. A call keeps this if it writes no such sender,
and each step of `sack::step` keeps it: the start, an acknowledgment and a timeout. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

theorem find_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok ((es.find? fun e => e.1 = k).map (·.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    have compared : event.FlowId.Insts.CoreCmpOrd.cmp k t = ok (compare k.val t.val) := by
      simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
    by_cases eq : k = t
    · subst eq; simp [Entries.find, compared]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h))
      simp only [Entries.find, bind_ok, compared, ih, List.find?_cons, show decide (t = k) = false by simp [Ne.symm eq]]

/-- The table shows its scoreboards. -/
theorem scores_table {table : image.TcpReceivers} {rows} : scores table = some rows ↔ ∃ t, table = .WithSack t ∧ ⟨t.senders, t.bbr⟩ = rows := by
  cases table <;> simp [scores]

/-- **The flow has a SACK row** exactly if there is a scoreboard for it. -/
theorem sacked_sender {table : image.TcpReceivers} {flow : event.FlowId} :
    sacked table flow true = true ↔ ∃ rows b, scores table = some rows ∧ (flow, b) ∈ rows.senders.entries := by
  cases table with
  | Plain =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, is, _⟩; cases is
  | WithSack t =>
    have look : alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.FlowId)
        event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd t.senders flow =
        ok ((t.senders.entries.find? fun e => e.1 = flow).map (·.2)) := find_flow _ _
    have asks : sacked (.WithSack t) flow true = (t.senders.entries.find? fun e => e.1 = flow).isSome := by
      simp only [sacked, asksRow, ite_true, look, bind_ok, Option.isSome_map]; rfl
    rw [asks, List.find?_isSome]
    constructor
    · rintro ⟨⟨f, b⟩, inside, eq⟩
      obtain rfl : f = flow := by simpa using eq
      exact ⟨_, b, rfl, inside⟩
    · rintro ⟨rows, b, is, inside⟩
      cases is; exact ⟨_, inside, by simp⟩

/-- A row of BBR is one of these. -/
theorem paced_row {o : Scores} {flow : event.FlowId} : WithBbr o flow ↔ ∃ t host row, o = some t ∧ t.bbr = some host ∧ (flow, row) ∈ host.senders.entries := by
  unfold WithBbr tickersOf
  constructor
  · rintro ⟨e, mem, rfl⟩
    cases o with
    | none => cases mem
    | some t =>
      cases bbr : t.bbr with
      | none => simp [bbr] at mem
      | some host =>
        simp only [Option.bind_some, bbr, Option.map_some, Option.getD_some, List.mem_map] at mem
        obtain ⟨⟨f, row⟩, mem, rfl⟩ := mem
        exact ⟨t, host, row, rfl, bbr, mem⟩
  · rintro ⟨t, host, row, rfl, bbr, mem⟩
    exact ⟨(flow, row.token), by simpa [bbr] using ⟨_, mem, rfl⟩, rfl⟩

theorem unsacked_sender {table : image.TcpReceivers} {flow : event.FlowId} (off : sacked table flow true = false) :
    Unboarded (scores table) flow := by
  intro rows b is inside
  rw [sacked_sender.mpr ⟨rows, b, is, inside⟩] at off
  cases off

/-- The probe of the shipped code gives this row. -/
theorem paced_probe {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {hit : Bool} {s : image.HostState}
    (whole : x.local_node = none) (host : (states x.hosts)[node.state_slot.val]? = some s)
    (run : scalar.host.bbr.TransitionState.bbr_endpoint x node flow = ok (.Ok hit)) : hit = true ↔ WithBbr (scores s.tcp_receivers) flow := by
  unfold scalar.host.bbr.TransitionState.bbr_endpoint at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok h =>
  obtain rfl := Option.some.inj ((state_read whole read).symm.trans host)
  rw [paced_row]
  cases table : h.tcp_receivers with
  | Plain rows =>
    simp only [table, image.TcpReceivers.sack, bind_ok] at run
    cases same run
    simp [scores]
  | WithSack rows =>
    simp only [table, image.TcpReceivers.sack, bind_ok] at run
    obtain ⟨o, look, run⟩ := bound run
    obtain rfl : o.isSome = hit := core.result.Result.Ok.inj (same run)
    unfold image.SackHost.bbr_sender at look
    simp only [scores, Option.some.injEq]
    cases bbr : rows.bbr with
    | none =>
      rw [bbr] at look; cases same look
      constructor
      · intro is; cases is
      · rintro ⟨_, host, _, rfl, is, _⟩
        exact nomatch (show (none : Option image.BbrHost) = some host from is)
    | some b =>
      rw [bbr] at look
      have found : o = (b.senders.entries.find? fun e => e.1 = flow).map (·.2) := same (look.symm.trans (find_flow _ _))
      rw [found, Option.isSome_map, List.find?_isSome]
      constructor
      · rintro ⟨⟨f, row⟩, mem, eq⟩
        obtain rfl : f = flow := by simpa using eq
        exact ⟨_, b, row, rfl, rfl, mem⟩
      · rintro ⟨_, b', row, rfl, is, mem⟩
        obtain rfl : b = b' := Option.some.inj is
        exact ⟨_, mem, by simp⟩

/-- A sender without a scoreboard has no BBR. -/
theorem Boarded.free {l : List image.FlowGeneratorState} {o : Scores} (boards : Boarded l o) {g : image.FlowGeneratorState} (mem : g ∈ l)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) (off : Unboarded o g.flow) : ¬ WithBbr o g.flow := by
  intro on
  obtain ⟨rows, host, row, is, bbr, inside⟩ := paced_row.mp on
  obtain ⟨b, board, _⟩ := ((boards rows is).2.2 host bbr).2 g mem t row kind inside
  exact off rows b is board

/-- **The first segment of a sender leaves the scoreboard right.** The segment lies behind all octets that the scoreboard speaks of. -/
theorem rep_grown {s t : image.TcpGenerator} {b : sack.SackSender} {timer : Option Nat} (R : SackProof.Rep s b timer) (within : t.next_sequence.val ≤ s.total_bytes.val)
    (grows : s.next_sequence.val ≤ t.next_sequence.val)
    (rest : t = { s with next_sequence := t.next_sequence, bytes_in_flight := t.bytes_in_flight, last_attempt := t.last_attempt }) : SackProof.Rep t b timer := by
  rw [rest]
  obtain ⟨good, ⟨una, _, board, limited, smss, point, high, below⟩, ready, mss, room, again⟩ := R
  refine ⟨good, ⟨una.trans grows, within, ?_, limited.trans (Nat.sub_le_sub_right grows _), smss, point, fun m => (high m).trans grows, below⟩, ready, mss, room, ?_⟩
  · exact board.mono grows
  · refine again.trans ?_
    change _ = if (SackProof.senderOf s b timer).mode = .ordinary then 0 else
      SackSpec.bare b.high_rxt.val (SackProof.Ring.view b.ranges) s.highest_ack.val t.next_sequence.val
    by_cases ordinary : (SackProof.senderOf s b timer).mode = .ordinary
    · simp only [ordinary, if_true]
    · simp only [ordinary, if_false]
      exact (SackSpec.bare_beyond (high ordinary) grows una).symm

open Sizes in
attribute [local irreducible] scalar.tcp.add core.result.Result.Insts.CoreOpsTry.branch in
/-- What the first segment of a sender writes into the sender. -/
theorem first_charged {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor} {header : image.TcpDataHeader}
    {g g' : image.FlowGeneratorState} (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) :
    g.next_emission.status = .Scheduled ∧ ∃ s t, g.kind = .Tcp s ∧ g'.kind = .Tcp t ∧ t.next_sequence.val = s.next_sequence.val + packet.size_bytes.val ∧
      t = { s with next_sequence := t.next_sequence, bytes_in_flight := t.bytes_in_flight, last_attempt := t.last_attempt } := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      g.next_emission.status = .Scheduled ∧ ∃ s t, g.kind = .Tcp s ∧ res.2.1.kind = .Tcp t ∧ t.next_sequence.val = s.next_sequence.val + packet.size_bytes.val ∧
        t = { s with next_sequence := t.next_sequence, bytes_in_flight := t.bytes_in_flight, last_attempt := t.last_attempt } := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         have is := TcpIssued.status_same ‹core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus _ _ = _› ‹¬_›
         have stored := ‹scalar.tcp.store _ _ = _›
         unfold scalar.tcp.store at stored
         cases Completion.same stored
         exact ⟨is, _, _, ‹_›, rfl, TcpCounts.added ‹scalar.tcp.add _ (image.TcpGenerator.next_sequence _) _ = _› ‹_›, rfl⟩)
  exact all _ run rfl

open OnSpec.Sack in
/-- **A step of a SACK sender keeps the agreement**: the start, an acknowledgment and a timeout. `h` is a host with the sender `g` and the
    scoreboards `o`, and `lone` says that the flow has one sender among `l`. A sender with BBR takes other steps. -/
theorem Boarded.stepped {l : List image.FlowGeneratorState} {o : Scores} (old : Boarded l o) {h h' : image.HostState} {src : scalar.tcp.Source}
    {position : Usize} {input : scalar.sack.Input} {rows : StepRows} {tm : Option Nat} {step : scalar.sack.Step} {out : Output}
    {kept : Option image.TcpTimerState} (pre : StepInputs src h position input rows tm) (W : OnSpec.Sack.Written src h position input rows tm step h' out kept)
    (boards : scores h.tcp_receivers = o) {i : Nat} (at' : l[i]? = some rows.gen)
    (lone : ∀ j g, l[j]? = some g → g.flow = src.flow → j = i) (plain : ¬ WithBbr o src.flow) : Boarded (l.set i out.gen) (scores h'.tcp_receivers) := by
  intro table mode
  have shows : o = some ⟨rows.table.senders, rows.table.bbr⟩ := by rw [← boards, pre.mode]; rfl
  obtain ⟨alone, agree, paced⟩ := old _ shows
  obtain rfl : table = ⟨⟨rows.before ++ (rows.gen.flow, out.board) :: rows.after⟩, rows.table.bbr⟩ := by
    rw [W.frame] at mode; exact (Option.some.inj mode).symm
  have flow : out.gen.flow = src.flow := by rw [W.generator]; exact pre.flow
  have kindO : out.gen.kind = .Tcp out.tcp := by rw [W.generator]; rfl
  rw [pre.entries] at alone agree
  have alone' : ((rows.before ++ (rows.gen.flow, out.board) :: rows.after).map Prod.fst).Nodup := by
    simpa [List.map_append, pre.flow] using alone
  dsimp only at paced ⊢
  refine ⟨alone', fun g inside s b kind row => ?_, fun host has => ⟨(paced host has).1, fun g inside s row kind mem => ?_⟩⟩
  swap
  · obtain ⟨j, at2⟩ := List.mem_iff_getElem?.mp inside
    by_cases here : i = j
    · subst here
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at at2
      obtain rfl := Option.some.inj at2
      exact absurd (paced_row.mpr ⟨_, host, row, shows, has, flow ▸ mem⟩) plain
    · rw [List.getElem?_set_ne here] at at2
      have other : g.flow ≠ src.flow := fun same' => here (lone j g at2 same').symm
      obtain ⟨b, own, kept⟩ := (paced host has).2 g (List.mem_of_getElem? at2) s row kind mem
      rw [pre.entries] at own
      refine ⟨b, ?_, kept⟩
      rcases List.mem_append.mp own with old | row
      · exact List.mem_append_left _ old
      · rcases List.mem_cons.mp row with eq | old
        · exact absurd (congrArg Prod.fst eq) other
        · exact List.mem_append_right _ (.tail _ old)
  obtain ⟨j, at2⟩ := List.mem_iff_getElem?.mp inside
  by_cases here : i = j
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at at2
    obtain rfl := Option.some.inj at2
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindO.symm.trans kind)
    have : b = out.board := by
      rw [flow, ← pre.flow] at row
      rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at alone'
      rcases List.mem_append.mp row with old | row
      · exact absurd rfl (alone'.2.2 _ (List.mem_map_of_mem old) _ List.mem_cons_self)
      · rcases List.mem_cons.mp row with eq | old
        · exact congrArg Prod.snd eq
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) old) alone'.2.1.1
    subst this
    refine ⟨W.rep, ?_⟩
    rw [W.total]; exact pre.capacity
  · rw [List.getElem?_set_ne here] at at2
    have other : g.flow ≠ src.flow := fun same' => here (lone j g at2 same').symm
    refine agree g (List.mem_of_getElem? at2) s b kind ?_
    rcases List.mem_append.mp row with old | row
    · exact List.mem_append_left _ old
    · rcases List.mem_cons.mp row with eq | old
      · exact absurd ((congrArg Prod.fst eq).trans pre.flow) other
      · exact List.mem_append_right _ (.tail _ old)

end DispatchProof.HostArm

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open HostArm (Boarded scores sacked)

/-- The scoreboards of a host state. -/
theorem Boards.boarded {h : image.HostState} (all : Boarded h.generators.val (scores h.tcp_receivers)) : Boards h := by
  intro t table
  obtain ⟨alone, agree, -⟩ := all ⟨t.senders, t.bbr⟩ (by rw [table]; rfl)
  exact ⟨alone, agree⟩

/-- **A due timer without a SACK row** belongs to a sender without a scoreboard. -/
theorem unexpired {h : image.HostState} {a : event.Event} (none' : scalar.sack.expired h a = ok none) {g : image.FlowGeneratorState}
    (inside : g ∈ h.generators.val) (due : TcpProof.Host.fires a g = true) : HostArm.Unboarded (scores h.tcp_receivers) g.flow := by
  intro rows b is row
  obtain ⟨table, mode, rfl⟩ := HostArm.scores_table.mp is
  have eq := OnSpec.Sack.expired_spec none'
  unfold OnSpec.Sack.expiryOf at eq
  rw [mode] at eq
  have missed := List.find?_eq_none.mp (Option.map_eq_none_iff.mp eq.symm) g inside
  simp only [OnSpec.Sack.expiryMatch, due, Bool.true_and, List.any_eq_true, beq_iff_eq] at missed
  exact missed ⟨_, row, rfl⟩

open OnSpec.Sack in
/-- **What the start or an acknowledgment needs for the specification of its step.** -/
theorem Boards.takes {h : image.HostState} (B : Boards h) {src : scalar.tcp.Source} {position : Usize} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} {input : scalar.sack.Input} (on : sacked h.tcp_receivers src.flow true = true) (at' : h.generators.val[position.val]? = some g)
    (flow : g.flow = src.flow) (kind : g.kind = .Tcp s) (good : TcpProof.Host.Valid s)
    (branch : match input with
      | .Start => deadline s = none
      | .Feedback p => p.flow = src.flow ∧ ((∃ h, p.kind = .TcpAck h) ∨ ∃ h, p.kind = .TcpSackAck h)
      | .Expiry => deadline s = some src.now.val) :
    ∃ rows, rows.gen = g ∧ rows.tcp = s ∧ StepInputs src h position input rows (deadline s) := by
  obtain ⟨_, b, is, row⟩ := HostArm.sacked_sender.mp on
  obtain ⟨table, mode, rfl⟩ := HostArm.scores_table.mp is
  obtain ⟨alone, agree⟩ := B table mode
  obtain ⟨rep, room⟩ := agree g (List.mem_of_getElem? at') s b kind (flow ▸ row)
  obtain ⟨before, after, eq⟩ := List.append_of_mem row
  refine ⟨⟨g, s, b, table, before, after⟩, rfl, rfl, at', flow, kind, mode, eq, fun row inside same' => ?_, rep, rfl, good.flight, room, branch⟩
  rw [eq, List.map_append, List.map_cons, List.nodup_append] at alone
  exact alone.2.2 _ (List.mem_map_of_mem inside) _ List.mem_cons_self same'

end DispatchProof.TcpTimeout
