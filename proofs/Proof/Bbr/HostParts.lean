import Proof.Bbr.Open
import Proof.Bbr.Ack
import Proof.Tcp.Arm
import Proof.Tcp.Receive
import Proof.PacketStore.Basic

/-!
# The host around a sender with BBR: its parts

What the parts of a host do that all flows with selective acknowledgements share: the packets of a step get their numbers
(`attempts_spec`), the resend timer starts (`arm_ran`), an ACK takes its option (`read_ack_spec`), and a table gives the entry of
a flow (`table_mut`). [Host](Host.lean) puts them together.
-/

namespace BbrProof.Host

open Aeneas Aeneas.Std Result RustTime
open SackProof (Rep senderOf segmentOf ackOf)
open TcpProof (stepped)
open TcpProof.Host (armed install clock)
open RustTime.image (HostState SackHost TcpTimerState TcpAckHeader GeneratorStatus)

abbrev Source := scalar.tcp.Source
abbrev Generator := image.FlowGeneratorState
abbrev Tcp := image.TcpGenerator
abbrev Packet := image.PacketDescriptor
abbrev Packets := alloc.vec.Vec Packet
abbrev Timer := TcpTimerState

/-- Sequence, size, resend bit and timestamp all belong to this attempt. -/
def Carries (src : Source) (id : ℕ) (s : SackSpec.Segment) (p : Packet) : Prop :=
  p.id.val = id ∧ p.flow = src.flow ∧ p.ecn_marked = false ∧ p.size_bytes.val = s.size ∧
  ∃ h, p.kind = .TcpData h ∧ h.sequence.val = s.start ∧ h.sent_time_ns = src.now ∧
    h.retransmission = s.again

def freshCount : List SackSpec.Segment → ℕ
  | [] => 0
  | s :: rest => (if s.again then 0 else 1) + freshCount rest

def freshBytes : List SackSpec.Segment → ℕ
  | [] => 0
  | s :: rest => (if s.again then 0 else s.size) + freshBytes rest

def lastAttempt (old : U64) (ps : List Packet) : U64 :=
  (ps.getLast?.map (·.id)).getD old

/-- Allocation advances for every segment. Only new data advances the
two counters. All other fields of both input rows are preserved. -/
structure Attempts (src : Source) (ss : List SackSpec.Segment) (gen : Generator)
    (tcp : Tcp) (cursor : U64) (ps : List Packet) (gen' : Generator) (tcp' : Tcp)
    (cursor' : U64) : Prop where
  length : ps.length = ss.length
  packet : ∀ i s, ss[i]? = some s →
    ∃ p, ps[i]? = some p ∧ Carries src (src.node.val + src.nodes.val * (cursor.val + i)) s p
  advance : cursor'.val = cursor.val + ss.length
  count : gen'.packets_emitted.val = gen.packets_emitted.val + freshCount ss
  bytes : gen'.bytes_emitted.val = gen.bytes_emitted.val + freshBytes ss
  generator : gen' = { gen with
    packets_emitted := gen'.packets_emitted
    bytes_emitted := gen'.bytes_emitted }
  transport : tcp' = { tcp with last_attempt := lastAttempt tcp.last_attempt ps }

/-! Successful allocation already supplies the arithmetic bounds. -/

theorem add_ok {node : event.NodeId} {a b value : U64}
    (run : scalar.tcp.add node a b = ok (.Ok value)) :
    value.val = a.val + b.val := by
  by_cases room : a.val + b.val ≤ TcpProof.Host.word
  · obtain ⟨v, add, sum⟩ := TcpProof.Host.add node a b room
    rw [run, ok.injEq, core.result.Result.Ok.injEq] at add
    exact add.symm ▸ sum
  · rw [TcpProof.Host.overflow node a b (Nat.lt_of_not_ge room), ok.injEq] at run
    contradiction

private theorem allocated {node : event.NodeId} {nodes cursor next id : U64}
    (run : scalar.tcp.allocate node nodes cursor = ok (.Ok id, next)) :
    id.val = node.val + nodes.val * cursor.val ∧ next.val = cursor.val + 1 := by
  have result := EventProof.from_node_sequence_refines node nodes cursor
  dsimp only at result
  split at result
  · rename_i h
    have space : TcpProof.Host.Space node nodes cursor (0 + 1) := by
      rw [show U64.max = TcpProof.Host.word by simp [U64.max_eq, TcpProof.Host.word, TcpStream.word]] at h
      refine ⟨h.1, ?_⟩
      intro i less
      have : i = 0 := by omega
      subst i
      exact h.2
    obtain ⟨v, c, call, eq, step, _⟩ := TcpProof.Host.allocate node nodes cursor space
    rw [run, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact ⟨eq, step⟩
  · simp [scalar.tcp.allocate, scalar.allocate_payload_id, result, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run

theorem pushed {α : Type} {xs ys : alloc.vec.Vec α} {x : α}
    (run : alloc.vec.Vec.push xs x = ok ys) :
    ys.val = xs.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [ok.injEq] at run
    rw [← run, alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at run

private structure Charge (s : sack.Segment) (g mid : Generator) : Prop where
  count : mid.packets_emitted.val = g.packets_emitted.val + if s.again then 0 else 1
  bytes : mid.bytes_emitted.val = g.bytes_emitted.val + if s.again then 0 else s.size.val
  frame : mid = { g with packets_emitted := mid.packets_emitted, bytes_emitted := mid.bytes_emitted }

private theorem prepend {src : Source} {s : sack.Segment} {ss : List SackSpec.Segment}
    {g mid g' : Generator} {t t' : Tcp} {cursor next cursor' id : U64} {ps : List Packet}
    (value : id.val = src.node.val + src.nodes.val * cursor.val)
    (inc : next.val = cursor.val + 1) (charge : Charge s g mid)
    (tail : Attempts src ss mid {t with last_attempt := id} next ps g' t' cursor') :
    Attempts src (segmentOf s :: ss) g t cursor
      (TcpProof.Host.segment src id s.start s.size s.again :: ps) g' t' cursor' := by
  refine ⟨congrArg Nat.succ tail.length, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x selected
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst x
      exact ⟨_, rfl, value, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩
    | succ i =>
      obtain ⟨p, at_i, match_i⟩ := tail.packet i x selected
      rw [inc, show cursor.val + 1 + i = cursor.val + i.succ by omega] at match_i
      exact ⟨p, at_i, match_i⟩
  · rw [tail.advance, inc, List.length_cons]; omega
  · rw [tail.count, charge.count, freshCount, Nat.add_assoc]; rfl
  · rw [tail.bytes, charge.bytes, freshBytes, Nat.add_assoc]; rfl
  · exact tail.generator.trans (congrArg (fun a : Generator =>
      { a with packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted }) charge.frame)
  · rw [tail.transport]
    cases ps <;> rfl

private theorem attempts_loop (src : Source) (out : Slice sack.Segment) (ps : Packets)
    (g' : Generator) (t' : Tcp) (cursor' : U64) :
    ∀ (n : ℕ) (i : Usize) (g : Generator) (t : Tcp) (cursor : U64) (acc : Packets),
      out.val.length - i.val = n →
      scalar.sack.attempts_loop src.node src.nodes src.flow src.now out g t cursor src.node acc i =
        ok (.Ok ps, g', t', cursor') →
      ∃ tail, ps.val = acc.val ++ tail ∧
        Attempts src ((out.val.drop i.val).map segmentOf) g t cursor tail g' t' cursor' := by
  intro n
  induction n with
  | zero =>
    intro i g t cursor acc remain run
    have done : ¬ i.val < out.val.length := by omega
    rw [scalar.sack.attempts_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, done, ↓reduceIte,
      ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]
    exact ⟨[], (List.append_nil _).symm, rfl, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro i g t cursor acc remain run
    have lt : i.val < out.val.length := by omega
    let s := out.val[i.val]
    have read : out.index_usize i = ok s := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt, s]
    obtain ⟨j, add, next_i⟩ := StoreProof.succ_usize i (by scalar_tac)
    rw [scalar.sack.attempts_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, lt, ↓reduceIte, read, bind_ok] at run
    obtain ⟨⟨res, next⟩, call, run⟩ := stepped run
    cases res with
    | Err err =>
      simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok id =>
      obtain ⟨value, inc⟩ := allocated call
      let p := TcpProof.Host.segment src id s.start s.size s.again
      have packet : src.data id s.start s.size s.again = ok p := rfl
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, packet, add] at run
      have charged : ∃ mid, Charge s g mid ∧
          (do
            let more ← alloc.vec.Vec.push acc p
            scalar.sack.attempts_loop src.node src.nodes src.flow src.now out mid
              { t with last_attempt := id } next src.node more j) = ok (.Ok ps, g', t', cursor') := by
        by_cases retry : s.again
        · rw [ite_eq_left retry] at run
          exact ⟨g, ⟨by rw [ite_eq_left retry, Nat.add_zero], by rw [ite_eq_left retry, Nat.add_zero], rfl⟩, run⟩
        rw [ite_eq_right retry] at run
        obtain ⟨count, countCall, run⟩ := stepped run
        cases count with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at run
        | Ok count =>
          simp only [bind_ok] at run
          obtain ⟨bytes, bytesCall, run⟩ := stepped run
          cases bytes with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at run
          | Ok bytes =>
            simp only [bind_ok] at run
            exact ⟨{ g with packets_emitted := count, bytes_emitted := bytes },
              ⟨by rw [ite_eq_right retry]; exact add_ok countCall,
               by rw [ite_eq_right retry]; exact add_ok bytesCall, rfl⟩, run⟩
      obtain ⟨mid, charge, rest⟩ := charged
      obtain ⟨more, push, loop⟩ := stepped rest
      obtain ⟨tail, eq, spec⟩ := ih j mid { t with last_attempt := id } next more (by omega) loop
      rw [next_i] at spec
      rw [List.drop_eq_getElem_cons lt, List.map_cons]
      exact ⟨p :: tail, by rw [eq, pushed push, List.append_assoc]; rfl,
        prepend value inc charge spec⟩

/-- A successful call returns the ordered data attempts and the exact
updated stream cursor, fresh counters and last attempt. -/
theorem attempts_spec {src : Source} {out : Slice sack.Segment} {gen gen' : Generator}
    {tcp tcp' : Tcp} {cursor cursor' : U64} {ps : Packets}
    (run : scalar.sack.attempts src out gen tcp cursor = ok (.Ok ps, gen', tcp', cursor')) :
    Attempts src (out.val.map segmentOf) gen tcp cursor ps.val gen' tcp' cursor' := by
  obtain ⟨tail, eq, spec⟩ := attempts_loop src out ps gen' tcp' cursor' out.val.length
    0#usize gen tcp cursor (alloc.vec.Vec.new _) (by simp) run
  have same : ps.val = tail := eq
  rw [same]
  simpa using spec

private theorem checked_sum {x y z : U64} (h : U64.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have eq := TcpProof.Admit.add_opt x y
  rw [h, Option.map_some] at eq
  split at eq
  · exact Option.some.inj eq
  · contradiction

theorem arm_ran {src : Source} {g g' : Tcp} {r : Bool} {timer : Option TcpTimerState}
    (flight : g.bytes_in_flight.val = g.next_sequence.val - g.highest_ack.val)
    (run : scalar.tcp.arm src g r = ok (.Ok timer, g')) :
    g' = armed g timer ∧ timer.map clock = install src g r := by
  by_cases enabled : TcpProof.Host.CanArm g r
  · have nonzero : g.bytes_in_flight ≠ 0#u64 := by
      rw [ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 from rfl, flight]
      have := enabled.2.2
      omega
    simp only [scalar.tcp.arm, enabled.1, Bool.false_eq_true, ↓reduceIte, enabled.2.1,
      core.option.Option.is_some, Option.isSome, nonzero, lift, bind_ok] at run
    obtain ⟨count, add, run⟩ := stepped run
    cases count with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok gen =>
      have next : gen.val = g.timer_generation.val + 1 := add_ok add
      cases time : U64.checked_add src.now g.rto_ns with
      | none =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or, time,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | some t =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or, time,
          bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl⟩ := run
        refine ⟨rfl, ?_⟩
        rw [TcpProof.Host.install_eq _ _ _ enabled]
        simp only [Option.map_some, clock, checked_sum time, next]
  · have no : install src g r = none := by
      cases eq : install src g r with
      | none => rfl
      | some _ => exact absurd ((TcpProof.Host.installs_iff _ _ _).mp (by rw [eq]; rfl)) enabled
    have skip : scalar.tcp.arm src g r = ok (.Ok none, g) := by
      cases r with
      | true => rfl
      | false =>
        cases h : g.active_timer with
        | some _ =>
          simp only [scalar.tcp.arm, Bool.false_eq_true, ↓reduceIte, h,
            core.option.Option.is_some, Option.isSome]
        | none =>
          have zero : g.bytes_in_flight.val = 0 := by
            simp [TcpProof.Host.CanArm, h] at enabled
            omega
          simp only [scalar.tcp.arm, Bool.false_eq_true, ↓reduceIte, h,
            core.option.Option.is_some, Option.isSome, UScalar.eq_equiv, show (0#u64).val = 0 from rfl, zero]
    rw [skip, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, no.symm⟩

/-! ## The tables of a host -/

/-- The entry of a flow, and the table with another one in its place. -/
theorem table_mut {V : Type} {flow : event.FlowId} {v : V} {m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global}
    {before after : List (event.FlowId × V)} (entries : m.entries = before ++ (flow, v) :: after) (first : ∀ e ∈ before, e.1 ≠ flow) :
    ∃ back, alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow = ok (some v, back) ∧
      ∀ v', back (some v') = ⟨before ++ (flow, v') :: after⟩ := by
  have found : Entries.split (core.borrow.Borrow.Blanket event.FlowId).borrow event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries =
      ok (some (before, flow, v, after)) := by
    rw [entries]
    show Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp flow (before ++ (flow, v) :: after) = _
    clear entries
    induction before with
    | nil => simp [Entries.split, event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
    | cons item tail ih =>
      obtain ⟨k, w⟩ := item
      have h : k ≠ flow := first _ List.mem_cons_self
      specialize ih (fun item hi => first item (List.mem_cons_of_mem _ hi))
      have ne : core.cmp.impls.OrdU64.cmp flow k ≠ .eq := by
        simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
      simp only [List.cons_append, Entries.split, bind_ok, event.FlowId.Insts.CoreCmpOrd.cmp]
      cases cmp : core.cmp.impls.OrdU64.cmp flow k <;> simp only [ih, bind_ok]
  refine ⟨fun | none => m | some v' => ⟨before ++ (flow, v') :: after⟩, ?_, fun _ => rfl⟩
  unfold alloc.collections.btree.map.BTreeMap.get_mut
  rw [found, bind_ok]
  exact congrArg (fun f => ok (some v, f)) (funext fun x => by cases x <;> rfl)

/-! ## The option beside an ACK -/

abbrev Replies := alloc.collections.btree.map.BTreeMap event.PayloadId image.SackReply alloc.alloc.Global

def emptyBlocks : sack.SackBlocks := ⟨0#usize, Array.repeat 4#usize ⟨0#u64, 0#u64⟩⟩

def readOption (live : Replies) (id : event.PayloadId) : Option image.SackReply :=
  (live.entries.find? fun item => item.1 == id).map Prod.snd

def consume (live : Replies) (id : event.PayloadId) : Replies :=
  ⟨live.entries.filter fun item => !(item.1 == id)⟩

/-- What the sender reads in an ACK: the header itself, or with the option that travels beside it. That option is then gone. -/
def Decoded (p : Packet) (live live' : Replies) (header : TcpAckHeader) (blocks : sack.SackBlocks) : Prop :=
  (p.kind = .TcpAck header ∧ live' = live ∧ blocks = emptyBlocks) ∨
  ∃ h row, p.kind = .TcpSackAck h ∧ readOption live p.id = some row ∧ live' = consume live p.id ∧
    header = ⟨h.acknowledgment, row.acknowledged_bytes, h.echoed_sent_time_ns⟩ ∧
    blocks.count.val = h.block_count.val ∧ blocks.ranges = row.ranges

private theorem remove_entries (id : event.PayloadId)
    (rows : List (event.PayloadId × image.SackReply)) :
    Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp id rows =
      ok ((rows.find? fun item => item.1 == id).map Prod.snd) ∧
    Entries.others ok event.PayloadId.Insts.CoreCmpOrd.cmp id rows =
      ok (rows.filter fun item => !(item.1 == id)) := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons item tail ih =>
    obtain ⟨k, v⟩ := item
    obtain ⟨find, filter⟩ := ih
    by_cases h : k = id
    · subst k
      simp only [Entries.find, Entries.others, bind_ok, filter, List.find?_cons, List.filter_cons]
      simp [event.PayloadId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
    · have ne : core.cmp.impls.OrdU64.cmp id k ≠ .eq := by
        simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
      simp only [Entries.find, Entries.others, bind_ok, filter, List.find?_cons, List.filter_cons,
        event.PayloadId.Insts.CoreCmpOrd.cmp]
      have diff : (k == id) = false := beq_eq_false_iff_ne.mpr h
      cases cmp : core.cmp.impls.OrdU64.cmp id k <;> simp [find, diff]

private theorem remove_reply (live : Replies) (id : event.PayloadId) :
    alloc.collections.btree.map.BTreeMap.remove
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
      event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd live id =
      ok (readOption live id, consume live id) := by
  obtain ⟨find, filter⟩ := remove_entries id live.entries
  unfold alloc.collections.btree.map.BTreeMap.remove Entries.remove
  change (do
    let (o, rows) ← (do
      let o ← Entries.find ok event.PayloadId.Insts.CoreCmpOrd.cmp id live.entries
      let rows ← Entries.others ok event.PayloadId.Insts.CoreCmpOrd.cmp id live.entries
      ok (o, rows))
    ok (o, (⟨rows⟩ : Replies))) = _
  simp [find, filter, readOption, consume]

theorem feedback_count {node : event.NodeId} {gen mid : Generator}
    (run : scalar.apply_generator_feedback gen node = ok (.Ok (), mid)) :
    mid = { gen with feedback.arrivals := mid.feedback.arrivals } ∧
    mid.feedback.arrivals.val = gen.feedback.arrivals.val + 1 := by
  cases added : U64.checked_add gen.feedback.arrivals 1#u64 with
  | none =>
    simp [scalar.apply_generator_feedback, added, core.option.Option.ok_or, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some n =>
    simp only [scalar.apply_generator_feedback, added, core.option.Option.ok_or, lift,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq, Prod.mk.injEq,
      true_and] at run
    subst mid
    exact ⟨rfl, checked_sum added⟩

private theorem plain_blocks : sack.SackBlocks.Insts.CoreDefaultDefault.default = ok emptyBlocks := by
  simp only [sack.SackBlocks.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    sack.Range.Insts.CoreDefaultDefault.default, bind_tc_ok]
  rw [bind_ok]
  rfl

private theorem count_cast (n : U8) : (UScalar.cast .Usize n).val = n.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

/-- **Reading an ACK.** Only an ACK is read, and only if its option is there. -/
theorem read_ack_spec {table table' : SackHost} {p : Packet} {header : TcpAckHeader} {blocks : sack.SackBlocks}
    (run : scalar.host.bbr.read_ack table p = ok (.Ok (header, blocks), table')) :
    table' = { table with live := table'.live } ∧ Decoded p table.live table'.live header blocks := by
  unfold scalar.host.bbr.read_ack at run
  cases kind : p.kind with
  | TcpAck h =>
    rw [kind] at run
    dsimp only at run
    rw [plain_blocks, bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    exact ⟨rfl, .inl ⟨kind, rfl, rfl⟩⟩
  | TcpSackAck h =>
    rw [kind] at run
    dsimp only at run
    rw [remove_reply, bind_ok] at run
    cases found : readOption table.live p.id with
    | none => rw [found] at run; simp at run
    | some row =>
      rw [found] at run
      change (do
        let i ← ok (UScalar.cast .Usize h.block_count)
        ok (core.result.Result.Ok (_, _), _)) = _ at run
      rw [bind_tc_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
      exact ⟨rfl, .inr ⟨h, row, kind, found, rfl, rfl, count_cast _, rfl⟩⟩
  | _ => rw [kind] at run; simp at run

/-- The read asks only for the option of its packet. -/
theorem read_ack_moved {table table' : SackHost} {p : Packet} {header : TcpAckHeader} {blocks : sack.SackBlocks} {live : Replies}
    (run : scalar.host.bbr.read_ack table p = ok (.Ok (header, blocks), table')) (same : readOption live p.id = readOption table.live p.id) :
    ∃ live', scalar.host.bbr.read_ack { table with live } p = ok (.Ok (header, blocks), { table with live := live' }) := by
  unfold scalar.host.bbr.read_ack at run ⊢
  cases kind : p.kind with
  | TcpAck h =>
    rw [kind] at run
    dsimp only at run ⊢
    rw [plain_blocks, bind_ok] at run ⊢
    rw [ok.injEq, Prod.mk.injEq] at run
    exact ⟨live, by rw [run.1]⟩
  | TcpSackAck h =>
    rw [kind] at run
    dsimp only at run ⊢
    rw [remove_reply, bind_ok] at run ⊢
    rw [same]
    cases found : readOption table.live p.id with
    | none => rw [found] at run; simp at run
    | some row =>
      rw [found] at run
      change (do
        let i ← ok (UScalar.cast .Usize h.block_count)
        ok (core.result.Result.Ok (_, _), _)) = _ at run
      rw [bind_tc_ok, ok.injEq, Prod.mk.injEq] at run
      refine ⟨consume live p.id, ?_⟩
      change (do
        let i ← ok (UScalar.cast .Usize h.block_count)
        ok (core.result.Result.Ok (_, _), _)) = _
      rw [bind_tc_ok, run.1]
  | _ => rw [kind] at run; simp at run

/-! ## The timer that a step ends -/

def retained (old : Option Timer) : sack.TimerAction → Option Timer
  | .Keep => old
  | .Stop | .Restart => none

def cancelled (src : Source) (old : Option Timer) : sack.TimerAction → Option scalar.SupersededTimer
  | .Keep => none
  | .Stop | .Restart => old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩

theorem release_spec (src : Source) (g : Tcp) (a : sack.TimerAction) : scalar.host.bbr.release_timer src.node g a =
    ok (cancelled src g.active_timer a, { g with active_timer := retained g.active_timer a }) := by
  have none' : g.active_timer = none → ({ g with active_timer := none } : Tcp) = g := by
    intro e; rw [← e]
  cases a <;> cases e : g.active_timer <;> simp [scalar.host.bbr.release_timer, retained, cancelled, e]
  all_goals first | exact (none' e).symm | (rw [← e])

end BbrProof.Host
