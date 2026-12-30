import Proof.Queue.Bridge
import Proof.Trim.Admit

/-!
# The class `high` of a port

`Holds` relates the state of a port in Rust to the class `high` of `TrimSpec.Port`. The data of the port is not in this state:
`arrive` says by its outcome what the caller does with it (`after`).
-/

namespace TrimProof

open Aeneas Aeneas.Std Result Protocols RustTime

/-- A port stores the high queue either directly or alongside SACK
options. Only the trimming state changes on a high-queue operation. -/
def withTrim (side : Option image.SackPort) (q : trim.TrimQueueState) : Option image.SwitchLinkControl :=
  match side with
  | none => some (.Trim q)
  | some p => some (.Sack { p with trim := some q })

theorem trim_mut_eq (side : Option image.SackPort) (q : trim.TrimQueueState) :
    ∃ put, image.SwitchLinkControl.trim_mut (withTrim side q) = ok (some q, put) ∧
      ∀ q', put (some q') = withTrim side q' := by
  cases side <;> simp [withTrim, image.SwitchLinkControl.trim_mut]

/-- `high` has the packets of the class in their order, with their bytes, and the count of trimmed packets. -/
structure Holds (q : trim.TrimQueueState) (p : TrimSpec.Port) : Prop where
  order : q.high.contents.map (·.val) = p.high.map TrimSpec.Packet.payload
  bytes : q.high_bytes.val = TrimSpec.bytesOf p.high
  count : q.trimmed_packets.val = p.trimmed

/-- What the caller tells of an arriving packet. The decision about data is that of the queue. The class of the flow has to be right
only if this decision is a drop. -/
def Tells (policy : QueueSpec.Policy) (u : Nat) (p : TrimSpec.Port) (m : QueueSpec.MarkPoint)
    (x : TrimSpec.Packet) : trim.TrimArrival → Prop
  | .Trimmed => ∃ l, x.kind = .trimmed l
  | .Control => x.kind = .control
  | .Data decision trimmable => ∃ t a, x.kind = .data t ∧
      policy.decide p.data.length (TrimSpec.bytesOf p.data) { x.asData with capable := m = .arrival } u = some a ∧
      decision = EcnProof.action (QueueProof.toAqm a) ∧ (a = .drop → trimmable = t)

/-- The port after an outcome, and its name in the specification. -/
def after (c : TrimSpec.Config) (lastHop : Bool) (p : TrimSpec.Port) (x : TrimSpec.Packet) :
    trim.TrimOutcome → TrimSpec.Port × TrimSpec.Outcome
  | .Queued => ({ p with data := p.data ++ [x] }, .queued)
  | .Marked => ({ p with data := p.data ++ [{ x with ce := true }] }, .marked)
  | .High => ({ p with high := p.high ++ [x] }, .queued)
  | .Trimmed _ => ({ p with high := p.high ++ [TrimSpec.trim c lastHop x], trimmed := p.trimmed + 1 }, .trimmed)
  | .Dropped => ({ p with dropped := p.dropped + 1 }, .dropped)

theorem bytes_append (l : List TrimSpec.Packet) (x : TrimSpec.Packet) :
    TrimSpec.bytesOf (l ++ [x]) = TrimSpec.bytesOf l + x.bytes := by
  simp [TrimSpec.bytesOf]

/-- `join_high` keeps a packet exactly if the class then holds at most `limit`. -/
theorem join_spec (q : trim.TrimQueueState) (id : event.PayloadId) (size limit : U64) :
    ∃ q', trim.join_high q id size limit = ok (decide (q.high_bytes.val + size.val ≤ limit.val), q') ∧
      if q.high_bytes.val + size.val ≤ limit.val then
        q'.high.contents = q.high.contents ++ [id] ∧ q'.high_bytes.val = q.high_bytes.val + size.val ∧
          q'.trimmed_packets = q.trimmed_packets ∧ q'.config = q.config
      else q' = q := by
  have hl := U64.le_max limit
  unfold trim.join_high
  by_cases big : limit.val < size.val
  · refine ⟨q, ?_, ?_⟩
    · simp [UScalar.lt_equiv, big]; omega
    · rw [ite_eq_right (by omega)]
  obtain ⟨room, hroom, vroom, _⟩ := success (U64.sub_spec (x := limit) (y := size) (by omega))
  by_cases full : room.val < q.high_bytes.val
  · refine ⟨q, ?_, ?_⟩
    · simp [UScalar.lt_equiv, big, hroom, full]; omega
    · rw [ite_eq_right (by omega)]
  obtain ⟨sum, hsum, vsum⟩ := success (U64.add_spec (x := q.high_bytes) (y := size) (by rw [U64.max_eq]; omega))
  have fits : q.high_bytes.val + size.val ≤ limit.val := by omega
  obtain ⟨high, joined, contents⟩ : ∃ high, q.high.push_back id = ok high ∧ high.contents = q.high.contents ++ [id] := ⟨_, rfl, rfl⟩
  refine ⟨{ q with high := high, high_bytes := sum }, ?_, ?_⟩
  · simp [UScalar.lt_equiv, big, hroom, full, hsum, fits, joined]
  · rw [ite_eq_left fits]
    exact ⟨contents, vsum, rfl, rfl⟩

/-- **`arrive` is `OnRX` of the specification.** `out` tells the caller what to do with the data and the packet. -/
theorem arrive_refines (c : trim.TrimConfig) (policy : QueueSpec.Policy) (lastHop : Bool) (u : Nat) (m : QueueSpec.MarkPoint)
    (q : trim.TrimQueueState) (p : TrimSpec.Port) (x : TrimSpec.Packet) (id : event.PayloadId) (size : U64) (a : trim.TrimArrival)
    (hc : q.config = c) (held : Holds q p) (named : id.val = x.payload) (bytes : size.val = x.bytes)
    (tells : Tells policy u p m x a) (room : p.trimmed + 1 < 2 ^ 64) :
    ∃ out q', trim.arrive q id size a = ok (out, q') ∧
      TrimSpec.arrive (configOf c) policy lastHop u p x m = some (after (configOf c) lastHop p x out) ∧
      Holds q' (after (configOf c) lastHop p x out).1 ∧ q'.config = c ∧
      (∀ n, out = .Trimmed n → n.val = (TrimSpec.trim (configOf c) lastHop x).bytes) := by
  cases a with
  | Trimmed =>
    obtain ⟨l, kind⟩ := tells
    obtain ⟨q', run, spec⟩ := join_spec q id size q.config.trimmed_capacity_bytes
    simp only [trim.arrive, run, bind_ok, TrimSpec.arrive, kind, TrimSpec.toHigh, TrimSpec.Config.highLimit]
    rw [held.bytes, bytes, hc] at spec ⊢
    by_cases fits : TrimSpec.bytesOf p.high + x.bytes ≤ c.trimmed_capacity_bytes.val
    · rw [ite_eq_left fits] at spec
      refine ⟨.High, q', by simp [fits], by simp [after, fits], ?_, spec.2.2.2, by simp⟩
      exact ⟨by simp [after, spec.1, held.order, named], spec.2.1.trans (bytes_append _ _).symm,
        by rw [spec.2.2.1]; exact held.count⟩
    · rw [ite_eq_right fits] at spec
      exact ⟨.Dropped, q', by simp [fits], by simp [after, fits], by rw [spec]; exact ⟨held.order, held.bytes, held.count⟩,
        by rw [spec, hc], by simp⟩
  | Control =>
    have kind : x.kind = .control := tells
    obtain ⟨q', run, spec⟩ := join_spec q id size q.config.control_capacity_bytes
    simp only [trim.arrive, run, bind_ok, TrimSpec.arrive, kind, TrimSpec.toHigh, TrimSpec.Config.highLimit]
    rw [held.bytes, bytes, hc] at spec ⊢
    by_cases fits : TrimSpec.bytesOf p.high + x.bytes ≤ c.control_capacity_bytes.val
    · rw [ite_eq_left fits] at spec
      refine ⟨.High, q', by simp [fits], by simp [after, fits], ?_, spec.2.2.2, by simp⟩
      exact ⟨by simp [after, spec.1, held.order, named], spec.2.1.trans (bytes_append _ _).symm,
        by rw [spec.2.2.1]; exact held.count⟩
    · rw [ite_eq_right fits] at spec
      exact ⟨.Dropped, q', by simp [fits], by simp [after, fits], by rw [spec]; exact ⟨held.order, held.bytes, held.count⟩,
        by rw [spec, hc], by simp⟩
  | Data decision trimmable =>
    obtain ⟨t, act, kind, decided, same, class_⟩ := tells
    subst same
    simp only [trim.arrive, TrimSpec.arrive, kind, decided, Option.map_some]
    cases act with
    | enqueue => exact ⟨.Queued, q, rfl, rfl, ⟨held.order, held.bytes, held.count⟩, hc, by simp⟩
    | mark => exact ⟨.Marked, q, rfl, by simp [after, kind], ⟨held.order, held.bytes, held.count⟩, hc, by simp⟩
    | drop =>
      rw [class_ rfl]
      cases t with
      | false => exact ⟨.Dropped, q, rfl, by simp [after], ⟨held.order, held.bytes, held.count⟩, hc, by simp⟩
      | true =>
        -- The size after the trim.
        obtain ⟨cut, cutRun, cutVal⟩ : ∃ cut : U64, (if size < q.config.size_bytes then ok size else ok q.config.size_bytes) = ok cut ∧
            cut.val = (TrimSpec.trim (configOf c) lastHop x).bytes := by
          have shape : (TrimSpec.trim (configOf c) lastHop x).bytes = min x.bytes c.size_bytes.val := rfl
          rw [shape, ← bytes, hc]
          by_cases less : size < c.size_bytes
          · exact ⟨size, by simp [less], by rw [UScalar.lt_equiv] at less; omega⟩
          · exact ⟨c.size_bytes, by simp [less], by rw [UScalar.lt_equiv] at less; omega⟩
        obtain ⟨q', run, spec⟩ := join_spec q id cut q.config.trimmed_capacity_bytes
        have limit : (configOf c).highLimit (TrimSpec.trim (configOf c) lastHop x).kind = c.trimmed_capacity_bytes.val := rfl
        simp only [EcnProof.action, QueueProof.toAqm, ite_true, cutRun, bind_ok, run, TrimSpec.toHigh, limit]
        rw [held.bytes, cutVal, hc] at spec ⊢
        by_cases fits : TrimSpec.bytesOf p.high + (TrimSpec.trim (configOf c) lastHop x).bytes ≤ c.trimmed_capacity_bytes.val
        · rw [ite_eq_left fits] at spec
          refine ⟨.Trimmed cut, { q' with trimmed_packets := core.num.U64.wrapping_add q'.trimmed_packets 1#u64 },
            by simp [fits, lift], by simp [after, fits], ⟨?_, ?_, ?_⟩, spec.2.2.2, by rintro n ⟨⟩; exact cutVal⟩
          · simp [after, spec.1, held.order, named, TrimSpec.trim]
          · exact spec.2.1.trans (bytes_append _ _).symm
          · have := held.count
            simp only [spec.2.2.1, core.num.U64.wrapping_add_val_eq, after]
            rw [this]; exact Nat.mod_eq_of_lt (by rw [UScalar.size_def, UScalarTy.U64_numBits_eq]; exact room)
        · rw [ite_eq_right fits] at spec
          exact ⟨.Dropped, q', by simp [fits], by simp [after, fits],
            by rw [spec]; exact ⟨held.order, held.bytes, held.count⟩, by rw [spec, hc], by simp⟩

/-- An empty port. -/
theorem new_refines (c : trim.TrimConfig) :
    ∃ q, trim.TrimQueueState.new c = ok q ∧ q.config = c ∧ Holds q .empty := by
  obtain ⟨high, made, none_⟩ : ∃ high,
      alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default event.PayloadId = ok high ∧
        high.contents = [] := ⟨_, rfl, rfl⟩
  exact ⟨⟨c, high, 0#u64, 0#u64⟩, by simp [trim.TrimQueueState.new, made], rfl, by simp [none_, TrimSpec.Port.empty], rfl, rfl⟩

/-- **The next packet of an idle port, if `high` has one.** `next_high` names the oldest packet of `high` and `take_high` takes it out,
as `serve` of the specification does under each discipline of the data. -/
theorem serve_high (discipline : List TrimSpec.Packet → Option Nat) (q : trim.TrimQueueState) (p : TrimSpec.Port)
    (x : TrimSpec.Packet) (rest : List TrimSpec.Packet) (size : U64) (held : Holds q p) (idle : p.busy = none)
    (first : p.high = x :: rest) (bytes : size.val = x.bytes) :
    ∃ id q' p', trim.next_high q = ok (some id) ∧ id.val = x.payload ∧ trim.take_high q size = ok (some id, q') ∧
      TrimSpec.serve discipline p = some (p', some x) ∧ Holds q' p' ∧ q'.config = q.config := by
  have order := held.order
  rw [first] at order
  obtain ⟨id, tail, contents, named, others⟩ := List.map_eq_cons_iff.mp order
  have sum : TrimSpec.bytesOf p.high = x.bytes + TrimSpec.bytesOf rest := by rw [first]; simp [TrimSpec.bytesOf]
  have total := held.bytes
  obtain ⟨left, hleft, vleft, _⟩ := success (U64.sub_spec (x := q.high_bytes) (y := size) (by omega))
  obtain ⟨high, popped, others'⟩ : ∃ high, q.high.pop_front = ok (some id, high) ∧ high.contents = tail :=
    ⟨_, by rw [alloc.collections.vec_deque.VecDeque.pop_front, contents]; rfl, rfl⟩
  have enough : ¬ q.high_bytes.val < size.val := by omega
  refine ⟨id, { q with high := high, high_bytes := left }, { p with high := rest, busy := some x }, ?_, named, ?_, ?_, ?_, rfl⟩
  · simp [trim.next_high, alloc.collections.vec_deque.VecDeque.front, contents, core.option.OptionShared0T.copied]
  · simp [trim.take_high, UScalar.lt_equiv, enough, popped, hleft]
  · simp [TrimSpec.serve, idle, first]
  · exact ⟨by rw [others']; exact others, by simp only []; omega, held.count⟩

/-- **Without a packet in `high`** the discipline chooses a data packet, and `high` stays as it is. -/
theorem serve_data (discipline : List TrimSpec.Packet → Option Nat) (q : trim.TrimQueueState) (p : TrimSpec.Port)
    (held : Holds q p) (idle : p.busy = none) (none_ : p.high = []) :
    trim.next_high q = ok none ∧ ∃ p' x, TrimSpec.serve discipline p = some (p', x) ∧ Holds q p' ∧ p'.high = [] := by
  have order := held.order
  rw [none_, List.map_nil, List.map_eq_nil_iff] at order
  refine ⟨by simp [trim.next_high, alloc.collections.vec_deque.VecDeque.front, order, core.option.OptionShared0T.copied], ?_⟩
  simp only [TrimSpec.serve, idle, none_]
  split
  · exact ⟨_, _, rfl, held, none_⟩
  · exact ⟨_, _, rfl, ⟨by rw [held.order, none_], by rw [held.bytes, none_], held.count⟩, rfl⟩

end TrimProof
