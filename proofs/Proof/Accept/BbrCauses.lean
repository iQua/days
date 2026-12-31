import Proof.Accept.BbrTrace

/-! # What each call of the run is for the flow, and the last book

The run does not reach the book `over`. The causes of its calls are read from the states of the engine, and the specification computes the
last book from them. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

section causes

attribute [local simp] OnSpec.Bbr.causeAt content SwitchArm.packets StoreProof.storeView StoreProof.specOf StoreProof.lookup StoreProof.payloadOf
  StoreProof.entryOf vec_lit OnSpec.Bbr.heardAck HostArm.held HostArm.states replyIn HostArm.optionsOf SackProof.pair Option.filter_some paced

/-! The first packet, and the four ACKs of the flow. -/

theorem c002 : OnSpec.Bbr.causeAt paced e001.after e002.event = .first := by
  simp [e001.after, e002.event]
theorem c045 : OnSpec.Bbr.causeAt paced e044.after e045.event = .ack ⟨0, [(1000, 2000)], 36102, false, 0⟩ := by
  simp [e044.after, e045.event]
theorem c081 : OnSpec.Bbr.causeAt paced e080.after e081.event = .ack ⟨0, [(1000, 3000)], 72203, false, 0⟩ := by
  simp [e080.after, e081.event]
theorem c095 : OnSpec.Bbr.causeAt paced e094.after e095.event = .ack ⟨0, [(1000, 4000)], 72383, false, 0⟩ := by
  simp [e094.after, e095.event]
theorem c119 : OnSpec.Bbr.causeAt paced e118.after e119.event = .ack ⟨4000, [], 78211, false, 0⟩ := by
  simp [e118.after, e119.event]

end causes

/-- What each event at host 1 is for the flow: the start, three departure events and four ACKs. The third ACK sends the lost segment again. -/
def causes : List (Nat × OnSpec.Bbr.Cause) :=
  [(0, .first), (0, .other), (1000, .other), (36102, .tick),
    (36102, .other), (37102, .other), (41110, .ack ⟨0, [(1000, 2000)], 36102, false, 0⟩), (72203, .tick),
    (72203, .other), (72383, .tick), (73203, .other), (73203, .other),
    (74203, .other), (77211, .ack ⟨0, [(1000, 3000)], 72203, false, 0⟩), (78211, .ack ⟨0, [(1000, 4000)], 72383, false, 0⟩), (78211, .other),
    (79211, .other), (83171, .ack ⟨4000, [], 78211, false, 0⟩)]

theorem read : OnSpec.Bbr.Heard paced start.state visits causes := by
  simp only [visits, List.append_assoc]
  exact
    .away (by decide) <| .here rfl (by decide) c002 <| .away (by decide) <| .here rfl (by decide) rfl <| .away (by decide) <| .here rfl (by decide) rfl <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <|
    .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .here rfl (by decide) rfl <| .here rfl (by decide) rfl <| .here rfl (by decide) rfl <| .away (by decide) <|
    .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <|
    .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <|
    .here rfl (by decide) c045 <| .here rfl (by decide) rfl <| .here rfl (by decide) rfl <| .here rfl (by decide) rfl <| .here rfl (by decide) rfl <| .here rfl (by decide) rfl <|
    .away (by decide) <| .away (by decide) <| .here rfl (by decide) rfl <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <|
    .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .here rfl (by decide) c081 <| .away (by decide) <|
    .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .here rfl (by decide) c095 <|
    .here rfl (by decide) rfl <| .here rfl (by decide) rfl <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <|
    .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .away (by decide) <| .here rfl (by decide) c119 <|
    .done

/-- **The last book of the run**: the last step was at 83171 ns. All 4000 octets are acknowledged, and no packet is in flight or marked as lost. -/
def Done (book : OnSpec.Bbr.Book) : Prop :=
  ∃ budget sender, book = .running 83171 budget sender ∧ sender.tcp.una = 4000 ∧ sender.tcp.nxt = 4000 ∧ sender.tcp.timer = none ∧
    sender.packets = [] ∧ sender.conn.inflight = 0 ∧ sender.conn.lost = 1000

/-- `Done`, as a check of what `lastBook` computes. -/
def done (book : Option OnSpec.Bbr.Book) : Bool :=
  match book with
  | some (.running last _ s) => decide (last = 83171 ∧ s.tcp.una = 4000 ∧ s.tcp.nxt = 4000 ∧ s.tcp.timer = none ∧ s.packets = [] ∧ s.conn.inflight = 0 ∧
      s.conn.lost = 1000)
  | _ => false

theorem computed : done (OnSpec.Bbr.lastBook paced causes .asleep) = true := by decide +kernel

theorem ends : ∃ book, OnSpec.Bbr.lastBook paced causes .asleep = some book ∧ Done book := by
  have yes := computed
  unfold done at yes
  split at yes
  · obtain ⟨rfl, rest⟩ := of_decide_eq_true yes
    exact ⟨_, ‹_›, _, _, rfl, rest⟩
  · cases yes

/-- **The theorem about BBR for a run that is written out.** It has 119 calls. Its flow paces its segments, the first segment is lost at a full port,
    three ACKs report blocks of SACK, and the third of them sends the segment again. All premises are discharged. The history does not reach `over`:
    its last book is `Done`. -/
theorem bbr_trace :
    let r := (launch (TRIM := true) false compiled 200001#u64 start.state visits).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state visits)) (driver (TRIM := true) false compiled 200001#u64)
        r.image (pinned (Dispatched (ranBodies false r)) origin) r.shape
        start.out before start.state () e119.out e119.state visits frames after ∧ frames.length = 119 ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger e119.state) (observe after) ∧
      OnSpec.Bbr.Whole r false paced before .asleep frames after ∧
      ∃ book, (OnSpec.Bbr.history r paced).Trace before .asleep frames after book ∧ Done book := by
  obtain ⟨before, frames, after, run, long, sees, whole, last⟩ := on_spec complete
  obtain ⟨book, is, done⟩ := ends
  exact ⟨before, frames, after, run, long, sees, whole, book, last causes book read is, done⟩

end DispatchProof.Accept.Bbr
