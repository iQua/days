import Proof.Dispatch.OnSpec.BbrCall
import Proof.Dispatch.OnSpec.BbrDeparture

/-! # The five events of a flow with BBR, from one state of the book to the next

Each theorem takes the call of `scalar.host.bbr.step` at the host of the sender. The result is a rule of the book, or a limit that
fails (`Leaves`). -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SackSpec (Segment)
open BbrProof.Host (deadline)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {f : Frame Rows} {b b' : Book}
  {gens gens' : List image.FlowGeneratorState} {o : Scores} {stages : Records}
  {src : BbrProof.Host.Source} {host host' : image.HostState} {pos : Usize} {a : BbrProof.Host.Rows} {step : scalar.host.bbr.Step}

/-! ## The rows -/

theorem Known.same {T n : Nat} {a a' : BbrProof.Host.Rows} {l : List Nat} {s : BbrSpec.Sender} (known : Known T a l n s) (tcp : a'.tcp = a.tcp)
    (board : a'.board = a.board) (row : a'.row = a.row) : Known T a' l n s := by
  obtain ⟨holds, timed, ticks⟩ := known
  cases a; cases a'
  simp only at tcp board row
  subst tcp board row
  exact ⟨holds, timed, ticks⟩

theorem Dormant.same {a a' : BbrProof.Host.Rows} {sent : Bool} (d : Dormant a sent) (tcp : a'.tcp = a.tcp)
    (board : a'.board = a.board) (row : a'.row = a.row) : Dormant a' sent := by
  obtain ⟨one, two, three⟩ := d
  cases a; cases a'
  simp only at tcp board row
  subst tcp board row
  exact ⟨one, two, three⟩

/-- Of the events in the list, only the one that was set last counts. -/
theorem Known.last {T n : Nat} {l : List Nat} {s : BbrSpec.Sender} (known : Known T a l n s) :
    Known T a (if T < a.row.armed_ns.val then [a.row.armed_ns.val] else []) n s := by
  refine ⟨known.holds, known.timed, ⟨?_, ?_, known.ticks.next, known.ticks.past⟩⟩
  · intro t mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; exact Nat.le_of_lt ‹_›
    · cases mem
  · split
    · simp [‹T < _›]
    · rfl

/-- The rows of the flow that the call reads. -/
structure Reads (p : Flow) (m : MachineState Rows) (b : Book) (off : Prop) (a : BbrProof.Host.Rows) : Prop where
  token : a.row.token = p.token
  mss : a.tcp.mss_bytes.val = p.mss
  total : a.tcp.total_bytes.val = p.total
  phase : Phase p m off a.gen a b

theorem Sends.reads (old : Sends p m b gens o stages) (w : BbrProof.Host.At src host pos a) (flow : src.flow = p.flow)
    (here : gens[p.place]? = some a.gen) (boards : scores host.tcp_receivers = o) : Reads p m b (OnSpec.Dormant stages p.place) a := by
  obtain ⟨g, t, k, r, at', named, kind, board, row, token, mss, total, phase⟩ := old
  cases here.symm.trans at'
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (w.kind.symm.trans kind)
  obtain ⟨one, two⟩ := at_rows w
  rw [boards, flow] at one two
  obtain rfl := Option.some.inj (one.symm.trans board)
  obtain rfl := Option.some.inj (two.symm.trans row)
  refine ⟨token, mss, total, ?_⟩
  cases phase with
  | asleep ready seed key rtt gate => exact .asleep (ready.same rfl rfl rfl) seed key rtt gate
  | running on at_ => exact .running on ⟨at_.known.same rfl rfl rfl, at_.event, at_.since, at_.sent⟩

theorem Alert.later {time : Nat} (has : Alert p m time) (step : Crossing run m f u) (later : f.parent.key.timeNs < time) : Alert p u time := by
  obtain ⟨e, mem, home, kind, same, rfl⟩ := has
  refine ⟨e, ?_, home, kind, same, rfl⟩
  rw [step.pending]
  exact non_timer_stays mem (by rintro rfl; exact absurd later (Nat.lt_irrefl _)) (by rw [kind]; decide)

/-! ## After a step -/

variable {rows' : BbrProof.Host.Rows} {old : Option image.TcpTimerState} {live : BbrProof.Host.Replies} {arrivals n : Nat}
  {completed : Option image.TcpAckHeader} {list out : List Segment} {s : BbrSpec.Sender}

/-- **The rows after a step** are those of the specification, and the event of the next departure is in the event list. -/
theorem Sends.after (cross : Crossing run m f u) (time : f.parent.key.timeNs = src.now.val) (flow : src.flow = p.flow)
    (node : src.node.val = p.source.id) (w : BbrProof.Host.At src host pos a)
    (left : BbrProof.Host.Left src host pos a old live arrivals completed list step host' rows') {pending : List Nat}
    (known : Known src.now.val rows' pending n s) (was : src.now.val < a.row.armed_ns.val → Alert p m a.row.armed_ns.val)
    (ops : ∀ c ∈ step.departure, Arises u c) (token : a.row.token = p.token) (mss : a.tcp.mss_bytes.val = p.mss)
    (total : a.tcp.total_bytes.val = p.total) (here : gens'[p.place]? = some rows'.gen) (on : ¬OnSpec.Dormant stages p.place) :
    Sends p u (.running src.now.val n s) gens' (scores host'.tcp_receivers) stages := by
  have place := left.at w
  obtain ⟨board, row⟩ := at_rows place
  rw [flow] at board row
  refine ⟨_, _, _, _, here, place.flow.trans flow, place.kind, board, row, ?_, ?_, ?_, .running on ⟨known.last.same rfl rfl rfl, ?_, ?_, ?_⟩⟩
  · rw [left.row]; exact token
  · rw [left.tcp.2.1]; exact mss
  · rw [left.tcp.1]; exact total
  · intro later
    change src.now.val < rows'.row.armed_ns.val at later
    change Alert p u rows'.row.armed_ns.val
    rw [left.armed] at later ⊢
    cases set : step.departure with
    | none =>
      rw [set] at later
      exact (was later).later cross (by rw [time]; exact later)
    | some c =>
      obtain ⟨e, mem, target, kind, payload, at_⟩ := ops c set
      have made := left.event c set
      rw [made] at target kind payload
      exact ⟨e, mem, target.trans node, kind, payload.trans (congrArg _ token), at_⟩
  · intro e mem
    rw [← time]; exact cross.later e mem
  · change rows'.gen.next_emission.status ≠ _
    rw [left.gen]
    simp only [BbrProof.Host.storeRow]
    split <;> simp

/-- The packets of a step. -/
theorem bears (left : BbrProof.Host.Left src host pos a old live arrivals completed list step host' rows') (flow : src.flow = p.flow) :
    List.Forall₂ (Bears p src.now.val) list step.plan.packets.val := by
  refine List.forall₂_iff_get.mpr ⟨left.length.symm, fun i inside inside' => ?_⟩
  obtain ⟨d, at', _, own, ecn, size, h, kind, first, sent, again⟩ := left.packet i _ (List.getElem?_eq_getElem inside)
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside').symm.trans at')
  exact ⟨own.trans flow, ecn, size, h, kind, first, congrArg _ sent, again⟩

/-- **What a step leaves**: a rule of the book, and unless a limit failed the rows of the specification and the packets. -/
def Turned (p : Flow) (now : Nat) (κ : Cause) (u : MachineState Rows) (b : Book) (gens' : List image.FlowGeneratorState) (host' : image.HostState)
    (stages : Records) (packets : List image.PacketDescriptor) : Prop :=
  ∃ b' out, Rule p now κ b out b' ∧ (b' ≠ .over → b'.awake ∧ Sends p u b' gens' (scores host'.tcp_receivers) stages ∧
    List.Forall₂ (Bears p now) out packets ∧ ∀ x ∈ out, Piece p.mss p.total x.start (x.start + x.size))

theorem Turned.leaves {κ : Cause} {now : Nat} {packets : List image.PacketDescriptor} (why : Leaves p now κ b) : Turned p now κ u b gens' host' stages packets :=
  ⟨.over, [], .leaves why, fun on => absurd rfl on⟩

/-! ## The start -/

/-- **The flow starts.** `first` is the packet that left before the call, if there is one. -/
theorem starts {κ : Cause} (free : κ = .other ∨ κ = .first) {sent : Bool} {first : List image.PacketDescriptor} (ready : Dormant a sent)
    (token : a.row.token = p.token) (mss : a.tcp.mss_bytes.val = p.mss) (total : a.tcp.total_bytes.val = p.total)
    (seed : a.row.seed.val = p.seed) (key : a.row.key.val = p.key) (rtt : BbrProof.knownOf a.row = p.rtt)
    (cross : Crossing run m f u) (time : f.parent.key.timeNs = src.now.val) (flow : src.flow = p.flow)
    (node : src.node.val = p.source.id) (w : BbrProof.Host.At src host pos a)
    (steps : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host'))
    (ops : ∀ c ∈ step.departure, Arises u c) (firsts : List.Forall₂ (Bears p src.now.val) (BbrProof.before a.tcp sent) first)
    (here : ∀ o' : BbrProof.Host.Rows, host'.generators.val[pos.val]? = some o'.gen → gens'[p.place]? = some o'.gen)
    (on : ¬OnSpec.Dormant stages p.place) :
    Turned p src.now.val κ u .asleep gens' host' stages (first ++ step.plan.packets.val) := by
  have opens : BbrProof.opens a.tcp a.row src.now.val = p.opens src.now.val := by
    unfold BbrProof.opens Flow.opens; rw [seed, key, rtt, mss, total]
  by_cases fits : StartFits p src.now.val
  swap
  · exact .leaves (.start free fits)
  have result := begins w ready fits.1 (by rw [opens]; exact fits.2) steps
  have begin' : BbrSpec.Sender.begin a.row.seed.val a.row.key.val a.tcp.mss_bytes.val a.tcp.total_bytes.val (BbrProof.knownOf a.row) src.now.val =
      p.begin src.now.val := by unfold Flow.begin; rw [seed, key, rtt, mss, total]
  dsimp only at result
  rw [begin'] at result
  rw [mss] at result
  obtain ⟨list, o', all, done, place, known⟩ := result
  refine ⟨_, _, .start free fits, fun _ => ⟨trivial, ?_, ?_, ?_⟩⟩
  · exact Sends.after cross time flow node w done.toLeft known (fun later => absurd later (by rw [ready.armed]; omega)) ops token mss total
      (here o' place.position) on
  · rw [← all]; exact List.rel_append firsts (bears done.toLeft flow)
  · have mss' : o'.tcp.mss_bytes.val = p.mss := by rw [done.tcp.2.1]; exact mss
    have total' : o'.tcp.total_bytes.val = p.total := by rw [done.tcp.1]; exact total
    rw [← mss', ← total']
    exact known.whole flying_begin

/-! ## A running flow -/

section
variable {last n₀ : Nat} {off : Prop} (reads : Reads p m (.running last n₀ s) off a)
  (cross : Crossing run m f u) (time : f.parent.key.timeNs = src.now.val) (flow : src.flow = p.flow)
  (node : src.node.val = p.source.id) (w : BbrProof.Host.At src host pos a) (ops : ∀ c ∈ step.departure, Arises u c)
  (here : ∀ o' : BbrProof.Host.Rows, host'.generators.val[pos.val]? = some o'.gen → gens'[p.place]? = some o'.gen)
  (on : ¬OnSpec.Dormant stages p.place)

include reads cross time in
private theorem front : last ≤ src.now.val ∧ ∀ t ∈ (if last < a.row.armed_ns.val then [a.row.armed_ns.val] else []), src.now.val ≤ t := by
  cases reads.phase with
  | running _ at_ =>
  refine ⟨by rw [← time]; exact at_.since _ cross.live, fun t mem => ?_⟩
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    obtain ⟨e, inside, _, kind, _, eq⟩ := at_.event ‹_›
    rw [← eq, ← time]
    by_cases same : e = f.parent
    · rw [same]
    · exact cross.later e (by rw [cross.pending]; exact non_timer_stays inside same (by rw [kind]; decide))
  · cases mem

include reads cross time flow node w ops here on in
private theorem done {pending : List Nat} (left : BbrProof.Host.Left src host pos a old live arrivals completed list step host' rows')
    (known : Known src.now.val rows' pending n s') (all : InFlight s' list) :
    Sends p u (.running src.now.val n s') gens' (scores host'.tcp_receivers) stages ∧
    List.Forall₂ (Bears p src.now.val) list step.plan.packets.val ∧ ∀ x ∈ list, Piece p.mss p.total x.start (x.start + x.size) := by
  obtain ⟨early, _⟩ := front reads cross time
  refine ⟨?_, bears left flow, ?_⟩
  · refine Sends.after cross time flow node w left known (fun later => ?_) ops reads.token reads.mss reads.total (here _ (left.at w).position) on
    cases reads.phase with
    | running _ at_ => exact at_.event (by omega)
  · rw [← reads.mss, ← reads.total, ← left.tcp.2.1, ← left.tcp.1]
    exact known.whole all

include reads cross time flow node w ops here on in
/-- **A departure event of the flow.** -/
theorem Reads.ticks (steps : scalar.host.bbr.step src host pos .Tick = ok (.Ok step, host')) :
    Turned p src.now.val .tick u (.running last n₀ s) gens' host' stages step.plan.packets.val := by
  by_cases fits : TickFits s n₀ src.now.val
  swap
  · exact .leaves (.tick fits)
  obtain ⟨early, front⟩ := front reads cross time
  have known : Known last a (if last < a.row.armed_ns.val then [a.row.armed_ns.val] else []) n₀ s := by cases reads.phase with | running _ at_ => exact at_.known
  obtain ⟨o', d, _, next⟩ := Bbr.ticks w known early front fits.1 fits.2 steps
  exact ⟨_, _, .tick fits, fun _ => ⟨trivial, done reads cross time flow node w ops here on d.toLeft next flying_tick⟩⟩

include reads cross time flow node w ops here on in
/-- **The resend timer of the flow is due.** -/
theorem Reads.expires (due : deadline a.tcp = some src.now.val) (steps : scalar.host.bbr.step src host pos .Expiry = ok (.Ok step, host')) :
    Turned p src.now.val .timeout u (.running last n₀ s) gens' host' stages step.plan.packets.val := by
  by_cases fits : TimeoutFits s n₀ src.now.val
  swap
  · exact .leaves (.timeout fits)
  obtain ⟨early, front⟩ := front reads cross time
  have known : Known last a (if last < a.row.armed_ns.val then [a.row.armed_ns.val] else []) n₀ s := by cases reads.phase with | running _ at_ => exact at_.known
  obtain ⟨o', d, _, next⟩ := Bbr.expires w known early front due fits.1 fits.2 steps
  exact ⟨_, _, .timeout (by rw [known.holds.tcp]; exact due) fits,
    fun _ => ⟨trivial, done reads cross time flow node w ops here on d.toLeft next flying_timeout⟩⟩

end

section
variable {last n₀ : Nat} {off : Prop} (reads : Reads p m (.running last n₀ s) off a)
  (cross : Crossing run m f u) (time : f.parent.key.timeNs = src.now.val) (flow : src.flow = p.flow)
  (node : src.node.val = p.source.id) (w : BbrProof.Host.At src host pos a) (ops : ∀ c ∈ step.departure, Arises u c)
  (here : ∀ o' : BbrProof.Host.Rows, host'.generators.val[pos.val]? = some o'.gen → gens'[p.place]? = some o'.gen)
  (on : ¬OnSpec.Dormant stages p.place)

include reads cross time flow node w ops here on in
/-- **An ACK for the flow.** `whole` is about the ACK as the host reads it. -/
theorem Reads.hears {d : image.PacketDescriptor} {ack : SackSpec.Ack} (whole : BbrProof.Edge p.mss p.total ack.edge ∧ Blocks p ack.blocks)
    (told : ∀ header blocks live, BbrProof.Host.Decoded d a.table.live live header blocks →
      SackProof.ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, d.ecn_marked, blocks⟩ = ack)
    (steps : scalar.host.bbr.step src host pos (.Feedback d) = ok (.Ok step, host')) :
    Turned p src.now.val (.ack ack) u (.running last n₀ s) gens' host' stages step.plan.packets.val := by
  obtain ⟨early, front⟩ := front reads cross time
  have known : Known last a (if last < a.row.armed_ns.val then [a.row.armed_ns.val] else []) n₀ s := by cases reads.phase with | running _ at_ => exact at_.known
  have smss : s.smss = p.mss := known.holds.toCore.smss.trans reads.mss
  have total : s.tcp.total = p.total := by rw [known.holds.tcp]; exact reads.total
  have acks : BbrProof.Whole.Ack s ack := ⟨by rw [smss, total]; exact whole.1, by rw [smss, total]; exact whole.2⟩
  by_cases fits : AckFits s n₀ ack src.now.val
  swap
  · exact .leaves (.ack acks fits)
  obtain ⟨header, blocks, live, o', read, dn, _, next⟩ := Bbr.hears w known early front
    (fun header blocks live read => by rw [told header blocks live read]; exact ⟨acks, fits.2⟩) fits.1 steps
  rw [told header blocks live read] at dn next
  exact ⟨_, _, .ack acks fits, fun _ => ⟨trivial, done reads cross time flow node w ops here on dn.toLeft next flying_ack⟩⟩

end

end DispatchProof.OnSpec.Bbr
