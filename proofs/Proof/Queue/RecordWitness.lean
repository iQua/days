import Proof.Queue.Record

/-! CI runs `configs/leanguard/aqm_roce_acks_ramp.toml` on Scalar and cuts
the run just before and just after five steps, each the only event at its
time that writes a total or a row: the first such enqueue, mark and drop of
the ECN ramp at a switch, the first such completed transmission, and the
mark again under summary observation. It compares them with this instance.

Each cut runs the shipped `scalar::record` functions through
`TransitionState`'s sink. For every step the change of the totals, the
retained CE bit and the new row are the specification's: the conclusions
of `arrival_refines`, `decided_marked` and `departure_refines`, with no
counter overflow and the marked packet resident. `model` is a sink that
meets `SinkOps`, so the contract is satisfiable. -/

namespace QueueRecord.Witness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

/-! ## A sink that meets the contract -/

abbrev Model := Records Unit

def model : scalar.record.Sink Model where
  full r := ok r.full
  totals r := ok (r.totals, fun s => { r with totals := s })
  resident r id := ok (r.residents id, fun
    | some x => { r with residents := put r.residents id x }
    | none => r)
  retained r id := ok (r.retained id, fun
    | some d => { r with retained := put r.retained id d }
    | none => r)
  retain r d := ok { r with retained := put r.retained d.id d }
  arrived r k row := ok { r with arrivals := r.arrivals ++ [(k, row)] }
  departed r k row := ok { r with departures := r.departures ++ [(k, row)] }
  enqueued r n k p := ok (.Ok (), { r with scheduled := r.scheduled ++ [.enqueue n k p] })
  completed r n k p := ok (.Ok (), { r with scheduled := r.scheduled ++ [.complete n k p] })

theorem model_ops : SinkOps model id (fun _ _ => .Ok ()) where
  full _ := rfl
  totals _ := ⟨_, rfl, fun _ => rfl⟩
  resident _ _ := ⟨_, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  retained _ _ := ⟨_, rfl, fun _ => rfl, fun _ => rfl⟩
  retain _ _ := ⟨_, rfl, rfl⟩
  arrived _ _ _ := ⟨_, rfl, rfl⟩
  departed _ _ _ := ⟨_, rfl, rfl⟩
  enqueued _ _ _ _ := ⟨_, rfl, rfl⟩
  completed _ _ _ _ := ⟨_, rfl, rfl⟩

/-! ## The captured steps -/

/-- `action` 0, 1 and 2 are a switch arrival's enqueue, mark and drop, 3 a
departure. `packet` is that step's payload, size and CE bit, `before` and
`after` the twelve totals, and `retained` its retained CE bit before and
after (2 when none is retained). Every arrival (payload, size,
disposition), departure (payload, size) and newly sourced size at the
step's time is listed. -/
structure Step where
  action : Nat
  full : Bool
  packet : List Nat
  before : List Nat
  after : List Nat
  retained : List Nat
  arrivals : List (List Nat)
  departures : List (List Nat)
  sourced : List Nat
  deriving Repr, DecidableEq

structure Capture where
  steps : List Step
  deriving Repr, DecidableEq

def captured : Capture where
  steps := [
    { action := 0, full := true, packet := [12, 1000, 0],
      before := [3, 3000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      after := [6, 6000, 3, 3000, 3, 3000, 0, 0, 0, 0, 0, 0],
      retained := [0, 0], arrivals := [[12, 1000, 0], [13, 1000, 0], [14, 1000, 0]],
      departures := [[12, 1000], [13, 1000], [14, 1000]], sourced := [1000, 1000, 1000] },
    { action := 1, full := true, packet := [169, 1000, 0],
      before := [67, 46408, 192, 131160, 159, 108456, 22, 22000, 0, 0, 11, 704],
      after := [68, 47408, 194, 133160, 161, 110456, 22, 22000, 0, 0, 11, 704],
      retained := [0, 1], arrivals := [[181, 1000, 0], [169, 1000, 0]],
      departures := [[181, 1000], [169, 1000]], sourced := [1000] },
    { action := 2, full := true, packet := [241, 1000, 0],
      before := [95, 63176, 288, 191592, 234, 156312, 34, 34000, 0, 0, 20, 1280],
      after := [96, 64176, 290, 193592, 235, 157312, 34, 34000, 1, 1000, 20, 1280],
      retained := [0, 0], arrivals := [[253, 1000, 0], [241, 1000, 1]],
      departures := [[253, 1000], [241, 1000]], sourced := [1000] },
    { action := 3, full := true, packet := [169, 1000, 1],
      before := [138, 90264, 433, 280432, 341, 218384, 51, 51000, 9, 9000, 32, 2048],
      after := [138, 90264, 435, 281496, 342, 219384, 51, 51000, 9, 9000, 33, 2112],
      retained := [1, 1], arrivals := [[278, 64, 3], [169, 1000, 0]],
      departures := [[278, 64], [169, 1000]], sourced := [] },
    { action := 1, full := false, packet := [169, 1000, 0],
      before := [67, 46408, 192, 131160, 159, 108456, 22, 22000, 0, 0, 11, 704],
      after := [68, 47408, 194, 133160, 161, 110456, 22, 22000, 0, 0, 11, 704],
      retained := [2, 2], arrivals := [[181, 1000, 0], [169, 1000, 0]],
      departures := [[181, 1000], [169, 1000]], sourced := [1000] }]

def totalsOfList (l : List Nat) : QueueSpec.Totals :=
  ⟨(l[0]!, l[1]!), (l[2]!, l[3]!), (l[4]!, l[5]!), (l[8]!, l[9]!), (l[6]!, l[7]!),
    (l[10]!, l[11]!)⟩

def actionOf : Nat → QueueSpec.Action
  | 0 => .enqueue
  | 1 => .mark
  | _ => .drop

def dispOfCode : Nat → QueueSpec.Disposition
  | 0 => .admitted
  | 1 => .dropped
  | 2 => .delivered
  | _ => .feedback

def dispCode : QueueSpec.Disposition → Nat
  | .admitted => 0
  | .dropped => 1
  | .delivered => 2
  | .feedback => 3

/-- The specification's totals after every record at the step's time. -/
def counted (s : Step) : Option QueueSpec.Totals :=
  let sourced := s.sourced.foldl (fun t b => t.bind (·.source ⟨0, b, true, false⟩))
    (some (totalsOfList s.before))
  let arrived := s.arrivals.foldl (fun t r => t.bind (·.receive (dispOfCode r[2]!) r[1]!)) sourced
  s.departures.foldl (fun t r => t.bind (·.depart ⟨r[0]!, r[1]!, true, false⟩)) arrived

/-- The specification's records of one step: the totals, the step's row
with its disposition, and under full observation the retained CE bit of
`QueueSpec.retain` with the recorded descriptor (`Packet.after`). -/
def holds (s : Step) : Bool :=
  let x : QueueSpec.Packet := ⟨s.packet[0]!, s.packet[1]!, true, s.packet[2]! == 1⟩
  let old : Option QueueSpec.Packet :=
    if s.retained[0]! = 2 then none else some { x with ce := s.retained[0]! == 1 }
  let y := if s.action = 3 then x else QueueSpec.recorded x (actionOf s.action)
  let row := if s.action = 3 then s.departures.contains [x.payload, x.bytes]
    else s.arrivals.contains [x.payload, x.bytes, dispCode (.ofAction (actionOf s.action))]
  s.action ≤ 3 && s.packet.length == 3 && s.retained.length == 2 && s.before.length == 12 &&
    s.after.length == 12 && s.arrivals.all (·.length == 3) && s.departures.all (·.length == 2) &&
    counted s == some (totalsOfList s.after) && row &&
    if s.full then s.retained[1]! == (QueueSpec.retain old y).ce.toNat
    else s.retained == [2, 2]

def Realized (c : Capture) : Prop :=
  c.steps.map Step.action = [0, 1, 2, 3, 1] ∧ c.steps.map Step.full = [true, true, true, true, false] ∧
    c.steps.all holds = true

theorem applies : Realized captured := by
  refine ⟨rfl, rfl, by decide +kernel⟩

/-! ## The record theorems on the captured mark -/

def u64 (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩
def u128 (n : Nat) : U128 := ⟨BitVec.ofNat _ n⟩

def summaryOf (l : List Nat) : RunSummary :=
  ⟨u128 l[0]!, u128 l[1]!, u128 l[2]!, u128 l[3]!, u128 l[4]!, u128 l[5]!, u128 l[6]!,
    u128 l[7]!, u128 l[8]!, u128 l[9]!, u128 l[10]!, u128 l[11]!⟩

/-- The captured mark's totals before the step and its unmarked packet. -/
def before : List Nat := [67, 46408, 192, 131160, 159, 108456, 22, 22000, 0, 0, 11, 704]

def packet : PacketDescriptor :=
  { id := u64 169, flow := u64 0, size_bytes := u64 1000, ecn_marked := false, kind := .Data }

theorem mark_captured :
    (captured.steps[1]?).map (fun s => (s.action, s.full, s.packet, s.before)) =
      some (1, true, [169, 1000, 0], before) := rfl

def resident : ResidentPacket :=
  { descriptor := packet, source_time_ns := none, transmitters := u64 0,
    before_trim := 0#u32, terminal := false }

/-- The model before the mark: the captured totals and the resident,
retained, unmarked packet. -/
def start : Model where
  full := true
  totals := summaryOf before
  residents := put (fun _ => none) packet.id resident
  retained := put (fun _ => none) packet.id packet
  arrivals := []
  departures := []
  scheduled := []
  rest := ()

theorem start_totals : totalsOf start.totals = totalsOfList before := by decide

set_option maxRecDepth 4096 in
/-- `decided_marked` and `arrival_refines` on the captured mark: the shipped
`decided` sets the resident packet's CE bit, counts the arrival as the
specification's `Totals.arrive`, retains `Packet.after`, writes the admitted
row and the enqueue moment, and succeeds. -/
theorem marked_step (n : NodeId) (e : Event) (he : e.payload = packet.id) :
    ∃ out, scalar.record.decided model start n e packet true true = ok (.Ok (), out) ∧
      some (totalsOf out.totals) =
        (totalsOfList before).arrive (QueueRole.packetOf packet) .mark ∧
      (out.residents packet.id).map (·.descriptor.ecn_marked) = some true ∧
      (out.retained packet.id).map QueueRole.packetOf =
        some (QueueSpec.recorded (QueueRole.packetOf packet) .mark) ∧
      out.arrivals = [(e.key, ⟨packet.id, e.key.time_ns, .Admitted⟩)] ∧
      out.scheduled = [.enqueue n e.key { packet with ecn_marked := true }] := by
  obtain ⟨t', vt', run⟩ := decided_marked model_ops start n e packet true resident
    (by simp [he, start, put]) (by simp [resident, he])
  simp only [id] at vt'
  subst vt'
  have valid : Compatible (start.mark e.payload resident) { packet with ecn_marked := true } := by
    intro o old
    change some packet = some o at old
    cases old
    exact Copies.same packet true
  have h := arrival_refines model_ops (start.mark e.payload resident) n
    { packet with ecn_marked := true } e.key .admitted
  specialize h (fun _ => valid)
  have receive : (totalsOf (start.mark e.payload resident).totals).receive
      .admitted packet.size_bytes.val =
      (totalsOfList before).arrive (QueueRole.packetOf packet) .mark := by
    rw [show (start.mark e.payload resident).totals = start.totals from rfl, start_totals]
    decide
  simp only [id] at h
  rw [receive] at h
  obtain ⟨s, out, st, hs, call, rest⟩ := h
  simp only [Records.mark, start, ite_true] at rest
  obtain ⟨rfl, view⟩ := rest
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run]; simpa [dispOfKept, toDisposition] using call
  · rw [view]
    simp only [Records.schedule, Records.arrived, Records.counted]
    rw [hs]
    decide
  · rw [view]
    simp [Records.schedule, Records.arrived, Records.counted, Records.observe, merge, join, original, put, he,
      marked, resident, packet]
  · rw [view]
    simp [Records.schedule, Records.arrived, Records.counted, Records.observe, merge, join, original, put, he,
      QueueRole.packetOf, QueueSpec.recorded, QueueSpec.Packet.after, packet]
  · rw [view]
    simp [Records.schedule, Records.arrived, Records.counted, Records.observe, toDisposition]
  · rw [view]
    simp [Records.schedule, Records.arrived, Records.counted, Records.observe]

end QueueRecord.Witness
