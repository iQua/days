import Proof.Pfc.SwitchWitnessState

/-! Real packet lookups for the first eligible frame, with and
without a live class index. Both cases also run the service root. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole HostRole Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)
open LeanGuard.Days.Semantics

abbrev Queue := Slice PayloadId

structure Service where
  waiting : HostRole.Packets
  fits : waiting.length ≤ Usize.max
  holders : OrderedSet
  e : Event
  cursor : U64
  chosen : PfcSelection

def resume : Service :=
  ⟨drainQueue, by change 7 ≤ Usize.max; scalar_tac, BoundedSet.empty, resumeEvent, 26#u64,
    0#usize, crossed.2, 3#usize, some 5#u64⟩

def bypass : Service :=
  ⟨bypassQueue, by change 7 ≤ Usize.max; scalar_tac, held, bypassEvent, 33#u64,
    1#usize, (inputB 91#u64).2, 0#usize, some 7#u64⟩

def Service.queue (c : Service) : Queue :=
  Slice.from (c.waiting.map (fun v => v.2.id)) (by simpa using c.fits)

def Service.packets (c : Service) := c.waiting.map Prod.snd

/-- The class of a packet of one of the image's flows. -/
def kinds : KindRead (List FlowDescriptor) := classOf PhysicalQueue.flows
def fetch : SelectedRead (List PacketDescriptor) :=
  ⟨fun xs id => PhysicalQueue.read.call xs id⟩

def route : RouteRead (List FlowDescriptor) :=
  ⟨fun xs d => match xs.find? (·.id == d.flow) with
    | some f => ok (.Ok (f, incoming f d.kind))
    | none => ok (.Err (.UnknownFlow d.flow))⟩

def fifo : Discipline Unit Queue := ⟨fun _ _ => ok (.Ok ())⟩

def Example (c : Service) : Prop := c = resume ∨ c = bypass

variable {c : Service} {b : pfc.egress.Buffer (Slice U64)}

theorem supplied (which : Example c) :
    Descriptors PhysicalQueue.read PhysicalQueue.flows c.packets [flow0, flow1]
      (PhysicalQueue.contents c.queue) c.waiting ∧
    (∀ v ∈ c.waiting, route.call_once [flow0, flow1] v.2 = ok (.Ok (v.1, incoming v.1 v.2.kind))) ∧
    (∀ v ∈ c.waiting, 0 < v.2.size_bytes.val) := by
  refine ⟨⟨by simp [PhysicalQueue.contents, Service.queue], ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intro v mem <;>
    rcases which with rfl | rfl <;>
    simp only [resume, bypass, drainQueue, secondQueue, bypassQueue, thirdQueue, Fifo.pause,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> first | rfl | decide

private theorem hit (which : Example c) :
    (contenders (mask c.holders) (trafficOf c.waiting)).head? = some (winner c.chosen) ∧
    c.packets[c.chosen.position.val]? = some c.chosen.packet := by
  constructor
  · rcases which with rfl | rfl <;>
      simp [resume, bypass, mask, contenders, trafficOf, drainQueue, secondQueue, bypassQueue,
        thirdQueue, Fifo.pause, Pfc.eligible, held, BoundedSet.empty, Std.HashMap.getD_insert,
        inputA, inputB, crossed, Fifo.data, flow0, flow1, traffic, incoming, Admission.packetClass,
        winner, Switch.chosen]
    · exact ⟨rfl, 5#u64, rfl, rfl⟩
    · exact ⟨rfl, by decide, rfl, 7#u64, rfl, rfl⟩
  · rcases which with rfl | rfl <;> rfl

private theorem same {s : PfcSelection} (which : Example c)
    (sel : Selected b.order.isSome (mask c.holders) incoming c.waiting s)
    (eq : winner s = winner c.chosen) : s = c.chosen := by
  have pos : s.position = c.chosen.position := UScalar.eq_of_val_eq (congrArg Prod.snd eq)
  have cls : s.priority = c.chosen.priority :=
    UScalar.eq_of_val_eq (congrArg (fun x => x.1.priority) eq)
  have link : s.incoming_link = c.chosen.incoming_link := by
    have h : s.incoming_link.map UScalar.val = c.chosen.incoming_link.map UScalar.val :=
      congrArg (fun x => x.1.incoming) eq
    cases ha : s.incoming_link <;> cases hb : c.chosen.incoming_link <;>
      simp [ha, hb, UScalar.eq_equiv] at h ⊢
    exact h
  have d := sel.descriptor
  rw [pos] at d
  have packet := Option.some.inj (d.symm.trans (hit which).2)
  cases s
  rcases c with ⟨_, _, _, _, _, ⟨_, _, _, _⟩⟩
  simp only at pos cls link packet
  rw [pos, cls, link, packet]

def Started (c : Service) (b b' : pfc.egress.Buffer (Slice U64))
    (signals : Threshold.Signals) : Prop :=
  let s := c.chosen
  pfc.egress.claim c.e 14#u64 none true = ok (.Ok (), false) ∧
  ∃ hit reads rest h,
    pfc.order.first Storage.bounded PhysicalQueue.ops OrderedSet.ops PhysicalQueue.read kinds
      c.e.target c.queue (sets c.holders) b.order c.packets [flow0, flow1] =
        ok (.Ok (hit, reads)) ∧
    pfc.order.selected fetch route hit c.packets [flow0, flow1] = ok (.Ok (some s)) ∧
    (b.order.isSome → reads.val = 0) ∧
    pfc.egress.start Storage.bounded PhysicalQueue.ops fifo c.e 0#u64 s b c.queue none () =
      ok (.Ok (s.packet.id, signals), b', rest, some s.packet.id) ∧
    PhysicalQueue.contents rest = (PhysicalQueue.contents c.queue).eraseIdx s.position.val ∧
    StartView Storage.bounded Slice.val b b' (some s.packet.id) (trafficOf c.waiting)
      (mask c.holders) c.e c.cursor s h (.Ok ()) (.Ok (s.packet.id, signals))

theorem started (which : Example c) (pre : BufferView Slice.val b (trafficOf c.waiting) c.cursor) :
    ∃ b' actual, Started c b b' actual := by
  obtain ⟨ds, routes, positive⟩ := supplied which
  obtain ⟨i, reads, out, first, choice, best, picked, cost⟩ :=
    head_refines (hop := incoming) (classes := kinds) (fetch := fetch)
      (route := route) (ctx := c.packets) (links := [flow0, flow1])
      pre (PhysicalQueue.model _) ds (counts c.holders) Storage.bounded_rings (classified ds) ds.packet
      routes c.e.target
  have best := best.trans (hit which).1
  cases out with
  | none => cases best
  | some s =>
    have sel := picked s rfl
    have eq := same (b := b) which sel (Option.some.inj best)
    subst s
    obtain ⟨result, b', rest, busy, answer, run, work, left, view⟩ :=
      sel.start (work := fifo) (ctx := ()) pre (PhysicalQueue.model _) ds Storage.bounded_rings
        c.e (by rcases which with rfl | rfl <;> rfl) positive (fun _ _ => ⟨_, rfl⟩)
    change ok (.Ok () : Status) = ok answer at work
    rw [ok.injEq] at work
    subst answer
    obtain ⟨actual, rfl, rfl, _⟩ := id view
    exact ⟨b', actual,
      (claim_refines c.e 14#u64 none true (mask c.holders) (trafficOf c.waiting) c.cursor).1,
      i, reads, rest, sel.class_bound, first, choice, cost, run, left, view⟩

end PfcControl.Switch.Witness
