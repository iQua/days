import Proof.Dispatch.TcpIssued
import Proof.Dispatch.Line

/-! # The source of an ID held by a TCP sender

The first packet of a scheduled sender has its own event. From then
on, an ACK may rearm from the last attempt as well as retain a timer.
A step keeps those IDs or takes them from actual data in the queue. -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm
open TcpIssued (Reserves Inherits)

variable {g g' g'' : image.FlowGeneratorState} {s t : image.TcpGenerator}
  {p : event.PayloadId} {f : event.FlowId} {gs hs js : List image.FlowGeneratorState}
  {q q' : List Seen} {ps : List image.PacketDescriptor}


def Claim (g : image.FlowGeneratorState) (p : event.PayloadId) : Prop :=
  ∃ s, g.kind = .Tcp s ∧ g.next_emission.status ≠ .Scheduled ∧ Reserves s p

def Held (gs : List image.FlowGeneratorState) (f : event.FlowId) (p : event.PayloadId) : Prop :=
  ∃ g ∈ gs, g.flow = f ∧ Claim g p

def Joined (q : List Seen) (f : event.FlowId) (p : event.PayloadId) : Prop :=
  ∃ stamp d, some (stamp, d) ∈ q ∧ d.id = p ∧ d.flow = f ∧ kindOf d.kind = .data

def Origin (gs hs : List image.FlowGeneratorState) (q : List Seen) : Prop :=
  ∀ f p, Held hs f p → Held gs f p ∨ Joined q f p

def Writes (g g' : image.FlowGeneratorState) (q : List Seen) : Prop :=
  ∀ p, Claim g' p → g.flow = g'.flow ∧ Claim g p ∨ Joined q g'.flow p

theorem Origin.same (gs : List image.FlowGeneratorState) (q : List Seen) : Origin gs gs q :=
  fun _ _ was => .inl was

theorem Origin.trans (one : Origin gs hs q) (two : Origin hs js q')
    (keep : ∀ z ∈ q, z ∈ q') : Origin gs js q' := by
  intro f p active
  rcases two f p active with mid | fresh
  · rcases one f p mid with old | ⟨t, d, mem, own⟩
    · exact .inl old
    · exact .inr ⟨t, d, keep _ mem, own⟩
  · exact .inr fresh

theorem Origin.set {i : Nat} (at' : gs[i]? = some g) (next : Writes g g' q) :
    Origin gs (gs.set i g') q := by
  rintro f p ⟨h, mem, rfl, claim⟩
  obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp mem
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at here
    cases here
    exact (next p claim).imp_left fun old => ⟨_, List.mem_of_getElem? at', old⟩
  · rw [List.getElem?_set_ne eq] at here
    exact .inl ⟨_, List.mem_of_getElem? here, rfl, claim⟩

theorem Writes.no (other : ∀ s, g'.kind ≠ .Tcp s) : Writes g g' q :=
  fun _ ⟨s, kind, _⟩ => absurd kind (other s)

theorem Writes.trans (first : Writes g g' []) (next : Writes g' g'' q) : Writes g g'' q := by
  intro p claim
  rcases next p claim with ⟨eq, was⟩ | now
  · rcases first p was with ⟨eq', old⟩ | ⟨_, _, h, _⟩
    · exact .inl ⟨eq'.trans eq, old⟩
    · cases h
  · exact .inr now

theorem line_keeps {time : U64} {l : List Nat × List Seen} {z : Seen} (here : z ∈ l.2) :
    z ∈ (line time l ps).2 := by
  induction ps generalizing l with
  | nil => exact here
  | cons p ps ih =>
    apply ih (l := enter time l p)
    exact (List.perm_insertIdx _ _ (spot_le p time l.2)).mem_iff.mpr (.tail _ here)

theorem joined_line {time : U64} {l : List Nat × List Seen} {d : image.PacketDescriptor} (mem : d ∈ ps)
    (id : d.id = p) (flow : d.flow = f) (kind : kindOf d.kind = .data) : Joined (line time l ps).2 f p := by
  induction ps generalizing l with
  | nil => cases mem
  | cons a ps ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨some time.val, { d with ecn_marked := false }, line_keeps (l := enter time l d) (ps := ps) ?_, id, flow, kind⟩
      exact (List.perm_insertIdx _ _ (spot_le d time l.2)).mem_iff.mpr (.head _)
    · exact ih mem (l := enter time l a)

theorem Writes.of_inherits (before : g.kind = .Tcp s) (after : g'.kind = .Tcp t)
    (fixed : g'.flow = g.flow) (status : g'.next_emission.status ≠ .Scheduled → g.next_emission.status ≠ .Scheduled)
    (next : Inherits s t ps) (joined : ∀ d ∈ ps, Joined q g.flow d.id) : Writes g g' q := by
  rintro p ⟨u, kind, free, claim⟩
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (after.symm.trans kind)
  rcases next _ claim with was | ⟨d, mem, rfl⟩
  · exact .inl ⟨fixed.symm, s, before, status free, was⟩
  · rw [fixed]; exact .inr (joined d mem)

theorem prepare {src : scalar.tcp.Source} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan}
    (kind : g.kind = .Tcp s) (flow : src.flow = g.flow)
    (status : g.next_emission.status = .Scheduled → reserved = true)
    (run : scalar.tcp.prepare src g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced'))
    (joins : ∀ d ∈ plan.packets.val, Joined q src.flow d.id) : Writes g g' q := by
  obtain ⟨eq, t, after, _, _, next⟩ := TcpIssued.prepares kind run
  refine .of_inherits kind after eq ?_ next (flow ▸ joins)
  intro free scheduled
  obtain rfl := status scheduled
  obtain ⟨_, _, same, _⟩ := TcpIssued.waiting kind run
  exact free (by rw [same, scheduled])

theorem from_plan {src : scalar.tcp.Source} {cursor sourced cursor' sourced' time : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} {l : List Nat × List Seen}
    (kind : g.kind = .Tcp s) (flow : src.flow = g.flow)
    (status : g.next_emission.status = .Scheduled → reserved = true)
    (run : scalar.tcp.prepare src g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    Writes g g' (line time l plan.packets.val).2 := by
  refine prepare kind flow status run fun d mem => ?_
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, owns, ⟨_, data⟩, _⟩ := (TcpMade.prepared run).1.each _ _ here
  exact joined_line mem rfl owns (by rw [data]; rfl)

theorem heard {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {note : TcpProof.Host.Note} {a : TcpProof.Host.Action}
    {n : U64} (H : TcpCounts.Heeded node key flow h stage g g' note s t a n) (valid : TcpProof.Host.Valid s) :
    Writes g g' q := by
  refine .of_inherits (ps := []) H.kind H.sender.1 H.sender.2 (by rw [H.after]; exact id) ?_ (by simp)
  rintro p (⟨flight, rfl⟩ | ⟨e, timer, rfl⟩)
  · have first := valid.flight
    have last := H.step.state.flight
    have grows := H.grows
    rw [H.step.frame.next] at last
    exact .inl (.inl ⟨by omega, H.step.frame.last.symm⟩)
  · rcases H.timer with ⟨same, _⟩ | ⟨none', _⟩
    · exact .inl (.inr ⟨e, same.symm.trans timer, rfl⟩)
    · cases none'.symm.trans timer

end DispatchProof.OnSpec.Attempts
