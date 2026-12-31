import Proof.Accept.StageRows
import Proof.Accept.ArrivalRows
import Proof.Dispatch.MonitorLanes

/-! # Control frames are allocated by switches

These are the same calls as in `Numbered` and `Framing`, retaining
the keys of the monitor tables and the reader of the arrival index
when a run needs separation from a TCP attempt. -/

namespace DispatchProof.Accept.TcpClaims

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open HostArm (kindOf flowOf)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {t : image.TcpGenerator} {e : image.TcpTimerState} {i : Nat}
  {f f' : event.FlowId} {p : event.PayloadId} {q : image.PacketDescriptor}


def ControlRows (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, (∃ h, kindOf q.kind = .pfc h) →
    (∃ (f : image.FlowDescriptor) (nodes owner seq : U64), nodes.val = im.nodes.val.length ∧
      validate.pfc.reserve.owner (reader (noted im)) q f nodes () = ok (.Ok (owner, seq))) ∧
    ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival → q.id = e.payload →
      (∀ h, q.kind = .Pfc h → ∃ (T A : Type) (monitor : core.ops.function.Fn T
        (event.NodeId × event.NodeId × event.LinkId) (Option image.PfcIngressState))
        (acts : validate.control.Actions A) (t : T) (a a' : A), validate.control.record monitor acts e h t a = ok (.Ok (), a') ∧
          ∀ origin target id m, monitor.call t (origin, target, id) = ok (some m) → (origin, m) ∈ pauses im) ∧
      ∀ h, q.kind = .CreditReturn h → ∃ (T A : Type) (lane : core.ops.function.Fn T
        (event.NodeId × event.NodeId × event.LinkId) (Option U32))
        (count : core.ops.function.FnMut A U32 Unit) (t : T) (units units' : U128) (a a' : A),
          validate.credit.returned lane count e.key.origin_node e.target h t units a = ok (true, units', a') ∧
          ∀ origin target id m, lane.call t (origin, target, id) = ok (some m) → ∃ r, (origin, r) ∈ granting im

open validate.control

theorem origin {id : event.PayloadId} {o : Origin} {node : event.NodeId}
    (run : noted im id = ok o) (found : o.unique = ok (some node)) :
    ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ id = e.payload ∧ e.key.origin_node = node := by
  have single : o = .Single node := by cases o <;> simp [Origin.unique] at found; rw [found]
  subst o
  have look (xs : List event.NodeId) : xs.foldlM Origin.note .Absent = ok (.Single node) → node ∈ xs := by
    have repeated (ys : List event.NodeId) : ys.foldlM Origin.note .Repeated = ok Origin.Repeated := by
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp [List.foldlM, Origin.note, ih]
    match xs with
    | [] => intro found; cases same found
    | [x] =>
      intro found
      simp [List.foldlM, Origin.note] at found
      simp [found]
    | x :: y :: ys =>
      intro found
      simp [List.foldlM, Origin.note, repeated] at found
  unfold noted at run
  obtain ⟨e, mem, eq⟩ := List.mem_map.mp (look _ run)
  obtain ⟨inside, is⟩ := List.mem_filter.mp mem
  obtain ⟨kind, id⟩ := of_decide_eq_true is
  exact ⟨e, inside, kind, id.symm, eq⟩

theorem origin_of {f : image.FlowDescriptor} {nodes owner seq : U64}
    (control : image.PacketKind.is_control_frame q.kind = ok true)
    (run : validate.pfc.reserve.owner (reader (noted im)) q f nodes () = ok (.Ok (owner, seq))) :
    ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ q.id = e.payload ∧ e.key.origin_node = owner := by
  unfold validate.pfc.reserve.owner at run
  obtain ⟨x, _, run⟩ := bound run
  obtain ⟨y, _, run⟩ := bound run
  simp only [control, bind_ok, ↓reduceIte] at run
  obtain ⟨o, read, run⟩ := bound run
  obtain ⟨id, unique, run⟩ := bound run
  cases id with
  | none => simp at run
  | some n =>
    by_cases same' : n = x
    · obtain ⟨rfl, rfl⟩ : x = owner ∧ y = seq := by simpa [same'] using run
      exact origin read (same' ▸ unique)
    · simp [same'] at run

theorem ControlRows.switch (rows : ControlRows im) (mq : q ∈ im.initial_packets.val)
    (frame : ∃ h, kindOf q.kind = .pfc h) (pos : im.nodes.val.length ≠ 0) :
    ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ n.id.val = q.id.val % im.nodes.val.length := by
  obtain ⟨⟨f, nodes, owner, seq, size, check⟩, arrivals⟩ := rows q mq frame
  have control : image.PacketKind.is_control_frame q.kind = ok true := by
    obtain ⟨_, is⟩ := frame
    cases k : q.kind <;> rw [k] at is <;> first | rfl | cases is
  obtain ⟨e, me, remote, id, sent⟩ := origin_of control check
  have number := (owner_checked (size ▸ pos) check).1
  rw [size, ← sent] at number
  obtain ⟨pause, credit⟩ := arrivals e me remote id
  obtain ⟨h, is⟩ := frame
  cases k : q.kind <;> rw [k] at is <;> cases is
  case Pfc header =>
    obtain ⟨_, _, _, _, _, _, _, run, table⟩ := pause header k
    unfold validate.control.record at run
    obtain ⟨o, look, run⟩ := bound run
    cases o with
    | none => exact nomatch same run
    | some m =>
      obtain ⟨n, mn, at'⟩ := List.mem_flatMap.mp (table _ _ _ m look)
      refine ⟨n, mn, ?_⟩
      cases role : n.kind with
      | Host => simp [role] at at'
      | Switch =>
        simp [role] at at'
        obtain ⟨_, _, _, _, _, _, _, eq⟩ := at'
        exact ⟨rfl, by rw [eq, number]⟩
  case CreditReturn header =>
    obtain ⟨_, _, _, _, _, _, _, _, _, run, table⟩ := credit header k
    unfold validate.credit.returned at run
    obtain ⟨o, look, run⟩ := bound run
    cases o with
    | none => exact nomatch same run
    | some m =>
      obtain ⟨_, granted⟩ := table _ _ _ m look
      obtain ⟨n, mn, at'⟩ := List.mem_flatMap.mp granted
      refine ⟨n, mn, ?_⟩
      cases role : n.kind with
      | Host => simp [role] at at'
      | Switch =>
        simp [role] at at'
        obtain ⟨_, _, _, _, _, _, _, eq⟩ := at'
        exact ⟨rfl, by rw [eq, number]⟩

/-- The opposite end owns every reply, including a generic Feedback. -/
theorem receiver {T : Type} {arrival : core.ops.function.Fn T event.PayloadId validate.control.Origin}
    {t : T} {f : image.FlowDescriptor} {nodes owner seq : U64}
    (run : validate.pfc.reserve.owner arrival q f nodes t = ok (.Ok (owner, seq)))
    (back : kindOf q.kind = .feedback) : owner = f.target := by
  have kinds : image.PacketKind.is_control_frame q.kind = ok false ∧ image.PacketKind.is_data q.kind = ok false ∧
      image.PacketKind.is_feedback q.kind = ok true := by
    cases k : q.kind <;> rw [k] at back <;> first | exact ⟨rfl, rfl, rfl⟩ | cases back
  unfold validate.pfc.reserve.owner at run
  obtain ⟨x, _, run⟩ := bound run
  obtain ⟨y, _, run⟩ := bound run
  simp only [kinds.1, kinds.2.1, kinds.2.2, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
  split at run
  · simp at run
  rename_i eq
  cases same run
  exact UScalar.eq_of_val_eq (by simpa using eq)

end DispatchProof.Accept.TcpClaims
