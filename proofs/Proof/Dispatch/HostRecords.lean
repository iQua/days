import Proof.Dispatch.HostAnswer
import Proof.Dispatch.HostReply
import Proof.Dispatch.SwitchDrop

/-! # What an arrival at a host records

Each transport calls `deliver` once, and sends at most one answer after it (`send_reply`,
`executor/src/scalar/host.rs`). Then the packets of the stages follow that start. `delivered_wrote` and
`replied_wrote` say what the two shipped functions record. `answered_notes` says that these entries
are the records of the event in the model (`Model.answered`). -/

namespace DispatchProof.HostReply

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Completion SourceTick Arrival SwitchArm Model

/-- **`deliver` writes one entry**: the arrival of the packet, with its CE bit and its disposition. -/
theorem delivered_wrote {SPRAY : Bool} {x y : Rust} {node : event.NodeId} {parent : event.Event}
    {packet : image.PacketDescriptor} {how : scalar.ArrivalDisposition} (inv : Inv x.packets)
    (ends : how = .Delivered ∨ how = .Feedback)
    (run : scalar.host.TransitionState.deliver SPRAY x node parent packet how = ok (.Ok (), y)) :
    Wrote [.arrived packet parent.key how] x y := by
  unfold scalar.host.TransitionState.deliver at run
  obtain ⟨⟨r, z⟩, log, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, rfl, _⟩ := retired_paths ((noted ends log).packets ▸ inv) run
  exact (arrival_wrote log).frame rfl rfl

/-- **`send_reply` writes one entry**: the answer is injected at this host. -/
theorem replied_wrote {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {reply : image.PacketDescriptor} {echoed : Option U32} {ready : Bool} {before out : Children}
    {t : scalar.HostTables} (whole : x.local_node = none) (table : x.hosts = .Table t) (inv : Inv x.packets)
    (run : scalar.host.TransitionState.send_reply SPRAY x node parent reply echoed ready before = ok (.Ok (), y, out)) :
    Wrote [.sourced reply] x y := by
  unfold scalar.host.TransitionState.send_reply at run
  obtain ⟨⟨r, v⟩, enter, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, ⟨ps, rfl⟩, _⟩ := entered inv enter
  obtain ⟨⟨w, reply'⟩, choose, run⟩ := bound run
  have chosen : reply' = reply ∧ ∃ choices, w = { x with packets := ps, spray := choices } := by
    split at choose
    · cases echoed with
      | none => cases same choose; exact ⟨rfl, _, rfl⟩
      | some choice =>
        obtain ⟨w', install, choose⟩ := bound choose
        cases same choose
        refine ⟨rfl, ?_⟩
        unfold scalar.TransitionState.install_spray_choice at install
        dsimp only at install
        cases kind : x.spray with
        | none => simp only [kind] at install; cases same install; exact ⟨_, rfl⟩
        | some spray =>
          simp only [kind] at install
          obtain ⟨⟨_, _⟩, _, install⟩ := bound install
          cases same install; exact ⟨_, rfl⟩
    · cases same choose; exact ⟨rfl, _, rfl⟩
  obtain ⟨rfl, choices, rfl⟩ := chosen
  obtain ⟨⟨r1, l⟩, log, run⟩ := bound run
  have kept := SourceTick.recorded log
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  have one := sourced_wrote log
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have whole' : l.local_node = none := by obtain ⟨_, _, _, _, rfl⟩ := kept; exact whole
  have table2 : l.hosts = .Table t := by obtain ⟨_, _, _, _, rfl⟩ := kept; exact table
  obtain ⟨⟨r2, back⟩, port, run⟩ := bound run
  cases r2 with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨h, _, rfl, put⟩ := port_viewed whole' table2 port
  obtain ⟨q, _, run⟩ := bound run
  have still : ∀ v, ledger (back (.Ok v)) = ledger l := by
    rintro ⟨v, count⟩; obtain ⟨_, eq, _⟩ := put v count; rw [eq]; rfl
  cases ready with
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨r3, seq, all⟩, _, run⟩ := bound run
    cases same run
    exact one.frame rfl (still _)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    exact one.frame rfl (still _)

/-! ## The same records in the model -/

/-- What an arrival records: its own packet, if the packet ends here, and then each packet that joins the queue. -/
def arrivalEntries (ends : Option scalar.ArrivalDisposition) (packet : RustTime.image.PacketDescriptor) (a : Raw)
    (joins : List RustTime.image.PacketDescriptor) : List Ledger.Entry :=
  (ends.toList.map fun how => .arrived packet a.key how) ++ joins.map .sourced

private theorem joined {classify : Trace.Classify} : ∀ ds : List RustTime.image.PacketDescriptor,
    Ledger.notes classify (ds.map .sourced) =
      { summary := injected (ds.map (Trace.descriptor classify)), packets := ds.map (Trace.descriptor classify) }
  | [] => rfl
  | d :: ds => by
    have := joined (classify := classify) ds
    unfold Ledger.notes at this ⊢
    rw [List.map_cons, List.foldr_cons, this]; rfl

/-- The packets that join are recorded with the CE bits that the model gives them. An answer that
    echoes the event may have its bit. -/
theorem joined_same {image : SimulationImage (family (Role Kept))} {identity : Nat → Option Facts}
    (listed : Listed image identity) {j : Join} {a : Raw} {mark : Bool} {marks : List Nat} {ds : List RustTime.image.PacketDescriptor}
    (ids : ds.map (·.id.val) = j.own a ++ j.fresh)
    (each : ∀ d ∈ ds, identity d.id.val = some (factsOf d) ∧ d.ecn_marked = j.bit a mark marks d.id.val) :
    ds.map (Trace.descriptor kindOf) = j.sourced image a mark marks := by
  unfold Join.sourced
  rw [← ids, List.map_map]
  refine List.map_congr_left fun d inside => ?_
  obtain ⟨known, bit⟩ := each d inside
  simp only [Function.comp, recordOf, listed.packet known, Trace.descriptor, PacketIdentity.toDescriptor, bit, factsOf]

/-- **The entries of an arrival are the records of its event in the model.** -/
theorem answered_notes {image : SimulationImage (family (Role Kept))} {identity : Nat → Option Facts}
    (listed : Listed image identity) {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : Nat} {p : Private (Role Kept n.kind)}
    {busy : Option Nat} {marks : List Nat} {plan : Plan (Role Kept n.kind)} {timer : Option ArmedTimer}
    {packet : RustTime.image.PacketDescriptor} {ds : List RustTime.image.PacketDescriptor} (named : packet.id = a.payload)
    (known : identity a.payload.val = some (factsOf packet)) (bit : mark = packet.ecn_marked)
    (joins : ds.map (Trace.descriptor kindOf) = plan.join.sourced image a mark marks) :
    Ledger.notes kindOf (arrivalEntries plan.ends packet a ds) = (answered image a mark seq p busy marks plan timer).notes := by
  have same : Trace.descriptor kindOf packet = recordOf image a.payload.val mark := by
    simp only [recordOf, listed.packet known, Trace.descriptor, PacketIdentity.toDescriptor, factsOf, bit, named]
  have size : (image.packetIdentity a.payload.val).sizeBytes = packet.size_bytes.val := by rw [listed.packet known]; rfl
  have rest := joined (classify := kindOf) ds
  rw [joins] at rest
  unfold Ledger.notes at rest ⊢
  cases ends : plan.ends with
  | none =>
    simp only [arrivalEntries, Option.toList_none, List.map_nil, List.nil_append, rest, TransitionResult.notes, answered,
      queued, ends]
  | some how =>
    simp only [arrivalEntries, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.foldr_cons, rest, Ledger.Entry.note, TransitionResult.notes, answered, queued, ends, same, size, named]
    rfl

end DispatchProof.HostReply
