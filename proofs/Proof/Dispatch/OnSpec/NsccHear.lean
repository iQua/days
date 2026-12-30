import Proof.Dispatch.OnSpec.NsccCall

/-! # Receiving a selected copy and queueing its reply -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}

open RustTime.roce_selective (RoceSelectiveReceiverState)

variable {H : Nscc.Sent} {table table' : HostSelectiveRoceState} {flow : event.FlowId} {i : Usize}
    {r r' : RoceSelectiveReceiverState} {counted counted' : Option U64} {packet : image.PacketDescriptor}
    {hdr : image.RoceDataHeader} {arrival : scalar.selective.SelectiveArrival}
    {answer : Option scalar.selective.SelectiveFeedback} {out : Option (image.PacketDescriptor × Bool)}
    {ready : Bool}

/-- The index used by the call belongs to the named flow. -/
theorem selected_flow (chosen : Selects table flow i r) : r.flow = flow := by
  obtain ⟨_, at', eq⟩ := position_flow chosen.1
  cases at'.symm.trans chosen.2
  exact same eq

/-- A receiver write keeps the keys used by the binary search. We need
    no separate hypothesis on uniqueness of the receiver table. -/
theorem Peer.put (old : Peer p H (some table)) (chosen : Selects table flow i r)
    (fixed : r'.flow = r.flow)
    (put : SelectiveProof.ReceiverPut table flow (table.receivers.set i r') counted' table')
    (hear : flow = p.flow → ∃ count', counted' = some count' ∧ Hears p.conf H r' count') :
    Peer p H (some table') := by
  intro next eq j row selected
  cases Option.some.inj eq
  have value : table'.receivers.val = table.receivers.val.set i.val r' := by
    unfold HostSelectiveRoceState.receivers; rw [put.rows]; exact Slice.set_val_eq _ _ _
  have inside := (List.getElem?_eq_some_iff.mp chosen.2).1
  have keys : ∀ l : Nat, (table'.receivers.val[l]?).map (·.flow) = (table.receivers.val[l]?).map (·.flow) := by
    intro l
    rw [value]
    by_cases here : i.val = l
    · subst l
      rw [List.getElem?_set_self inside, chosen.2]; exact congrArg some fixed
    · rw [List.getElem?_set_ne here]
  have before := position_kept (items := table.receivers) (items' := table'.receivers)
    RoceSelectiveReceiverState.Insts.Days_executorScalarOfFlow (·.flow) (fun _ => rfl) keys selected.1
  have read := selected.2
  rw [value] at read
  by_cases pos : i.val = j.val
  · rw [← pos, List.getElem?_set_self inside] at read
    cases Option.some.inj read
    have own := (selected_flow chosen).symm.trans (fixed.symm.trans (selected_flow selected))
    obtain ⟨count', wrote, heard⟩ := hear own
    exact ⟨count', by rw [← own]; exact put.received.trans wrote, heard⟩
  · rw [List.getElem?_set_ne pos] at read
    have other : p.flow ≠ flow := by
      rintro rfl
      cases same (chosen.1.symm.trans before)
      exact pos rfl
    obtain ⟨count, got, heard⟩ := old table rfl j row ⟨before, read⟩
    exact ⟨count, (put.others _ other).trans got, heard⟩

/-- All descriptors in a reply join the queue before service. -/
def WaitingReply (p : Pair) (m : MachineState Rows) (H : Nscc.Sent)
    (out : Option (image.PacketDescriptor × Bool)) : Prop :=
  ∀ d wake, out = some (d, wake) → Waits p m H d

theorem Queued.answered {w : List Seen} {q : List Nat} {now : U64}
    (old : Queued p u H w) (good : WaitingReply p u H out) :
    Queued p u H (HostArm.line now (q, w) (out.map (·.1)).toList).2 := by
  refine old.line fun d mem => ?_
  obtain ⟨⟨_, wake⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  exact good _ wake is

/-- The receiver call has the very counter from the history. `onData`
    answers for this copy. A packed ACK waits from this event onwards. -/
theorem Peer.data {host : event.NodeId} {nodes received next sourced received' next' sourced' : U64}
    {idle wake wake' : Bool}
    (old : Peer p H (some table)) (chosen : Selects table packet.flow i r)
    (count : counted = SelectiveProof.receivedOf table packet.flow)
    (put : SelectiveProof.ReceiverPut table packet.flow (table.receivers.set i r') counted' table')
    (past : Since u a.key.time_ns.val) (good : Travels p H packet) (kind : packet.kind = .RoceData hdr)
    (arrive : scalar.selective.arrive r packet hdr = ok (.Ok arrival, r'))
    (respond : scalar.selective.answer host nodes a.key packet hdr r' arrival counted received next sourced idle wake false =
      ok (.Ok (answer, ready, none), counted', received', next', sourced', wake'))
    (returned : HostArm.Returned packet ready answer out) :
    Peer p H (some table') ∧ WaitingReply p u H out := by
  have fixed : r'.flow = r.flow := by rw [arrive_keeps arrive]
  by_cases own : packet.flow = p.flow
  · obtain ⟨n, got, hears⟩ := old table rfl i r (own ▸ chosen)
    have some' : counted = some n := by rw [count, own]; exact got
    rw [some'] at respond
    have words := good own
    rw [kind] at words
    obtain ⟨n', result, wrote, heard, _, _, _, _, _, both⟩ :=
      data_step hears ⟨kind, words⟩ arrive respond
    refine ⟨old.put chosen fixed put (fun _ => ⟨n', wrote, heard⟩), ?_⟩
    intro d wake' made
    cases answer with
    | none => cases returned; cases made
    | some ans =>
      obtain ⟨desc, reply, rfl⟩ := returned
      cases made
      cases same reply
      cases said : result.reply with
      | none => rw [said] at both; exact both.elim
      | some ack =>
        rw [said] at both
        obtain ⟨header, k, _, _, _, _, wait, copy⟩ := both
        intro _
        change Words p H (some u) ans.kind
        rw [k]
        exact ⟨_, _, _, hears.mtu.symm, hears.total.symm, copy, wait, past⟩
  · refine ⟨old.put chosen fixed put (fun eq => absurd eq own), ?_⟩
    intro d wake' made flow
    cases answer with
    | none => cases returned; cases made
    | some ans =>
      obtain ⟨_, reply, rfl⟩ := returned
      cases made
      cases same reply
      exact absurd flow own

end DispatchProof.OnSpec.Nscc
