import Proof.Dispatch.TableChecks
import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.Walks

/-! # What `packets::check` and `packets::senders` say of the packets and their walks

`packets::check` accepts each packet of the image: it has a flow, only a timer token is empty,
and each hop of its route is noted. `packets::senders` notes the hops of the packets that the
senders can still make. `Noting` lists what the callbacks of the two loops read from the image,
which is not extracted, and `walks_of` proves `Wiring.Walks` from the two returns. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm HostArm Wiring

variable {im : Image}

noncomputable local instance (g : image.FlowGeneratorState) : Decidable (Idle g) := Classical.propDecidable _

/-- `flow_at` finds a flow that the engine finds. -/
theorem flow_at_iff {id : event.FlowId} {o : Option image.FlowDescriptor}
    (run : validate.packets.flow_at im.flows.deref id = ok o) {f : image.FlowDescriptor} (is : o = some f) :
    HostArm.flowOf im id = some f := by
  subst is
  have back : (UScalar.cast .U64 (UScalar.cast .Usize id)).val = (UScalar.cast .Usize id).val := slot_back _
  unfold validate.packets.flow_at at run
  simp only [lift, bind_ok] at run
  split at run
  · rename_i fits
    split at run
    · rename_i inside
      obtain ⟨g, read, run⟩ := bound run
      simp only [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, bind_ok] at run
      split at run
      · rename_i named
        have same' := same run
        cases same'
        have find : scalar.image_flow im id = ok (.Ok f) := by
          unfold scalar.image_flow scalar.indexed_lookup
          simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok, ↓reduceIte, inside, read,
            scalar.image_flow.closure.Insts.CoreOpsFunctionFnTupleShared2FlowDescriptorBool,
            scalar.image_flow.closure.Insts.CoreOpsFunctionFnTupleShared2FlowDescriptorBool.call,
            event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, named, core.option.Option.ok_or]
        simp only [HostArm.flowOf, find, Result.match.ok]
      · cases same run
    · cases same run
  · cases same run

section Packets

variable {E C O F S H T : Type}
  {compute : core.ops.function.Fn C image.PacketDescriptor Bool}
  {owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool}
  {frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E)}
  {sprayed : core.ops.function.Fn S image.PacketDescriptor (Option spray.DecodedPath)}
  {held : core.ops.function.Fn H event.PayloadId Bool}
  {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {c : C} {o : O} {f : F} {s : S} {h : H} {a b : T}

/-- The call for one packet. -/
abbrev Judged (compute : core.ops.function.Fn C image.PacketDescriptor Bool)
    (owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool)
    (frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E))
    (sprayed : core.ops.function.Fn S image.PacketDescriptor (Option spray.DecodedPath))
    (held : core.ops.function.Fn H event.PayloadId Bool)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit)
    (im : Image) (c : C) (o : O) (f : F) (s : S) (h : H) (q : image.PacketDescriptor) (x y : T) : Prop :=
  validate.packets.packet compute owned frame sprayed held note im.links.deref im.flows.deref q c o f s h x = ok (.Ok (), y)

/-- **Every packet of an accepted image passed `packets::packet`**, in order. -/
theorem packets_run (run : validate.packets.check compute owned frame sprayed held note im.links.deref im.flows.deref
      im.initial_packets.deref c o f s h a = ok (.Ok (), b)) :
    Runs (Judged compute owned frame sprayed held note im c o f s h) im.initial_packets.val a b := by
  have all := runs (l := im.initial_packets.val) (step := Judged compute owned frame sprayed held note im c o f s h)
    (loop := fun x i => validate.packets.check_loop compute owned frame sprayed held note im.links.deref im.flows.deref
      im.initial_packets.deref c o f s h x i) (b := b) (fun x i run => by
      rw [validate.packets.check_loop] at run
      split at run
      · obtain ⟨q, read, run⟩ := bound run
        obtain ⟨⟨r, t⟩, here, run⟩ := bound run
        cases r with
        | Err => simp at run
        | Ok =>
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨q, t, j, by simpa using slice_at read, here, add, run⟩
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) run
  simpa using all

/-- The token of a compute stage is an empty data packet. -/
private theorem token_kind {q : image.PacketDescriptor} {id : event.FlowId}
    (run : validate.senders.compute_token q id = ok true) : q.kind = .Data ∧ q.size_bytes = 0#u64 := by
  unfold validate.senders.compute_token at run
  obtain ⟨own, _, run⟩ := bound run
  split at run
  · split at run
    · rename_i empty
      refine ⟨?_, empty⟩
      obtain ⟨plain, kind, run⟩ := bound run
      cases plain with
      | false => simp at run
      | true => cases k : q.kind with
        | Data => rfl
        | _ => rw [k] at kind; exact nomatch same kind
    · simp at run
  · simp at run

/-- What one accepted packet passed: the token of a compute stage, the token of a queue pair, a
    control frame, or a packet whose hops are noted. -/
inductive Packed (compute : core.ops.function.Fn C image.PacketDescriptor Bool)
    (sprayed : core.ops.function.Fn S image.PacketDescriptor (Option spray.DecodedPath))
    (held : core.ops.function.Fn H event.PayloadId Bool)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit)
    (im : Image) (c : C) (s : S) (h : H) (q : image.PacketDescriptor) (x y : T) : Prop
  | computes (own : compute.call c q = ok true) (token : validate.senders.compute_token q q.flow = ok true) (still : x = y)
  | token (flow : ∃ d, HostArm.flowOf im q.flow = some d) (is : image.PacketKind.is_timer_token q.kind = ok true)
      (empty : q.size_bytes = 0#u64) (still : x = y)
  | control (flow : ∃ d, HostArm.flowOf im q.flow = some d) (is : image.PacketKind.is_control_frame q.kind = ok true)
      (full : q.size_bytes ≠ 0#u64) (still : x = y)
  | walked (d : image.FlowDescriptor) (flow : HostArm.flowOf im q.flow = some d) (full : q.size_bytes ≠ 0#u64)
      (plain : image.PacketKind.is_timer_token q.kind = ok false)
      (path : Slice event.LinkId) (terminal : event.NodeId) (live : Bool) (ends : validate.packet_terminal d q.kind = ok terminal)
      (way : sprayed.call s q = ok none → validate.packet_route d q.kind = ok path)
      (asked : path.val ≠ [] → held.call h q.id = ok live)
      (run : validate.route.delays note im.links.deref path terminal q.size_bytes live true x = ok (.Ok (), y))

private theorem empty_slice {α : Type} {p : Slice α} {b : Bool} (run : core.slice.Slice.is_empty p = ok b) : b = true ↔ p.val = [] := by
  unfold core.slice.Slice.is_empty at run
  rw [← same run]
  simp [Slice.length, List.length_eq_zero_iff]

theorem Packed.of {q : image.PacketDescriptor} {x y : T}
    (run : Judged compute owned frame sprayed held note im c o f s h q x y) : Packed compute sprayed held note im c s h q x y := by
  unfold Judged validate.packets.packet at run
  obtain ⟨own, isOwn, run⟩ := bound run
  cases own with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨token, is, run⟩ := bound run
    cases token with
    | false => simp at run
    | true => cases same run; exact .computes isOwn is rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨token, isToken, run⟩ := bound run
  by_cases empty : q.size_bytes = 0#u64
  · simp only [empty, ↓reduceIte] at run
    cases token with
    | false => simp at run
    | true =>
    simp only [↓reduceIte] at run
    obtain ⟨d, look, run⟩ := bound run
    cases d with
    | none => simp at run
    | some d =>
    dsimp only at run
    -- A marked packet has one more test, and what follows is the same.
    split at run
    · obtain ⟨may, _, run⟩ := bound run
      cases may with
      | false => simp at run
      | true =>
      simp only [↓reduceIte] at run
      obtain ⟨own, _, run⟩ := bound run
      cases own with
      | false => simp at run
      | true => cases same run; exact .token ⟨d, flow_at_iff look rfl⟩ isToken empty rfl
    · obtain ⟨own, _, run⟩ := bound run
      cases own with
      | false => simp at run
      | true => cases same run; exact .token ⟨d, flow_at_iff look rfl⟩ isToken empty rfl
  · simp only [empty, ↓reduceIte] at run
    obtain ⟨d, look, run⟩ := bound run
    cases d with
    | none => simp at run
    | some d =>
    have flow := flow_at_iff look rfl
    dsimp only at run
    cases token with
    | true =>
      split at run
      · obtain ⟨may, _, run⟩ := bound run
        cases may <;> simp at run
      · simp at run
    | false =>
    split at run
    on_goal 1 =>
      obtain ⟨may, _, run⟩ := bound run
      cases may with
      | false => simp at run
      | true => ?_
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err => simp at run
      | Ok =>
      obtain ⟨control, isControl, run⟩ := bound run
      cases control with
      | true => cases same run; exact .control ⟨d, flow⟩ isControl empty rfl
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨terminal, ends, run⟩ := bound run
      obtain ⟨way, chosen, run⟩ := bound run
      obtain ⟨⟨z, walked⟩, walk, run⟩ := bound run
      cases walked with
      | Err p => obtain ⟨_, _⟩ := p; simp at run
      | Ok =>
      cases same run
      cases way with
      | none =>
        obtain ⟨path, route, walk⟩ := bound walk
        obtain ⟨none', isNone, walk⟩ := bound walk
        obtain ⟨live, asked, walk⟩ := bound walk
        obtain ⟨⟨w, z'⟩, walk, out⟩ := bound walk
        cases same out
        refine .walked d flow empty isToken path terminal live ends (fun _ => route) (fun some' => ?_) walk
        cases none' with
        | true => exact absurd ((empty_slice isNone).mp rfl) some'
        | false => simpa using asked
      | some choice =>
        obtain ⟨i, _, walk⟩ := bound walk
        obtain ⟨path, _, walk⟩ := bound walk
        obtain ⟨none', isNone, walk⟩ := bound walk
        obtain ⟨live, asked, walk⟩ := bound walk
        obtain ⟨⟨w, z'⟩, walk, out⟩ := bound walk
        cases same out
        refine .walked d flow empty isToken path terminal live ends (fun no => ?_) (fun some' => ?_) walk
        · rw [chosen] at no; cases same no
        · cases none' with
          | true => exact absurd ((empty_slice isNone).mp rfl) some'
          | false => simpa using asked

/-- Each packet of an accepted image has a flow, except the token of a compute stage. -/
theorem packets_known (run : validate.packets.check compute owned frame sprayed held note im.links.deref im.flows.deref
      im.initial_packets.deref c o f s h a = ok (.Ok (), b)) :
    ∀ q ∈ im.initial_packets.val, (∃ d, HostArm.flowOf im q.flow = some d) ∨ compute.call c q = ok true := by
  intro q mem
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each q mem
  cases Packed.of here with
  | computes own => exact .inr own
  | token flow => exact .inl flow
  | control flow => exact .inl flow
  | walked d flow => exact .inl ⟨d, flow⟩

/-- **No packet but a timer token is empty.** This is `full` of `Passed`. -/
theorem packets_full (run : validate.packets.check compute owned frame sprayed held note im.links.deref im.flows.deref
      im.initial_packets.deref c o f s h a = ok (.Ok (), b)) :
    ∀ q ∈ im.initial_packets.val, ∀ d, q.kind = .TcpData d → 1 ≤ q.size_bytes.val := by
  intro q mem d is
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each q mem
  have some' : q.size_bytes ≠ 0#u64 → 1 ≤ q.size_bytes.val := fun full => by
    have : q.size_bytes.val ≠ (0#u64 : U64).val := fun eq => full (UScalar.eq_of_val_eq eq)
    have : (0#u64 : U64).val = 0 := rfl
    omega
  cases Packed.of here with
  | computes _ token => exact nomatch is.symm.trans (token_kind token).1
  | token _ token => simp [image.PacketKind.is_timer_token, is] at token
  | control _ _ full => exact some' full
  | walked _ _ full => exact some' full

/-- **A timer token has no bytes.** This is `zero` of `Passed`. -/
theorem packets_zero (run : validate.packets.check compute owned frame sprayed held note im.links.deref im.flows.deref
      im.initial_packets.deref c o f s h a = ok (.Ok (), b)) :
    ∀ q ∈ im.initial_packets.val, kindOf q.kind = .rocePacingTimer → q.size_bytes.val = 0 := by
  intro q mem is
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each q mem
  cases Packed.of here with
  | computes _ token => rw [(token_kind token).2]; rfl
  | token _ _ empty => rw [empty]; rfl
  | control _ control => cases k : q.kind <;> simp [image.PacketKind.is_control_frame, kindOf, k] at control is
  | walked _ _ _ plain => cases k : q.kind <;> simp [image.PacketKind.is_timer_token, kindOf, k] at plain is

end Packets

/-! ## Senders -/

section Senders

variable {P B D T : Type}
  {hops : core.ops.function.Fn P image.FlowDescriptor (alloc.vec.Vec (event.LinkId × event.NodeId))}
  {reply : core.ops.function.Fn B image.FlowDescriptor U64}
  {data : core.ops.function.Fn D event.FlowId Bool}
  {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {p : P} {r : B} {d : D} {a b : T}

/-- The call for one sender of a run without spraying. -/
abbrev Sender (hops : core.ops.function.Fn P image.FlowDescriptor (alloc.vec.Vec (event.LinkId × event.NodeId)))
    (reply : core.ops.function.Fn B image.FlowDescriptor U64) (data : core.ops.function.Fn D event.FlowId Bool)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (im : Image) (p : P) (r : B) (d : D)
    (g : image.FlowGeneratorState) (x y : T) : Prop :=
  validate.packets.sender hops reply data note im.links.deref im.flows.deref g false p r d x = ok (.Ok (), y)

/-- **Every sender of an accepted image passed `packets::sender`**, host by host. -/
theorem senders_run (run : validate.packets.senders hops reply data note im.links.deref im.flows.deref im.host_states.deref false p r d a =
      ok (.Ok (), b)) :
    Runs (fun s => Runs (Sender hops reply data note im p r d) s.generators.val) im.host_states.val a b := by
  have all := runs (l := im.host_states.val) (step := fun s => Runs (Sender hops reply data note im p r d) s.generators.val)
    (loop := fun x i => validate.packets.senders_loop hops reply data note im.links.deref im.flows.deref im.host_states.deref false p r d x i)
    (b := b) (fun x i run => by
      rw [validate.packets.senders_loop] at run
      split at run
      · obtain ⟨s, read, run⟩ := bound run
        obtain ⟨⟨o, t⟩, here, run⟩ := bound run
        cases o with
        | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        | Ok =>
          obtain ⟨_, went, run⟩ := bound run
          cases same went
          obtain ⟨j, add, run⟩ := bound run
          refine .inr ⟨s, t, j, by simpa using slice_at read, ?_, add, run⟩
          have table := runs (l := s.generators.val) (step := Sender hops reply data note im p r d)
            (loop := fun x i => validate.packets.table_senders_loop hops reply data note im.links.deref im.flows.deref
              s.generators.deref false p r d x i) (b := t) (fun x i run => by
              rw [validate.packets.table_senders_loop] at run
              split at run
              · obtain ⟨g, read, run⟩ := bound run
                obtain ⟨⟨o, z⟩, here, run⟩ := bound run
                cases o with
                | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
                | Ok =>
                  obtain ⟨_, went, run⟩ := bound run
                  cases same went
                  obtain ⟨j, add, run⟩ := bound run
                  exact .inr ⟨g, z, j, by simpa using slice_at read, here, add, run⟩
              · rename_i out
                cases same run
                exact .inl ⟨by simpa [below] using out, rfl⟩) here
          simpa using table
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) run
  simpa using all

/-- **What one accepted sender passed**: both routes of its flow are walked. The walk of the
    replies asks for channels if a packet can still cause one. -/
structure Sent (reply : core.ops.function.Fn B image.FlowDescriptor U64) (data : core.ops.function.Fn D event.FlowId Bool)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (im : Image) (r : B) (d : D)
    (g : image.FlowGeneratorState) (x y : T) : Prop where
  walks : ∃ f least z, HostArm.flowOf im g.flow = some f ∧ validate.packets.least g = ok least ∧
    validate.route.delays note im.links.deref f.route.deref f.target least (decide (¬Idle g)) false z = ok (.Ok (), y) ∧
    ∃ o, validate.packets.reply reply g f r = ok o ∧
      (o = none → z = x) ∧ ∀ bytes caused, o = some (bytes, caused) → ∃ live,
        (¬Idle g → live = true) ∧ (data.call d f.id = ok true → live = true) ∧
        validate.route.delays note im.links.deref f.reverse_route.deref f.source bytes live false x = ok (.Ok (), z)

theorem sent_of {g : image.FlowGeneratorState} {x y : T} (run : Sender hops reply data note im p r d g x y) :
    Sent reply data note im r d g x y := by
  unfold Sender validate.packets.sender at run
  obtain ⟨o, look, run⟩ := bound run
  obtain ⟨f, got, run⟩ := bound run
  have flow := flow_at_iff look (Route.expected got)
  obtain ⟨⟨k, done⟩, status, run⟩ := bound run
  obtain ⟨kept, idle⟩ : k = g.next_emission.status ∧ (done = true ↔ Idle g) := by
    unfold Idle
    cases is : g.next_emission.status <;> rw [is] at status <;> cases same status <;> simp
  obtain rfl : done = decide (Idle g) := by rw [Bool.eq_iff_iff]; simpa using idle
  subst kept
  obtain ⟨o, answer, run⟩ := bound run
  -- The walk of the data is the same for both cases of the reply.
  have forth : ∀ z, (do
      let bytes ← validate.packets.least g
      let (note1, walked) ← do
        let (walked1, note2) ← validate.route.delays note im.links.deref f.route.deref f.target bytes (!decide (Idle g)) false z
        ok (note2, walked1)
      match walked with
      | core.result.Result.Ok _ => ok (core.result.Result.Ok (), note1)
      | core.result.Result.Err p =>
        let (link, error) := p
        ok (core.result.Result.Err ({ sender := g, reply := false, link, error } : validate.packets.SenderRefusal), note1)) = ok (.Ok (), y) →
      ∃ least, validate.packets.least g = ok least ∧
        validate.route.delays note im.links.deref f.route.deref f.target least (decide (¬Idle g)) false z = ok (.Ok (), y) := by
    intro z run
    obtain ⟨least, size, run⟩ := bound run
    obtain ⟨⟨w, walked⟩, walk, run⟩ := bound run
    obtain ⟨⟨walked', w'⟩, walk, out⟩ := bound walk
    cases same out
    cases walked with
    | Err p => obtain ⟨_, _⟩ := p; simp at run
    | Ok => cases same run; exact ⟨least, size, by simpa using walk⟩
  cases o with
  | none =>
    obtain ⟨least, size, walk⟩ := forth x run
    exact ⟨f, least, x, flow, size, walk, none, answer, fun _ => rfl, by simp⟩
  | some pair =>
    obtain ⟨bytes, caused⟩ := pair
    dsimp only at run
    obtain ⟨⟨f', live⟩, alive, rest⟩ := bound run
    obtain ⟨rfl, stays, asks⟩ : f' = f ∧ (¬Idle g → live = true) ∧ (data.call d f.id = ok true → live = true) := by
      by_cases idle : Idle g
      · simp only [idle, decide_true, not_true_eq_false, ↓reduceIte] at alive
        split at alive
        · cases same alive; simp
        · obtain ⟨v, has, alive⟩ := bound alive
          cases same alive
          exact ⟨rfl, fun no => absurd idle no, fun yes => same (has.symm.trans yes)⟩
      · simp only [idle, decide_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at alive
        cases same alive; simp
    obtain ⟨⟨o, z⟩, back, rest⟩ := bound rest
    cases o with
    | Err p => obtain ⟨_, _⟩ := p; simp at rest
    | Ok =>
    obtain ⟨least, size, walk⟩ := forth z rest
    refine ⟨f', least, z, flow, size, walk, some (bytes, caused), answer, by simp, ?_⟩
    rintro b c ⟨⟩
    exact ⟨live, stays, asks, back⟩

end Senders

/-! ## The walks -/

section Walks

variable {E C O F S H P B D T : Type}
  {compute : core.ops.function.Fn C image.PacketDescriptor Bool}
  {owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool}
  {frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E)}
  {sprayed : core.ops.function.Fn S image.PacketDescriptor (Option spray.DecodedPath)}
  {held : core.ops.function.Fn H event.PayloadId Bool}
  {hops : core.ops.function.Fn P image.FlowDescriptor (alloc.vec.Vec (event.LinkId × event.NodeId))}
  {reply : core.ops.function.Fn B image.FlowDescriptor U64}
  {data : core.ops.function.Fn D event.FlowId Bool}
  {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {c : C} {o : O} {f : F} {s : S} {h : H} {p : P} {r : B} {d : D} {a b last : T} {n : Notebook T}

/-- **What the callbacks of the two loops read from the image.** They read maps of the
    validator and are not extracted.

    `live` is a limit: the image has no data or feedback that neither an event nor a queue holds.
    `counted` is a check of `validate_generators`: an open-loop sender that is not done has
    sent whole packets, and not all of its bytes. `answered` is about its receivers: each has a sender
    of its flow, with a reply of the same size. -/
structure Noting (compute : core.ops.function.Fn C image.PacketDescriptor Bool)
    (sprayed : core.ops.function.Fn S image.PacketDescriptor (Option spray.DecodedPath))
    (held : core.ops.function.Fn H event.PayloadId Bool) (reply : core.ops.function.Fn B image.FlowDescriptor U64)
    (data : core.ops.function.Fn D event.FlowId Bool) (im : Image) (c : C) (s : S) (h : H) (r : B) (d : D) : Prop where
  unsprayed : ∀ q ∈ im.initial_packets.val, sprayed.call s q = ok none
  live : ∀ q ∈ im.initial_packets.val, (factsOf q).travels → held.call h q.id = ok true
  computes : ∀ q ∈ im.initial_packets.val, compute.call c q = ok true → ∀ f, HostArm.flowOf im q.flow = some f → f.route.val = []
  resident : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → data.call d q.flow = ok true
  counted : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ¬Idle g → ∀ size total,
    (fixedOf g).2 = .rate size total ∨ (fixedOf g).2 = .dcqcn size total →
      g.bytes_emitted.val % size.val = 0 ∧ g.bytes_emitted.val < total.val
  answered : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (receiversOf s) s.roce_selective,
    ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧
      ∀ f, HostArm.flowOf im g.flow = some f → ∃ bytes caused, validate.packets.reply reply g f r = ok (some (bytes, caused)) ∧
        bytes.val ≤ row.2.val

/-- A walk of a route without links notes nothing. -/
theorem delays_nil {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {terminal : event.NodeId} {bytes : U64}
    {live bounded : Bool} {x : T} (none' : path.val = []) :
    validate.route.delays note links path terminal bytes live bounded x = ok (.Ok (), x) := by
  unfold validate.route.delays
  rw [validate.route.delays_loop]
  have : ¬ (0#usize < Slice.len path) := by rw [below, none']; simp
  simp only [this, ↓reduceIte]

/-- One walk only adds hops, or lowers delays. -/
theorem delays_later (notes : n.Notes note) {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {terminal : event.NodeId}
    {bytes : U64} {live bounded : Bool} {x y : T}
    (run : validate.route.delays note links path terminal bytes live bounded x = ok (.Ok (), y)) : n.Later x y :=
  (walk_notes notes _ rfl run).1

theorem Packed.later (notes : n.Notes note) {q : image.PacketDescriptor} {x y : T}
    (is : Packed compute sprayed held note im c s h q x y) : n.Later x y := by
  cases is with
  | computes _ _ still => exact still ▸ .refl n _
  | token _ _ _ still => exact still ▸ .refl n _
  | control _ _ _ still => exact still ▸ .refl n _
  | walked _ _ _ _ _ _ _ _ _ _ run => exact delays_later notes run

theorem Sent.later (notes : n.Notes note) {g : image.FlowGeneratorState} {x y : T} (is : Sent reply data note im r d g x y) :
    n.Later x y := by
  obtain ⟨f, least, z, _, _, forth, o, _, none', some'⟩ := is
  refine Notebook.Later.trans ?_ (delays_later notes forth)
  cases o with
  | none => rw [none' rfl]; exact .refl n _
  | some pair => obtain ⟨live, _, _, back⟩ := some' _ _ rfl; exact delays_later notes back

/-- The size that the validator walks with is at most the least size of a new packet. -/
theorem least_fixed {g : image.FlowGeneratorState} {least : U64} (run : validate.packets.least g = ok least)
    (counted : ∀ size total, (fixedOf g).2 = .rate size total ∨ (fixedOf g).2 = .dcqcn size total →
      g.bytes_emitted.val % size.val = 0 ∧ g.bytes_emitted.val < total.val) : least.val ≤ (fixedOf g).2.least := by
  have left {total size : U64} {lo : U64} (whole : g.bytes_emitted.val % size.val = 0) (more : g.bytes_emitted.val < total.val)
      (run : validate.least_packet_bytes (core.num.U64.saturating_sub total g.bytes_emitted) size = ok lo) :
      lo.val ≤ Sizes.least total.val size.val := by
    obtain ⟨lo', eq, val⟩ := Sizes.least_refines (core.num.U64.saturating_sub total g.bytes_emitted) size
    cases same (run.symm.trans eq)
    rw [val]
    have sub : (core.num.U64.saturating_sub total g.bytes_emitted).val = total.val - g.bytes_emitted.val := by
      have := U64.le_max total
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
        Nat.zero_max]
      exact Nat.mod_eq_of_lt (by omega)
    rw [sub]
    refine Nat.le_of_eq ?_
    unfold Sizes.least
    by_cases zero : size.val = 0
    · simp [zero, Nat.mod_one]
    rw [max_eq_left (by omega : 1 ≤ size.val)]
    have : (total.val - g.bytes_emitted.val) % size.val = total.val % size.val := by
      obtain ⟨k, eq⟩ := Nat.dvd_of_mod_eq_zero whole
      rw [eq] at more ⊢
      exact Nat.sub_mul_mod (by omega)
    rw [this]
  have plain {total size : U64} {lo : U64} (run : validate.least_packet_bytes total size = ok lo) : lo.val = Sizes.least total.val size.val := by
    obtain ⟨lo', eq, val⟩ := Sizes.least_refines total size
    cases same (run.symm.trans eq); exact val
  unfold validate.packets.least at run
  cases is : g.kind <;> rw [is] at run <;> dsimp only at run
  case Constant q => cases same run; simp [fixedOf, is, Transport.least]
  case Tcp q => cases same run; simp [fixedOf, is, Transport.least]
  case Rate q =>
    obtain ⟨whole, more⟩ := counted q.packet_size_bytes q.total_bytes (.inl (by simp [fixedOf, is]))
    simpa [fixedOf, is, Transport.least] using left whole more (by simpa [lift] using run)
  case Dcqcn q =>
    obtain ⟨whole, more⟩ := counted q.rate.packet_size_bytes q.rate.total_bytes (.inr (by simp [fixedOf, is]))
    simpa [fixedOf, is, Transport.least] using left whole more (by simpa [lift] using run)
  case Roce q => simpa [fixedOf, is, Transport.least] using (plain run).le
  case Swift q => simpa [fixedOf, is, Transport.least] using (plain run).le
  case Hpcc q =>
    obtain ⟨lo, eq, run⟩ := bound run
    cases same run
    have := plain eq
    simp only [fixedOf, is, Transport.least]
    rw [← this]
    simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans (Nat.min_le_right _ _)

/-- **The walks of `validate_packets_and_derive_delays`**, from the returns of `packets::check`
    and `packets::senders`, for an image without a spray plan. The second loop goes on from the notes of the first. -/
theorem walks_of (off : im.spray = none) (one : HostArm.OneSender im) (notes : n.Notes note) (reads : Noting compute sprayed held reply data im c s h r d)
    (first : validate.packets.check compute owned frame sprayed held note im.links.deref im.flows.deref im.initial_packets.deref
      c o f s h a = ok (.Ok (), b))
    (second : validate.packets.senders hops reply data note im.links.deref im.flows.deref im.host_states.deref false p r d b = ok (.Ok (), last)) :
    Walks n last im := by
  have packets := packets_run first
  have hosts := senders_run second
  have table {s : image.HostState} {x y : T} (runs : Runs (Sender hops reply data note im p r d) s.generators.val x y) : n.Later x y :=
    runs.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (sent_of here).later notes
  have rest : n.Later b last := hosts.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => table here
  -- What one sender of the image leaves in the last notes.
  have sent : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∃ x y, Sent reply data note im r d g x y ∧ n.Later y last := by
    intro s inS g inG
    obtain ⟨x, y, _, _, _, here, after⟩ := hosts.each s inS
    obtain ⟨z, w, _, _, _, own, more⟩ := here.each g inG
    exact ⟨z, w, sent_of own, (more.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (sent_of here).later notes).trans
      (after.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => table here)⟩
  have plain (q : image.PacketDescriptor) : sprays im q = false := by simp [sprays, off]
  refine ⟨fun q mem travels _ f' found => ?_, fun q _ on => (by rw [plain q] at on; cases on), fun s inS g inG busy _ f' found => ?_,
    fun s _ g _ _ on => (by simp [fanned, off] at on), fun s inS row inRow cause f' found => ?_⟩
  · rw [imagePath_off off]
    obtain ⟨x, y, _, _, _, here, after⟩ := packets.each q mem
    have later := (after.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (Packed.of here).later notes).trans rest
    cases Packed.of here with
    | computes own token still =>
      have none' := reads.computes q mem own f' found
      have data : kindOf q.kind = .data := by rw [(token_kind token).1]; rfl
      refine ⟨f'.route.deref, f'.target, q.size_bytes, false, note, y, y, ?_, Nat.le_refl _, notes, delays_nil (by simpa using none'), later⟩
      simp [trip, data]
    | token _ is => cases k : q.kind <;> simp [image.PacketKind.is_timer_token, k, Facts.travels, factsOf, kindOf, PacketKind.deliveryLane] at is travels
    | control _ is => cases k : q.kind <;> simp [image.PacketKind.is_control_frame, k, Facts.travels, factsOf, kindOf, PacketKind.deliveryLane] at is travels
    | walked g flow full plain path terminal live ends way asked run =>
      cases (Option.some.inj (flow.symm.trans found))
      have route := way (reads.unsprayed q mem)
      have run' : validate.route.delays note im.links.deref path terminal q.size_bytes true true x = ok (.Ok (), y) := by
        by_cases none' : path.val = []
        · rw [delays_nil none'] at run ⊢; exact run
        · cases same ((asked none').symm.trans (reads.live q mem travels)); exact run
      refine ⟨path, terminal, q.size_bytes, true, note, x, y, ?_, Nat.le_refl _, notes, run', later⟩
      cases k : q.kind <;> rw [k] at route ends <;>
        simp only [validate.packet_route, validate.packet_terminal, ok.injEq] at route ends <;> subst route <;> subst ends <;>
        first
          | simp [trip, kindOf]; done
          | simp [k, Facts.travels, factsOf, kindOf, PacketKind.deliveryLane] at travels
  · obtain ⟨x, y, ⟨f, least, z, flow, size, forth, _⟩, later⟩ := sent s inS g inG
    cases (Option.some.inj (flow.symm.trans found))
    refine ⟨f'.route.deref, f'.target, least, false, note, z, y, by simp [trip], least_fixed size (reads.counted s inS g inG busy), notes, ?_, later⟩
    simpa [busy] using forth
  · obtain ⟨t, inT, g, inG, own, answer⟩ := reads.answered s inS row inRow
    obtain ⟨x, y, is, later⟩ := sent t inT g inG
    obtain ⟨f, least, z, flow, _, forth, o, asked, _, back⟩ := is
    rw [own] at flow
    cases (Option.some.inj (flow.symm.trans found))
    obtain ⟨bytes, caused, eq, small⟩ := answer f' (by rw [own]; exact flow)
    cases same (asked.symm.trans eq)
    obtain ⟨live, busy, resident, walk⟩ := back _ _ rfl
    obtain rfl : live = true := by
      rcases cause with ⟨u, inU, g', inG', own', busy'⟩ | ⟨q, mem, own', kind⟩
      · cases HostArm.OneSender.single one u inU g' inG' t inT g inG (own'.trans own.symm)
        exact busy busy'
      · exact resident (by rw [(flow_known flow).2, ← own']; exact reads.resident q mem kind)
    exact ⟨f'.reverse_route.deref, f'.source, bytes, false, note, x, z, by simp [trip], small, notes, walk, (delays_later notes forth).trans later⟩

end Walks

end DispatchProof.Start
