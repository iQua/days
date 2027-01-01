import Proof.Dispatch.Loops
import Proof.Dispatch.Walks

/-! # What `packets::check` and `packets::senders` say of the packets and their walks

`packets::check` accepts each packet of the image: it has a flow, only a timer token is empty,
and each hop of its route is noted. `packets::senders` notes the hops of the packets that the
senders can still make. `Noting` lists what the callbacks of the two loops read from the image,
which is not extracted, and `walks_of` proves `Wiring.Walks` from the two returns. For an image with a
spray plan, `Spreading` adds what the closure for the hops of a flow reads. -/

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

/-- The links of a sprayed path, as the validator cuts them from the array. -/
private theorem path_links {path : spray.DecodedPath} {route : Slice event.LinkId}
    (cut : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice event.LinkId))
      path.links { «end» := UScalar.cast .Usize path.len } = ok route) :
    route.val = path.links.val.take path.len.val := by
  change (if (UScalar.cast .Usize path.len).val ≤ path.links.to_slice.length then
    ok (Slice.from (path.links.to_slice.val.slice 0 (UScalar.cast .Usize path.len).val) _) else fail .panic) =
      ok route at cut
  split at cut
  · cases same cut; simp [List.slice, Array.to_slice, Slice.from_val]
  · simp at cut

/-- The LP whose link the walk of a packet passes over: the source of the flow, if the packet is cut. -/
def passedOver (q : image.PacketDescriptor) (d : image.FlowDescriptor) : Option event.NodeId :=
  if decide (kindOf q.kind = .roceTrimmed) then some d.source else none

section Packets

variable {E C O F W T : Type}
  {compute : core.ops.function.Fn C image.PacketDescriptor Bool}
  {owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool}
  {frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E)}
  {way : core.ops.function.Fn W (image.PacketDescriptor × image.FlowDescriptor) validate.packets.Way}
  {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {c : C} {o : O} {f : F} {w : W} {a b : T}

/-- The call for one packet. -/
abbrev Judged (compute : core.ops.function.Fn C image.PacketDescriptor Bool)
    (owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool)
    (frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E))
    (way : core.ops.function.Fn W (image.PacketDescriptor × image.FlowDescriptor) validate.packets.Way)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit)
    (im : Image) (c : C) (o : O) (f : F) (w : W) (q : image.PacketDescriptor) (x y : T) : Prop :=
  validate.packets.packet compute owned frame way note im.links.deref im.flows.deref q c o f w x = ok (.Ok (), y)

/-- **Every packet of an accepted image passed `packets::packet`**, in order. -/
theorem packets_run (run : validate.packets.check compute owned frame way note im.links.deref im.flows.deref
      im.initial_packets.deref c o f w a = ok (.Ok (), b)) :
    Runs (Judged compute owned frame way note im c o f w) im.initial_packets.val a b := by
  have all := runs (l := im.initial_packets.val) (step := Judged compute owned frame way note im c o f w)
    (loop := fun x i => validate.packets.check_loop compute owned frame way note im.links.deref im.flows.deref
      im.initial_packets.deref c o f w x i) (b := b) (fun x i run => by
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
    (way : core.ops.function.Fn W (image.PacketDescriptor × image.FlowDescriptor) validate.packets.Way)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit)
    (im : Image) (c : C) (w : W) (q : image.PacketDescriptor) (x y : T) : Prop
  | computes (own : compute.call c q = ok true) (token : validate.senders.compute_token q q.flow = ok true) (still : x = y)
  | token (flow : ∃ d, HostArm.flowOf im q.flow = some d) (is : image.PacketKind.is_timer_token q.kind = ok true)
      (empty : q.size_bytes = 0#u64) (still : x = y)
  | control (flow : ∃ d, HostArm.flowOf im q.flow = some d) (is : image.PacketKind.is_control_frame q.kind = ok true)
      (full : q.size_bytes ≠ 0#u64) (still : x = y)
  | walked (d : image.FlowDescriptor) (flow : HostArm.flowOf im q.flow = some d) (full : q.size_bytes ≠ 0#u64)
      (plain : image.PacketKind.is_timer_token q.kind = ok false)
      (path : Slice event.LinkId) (terminal : event.NodeId) (ends : validate.packet_terminal d q.kind = ok terminal)
      (taken : way.call w (q, d) = ok .Fixed ∧ validate.packet_route d q.kind = ok path ∨
        ∃ choice, way.call w (q, d) = ok (.Chosen choice) ∧ path.val = choice.links.val.take choice.len.val)
      (run : validate.route.delays note im.links.deref path terminal q.size_bytes true true (passedOver q d) x = ok (.Ok (), y))
  | spread (d : image.FlowDescriptor) (flow : HostArm.flowOf im q.flow = some d) (full : q.size_bytes ≠ 0#u64)
      (plain : image.PacketKind.is_timer_token q.kind = ok false) (all : alloc.vec.Vec (event.LinkId × event.NodeId))
      (taken : way.call w (q, d) = ok (.Any all))
      (run : validate.packets.spread note im.links.deref all.deref q.size_bytes true (passedOver q d) x = ok (.Ok (), y))

theorem Packed.of {q : image.PacketDescriptor} {x y : T}
    (run : Judged compute owned frame way note im c o f w q x y) : Packed compute way note im c w q x y := by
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
      obtain ⟨read, head, run⟩ := bound run
      -- The branch of a marked packet hands on the flow too.
      first
        | obtain rfl : read = (q.kind, passedOver q d) := by
            cases k : q.kind <;> rw [k] at head <;> cases same head <;> simp [passedOver, k, kindOf]
        | obtain rfl : read = (q.kind, d, passedOver q d) := by
            cases k : q.kind <;> rw [k] at head <;> cases same head <;> simp [passedOver, k, kindOf]
      dsimp only [uncurry] at run
      obtain ⟨hops, chosen, run⟩ := bound run
      obtain ⟨⟨z, walked⟩, walk, run⟩ := bound run
      cases walked with
      | Err p => obtain ⟨_, _⟩ := p; simp at run
      | Ok =>
      cases same run
      cases hops with
      | Fixed =>
        obtain ⟨path, route, walk⟩ := bound walk
        obtain ⟨⟨_, _⟩, walk, out⟩ := bound walk
        cases same out
        exact .walked d flow empty isToken path terminal ends (.inl ⟨chosen, route⟩) walk
      | Chosen choice =>
        obtain ⟨i, size, walk⟩ := bound walk
        cases same size
        obtain ⟨path, taken, walk⟩ := bound walk
        obtain ⟨⟨_, _⟩, walk, out⟩ := bound walk
        cases same out
        exact .walked d flow empty isToken path terminal ends (.inr ⟨choice, chosen, path_links taken⟩) walk
      | Any all =>
        obtain ⟨⟨_, _⟩, walk, out⟩ := bound walk
        cases same out
        exact .spread d flow empty isToken all chosen walk

/-- Each packet of an accepted image has a flow, except the token of a compute stage. -/
theorem packets_known (run : validate.packets.check compute owned frame way note im.links.deref im.flows.deref
      im.initial_packets.deref c o f w a = ok (.Ok (), b)) :
    ∀ q ∈ im.initial_packets.val, (∃ d, HostArm.flowOf im q.flow = some d) ∨ compute.call c q = ok true := by
  intro q mem
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each q mem
  cases Packed.of here with
  | computes own => exact .inr own
  | token flow => exact .inl flow
  | control flow => exact .inl flow
  | walked d flow => exact .inl ⟨d, flow⟩
  | spread d flow => exact .inl ⟨d, flow⟩

/-- **No packet but a timer token is empty.** This is `full` of `Passed`. -/
theorem packets_full (run : validate.packets.check compute owned frame way note im.links.deref im.flows.deref
      im.initial_packets.deref c o f w a = ok (.Ok (), b)) :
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
  | spread _ _ full => exact some' full

/-- **A timer token has no bytes.** This is `zero` of `Passed`. -/
theorem packets_zero (run : validate.packets.check compute owned frame way note im.links.deref im.flows.deref
      im.initial_packets.deref c o f w a = ok (.Ok (), b)) :
    ∀ q ∈ im.initial_packets.val, kindOf q.kind = .rocePacingTimer → q.size_bytes.val = 0 := by
  intro q mem is
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each q mem
  cases Packed.of here with
  | computes _ token => rw [(token_kind token).2]; rfl
  | token _ _ empty => rw [empty]; rfl
  | control _ control => cases k : q.kind <;> simp [image.PacketKind.is_control_frame, kindOf, k] at control is
  | walked _ _ _ plain => cases k : q.kind <;> simp [image.PacketKind.is_timer_token, kindOf, k] at plain is
  | spread _ _ _ plain => cases k : q.kind <;> simp [image.PacketKind.is_timer_token, kindOf, k] at plain is

end Packets

/-! ## Senders -/

section Senders

variable {P B D T : Type}
  {hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))}
  {reply : core.ops.function.Fn B image.FlowDescriptor U64}
  {data : core.ops.function.Fn D event.FlowId Bool}
  {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {spread : Bool} {p : P} {r : B} {d : D} {a b : T}

/-- The call for one sender. `spread` says whether the image has a spray plan. -/
abbrev Sender (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId)))
    (reply : core.ops.function.Fn B image.FlowDescriptor U64) (data : core.ops.function.Fn D event.FlowId Bool)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (im : Image) (spread : Bool) (p : P) (r : B) (d : D)
    (g : image.FlowGeneratorState) (x y : T) : Prop :=
  validate.packets.sender hops reply data note im.links.deref im.flows.deref g spread p r d x = ok (.Ok (), y)

/-- **Every sender of an accepted image passed `packets::sender`**, host by host. -/
theorem senders_run (run : validate.packets.senders hops reply data note im.links.deref im.flows.deref im.host_states.deref spread p r d a =
      ok (.Ok (), b)) :
    Runs (fun s => Runs (Sender hops reply data note im spread p r d) s.generators.val) im.host_states.val a b := by
  have all := runs (l := im.host_states.val) (step := fun s => Runs (Sender hops reply data note im spread p r d) s.generators.val)
    (loop := fun x i => validate.packets.senders_loop hops reply data note im.links.deref im.flows.deref im.host_states.deref spread p r d x i)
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
          have table := runs (l := s.generators.val) (step := Sender hops reply data note im spread p r d)
            (loop := fun x i => validate.packets.table_senders_loop hops reply data note im.links.deref im.flows.deref
              s.generators.deref spread p r d x i) (b := t) (fun x i run => by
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

/-- What the validator notes for a packet in either direction: the fixed route of the flow, or in an image with a spray plan
    each hop that the closure `hops` lists. -/
def Forth (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId)))
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (im : Image) (p : P)
    (f : image.FlowDescriptor) (outbound : Bool) (least : U64) (live : Bool) (z y : T) : Bool → Prop
  | false => validate.route.delays note im.links.deref (if outbound then f.route else f.reverse_route).deref
      (if outbound then f.target else f.source) least live false none z = ok (.Ok (), y)
  | true => ∃ all, hops.call p (f, !outbound) = ok all ∧ validate.packets.spread note im.links.deref all.deref least live none z = ok (.Ok (), y)

/-- **What one accepted sender passed**: both routes of its flow are walked. The walk of the
    replies asks for channels if a packet can still cause one. -/
structure Sent (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId)))
    (reply : core.ops.function.Fn B image.FlowDescriptor U64) (data : core.ops.function.Fn D event.FlowId Bool)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (im : Image) (spread : Bool) (p : P) (r : B) (d : D)
    (g : image.FlowGeneratorState) (x y : T) : Prop where
  walks : ∃ f least z, HostArm.flowOf im g.flow = some f ∧ validate.packets.least g = ok least ∧
    Forth hops note im p f true least (decide (¬Idle g)) z y spread ∧
    ∃ o, validate.packets.reply reply g f r = ok o ∧
      (o = none → z = x) ∧ ∀ bytes caused, o = some (bytes, caused) → ∃ live,
        (¬Idle g → live = true) ∧ (data.call d f.id = ok true → live = true) ∧
        Forth hops note im p f false bytes live x z spread

theorem sent_of {g : image.FlowGeneratorState} {x y : T} (run : Sender hops reply data note im spread p r d g x y) :
    Sent hops reply data note im spread p r d g x y := by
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
        if spread then
          let v ← hops.call p (f, false)
          let (walked1, note2) ← validate.packets.spread note im.links.deref v.deref bytes (!decide (Idle g)) none z
          ok (note2, walked1)
        else
          let (walked1, note2) ← validate.route.delays note im.links.deref f.route.deref f.target bytes (!decide (Idle g)) false none z
          ok (note2, walked1)
      match walked with
      | core.result.Result.Ok _ => ok (core.result.Result.Ok (), note1)
      | core.result.Result.Err p =>
        let (link, error) := p
        ok (core.result.Result.Err ({ sender := g, reply := false, link, error } : validate.packets.SenderRefusal), note1)) = ok (.Ok (), y) →
      ∃ least, validate.packets.least g = ok least ∧
        Forth hops note im p f true least (decide (¬Idle g)) z y spread := by
    intro z run
    obtain ⟨least, size, run⟩ := bound run
    obtain ⟨⟨w, walked⟩, walk, run⟩ := bound run
    refine ⟨least, size, ?_⟩
    cases walked with
    | Err p => obtain ⟨_, _⟩ := p; simp at run
    | Ok =>
    cases same run
    cases spread with
    | false =>
      obtain ⟨⟨walked', w'⟩, walk, out⟩ := bound walk
      cases same out
      simpa [Forth] using walk
    | true =>
      obtain ⟨all, listed, walk⟩ := bound walk
      obtain ⟨⟨walked', w'⟩, walk, out⟩ := bound walk
      cases same out
      exact ⟨all, listed, by simpa using walk⟩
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
    obtain ⟨⟨z, o⟩, back, rest⟩ := bound rest
    cases o with
    | Err p => obtain ⟨_, _⟩ := p; simp at rest
    | Ok =>
    obtain ⟨least, size, walk⟩ := forth z rest
    refine ⟨f', least, z, flow, size, walk, some (bytes, caused), answer, by simp, ?_⟩
    rintro b c ⟨⟩
    refine ⟨live, stays, asks, ?_⟩
    cases spread with
    | false =>
      obtain ⟨⟨_, _⟩, walk, out⟩ := bound back
      cases same out
      exact walk
    | true =>
      obtain ⟨all, listed, back⟩ := bound back
      obtain ⟨⟨_, _⟩, walk, out⟩ := bound back
      cases same out
      exact ⟨all, listed, walk⟩

end Senders

/-! ## The walks -/

section Walks

variable {E C O F W P B D T : Type}
  {compute : core.ops.function.Fn C image.PacketDescriptor Bool}
  {owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool}
  {frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E)}
  {way : core.ops.function.Fn W (image.PacketDescriptor × image.FlowDescriptor) validate.packets.Way}
  {hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))}
  {reply : core.ops.function.Fn B image.FlowDescriptor U64}
  {data : core.ops.function.Fn D event.FlowId Bool}
  {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {c : C} {o : O} {f : F} {w : W} {spread : Bool} {p : P} {r : B} {d : D} {a b last : T} {n : Notebook T}

/-- **What the callbacks of the two loops read from the image.** They read maps of the
    validator and are not extracted.

    `paths` says which hops a packet takes: those of its path, those of all paths of its flow if it is sprayed and
    has no path yet, or the fixed route.
    `answered` gives each receiver a sender
    of its flow, with a reply of the same size. -/
structure Noting (compute : core.ops.function.Fn C image.PacketDescriptor Bool)
    (way : core.ops.function.Fn W (image.PacketDescriptor × image.FlowDescriptor) validate.packets.Way)
    (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId)))
    (reply : core.ops.function.Fn B image.FlowDescriptor U64)
    (data : core.ops.function.Fn D event.FlowId Bool) (im : Image) (c : C) (w : W) (p : P) (r : B) (d : D) : Prop where
  paths : ∀ q ∈ im.initial_packets.val, ∀ f taken, way.call w (q, f) = ok taken → match settledPath im q.id with
    | some path => taken = .Chosen path
    | none => if sprays im q = true then ∃ all, taken = .Any all ∧ hops.call p (f, !forward q.kind) = ok all else taken = .Fixed
  computes : ∀ q ∈ im.initial_packets.val, compute.call c q = ok true → ∀ f, HostArm.flowOf im q.flow = some f → f.route.val = []
  resident : ∀ q ∈ im.initial_packets.val, forward q.kind = true → data.call d q.flow = ok true
  answered : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (receiversOf s) s.roce_selective,
    ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧
      ∀ f, HostArm.flowOf im g.flow = some f → ∃ bytes caused, validate.packets.reply reply g f r = ok (some (bytes, caused)) ∧
        bytes.val ≤ row.2.val

/-- A walk of a route without links notes nothing. -/
theorem delays_nil {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {terminal : event.NodeId} {bytes : U64}
    {live bounded : Bool} {skip : Option event.NodeId} {x : T} (none' : path.val = []) :
    validate.route.delays note links path terminal bytes live bounded skip x = ok (.Ok (), x) := by
  unfold validate.route.delays
  rw [validate.route.delays_loop]
  have : ¬ (0#usize < Slice.len path) := by rw [below, none']; simp
  simp only [this, ↓reduceIte]

/-- One walk only adds hops, or lowers delays. -/
theorem delays_later (notes : n.Notes note) {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {terminal : event.NodeId}
    {bytes : U64} {live bounded : Bool} {skip : Option event.NodeId} {x y : T}
    (run : validate.route.delays note links path terminal bytes live bounded skip x = ok (.Ok (), y)) : n.Later x y :=
  (walk_notes notes _ rfl run).1

private theorem delay_exact {l : image.LinkDescriptor} {bytes delay : U64} (took : image.LinkDescriptor.delay_ns l bytes = ok (.Ok delay)) :
    delay.val = linkDelayNs (TimeProof.link l) bytes.val ∧ 0 < l.rate_bps.val := by
  have spec := TimeProof.delay_ns_refines l bytes
  unfold TimeProof.Refines at spec
  split_ifs at spec
  · rw [spec] at took; cases same took
  · rw [spec] at took; cases same took
  · rw [spec] at took; cases same took
  · rename_i rate _ _
    obtain ⟨v, eq, val⟩ := spec
    rw [eq] at took
    cases same took
    exact ⟨val, Nat.pos_of_ne_zero rate⟩

/-- **What one call of `spread` leaves behind**: as `walk_notes`, for a list of hops with their targets. A link out of the LP `skip` is not noted. -/
theorem spread_notes (notes : n.Notes note) {links : Slice image.LinkDescriptor} {all : Slice (event.LinkId × event.NodeId)}
    {bytes : U64} {live : Bool} {skip : Option event.NodeId} (left : Nat) : ∀ {x y : T} {i : Usize}, all.val.length - i.val = left →
    validate.packets.spread_loop note links all bytes live skip x i = ok (.Ok (), y) →
    n.Later x y ∧ ∀ step : Nat, i.val ≤ step → step < all.val.length →
      ∃ (l : image.LinkDescriptor) (u : event.NodeId), all.val[step]? = some (l.id, u) ∧ links.val[l.id.val]? = some l ∧ 0 < l.rate_bps.val ∧
        (skip ≠ some l.source → (live = true → n.needed y (l.id, u)) ∧
          ∃ m : U64, n.limit y (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes.val) := by
  induction left with
  | zero =>
    intro x y i gap run
    rw [validate.packets.spread_loop] at run
    have stop : ¬ i < all.len := by rw [below]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, fun step le less => by omega⟩
  | succ left ih =>
    intro x y i gap run
    rw [validate.packets.spread_loop] at run
    have here : i < all.len := by rw [below]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨⟨id, u⟩, read, run⟩ := bound run
    obtain ⟨o, look, run⟩ := bound run
    obtain ⟨l, got, run⟩ := bound run
    rw [Route.expected got] at look
    obtain ⟨at', named⟩ := (link_at_iff look l).mp rfl
    obtain ⟨res, took, run⟩ := bound run
    cases res with
    | Err => simp at run
    | Ok delay =>
    dsimp only at run
    obtain ⟨visit, test, run⟩ := bound run
    obtain ⟨mid, write, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := Route.next_step add
    have effects : n.Later x mid ∧ (skip ≠ some l.source →
        (live = true → n.needed mid (l.id, u)) ∧ ∃ m : U64, n.limit mid (l.id, u) = some m ∧ m.val ≤ delay.val) := by
      cases visit with
      | false => cases same write; exact ⟨.refl n _, fun h => absurd ((skip_eq test).mp rfl) h⟩
      | true =>
        obtain ⟨⟨_, _⟩, noted, write⟩ := bound write
        cases same write
        obtain ⟨before, stats⟩ := notes.put noted
        exact ⟨before, fun _ => stats⟩
    obtain ⟨before, report⟩ := effects
    obtain ⟨after, rest⟩ := ih (by omega) run
    refine ⟨before.trans after, fun step from' less => ?_⟩
    rcases Nat.lt_or_ge i.val step with later | first
    · exact rest step (by omega) less
    · obtain rfl : i.val = step := by omega
      refine ⟨l, u, by rw [slice_at read, named], by rw [named]; exact at', (delay_exact took).2, fun visits => ?_⟩
      obtain ⟨need, m, limit, le⟩ := report visits
      obtain ⟨m', limit', le'⟩ := after.1 _ m limit
      exact ⟨fun lives => after.2 _ (need lives), m', limit', (le'.trans le).trans (delay_exact took).1.le⟩

/-- **On the hops of a fixed route, `spread` is a walk of `delays`.** -/
theorem spread_walk (notes : n.Notes note) {links : Slice image.LinkDescriptor} {all : Slice (event.LinkId × event.NodeId)}
    {path : Slice event.LinkId} {terminal : event.NodeId} {bytes : U64} {live : Bool} {skip : Option event.NodeId} (size : path.val.length = all.val.length)
    (each : ∀ i id u, all.val[i]? = some (id, u) → path.val[i]? = some id ∧ match path.val[i + 1]? with
      | none => u = terminal
      | some next => ∃ k, links.val[next.val]? = some k ∧ u = k.source)
    (left : Nat) : ∀ {x y : T} {i : Usize} {sum : U64}, all.val.length - i.val = left →
    validate.packets.spread_loop note links all bytes live skip x i = ok (.Ok (), y) →
    validate.route.delays_loop note links path terminal bytes live false skip x i sum = ok (.Ok (), y) := by
  have length : path.len.val = all.len.val := by simpa [Slice.len_val] using size
  induction left with
  | zero =>
    intro x y i sum gap run
    rw [validate.packets.spread_loop] at run
    rw [validate.route.delays_loop]
    have stop : ¬ i < all.len := by rw [below]; omega
    have stop' : ¬ i < path.len := by rw [below]; omega
    simp only [stop, stop', ↓reduceIte] at run ⊢
    exact run
  | succ left ih =>
    intro x y i sum gap run
    have whole := (spread_notes notes _ rfl run).2
    rw [validate.packets.spread_loop] at run
    rw [validate.route.delays_loop]
    have here : i < all.len := by rw [below]; omega
    have here' : i < path.len := by rw [below]; omega
    simp only [here, here', ↓reduceIte] at run ⊢
    obtain ⟨⟨id, u⟩, read, run⟩ := bound run
    obtain ⟨own, next⟩ := each _ _ _ (slice_at read)
    obtain ⟨o, look, run⟩ := bound run
    obtain ⟨l, got, run⟩ := bound run
    obtain ⟨res, took, run⟩ := bound run
    cases res with
    | Err => simp at run
    | Ok delay =>
    dsimp only at run
    obtain ⟨visit, test, run⟩ := bound run
    obtain ⟨mid, write, goes⟩ := bound run
    obtain ⟨j, add, onward⟩ := bound goes
    have value := Route.next_step add
    have leads : validate.route.direct_target links path i terminal = ok u := by
      unfold validate.route.direct_target
      rw [add, bind_ok]
      dsimp only
      cases after : path.val[i.val + 1]? with
      | none =>
        have stop : ¬ j < path.len := by have := List.getElem?_eq_none_iff.mp after; rw [below]; omega
        rw [after] at next
        rw [ite_eq_right stop, next]
      | some id' =>
        have inside := (List.getElem?_eq_some_iff.mp after).1
        have go : j < path.len := by rw [below]; omega
        rw [after] at next
        obtain ⟨k, look', rfl⟩ := next
        obtain ⟨l', u', at', look'', _⟩ := whole (i.val + 1) (by omega) (by omega)
        cases Option.some.inj (after.symm.trans (each _ _ _ at').1)
        cases Option.some.inj (look'.symm.trans look'')
        rw [ite_eq_left go, PfcControl.Validated.at_index (by rw [value]; exact after), bind_ok, link_read look'' rfl, bind_ok]
        simp [core.option.Option.expect, ofOption]
    rw [PfcControl.Validated.at_index own, bind_ok, look, bind_ok, Route.expected got]
    simp only [core.option.Option.expect, ofOption, bind_ok, took]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [test, bind_ok]
    cases visit with
    | false =>
      cases same write
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, add]
      exact ih (by omega) onward
    | true =>
    obtain ⟨⟨_, _⟩, noted, write⟩ := bound write
    cases same write
    simp only [↓reduceIte, leads, bind_ok, noted, uncurry, add]
    exact ih (by omega) onward

/-- The result of `route_hops` with a plan. A routed pair lists the links of the
    fabric in the requested direction. For a local pair both routes must be empty. -/
def routeHops (im : Image) (f : image.FlowDescriptor) (reply : Bool) : Option (List (event.LinkId × event.NodeId)) := do
  let plan ← im.spray
  match (entryOf plan f.id).filter usesPaths with
  | none => if (if !reply then f.route else f.reverse_route).val.isEmpty then some [] else none
  | some entry =>
    match (spray.collect_pair_forward_hops plan.fabric (fromSlot entry (!reply)) (toSlot entry (!reply))
        (alloc.vec.Vec.new _)).match with
    | .ok (true, hops) => hops.val.mapM fun hop => match hop.2 with
      | none => some (hop.1, if !reply then f.target else f.source)
      | some next => im.links.val[next.val]?.map fun k => (hop.1, k.source)
    | _ => none

/-- **What the walks need of a spray plan**, beside the two returns.

    `hops` is what the closure for the hops of a flow returns. `narrow` is about memory: the list of the hops of a pair
    fits. `plan_fits` asks for it. -/
structure Spreading (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))) (im : Image) (p : P)
    (plan : spray.SprayImage) : Prop where
  hops : ∀ f ∈ im.flows.val, ∀ back all, hops.call p (f, back) = ok all → routeHops im f back = some all.val
  ids : (im.initial_packets.val.map (·.id.val)).Nodup
  links : ∀ (i : Nat) (l : image.LinkDescriptor), im.links.val[i]? = some l → l.id.val = i
  woven : Woven im plan
  seated : Seated im plan
  narrow : plan.fabric.param_b.val ≤ 2 ^ 15

theorem Packed.later (notes : n.Notes note) {q : image.PacketDescriptor} {x y : T}
    (is : Packed compute way note im c w q x y) : n.Later x y := by
  cases is with
  | computes _ _ still => exact still ▸ .refl n _
  | token _ _ _ still => exact still ▸ .refl n _
  | control _ _ _ still => exact still ▸ .refl n _
  | walked _ _ _ _ _ _ _ _ run => exact delays_later notes run
  | spread _ _ _ _ _ _ run => exact (spread_notes notes _ rfl run).1

theorem Forth.later (notes : n.Notes note) {outbound : Bool} {f : image.FlowDescriptor} {least : U64} {live : Bool} {x y : T}
    (is : Forth hops note im p f outbound least live x y spread) : n.Later x y := by
  cases spread with
  | false => exact delays_later notes is
  | true => obtain ⟨_, _, run⟩ := is; exact (spread_notes notes _ rfl run).1

theorem Sent.later (notes : n.Notes note) {g : image.FlowGeneratorState} {x y : T} (is : Sent hops reply data note im spread p r d g x y) :
    n.Later x y := by
  obtain ⟨f, least, z, _, _, forth, o, _, none', some'⟩ := is
  refine Notebook.Later.trans ?_ (forth.later notes)
  cases o with
  | none => rw [none' rfl]; exact .refl n _
  | some pair => obtain ⟨live, _, _, back⟩ := some' _ _ rfl; exact back.later notes

/-- The size that the validator walks with is at most the least size of a new packet. -/
theorem least_fixed {g : image.FlowGeneratorState} {least : U64} (run : validate.packets.least g = ok least)
    : least.val ≤ (fixedOf g).2.least := by
  have plain {total size : U64} {lo : U64} (run : validate.least_packet_bytes total size = ok lo) : lo.val = Sizes.least total.val size.val := by
    obtain ⟨lo', eq, val⟩ := Sizes.least_refines total size
    cases same (run.symm.trans eq); exact val
  unfold validate.packets.least at run
  cases is : g.kind <;> rw [is] at run <;> dsimp only at run
  case Constant q => cases same run; simp [fixedOf, is, Transport.least]
  case Tcp q => cases same run; simp [fixedOf, is, Transport.least]
  case Roce q => simpa [fixedOf, is, Transport.least] using (plain run).le
  case Swift q => simpa [fixedOf, is, Transport.least] using (plain run).le
  case Falcon h => simpa [fixedOf, is, Transport.least] using (plain run).le
  case Hpcc q =>
    obtain ⟨lo, eq, run⟩ := bound run
    cases same run
    have := plain eq
    simp only [fixedOf, is, Transport.least]
    rw [← this]
    simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans (Nat.min_le_right _ _)

/-- A path of a packet of the image belongs to data of a sprayed flow. -/
private theorem path_sprays (ids : (im.initial_packets.val.map (·.id.val)).Nodup) {q : image.PacketDescriptor}
    (mem : q ∈ im.initial_packets.val) {way : spray.DecodedPath} (is : imagePath im q.id = some way) : sprays im q = true := by
  simp only [imagePath, found_packet ids mem, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at is
  obtain ⟨plan, on, is⟩ := is
  split at is
  · rename_i data
    obtain ⟨entry, at', is⟩ := Option.bind_eq_some_iff.mp is
    split at is
    · rename_i routed; exact sprays_iff.mpr ⟨data, plan, entry, on, at', routed⟩
    · cases is
  · cases is

/-- **A sprayed flow has a fixed route with links.** -/
private theorem Spreading.linked {plan : spray.SprayImage} (sp : Spreading hops im p plan)
    {g : image.FlowDescriptor} (mem : g ∈ im.flows.val) {entry : spray.SprayFlowState} (at' : entryOf plan g.id = some entry)
    (routed : usesPaths entry = true) : g.route.val ≠ [] := by
  obtain ⟨here, there⟩ := sp.woven.charted.slots entry (List.mem_of_getElem? at') routed
  obtain ⟨way, decoded, route⟩ := sp.seated.first g mem entry at' routed
  obtain ⟨id, rest, eq, _⟩ := decoded_head sp.woven.joined (by rw [SprayProof.u32_to_usize_val]; exact here)
    (by rw [SprayProof.u32_to_usize_val]; exact there) decoded
  rw [route, eq]; simp

/-- In a plan, a flow without paths is local in both directions. -/
private theorem Spreading.plain {plan : spray.SprayImage} (sp : Spreading hops im p plan) (on : im.spray = some plan) (notes : n.Notes note)
    {g : image.FlowDescriptor} (mem : g ∈ im.flows.val) (off : fanned im g.id = false) {least : U64} {outbound live : Bool} {x y : T}
    (forth : Forth hops note im p g outbound least live x y true) :
    validate.route.delays note im.links.deref (if outbound then g.route else g.reverse_route).deref
      (if outbound then g.target else g.source) least live false none x = ok (.Ok (), y) := by
  obtain ⟨all, listed, run⟩ := forth
  have list := sp.hops g mem _ all listed
  have none' : (entryOf plan g.id).filter usesPaths = none := by
    simp only [fanned, on, Option.any_some] at off
    cases at' : entryOf plan g.id <;> simp_all
  simp only [routeHops, on, Option.bind_some, none', Option.bind_eq_bind, Bool.not_not] at list
  by_cases empty : (if outbound then g.route else g.reverse_route).val.isEmpty = true
  · rw [ite_eq_left empty] at list
    have nil := (Option.some.inj list).symm
    have zero := List.isEmpty_iff.mp empty
    exact spread_walk notes (by simp [zero, nil]) (fun i id u at' => by simp [nil] at at') _ rfl run
  · rw [ite_eq_right empty] at list; cases list

/-- **Each hop of all paths of a sprayed flow is noted.** -/
private theorem Spreading.fans {plan : spray.SprayImage} (sp : Spreading hops im p plan) (on : im.spray = some plan) (notes : n.Notes note)
    {g : image.FlowDescriptor} (known : HostArm.flowOf im g.id = some g) (routes : fanned im g.id = true) {least : U64} {bytes : Nat} (small : least.val ≤ bytes) {x y : T}
    (outbound cut : Bool) (forth : ∃ all, hops.call p (g, !outbound) = ok all ∧
      validate.packets.spread note im.links.deref all.deref least true (if cut then some g.source else none) x = ok (.Ok (), y)) (later : n.Later y last) :
    Fanned n last im g.id outbound cut bytes := by
  intro f' found plan' s is at'
  cases Option.some.inj (known.symm.trans found)
  cases Option.some.inj (on.symm.trans is)
  have routed : usesPaths s = true := by simpa [fanned, on, at'] using routes
  obtain ⟨here, there⟩ := sp.woven.charted.slots s (List.mem_of_getElem? at') routed
  have room : (alloc.vec.Vec.new (event.LinkId × Option event.LinkId)).length + 3 * plan.fabric.param_b.val * plan.fabric.param_b.val +
      2 * plan.fabric.param_b.val + 3 ≤ Usize.max := by
    have := sp.narrow
    have : plan.fabric.param_b.val * plan.fabric.param_b.val ≤ 2 ^ 15 * 2 ^ 15 := Nat.mul_le_mul sp.narrow sp.narrow
    have large : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have none' : (alloc.vec.Vec.new (event.LinkId × Option event.LinkId)).length = 0 := by simp
    rw [none', Nat.mul_assoc]
    omega
  obtain ⟨a, b⟩ := slot_bounds outbound here there
  obtain ⟨out, collect, _⟩ := SprayProof.collect_pair_forward_hops_covers_all_ranks plan.fabric _ sp.woven.joined.wired
    (fromSlot s outbound) (toSlot s outbound) a b _ room
  obtain ⟨all, listed, run⟩ := forth
  have list := sp.hops g (by simpa using (flow_known known).1) _ all listed
  simp only [routeHops, on, Option.bind_some, at', Option.filter_some, routed, ↓reduceIte, Bool.not_not, collect, Result.match.ok,
    Option.bind_eq_bind] at list
  have pairs := List.mapM_eq_some_iff_forall₂.mp list
  refine ⟨_, out, room, collect, fun hop mem => ?_⟩
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp mem
  have inside' : i < all.val.length := pairs.length_eq ▸ inside
  have pair := pairs.get inside inside'
  simp only [List.get_eq_getElem] at pair
  obtain ⟨l, u, at'', look, rate, called⟩ := (spread_notes notes _ rfl run).2 i (Nat.zero_le _) (by simpa using inside')
  have entry : all.val[i]'inside' = (l.id, u) := by simpa [List.getElem?_eq_getElem inside'] using at''
  rw [entry] at pair
  have facts (visits : cut = true → l.source ≠ g.source) : ∃ m' : U64, n.limit last (l.id, u) = some m' ∧ n.needed last (l.id, u) ∧
      m'.val ≤ linkDelayNs (TimeProof.link l) bytes := by
    obtain ⟨need, m, limit, le⟩ := called (by
      cases cut with
      | false => simp
      | true => simpa using fun same => visits rfl (UScalar.eq_of_val_eq same.symm))
    obtain ⟨m', limit', le'⟩ := later.1 _ m limit
    exact ⟨m', limit', later.2 _ (need rfl), (le'.trans le).trans (delay_mono l rate small)⟩
  cases next : (out.val[i]).2 with
  | none =>
    simp only [next, Option.some.injEq, Prod.mk.injEq] at pair
    refine ⟨l, pair.1, look, fun visits => ?_⟩
    obtain ⟨m', limit', need, le⟩ := facts visits
    exact ⟨u, m', pair.2.symm, need, limit', le⟩
  | some id =>
    simp only [next, Option.map_eq_some_iff, Prod.mk.injEq] at pair
    obtain ⟨k, look', one, two⟩ := pair
    refine ⟨l, one, look, fun visits => ?_⟩
    obtain ⟨m', limit', need, le⟩ := facts visits
    exact ⟨u, m', ⟨k, by simpa using look', UScalar.eq_of_val_eq (sp.links _ k look'), two.symm⟩, need, limit', le⟩

/-- **The walks of `validate_packets_and_derive_delays`**, from the returns of `packets::check`
    and `packets::senders`. The second loop goes on from the notes of the first. Each packet of the image takes the path
    that `way` returns for it (`Noting.paths`). An image without a spray plan has no such path, and `spreads` asks nothing of it. -/
theorem walks_of (one : Edges.Single im) (notes : n.Notes note) (reads : Noting compute way hops reply data im c w p r d)
    (spreads : ∀ plan, im.spray = some plan → Spreading hops im p plan)
    (first : validate.packets.check compute owned frame way note im.links.deref im.flows.deref im.initial_packets.deref
      c o f w a = ok (.Ok (), b))
    (second : validate.packets.senders hops reply data note im.links.deref im.flows.deref im.host_states.deref im.spray.isSome p r d b =
      ok (.Ok (), last))
    (held : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Idle g →
      (fixedOf g).2.isFalcon = true → Edges.AckOwed im g.flow → data.call d g.flow = ok true) :
    Walks n last im := by
  generalize on : im.spray.isSome = spread at second
  have packets := packets_run first
  have hosts := senders_run second
  have table {s : image.HostState} {x y : T} (runs : Runs (Sender hops reply data note im spread p r d) s.generators.val x y) : n.Later x y :=
    runs.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (sent_of here).later notes
  have rest : n.Later b last := hosts.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => table here
  -- What one sender of the image leaves in the last notes.
  have sent : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∃ x y, Sent hops reply data note im spread p r d g x y ∧ n.Later y last := by
    intro s inS g inG
    obtain ⟨x, y, _, _, _, here, after⟩ := hosts.each s inS
    obtain ⟨z, w, _, _, _, own, more⟩ := here.each g inG
    exact ⟨z, w, sent_of own, (more.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (sent_of here).later notes).trans
      (after.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => table here)⟩
  refine ⟨fun q mem travels has f' found => ?_, fun q mem route none' => ?_, fun s inS g inG busy off f' found => ?_,
    fun s inS g inG busy routes => ?_, fun s inS row inRow cause => ?_⟩
  · obtain ⟨x, y, _, _, _, here, after⟩ := packets.each q mem
    have later := (after.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (Packed.of here).later notes).trans rest
    -- A packet with a path travels on the service lane.
    have own {way : spray.DecodedPath} (is : settledPath im q.id = some way) : (kindOf q.kind).deliveryLane = some .service ∧ f'.route.val ≠ [] := by
      unfold settledPath at is
      split at is
      · cases is
      obtain ⟨plan, plan'⟩ : ∃ plan, im.spray = some plan := by
        cases plan' : im.spray with
        | none => rw [imagePath_off plan'] at is; cases is
        | some plan => exact ⟨plan, rfl⟩
      have sp := spreads plan plan'
      obtain ⟨data, plan2, entry, two, at', routed⟩ := sprays_iff.mp (path_sprays sp.ids mem is)
      cases Option.some.inj (plan'.symm.trans two)
      obtain ⟨inF, id⟩ := flow_known found
      exact ⟨choice_lane data, sp.linked (by simpa using inF) (by rw [id]; exact at') routed⟩
    cases Packed.of here with
    | computes own' token still =>
      have none' := reads.computes q mem own' f' found
      have data : kindOf q.kind = .data := by rw [(token_kind token).1]; rfl
      cases is : settledPath im q.id with
      | some way => exact absurd none' (own is).2
      | none =>
      refine ⟨f'.route.deref, f'.target, q.size_bytes, false, note, y, y, ?_, Nat.le_refl _, notes, delays_nil (by simpa using none'), later⟩
      simp [trip, forward, data]
    | token _ is => cases k : q.kind <;> simp [image.PacketKind.is_timer_token, k, Facts.travels, factsOf, kindOf, PacketKind.deliveryLane] at is travels
    | control _ is => cases k : q.kind <;> simp [image.PacketKind.is_control_frame, k, Facts.travels, factsOf, kindOf, PacketKind.deliveryLane] at is travels
    | spread g flow full plain all taken run =>
      have paths := reads.paths q mem g _ taken
      cases is : settledPath im q.id with
      | some choice => rw [is] at paths; cases paths
      | none =>
      rw [is] at paths
      by_cases on : sprays im q = true
      · exact absurd is (has on)
      · simp [on] at paths
    | walked g flow full plain path terminal ends taken run =>
      cases (Option.some.inj (flow.symm.trans found))
      refine ⟨path, terminal, q.size_bytes, true, note, x, y, ?_, Nat.le_refl _, notes, run, later⟩
      cases is : settledPath im q.id with
      | some choice =>
        have data := (own is).1
        obtain ⟨fixed, _⟩ | ⟨choice', chosen, cut⟩ := taken
        · have paths := reads.paths q mem f' _ fixed
          rw [is] at paths; cases paths
        have paths := reads.paths q mem f' _ chosen
        rw [is] at paths
        cases paths
        rw [cut]
        cases k : q.kind <;> rw [k] at ends data <;> simp only [validate.packet_terminal, ok.injEq] at ends <;>
          first
            | (subst ends; simp [trip, forward, kindOf]; done)
            | simp [kindOf, PacketKind.deliveryLane] at data
      | none =>
      obtain ⟨_, route⟩ | ⟨choice, chosen, _⟩ := taken
      case inr =>
        have paths := reads.paths q mem f' _ chosen
        rw [is] at paths
        dsimp only at paths
        split at paths
        · obtain ⟨_, no, _⟩ := paths; cases no
        · cases paths
      cases k : q.kind <;> rw [k] at route ends <;>
        simp only [validate.packet_route, validate.packet_terminal, ok.injEq] at route ends <;> subst route <;> subst ends <;>
        first
          | simp [trip, forward, kindOf]; done
          | simp [k, Facts.travels, factsOf, kindOf, PacketKind.deliveryLane] at travels
  · -- A sprayed packet without a settled choice: `spread` walked all paths of its flow.
    obtain ⟨data, plan, entry, is, at', routed⟩ := sprays_iff.mp route
    have sp := spreads plan is
    intro f' found
    obtain ⟨inF, id⟩ := flow_known found
    obtain ⟨x, y, _, _, _, here, after⟩ := packets.each q mem
    have later := (after.along (.refl n) (fun x y => x.trans y) fun _ _ _ here => (Packed.of here).later notes).trans rest
    cases Packed.of here with
    | computes own => exact absurd (reads.computes q mem own f' found) (sp.linked (by simpa using inF) (by rw [id]; exact at') routed)
    | token _ is => cases k : q.kind <;> simp [image.PacketKind.is_timer_token, k, needsChoice, forward, kindOf] at is data
    | control _ is => cases k : q.kind <;> simp [image.PacketKind.is_control_frame, k, needsChoice, forward, kindOf] at is data
    | walked g _ _ _ _ _ _ taken =>
      obtain ⟨fixed, _⟩ | ⟨choice, chosen, _⟩ := taken
      · have paths := reads.paths q mem g _ fixed
        simp [none', route] at paths
      · have paths := reads.paths q mem g _ chosen
        simp [none', route] at paths
    | spread g flow _ _ all taken run =>
      cases (Option.some.inj (flow.symm.trans found))
      have paths := reads.paths q mem f' _ taken
      simp only [none', route, ↓reduceIte] at paths
      obtain ⟨_, same', listed⟩ := paths
      cases same'
      have fan := sp.fans is notes (id ▸ found) (by simp [fanned, is, id, at', routed]) (Nat.le_refl q.size_bytes.val) (forward q.kind)
        (decide (kindOf q.kind = .roceTrimmed)) ⟨all, listed, run⟩ later
      rw [id] at fan
      exact fan f' found
  · obtain ⟨x, y, ⟨f, least, z, flow, size, forth, _⟩, later⟩ := sent s inS g inG
    cases (Option.some.inj (flow.symm.trans found))
    have small := least_fixed size
    simp only [busy, not_false_eq_true, decide_true] at forth
    refine ⟨f'.route.deref, f'.target, least, false, note, z, y, by simp [trip], small, notes, ?_, later⟩
    cases plan' : im.spray with
    | none =>
      obtain rfl : spread = false := by rw [← on, plan']; rfl
      exact forth
    | some plan =>
      obtain rfl : spread = true := by rw [← on, plan']; rfl
      exact (spreads plan plan').plain plan' notes (by simpa using (flow_known flow).1) (by rw [(flow_known flow).2]; exact off) forth
  · obtain ⟨x, y, ⟨f, least, z, flow, size, forth, _⟩, later⟩ := sent s inS g inG
    obtain ⟨plan, plan'⟩ : ∃ plan, im.spray = some plan := by
      cases plan' : im.spray with
      | none => simp [fanned, plan'] at routes
      | some plan => exact ⟨plan, rfl⟩
    obtain rfl : spread = true := by rw [← on, plan']; rfl
    simp only [busy, not_false_eq_true, decide_true] at forth
    have id := (flow_known flow).2
    have fan := (spreads plan plan').fans plan' notes (id ▸ flow) (id ▸ routes)
      (least_fixed size) true false forth later
    rw [id] at fan
    exact fan
  · obtain ⟨t, inT, g, inG, own, answer⟩ := reads.answered s inS row inRow
    obtain ⟨x, y, is, later⟩ := sent t inT g inG
    obtain ⟨f, least, z, flow, _, forth, o, asked, _, back⟩ := is
    rw [own] at flow
    obtain ⟨bytes, caused, eq, small⟩ := answer f (by rw [own]; exact flow)
    cases same (asked.symm.trans eq)
    obtain ⟨live, busy, resident, walk⟩ := back _ _ rfl
    obtain rfl : live = true := by
      rcases cause with ⟨u, inU, g', inG', own', busy'⟩ | ⟨q, mem, own', kind⟩
      · cases one u inU g' inG' t inT g inG (own'.trans own.symm)
        by_cases done : Idle g
        · have owing := busy'.resolve_left (not_not.mpr done)
          exact resident (by rw [(flow_known flow).2, ← own]; exact held t inT g inG done owing.1 owing.2)
        · exact busy done
      · exact resident (by rw [(flow_known flow).2, ← own']; exact reads.resident q mem kind)
    have tail := (forth.later notes).trans later
    have id := (flow_known flow).2
    split
    next routes =>
      obtain ⟨plan, plan'⟩ : ∃ plan, im.spray = some plan := by
        cases is : im.spray with
        | none => simp [fanned, is] at routes
        | some plan => exact ⟨plan, rfl⟩
      obtain rfl : spread = true := by rw [← on, plan']; rfl
      have fan := (spreads plan plan').fans plan' notes (id ▸ flow) (id ▸ routes) small false false walk tail
      rw [id] at fan
      exact fan
    next off =>
      intro f' found
      cases Option.some.inj (flow.symm.trans found)
      refine ⟨f.reverse_route.deref, f.source, bytes, false, note, x, z, by simp [trip], small, notes, ?_, tail⟩
      cases plan' : im.spray with
      | none =>
        obtain rfl : spread = false := by rw [← on, plan']; rfl
        exact walk
      | some plan =>
        obtain rfl : spread = true := by rw [← on, plan']; rfl
        exact (spreads plan plan').plain plan' notes (by simpa using (flow_known flow).1) (by simpa [id] using off) walk

end Walks

end DispatchProof.Start
