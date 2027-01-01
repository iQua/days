import Proof.Accept.Rows
import Proof.Bisect
import Proof.Selective.Admit

/-! # Which flows have a selective record

A selective pair has a record at the host that sends the flow. `selective::records` checks that the records of a host are in the
order of their flows and that the host sends each flow. So the binary search `find_sender` at the source of a flow says whether any
host has a record for it. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open HostArm (kindOf receiversOf)

variable {im : Image}

/-- **`selective::records` accepted the records of each host.** -/
def Recorded (im : Image) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ state, s.roce_selective = some state →
    validate.selective.records state.senders im.flows.deref d.id = ok (.Ok ())

/-- **`selective::recorded` found no record for the flow of each Go-back-N receiver.** -/
def Plain (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).roce,
    validate.selective.recorded im.flows.deref im.nodes.deref im.host_states.deref r.flow = ok false

/-- **A Go-back-N reply passed the check of its pair.** `qp::packet` reads the receiver of the flow at its target, and
    `selective::packet` is the check for a pair with a record. -/
def Replied (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, ((∃ h, q.kind = .RoceAck h) ∨ ∃ h, q.kind = .RoceNack h) → ∃ g : image.FlowGeneratorState,
    (∃ (T : Type) (f : core.ops.function.FnOnce T Unit (Option (U64 × U64))) (arg : T) (peer : Option (U64 × U64)),
      f.call_once arg () = ok peer ∧ (peer.isSome → ∃ s ∈ im.host_states.val, ∃ r ∈ (receiversOf s).roce, r.flow = q.flow) ∧
        validate.qp.packet f q g arg = ok (.Ok ())) ∨
    ∃ record receiver trim first ack, validate.selective.packet q g record receiver trim first ack = ok (.Ok ())

/-- The records are in the order of their flows. -/
abbrev Ordered (l : List roce_selective.RoceSelectiveSenderState) : Prop := l.Pairwise fun a b => a.flow.val < b.flow.val

theorem records_checked {l : Slice roce_selective.RoceSelectiveSenderState} {flows : Slice image.FlowDescriptor} {owner : event.NodeId}
    (run : validate.selective.records l flows owner = ok (.Ok ())) :
    Ordered l.val ∧ ∀ x ∈ l.val, ∃ f, validate.senders.own_flow flows owner x.flow = ok (.Ok f) := by
  have each := scanned_at (l := l) (loop := validate.selective.records_loop l flows owner)
    (P := fun i x => (0 < i → ∃ y, l.val[i - 1]? = some y ∧ y.flow.val < x.flow.val) ∧
      ∃ f, validate.senders.own_flow flows owner x.flow = ok (.Ok f)) (fun i run => ?_) run
  · constructor
    · refine List.IsChain.pairwise (List.isChain_iff_getElem.mpr fun i h => ?_)
      obtain ⟨y, at', less⟩ := (each (i + 1) _ (List.getElem?_eq_getElem h)).1 (by omega)
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp at'
      exact less
    · intro x mem
      obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
      exact (each i x at').2
  · rw [validate.selective.records_loop] at run
    split at run
    · obtain ⟨x, read, run⟩ := bound run
      have own {r : Result (core.result.Result Unit validate.selective.RecordRefusal)}
          (run : (do let o ← validate.senders.own_flow flows owner x.flow
                     match o with
                     | .Ok _ => r
                     | .Err _ => ok (.Err (.Owner x.flow))) = ok (.Ok ())) :
          (∃ f, validate.senders.own_flow flows owner x.flow = ok (.Ok f)) ∧ r = ok (.Ok ()) := by
        obtain ⟨o, look, run⟩ := bound run
        cases o with
        | Err => simp at run
        | Ok f => exact ⟨⟨f, look⟩, run⟩
      split at run
      · rename_i later
        have later : 0 < i.val := by simpa [UScalar.lt_equiv] using later
        obtain ⟨k, minus, run⟩ := bound run
        obtain ⟨k', minus', value, _⟩ := Protocols.success (Usize.sub_spec (x := i) (y := 1#usize) (by simpa using Nat.succ_le_of_lt later))
        cases same (minus.symm.trans minus')
        obtain ⟨y, before, run⟩ := bound run
        dsimp only at run
        split at run
        · simp at run
        rename_i less
        obtain ⟨found, run⟩ := own run
        obtain ⟨j, add, run⟩ := bound run
        have at' := slice_at before
        rw [value] at at'
        exact .inr ⟨x, j, read, ⟨fun _ => ⟨y, by simpa using at', by simpa [UScalar.le_equiv] using less⟩, found⟩, add, run⟩
      · rename_i first
        obtain ⟨found, run⟩ := own run
        obtain ⟨j, add, run⟩ := bound run
        exact .inr ⟨x, j, read, ⟨fun later => absurd later (by simpa [UScalar.lt_equiv] using first), found⟩, add, run⟩
    · exact .inl ‹_›

/-- **The binary search stops at the first record whose flow is not smaller.** -/
theorem record_stops {items : Slice roce_selective.RoceSelectiveSenderState} {flow : event.FlowId} (order : Ordered items.val) (n : Nat) :
    ∀ {low high r : Usize} {flow' : event.FlowId}, high.val - low.val = n → low.val ≤ high.val → high.val ≤ items.val.length →
      (∀ (j : Nat) e, j < low.val → items.val[j]? = some e → e.flow.val < flow.val) →
      (∀ (j : Nat) e, high.val ≤ j → items.val[j]? = some e → flow.val ≤ e.flow.val) →
      scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low high = ok (flow', r) →
      flow' = flow ∧ (∀ (j : Nat) e, j < r.val → items.val[j]? = some e → e.flow.val < flow.val) ∧
        ∀ (j : Nat) e, r.val ≤ j → items.val[j]? = some e → flow.val ≤ e.flow.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro low high r flow' left below inside small large run
    rw [scalar.flow_position_loop] at run
    split at run
    · rename_i more
      have more : low.val < high.val := more
      obtain ⟨i, minus, run⟩ := bound run
      obtain ⟨i1, half, run⟩ := bound run
      obtain ⟨middle, plus, run⟩ := bound run
      obtain ⟨d, half', mid, _, minus', half2, plus', _, above, under, _⟩ := Protocols.midpoint more
      cases same (minus.symm.trans minus')
      cases same (half.symm.trans half2)
      cases same (plus.symm.trans plus')
      obtain ⟨t, look, run⟩ := bound run
      have here := slice_at look
      simp only [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok] at run
      split at run
      · rename_i less
        have less : t.flow.val < flow.val := less
        obtain ⟨low1, step, run⟩ := bound run
        have step : low1.val = middle.val + 1 := _root_.DispatchProof.Start.next step
        refine ih (high.val - low1.val) (by omega) rfl (by omega) inside (fun j e lt at' => ?_) large run
        by_cases eq : j = middle.val
        · subst eq; cases Option.some.inj (here.symm.trans at'); exact less
        · by_cases old : j < low.val
          · exact small j e old at'
          · have := List.pairwise_iff_getElem.mp order j middle.val (List.getElem?_eq_some_iff.mp at').1 (List.getElem?_eq_some_iff.mp here).1 (by omega)
            rw [(List.getElem?_eq_some_iff.mp at').2, (List.getElem?_eq_some_iff.mp here).2] at this
            exact this.trans less
      · rename_i less
        have less : flow.val ≤ t.flow.val := Nat.le_of_not_lt less
        refine ih (middle.val - low.val) (by omega) rfl (by omega) (by omega) small (fun j e le at' => ?_) run
        rcases Nat.eq_or_lt_of_le le with eq | lt
        · subst eq; cases Option.some.inj (here.symm.trans at'); exact less
        · have := List.pairwise_iff_getElem.mp order middle.val j (List.getElem?_eq_some_iff.mp here).1 (List.getElem?_eq_some_iff.mp at').1 lt
          rw [(List.getElem?_eq_some_iff.mp at').2, (List.getElem?_eq_some_iff.mp here).2] at this
          exact less.trans this.le
    · rename_i stop
      have stop : ¬low.val < high.val := stop
      cases same run
      exact ⟨rfl, small, fun j e le at' => large j e (by omega) at'⟩

/-- **A search that finds nothing in ordered records means that the flow has none.** -/
theorem not_recorded {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    (order : ∀ state, sel = some state → Ordered state.senders.val) (run : scalar.selective.find_sender sel flow = ok none) :
    Edges.Unrecorded sel flow := by
  rintro r is mem
  cases sel with
  | none => cases is
  | some state =>
  obtain rfl := Option.some.inj is
  obtain ⟨x, inside, own⟩ := List.mem_map.mp mem
  obtain ⟨j, at'⟩ := List.getElem?_of_mem inside
  simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok] at run
  obtain ⟨o, search, run⟩ := bound run
  cases o with
  | some position => obtain ⟨_, _, run⟩ := bound run; exact nomatch same run
  | none =>
  unfold scalar.flow_position at search
  obtain ⟨⟨flow', low⟩, loop, last⟩ := bound search
  obtain ⟨rfl, small, large⟩ := record_stops (order state rfl) _ rfl (by simp) (by simp) (fun j e lt => by simp at lt)
    (fun j e le at' => absurd (List.getElem?_eq_some_iff.mp at').1 (by simpa using le)) loop
  have least : low.val ≤ j := by by_contra lt; exact absurd (small j x (by omega) at') (by rw [own]; omega)
  have inBounds : low.val < state.senders.val.length := least.trans_lt (List.getElem?_eq_some_iff.mp at').1
  change (if low < state.senders.len then _ else _) = _ at last
  rw [ite_eq_left (by simpa [UScalar.lt_equiv] using inBounds)] at last
  obtain ⟨t, read, last⟩ := bound last
  have here := slice_at read
  have first := large low.val t (Nat.le_refl _) here
  have equal : t.flow = flow' := UScalar.eq_of_val_eq (by
    rcases Nat.eq_or_lt_of_le least with eq | lt
    · rw [eq] at here; rw [Option.some.inj (here.symm.trans at'), own]
    · have := List.pairwise_iff_getElem.mp (order state rfl) low.val j inBounds (List.getElem?_eq_some_iff.mp at').1 lt
      rw [(List.getElem?_eq_some_iff.mp at').2, (List.getElem?_eq_some_iff.mp here).2, own] at this
      omega)
  simp [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, equal] at last

/-- **No host has a record for a flow that has none at its source.** -/
theorem cumulative_of (recorded : Recorded im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i) {id : event.FlowId}
    (run : validate.selective.recorded im.flows.deref im.nodes.deref im.host_states.deref id = ok false) : Edges.Cumulative im id := by
  unfold validate.selective.recorded at run
  simp only [lift, bind_ok] at run
  obtain ⟨f, readFlow, run⟩ := bound run
  obtain ⟨n, readNode, run⟩ := bound run
  obtain ⟨h, readHost, run⟩ := bound run
  obtain ⟨o, search, run⟩ := bound run
  have none' : o = none := by cases o <;> simp_all [core.option.Option.is_some]
  subst none'
  intro s mem r is inside
  obtain ⟨slot, here⟩ := List.getElem?_of_mem mem
  have there := (hosts.2 slot).mpr (List.getElem?_eq_some_iff.mp here).1
  simp only [Slots.named, List.mem_filterMap, Option.ite_none_right_eq_some] at there
  obtain ⟨d, md, host, own⟩ := there
  obtain rfl := Option.some.inj own
  have host : d.kind = .Host := by cases k : d.kind with
    | Host => rfl
    | Switch => rw [k] at host; exact nomatch host
  cases some' : s.roce_selective with
  | none => rw [some'] at is; cases is
  | some state =>
  obtain ⟨order, owns⟩ := records_checked (recorded d md host s here state some')
  rw [some'] at is
  obtain rfl := Option.some.inj is
  obtain ⟨x, mx, flow⟩ := List.mem_map.mp inside
  obtain ⟨f', owned⟩ := owns x mx
  obtain ⟨source, _, at'⟩ := Senders.own_flow owned
  rw [flow] at at'
  have eq : f = f' := Option.some.inj ((slice_at readFlow).symm.trans at')
  subst eq
  obtain ⟨j, node⟩ := List.getElem?_of_mem md
  have atNode : im.nodes.val[f.source.val]? = some n := by
    have low : f.source.val < im.nodes.val.length := by rw [source, dense j d node]; exact (List.getElem?_eq_some_iff.mp node).1
    have fits : f.source.val % 2 ^ System.Platform.numBits = f.source.val := Nat.mod_eq_of_lt (by
      have := im.nodes.property
      simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at this
      omega)
    simpa [fits] using slice_at readNode
  have : n = d := by
    rw [source, dense j d node] at atNode
    exact Option.some.inj (atNode.symm.trans node)
  subst this
  have : h = s := Option.some.inj ((show im.host_states.val[n.state_slot.val]? = some h by simpa using slice_at readHost).symm.trans here)
  subst this
  exact not_recorded (fun st is' => by rw [some'] at is'; cases is'; exact order) search _ (by rw [some']; rfl) inside

/-- A cumulative RoCE acknowledgment is accepted only with a peer in the receiver table. -/
theorem Replied.receiver (replied : Replied im) {q : Packet} (mq : q ∈ im.initial_packets.val)
    (is : (∃ h, q.kind = .RoceAck h) ∨ ∃ h, q.kind = .RoceNack h) :
    ∃ s ∈ im.host_states.val, ∃ r ∈ (receiversOf s).roce, r.flow = q.flow := by
  obtain ⟨g, ⟨T, f, arg, peer, call, found, run⟩ | ⟨record, receiver, trim, first, ack, run⟩⟩ := replied q mq is
  · cases peer with
    | some =>
      exact found rfl
    | none =>
      exfalso
      unfold validate.qp.packet at run
      rcases is with ⟨h, is⟩ | ⟨h, is⟩ <;> cases sender : g.kind <;>
        simp [sender, is, call, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · exfalso
    cases sender : g.kind with
    | Roce r =>
      rw [SelectiveProof.validate_selective_packet_rejects_legacy_feedback q g r record receiver trim first ack sender is] at run
      cases same run
    | _ => simp [validate.selective.packet, sender] at run

/-- **What the validator checks of the Go-back-N feedback** gives the premise about it. -/
theorem separate_of (recorded : Recorded im) (plain : Plain im) (replied : Replied im) {used : Bool}
    (alone : validate.hpcc.alone im = ok (.Ok used)) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i)
    (used : ∀ q ∈ im.initial_packets.val, ((∃ h, q.kind = .HpccAck h) ∨ ∃ h, q.kind = .HpccNack h) → scalar.image_has_hpcc im = ok true) :
    Edges.Separate im where
  apart s mem row inside := by
    obtain ⟨r, mr, rfl⟩ := List.mem_map.mp inside
    exact cumulative_of recorded hosts dense (plain s mem r mr)
  sent q mq kind n ends := by
    have reply (is : (∃ h, q.kind = .RoceAck h) ∨ ∃ h, q.kind = .RoceNack h) : Edges.Cumulative im q.flow := by
      obtain ⟨s, ms, r, mr, flow⟩ := replied.receiver mq is
      exact flow ▸ cumulative_of recorded hosts dense (plain s ms r mr)
    have plainly (is : (∃ h, q.kind = .HpccAck h) ∨ ∃ h, q.kind = .HpccNack h) : Edges.Cumulative im q.flow := by
      intro s ms r is'
      have none' := List.any_eq_false.mp (alone_checked alone (used q mq is)).1 s ms
      cases some' : s.roce_selective <;> simp_all [HostArm.recorded]
    unfold edgeOf at ends
    cases k : q.kind <;> rw [k] at kind ends <;> first | (cases kind; done) | (cases ends; done) | skip
    · exact reply (.inl ⟨_, k⟩)
    · exact reply (.inr ⟨_, k⟩)
    · exact plainly (.inl ⟨_, k⟩)
    · exact plainly (.inr ⟨_, k⟩)

end DispatchProof.Accept
