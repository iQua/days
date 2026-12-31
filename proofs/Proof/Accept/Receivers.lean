import Proof.Accept.Records
import Proof.Accept.Readers
import Proof.Accept.SenderRows
import Proof.Dispatch.OnSpec.FalconEvent

/-! # The receivers of a flow

`validate_generators` refuses a second receiver of a flow, and a receiver without a sender of its transport. So the size of a reply
that `packets::senders` counts with is the size that the receiver of the flow sends (`answered_of`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open HostArm (kindOf receiversOf recordFor)

variable {im : Image}

/-- `GeneratorTransport::serves` accepted the sender for the receivers of the transport `table`. -/
def Serves (g : image.FlowGeneratorState) (table : validate.senders.GeneratorTransport) : Prop :=
  ∃ staged transport, validate.senders.GeneratorTransport.of g.kind staged = ok transport ∧ transport.serves table = ok true

/-- The tables of the receivers that answer with a size of their own, Go-back-N, selective and Swift: the transport, and the flows with the sizes. -/
def answering (s : image.HostState) : List (validate.senders.GeneratorTransport × List (event.FlowId × U64)) :=
  [(.Roce, (receiversOf s).roce.map fun r => (r.flow, r.ack_size_bytes)), (.Roce, ((HostArm.recorded s.roce_selective).map (·.2)).getD []),
    (.Swift, (receiversOf s).swift.map fun r => (r.flow, r.ack_size_bytes))]

/-- **`senders::ascends` and `senders::hears` accepted each receiver of these tables** at the host that has it, and `serves` the sender of its flow. -/
def Hears (im : Image) : Prop :=
  ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ table ∈ answering s, ∀ (i : Nat) row,
    table.2[i]? = some row → validate.senders.hears im.flows.deref d.id row.1 = ok true ∧
      validate.senders.ascends (if i = 0 then none else (table.2[i - 1]?).map (·.1)) row.1 = ok true ∧
        ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ Serves g table.1

/-- **The calls for each Go-back-N receiver and the sender of its flow returned without a refusal**, for a RoCE pair and for an HPCC pair. -/
def Listened (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).roce, ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, g.flow = r.flow →
    (∀ q, g.kind = .Roce q → ∃ high, validate.qp.receiver q high r = ok (.Ok ())) ∧
      ∀ q, g.kind = .Hpcc q → validate.hpcc.validate_receiver r q = ok none

/-- **Each selective receiver passed its check against the sender of its flow** (`selective::sender`). -/
def Attended (im : Image) : Prop :=
  ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state → ∀ p ∈ state.receivers.val,
    ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.flow = p.flow ∧ g.kind = .Roce r ∧ recordFor h'.roce_selective g.flow = some s ∧
      validate.selective.receiver r s p = ok (.Ok ())

/-- **Each TCP receiver agrees with its sender on the size of an ACK** (`tcp::acked_by`), and each Swift sender passed the check of the
    receiver of its flow (`swift::validate_receiver_state`). -/
structure Answered (im : Image) : Prop where
  tcp : ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).tcp, ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = r.flow ∧ Serves g .Tcp ∧
    ∀ q, g.kind = .Tcp q → validate.tcp.acked_by q r.ack_size_bytes = ok true
  swift : ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∀ q, g.kind = .Swift q → ∃ s ∈ im.host_states.val, ∃ r ∈ (receiversOf s).swift, r.flow = g.flow ∧
    ∃ (token : Option Packet) (ticks head : Usize), RustSwift.validate.swift.validate_receiver_state q g.bytes_emitted r im.stop_time_ns token ticks head = ok (.Ok ())

/-- The senders of a transport. HPCC has the receivers of RoCE. -/
def Speaks (g : image.FlowGeneratorState) : validate.senders.GeneratorTransport → Prop
  | .Tcp => ∃ q, g.kind = .Tcp q
  | .Roce => (∃ q, g.kind = .Roce q) ∨ ∃ q, g.kind = .Hpcc q
  | .Swift => ∃ q, g.kind = .Swift q
  | .Falcon => ∃ h, g.kind = .Falcon h
  | _ => False

theorem Serves.kind {g : image.FlowGeneratorState} {table : validate.senders.GeneratorTransport} (serves : Serves g table) : Speaks g table := by
  obtain ⟨staged, transport, own, run⟩ := serves
  unfold validate.senders.GeneratorTransport.of at own
  unfold validate.senders.GeneratorTransport.serves at run
  cases table <;> cases kind : g.kind <;> cases staged <;> cases transport <;> simp_all [Speaks]

/-! ## The sender of a selective pair -/

/-- **`GeneratorTransport::serves` accepted the sender of each selective record** as one of RoCE. -/
def Kept (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ state, s.roce_selective = some state → ∀ r ∈ state.senders.val,
    ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = r.flow ∧ Serves g .Roce

/-! ## One receiver of a flow -/

theorem hears_target {flows : Slice image.FlowDescriptor} {owner : event.NodeId} {id : event.FlowId}
    (run : validate.senders.hears flows owner id = ok true) :
    ∃ f, flows.val[(UScalar.cast .Usize id : Usize).val]? = some f ∧ f.id = id ∧ f.target = owner ∧ f.source ≠ owner := by
  unfold validate.senders.hears at run
  simp only [lift, bind_ok] at run
  split at run
  · simp at run
  obtain ⟨g, read, run⟩ := bound run
  refine ⟨g, slice_at read, ?_⟩
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · simp at run
  obtain ⟨b, own, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]

theorem ascends_less {last id : event.FlowId} (run : validate.senders.ascends (some last) id = ok true) : last.val < id.val := by
  unfold validate.senders.ascends at run
  simpa [UScalar.lt_equiv] using run

/-- **The flows of a table of receivers ascend**, if `senders::ascends` accepted each of them after the one before it. -/
theorem ascends_all {flows : List event.FlowId} (each : ∀ (i : Nat) flow, flows[i]? = some flow →
    validate.senders.ascends (if i = 0 then none else flows[i - 1]?) flow = ok true) : flows.Pairwise fun a b => a.val < b.val := by
  refine List.IsChain.pairwise (List.isChain_iff_getElem.mpr fun i low => ?_)
  have := each (i + 1) _ (List.getElem?_eq_getElem low)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem (show i < flows.length by omega)] at this
  exact ascends_less this

/-- **No host sends a flow that it receives.** -/
theorem Hears.sided (h : Hears im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im) :
    HostArm.OneSided im := by
  intro s mem r mr g mg flow
  obtain ⟨i, here⟩ := List.getElem?_of_mem mem
  obtain ⟨m, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨d, md, kind, slot, f, source, _, there, _⟩ := Senders.placed hosts sends here at'
  obtain ⟨k, row⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := fun r : image.SwiftReceiverState => (r.flow, r.ack_size_bytes)) mr)
  obtain ⟨f', read, _, _, other⟩ := hears_target (h d md kind s (slot ▸ here) _ (List.mem_of_getElem? (l := answering s) (i := 2) rfl) k _ row).1
  rw [← flow] at read
  cases Option.some.inj ((show im.flows.val[_]? = some f' by simpa using read).symm.trans there)
  exact other source

/-- The LP of a host. -/
theorem host_of (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) {s : image.HostState} (ms : s ∈ im.host_states.val) :
    ∃ d ∈ im.nodes.val, d.kind = .Host ∧ im.host_states.val[d.state_slot.val]? = some s := by
  obtain ⟨i, here⟩ := List.getElem?_of_mem ms
  have inside := (hosts.2 i).mpr (List.getElem?_eq_some_iff.mp here).1
  simp only [Slots.named, List.mem_filterMap, Option.ite_none_right_eq_some] at inside
  obtain ⟨d, declared, kind, slot⟩ := inside
  refine ⟨d, declared, ?_, Option.some.inj slot ▸ here⟩
  cases k : d.kind with
  | Host => rfl
  | Switch => rw [k] at kind; exact nomatch kind

/-- The Go-back-N receivers have senders of RoCE or HPCC, so `Listened` is what `whole_run` asks for. -/
theorem Listened.heard (l : Listened im) (h : Hears im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (lone : Start.Lone im) :
    Heard im := by
  intro s ms r mr t mt g mg flow
  obtain ⟨roce, hpcc⟩ := l s ms r mr t mt g mg flow
  obtain ⟨d, md, kind, here⟩ := host_of hosts ms
  obtain ⟨k, row⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := fun r : image.RoceReceiverState => (r.flow, r.ack_size_bytes)) mr)
  obtain ⟨_, _, t', mt', g', mg', flow', serves⟩ := h d md kind s here _ (List.mem_of_getElem? (l := answering s) (i := 0) rfl) k _ row
  obtain ⟨_, rfl⟩ := sender_once lone mt mt' mg mg' (flow.trans flow'.symm)
  rcases serves.kind with ⟨q, kind⟩ | ⟨q, kind⟩ <;> rw [kind]
  · exact roce q kind
  · exact hpcc q kind

/-- The host of a receiver is the target of its flow, and its table has no other receiver of the flow. -/
theorem Hears.location (h : Hears im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (ids : (im.nodes.val.map (·.id.val)).Nodup)
    {s t : image.HostState} (ms : s ∈ im.host_states.val) (mt : t ∈ im.host_states.val) {j : Nat} {rows rows' : _ × List (event.FlowId × U64)}
    (one : (answering s)[j]? = some rows) (two : (answering t)[j]? = some rows') {a b : event.FlowId × U64}
    {m n : Nat} (at' : rows.2[m]? = some a) (at'' : rows'.2[n]? = some b)
    (flow : a.1 = b.1) : s = t ∧ m = n := by
  obtain ⟨d, md, kind, here⟩ := host_of hosts ms
  obtain ⟨e, me, kind', there⟩ := host_of hosts mt
  have each := h d md kind s here rows (List.mem_of_getElem? one)
  obtain ⟨f, read, _, target, _⟩ := hears_target (each m a at').1
  obtain ⟨f', read', _, target', _⟩ := hears_target (h e me kind' t there rows' (List.mem_of_getElem? two) n b at'').1
  rw [← flow] at read'
  cases Option.some.inj (read.symm.trans read')
  obtain rfl : d = e := List.inj_on_of_nodup_map ids md me (congrArg UScalar.val (target.symm.trans target'))
  cases Option.some.inj (here.symm.trans there)
  cases Option.some.inj (one.symm.trans two)
  have order : rows.2.Pairwise fun a b => a.1.val < b.1.val := by
    refine List.IsChain.pairwise (List.isChain_iff_getElem.mpr fun i low => ?_)
    have := (each (i + 1) _ (List.getElem?_eq_getElem low)).2.1
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem (show i < rows.2.length by omega), Option.map_some] at this
    exact ascends_less this
  obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨low', rfl⟩ := List.getElem?_eq_some_iff.mp at''
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy m n with less | rfl | less
  · exact absurd (congrArg UScalar.val flow) (List.pairwise_iff_getElem.mp order m n low low' less).ne
  · rfl
  · exact absurd (congrArg UScalar.val flow) (List.pairwise_iff_getElem.mp order n m low' low less).ne'

/-- The host of a receiver is the target of its flow, and its table has no other receiver of the flow. -/
theorem Hears.once (h : Hears im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (ids : (im.nodes.val.map (·.id.val)).Nodup)
    {s t : image.HostState} (ms : s ∈ im.host_states.val) (mt : t ∈ im.host_states.val) {j : Nat} {rows rows' : _ × List (event.FlowId × U64)}
    (one : (answering s)[j]? = some rows) (two : (answering t)[j]? = some rows') {a b : event.FlowId × U64} (ma : a ∈ rows.2) (mb : b ∈ rows'.2)
    (flow : a.1 = b.1) : a = b := by
  obtain ⟨m, at'⟩ := List.getElem?_of_mem ma
  obtain ⟨n, at''⟩ := List.getElem?_of_mem mb
  obtain ⟨rfl, rfl⟩ := h.location hosts ids ms mt one two at' at'' flow
  cases Option.some.inj (one.symm.trans two)
  exact Option.some.inj (at'.symm.trans at'')

/-- **The flow of a Swift sender has a Swift receiver at its target.** -/
theorem Answered.at_target (answered : Answered im) (h : Hears im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (ids : (im.flows.val.map (·.id.val)).Nodup)
    {t : image.HostState} (mt : t ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ t.generators.val) {q : image.SwiftGenerator}
    (kind : g.kind = .Swift q) {f : image.FlowDescriptor} (found : HostArm.flowOf im g.flow = some f) :
    ∃ d ∈ im.nodes.val, d.id = f.target ∧ d.kind = .Host ∧ ∃ s, im.host_states.val[d.state_slot.val]? = some s ∧ ∃ r ∈ (receiversOf s).swift, r.flow = g.flow := by
  obtain ⟨s, ms, r, mr, flow, _⟩ := answered.swift t mt g mg q kind
  obtain ⟨d, md, host, here⟩ := host_of hosts ms
  obtain ⟨k, row⟩ := List.getElem?_of_mem (List.mem_map_of_mem (f := fun r : image.SwiftReceiverState => (r.flow, r.ack_size_bytes)) mr)
  obtain ⟨f', read, id, target, _⟩ := hears_target (h d md host s here _ (List.mem_of_getElem? (l := answering s) (i := 2) rfl) k _ row).1
  obtain ⟨mf, id'⟩ := Wiring.flow_known found
  have : f' = f := List.inj_on_of_nodup_map ids (by simpa [slice_val] using List.mem_of_getElem? read) (by simpa [slice_val] using mf)
    (congrArg UScalar.val (id.trans (flow.trans id'.symm)))
  exact ⟨d, md, this ▸ target.symm, host, s, here, r, mr, flow⟩

/-- The sender of a flow with a receiver in the table `j` of `answering`. -/
def Answers (im : Image) (j : Nat) (t : image.HostState) (g : image.FlowGeneratorState) : Prop := match j with
  | 0 => ((∃ q, g.kind = .Roce q) ∨ ∃ q, g.kind = .Hpcc q) ∧ Edges.Cumulative im g.flow
  | 1 => (∃ q, g.kind = .Roce q) ∧ recordFor t.roce_selective g.flow ≠ none
  | _ => ∃ q, g.kind = .Swift q

/-- **A receiver has a sender of its flow, and the reply that `packets::senders` counts with is no larger than its own.** -/
theorem answered_of (lone : Start.Lone im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i) (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (answered : Answered im) (hears : Hears im) (attended : Attended im) (recorded : Recorded im) (plain : Plain im)
    (sources : OnSpec.FalconSources im) : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (receiversOf s) s.roce_selective,
      ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf im g.flow = some f →
        ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val := by
  -- Each row of the three tables has a sender of the transport of its table.
  have served : ∀ s ∈ im.host_states.val, ∀ (j : Nat) rows, (answering s)[j]? = some rows → ∀ row ∈ rows.2,
      ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ Answers im j t g := by
    intro s ms j rows is row mr
    obtain ⟨d, md, kind, here⟩ := host_of hosts ms
    obtain ⟨k, at'⟩ := List.getElem?_of_mem mr
    obtain ⟨_, _, t, mt, g, mg, flow, serves⟩ := hears d md kind s here rows (List.mem_of_getElem? is) k row at'
    match j with
    | 0 =>
      cases Option.some.inj is
      obtain ⟨r, mem, rfl⟩ := List.mem_map.mp mr
      refine ⟨t, mt, g, mg, flow, serves.kind, ?_⟩
      rw [flow]
      exact cumulative_of recorded hosts dense (plain s ms r mem)
    | 1 =>
      cases Option.some.inj is
      cases has : s.roce_selective with
      | none => simp [has, HostArm.recorded] at mr
      | some state =>
      obtain ⟨p, mem, rfl⟩ : ∃ p ∈ state.receivers.val, (p.flow, p.ack_size_bytes) = row := by simpa [has, HostArm.recorded] using mr
      obtain ⟨t, mt, g, mg, q, record, flow, kind, look, _⟩ := attended s ms state has p mem
      exact ⟨t, mt, g, mg, flow, ⟨q, kind⟩, by simp [look]⟩
    | 2 =>
      cases Option.some.inj is
      exact ⟨t, mt, g, mg, flow, serves.kind⟩
    | j + 3 => simp [answering] at is
  -- So two receivers of one flow are in one table, and `Hears.once` says that they are one.
  have single : ∀ s ∈ im.host_states.val, ∀ (j : Nat) rows, (answering s)[j]? = some rows → ∀ a ∈ rows.2, ∀ t ∈ im.host_states.val, ∀ (k : Nat) rows',
      (answering t)[k]? = some rows' → ∀ b ∈ rows'.2, a.1 = b.1 → a = b := by
    intro s ms j rows one a ma t mt k rows' two b mb flow
    obtain ⟨u, mu, g, mg, own, role⟩ := served s ms j rows one a ma
    obtain ⟨v, mv, h, mh, own', role'⟩ := served t mt k rows' two b mb
    obtain ⟨rfl, rfl⟩ := sender_once lone mu mv mg mh (own.trans (flow.trans own'.symm))
    have low : j < 3 := by simpa [answering] using (List.getElem?_eq_some_iff.mp one).1
    have low' : k < 3 := by simpa [answering] using (List.getElem?_eq_some_iff.mp two).1
    have apart (all : Edges.Cumulative im g.flow) : recordFor u.roce_selective g.flow = none :=
      HostArm.recordFor_none (HostArm.unrecorded_bare (all u mu)).choose_spec
    obtain rfl : j = k := by
      rcases j with _ | _ | _ | j <;> rcases k with _ | _ | _ | k <;> first | rfl | omega | skip
      · exact absurd (apart role.2) role'.2
      · obtain ⟨⟨_, k⟩ | ⟨_, k⟩, _⟩ := role <;> obtain ⟨_, k'⟩ := role' <;> cases k.symm.trans k'
      · exact absurd (apart role'.2) role.2
      · obtain ⟨⟨_, k⟩, _⟩ := role; obtain ⟨_, k'⟩ := role'; cases k.symm.trans k'
      · obtain ⟨⟨_, k⟩ | ⟨_, k⟩, _⟩ := role' <;> obtain ⟨_, k'⟩ := role <;> cases k.symm.trans k'
      · obtain ⟨⟨_, k⟩, _⟩ := role'; obtain ⟨_, k'⟩ := role; cases k.symm.trans k'
    exact hears.once hosts ids ms mt one two ma mb flow
  have size : ∀ s ∈ im.host_states.val, ∀ (j : Nat) rows, (answering s)[j]? = some rows → ∀ row ∈ rows.2, ∀ f : image.FlowDescriptor, f.id = row.1 →
      replyBytes im f = row.2 := by
    intro s ms j rows is row mr f id
    have all : ∀ b, b ∈ ((im.host_states.val.flatMap fun h => (receiversOf h).roce.map fun r => (r.flow, r.ack_size_bytes)) ++
        (im.host_states.val.flatMap fun h => ((HostArm.recorded h.roce_selective).map (·.2)).getD []) ++
        im.host_states.val.flatMap fun h => (receiversOf h).swift.map fun r => (r.flow, r.ack_size_bytes)) ↔
          ∃ t ∈ im.host_states.val, ∃ (k : Nat) (rows' : _), (answering t)[k]? = some rows' ∧ b ∈ rows'.2 := by
      intro b
      simp only [List.mem_append, List.mem_flatMap]
      constructor
      · rintro ((⟨t, mt, mb⟩ | ⟨t, mt, mb⟩) | ⟨t, mt, mb⟩)
        · exact ⟨t, mt, 0, _, rfl, mb⟩
        · exact ⟨t, mt, 1, _, rfl, mb⟩
        · exact ⟨t, mt, 2, _, rfl, mb⟩
      · rintro ⟨t, mt, k, rows', two, mb⟩
        match k with
        | 0 => cases Option.some.inj two; exact .inl (.inl ⟨t, mt, mb⟩)
        | 1 => cases Option.some.inj two; exact .inl (.inr ⟨t, mt, mb⟩)
        | 2 => cases Option.some.inj two; exact .inr ⟨t, mt, mb⟩
        | k + 3 => simp [answering] at two
    unfold replyBytes
    dsimp only
    cases found : List.find? (fun r : event.FlowId × U64 => decide (r.1 = f.id)) _ with
    | none =>
      have := List.find?_eq_none.mp found row ((all row).mpr ⟨s, ms, j, rows, is, mr⟩)
      simp [id] at this
    | some b =>
      obtain ⟨t, mt, k, rows', two, mb⟩ := (all b).mp (List.mem_of_find?_eq_some found)
      have own : b.1 = f.id := by simpa using List.find?_some found
      rw [single s ms j rows is row mr t mt k rows' two b mb (id.symm.trans own.symm)]
      rfl
  have less (a b : U64) : ∃ c, (do ok (decide (a < b)) : Result Bool) = ok c := ⟨_, rfl⟩
  -- The three tables.
  have table : ∀ s ∈ im.host_states.val, ∀ (j : Nat) rows, (answering s)[j]? = some rows → ∀ row ∈ rows.2,
      ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf im g.flow = some f →
        ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val := by
    intro s ms j rows is row mr
    obtain ⟨t, mt, g, mg, flow, role⟩ := served s ms j rows is row mr
    refine ⟨t, mt, g, mg, flow, fun f found => ?_⟩
    have bytes := size s ms j rows is row mr f ((Wiring.flow_known found).2.trans flow)
    have kinds : (∃ q, g.kind = .Roce q) ∨ (∃ q, g.kind = .Hpcc q) ∨ ∃ q, g.kind = .Swift q := by
      match j with
      | 0 => exact role.1.imp id .inl
      | 1 => exact .inl role.1
      | _ + 2 => exact .inr (.inr role)
    unfold validate.packets.reply
    rcases kinds with ⟨q, kind⟩ | ⟨q, kind⟩ | ⟨q, kind⟩ <;> simp [kind, reads, bytes, lift]
  intro s ms row mr
  simp only [Edges.replies, HostArm.Receivers.fixed, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at mr
  rcases mr with (mr | mr | mr | mr) | mr
  · obtain ⟨r, mem, rfl⟩ := List.mem_map.mp mr
    obtain ⟨t, mt, g, mg, flow, serves, run⟩ := answered.tcp s ms r mem
    obtain ⟨q, kind⟩ := serves.kind
    have run := run q kind
    refine ⟨t, mt, g, mg, flow, fun f _ => ⟨q.ack_size_bytes, false, by simp [validate.packets.reply, kind], ?_⟩⟩
    have : q.ack_size_bytes = r.ack_size_bytes := by simpa [validate.tcp.acked_by] using run
    exact this ▸ Nat.le_refl _
  · exact table s ms 0 _ rfl row mr
  · exact table s ms 2 _ rfl row mr
  · obtain ⟨pair, mem, mr⟩ := List.mem_flatMap.mp mr
    obtain ⟨t, mt, g, mg, flow, fal⟩ := sources s ms pair mem
    have kind : ∃ h, g.kind = .Falcon h := by
      cases own : g.kind <;> simp [HostArm.fixedOf, HostArm.Transport.isFalcon, own] at fal ⊢
    obtain ⟨h, kind⟩ := kind
    have check (f) : validate.packets.reply (reads (replyBytes im)) g f () =
        ok (some (94#u64, decide (g.feedback.outstanding_bytes > 0#u64))) := by
      simp only [validate.packets.reply, kind, validate.falcon.MIN_REPLY_BYTES, falcon.reply_bytes,
        falcon.FALCON_ACK_BYTES, falcon.FALCON_LOWER_LAYER_BYTES, bind_ok]
      obtain ⟨n, add, eq⟩ := Protocols.success (U64.add_spec (x := 32#u64) (y := 62#u64) (by scalar_tac))
      have size : n = 94#u64 := UScalar.eq_of_val_eq (by simpa using eq)
      simp only [add, bind_ok, size]
    simp only [HostArm.falconReplies, List.mem_cons, List.not_mem_nil, or_false] at mr
    rcases mr with rfl | rfl | rfl <;> exact ⟨t, mt, g, mg, flow, fun f _ => ⟨_, _, check f, by simp⟩⟩
  · exact table s ms 1 _ rfl row mr

end DispatchProof.Accept
