import Proof.Dispatch.OnSpec.PortSpare

/-! # From a ready call to the local discipline and the wire -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof

variable {H M A Y : Type} {r : Setting H M A Y} {a : Raw} {input : RoleState Rows .switch}
    {res : TransitionResult Rows .switch} {ps : List PortRow} {j i id slot : Nat} {p : PortRow}
    {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {h : model.TransitionHandler} {q : image.SwitchQueueState} {time : Option Nat}
    {d : image.PacketDescriptor} {v : Service} {due arr next : U64}

theorem wire_at (links : LocalPorts r a.key.time_ns.val input ps) (found : ps[j]? = some p)
    (one : (input.privateState.rest.focus j).queues = [q]) (policy : QueueRole.Admitted q.drop_mark)
    (wait : (waitingAt ps j p input.privateState.waiting)[i]? = some (some (time, d)))
    (start : res.nextState.privateState.rest.focus j =
      r.port.start .switch (input.privateState.rest.focus j) (waitingAt ps j p input.privateState.waiting) i a)
    (tagged : (input.marked.contains v.payload.val || marksLeaving (disciplined (HostArm.pathsOf r.values.chosen))
      (input.privateState.rest.focus j) (waitingAt ps j p input.privateState.waiting) i a ⟨BitVec.ofNat _ j⟩) = v.marked)
    (done : ({v.done due with marked := v.marked} : Recorded).wire ∈ res.children)
    (delivery : (v.arrival arr next).wire ∈ res.children) :
    WireBit j a input res q d v.payload.val v.marked := by
  refine ⟨_, links.tag found, ?_, _, done, _, delivery, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let service := disciplined (HostArm.pathsOf r.values.chosen)
  have debit : res.nextState.privateState.rest.bytes.bind (·.val[j]?) =
      (service.start (input.privateState.rest.focus j) (waitingAt ps j p input.privateState.waiting) i a).bytes.bind
        (·.val[0]?) := by
    rw [← byte_read]
    change (res.nextState.privateState.rest.focus j).bytes.bind _ = _
    rw [start]
    change ((counting r.HPCC service).start _ _ _ _).bytes.bind _ = _
    simp only [counting]
    split <;> rfl
  rw [debit, ← tagged]
  exact congrArg (fun m => input.marked.contains v.payload.val || m) (leaves_mark _ service one policy wait)

theorem ready_at (links : LocalPorts r a.key.time_ns.val input ps) (after : Aligned res.nextState)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    a.kind = .TxReady ∧ PortReady a input res ps (r.values.slot a) ∧
    Neighbours input res.nextState ps (r.values.slot a) := by
  obtain ⟨priv, ids, marks, _, _, kind, _, _, _, rfl, ⟨unique, free⟩, _, _, pick⟩ := call
  have layout : priv.layout = some ps := links.layout
  let j := r.port.slot a
  simp only [Private.free, layout] at free
  obtain ⟨_, p, found, idle⟩ := free
  change ps[j]? = some p at found
  obtain ⟨port, ⟨credit, quiet⟩, policies⟩ := links.localPort j p found
  obtain ⟨q, one⟩ := port.single
  have valid := policies q one
  let k := priv.rest.focus j
  let line := waitingAt ps j p priv.waiting
  let rule := disciplined (HostArm.pathsOf r.values.chosen)
  have select : (r.port.select priv.layout a).pick .switch priv.rest a ids priv.waiting =
      (rule.pick k p.queue line).map (PortRow.offset ps j + ·) := by
    simp only [Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some, Option.getD_some]
    rfl
  refine ⟨kind, ?_⟩
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    have no : rule.pick k p.queue line = none := Option.map_eq_none_iff.mp (select.symm.trans none')
    refine ⟨⟨p, found, idle, .inl ⟨high_empty no, fun _ _ _ single choose =>
      Bool.false_ne_true (credit.symm.trans (picks_chosen single choose no).1), ?_⟩⟩,
      rest_beside layout j⟩
    simp only [idleFrame, Private.spend, layout, show r.port.slot a = j from rfl, PortRow.modify_at found]
    exact ⟨rfl, trivial, trivial, trivial⟩
  rename_i pos picked
  obtain ⟨i, localPick, rfl⟩ := Option.map_eq_some_iff.mp (select.symm.trans picked)
  obtain ⟨v, due, arr, next, leaves, _, _, write⟩ := pick
  obtain ⟨time, d, there, _⟩ := leaves.packet
  let part := r.port.start .switch k line i a
  have effect : res.nextState =
      ⟨priv.launch (priv.rest.install j part) j (PortRow.offset ps j + i) v.payload.val v.seq.val v.marked [some (time, d)],
        ids.eraseIdx (PortRow.offset ps j + i), priv.engage j v.payload.val, priv.moveMark j (atService marks v.payload.val v.marked) v.payload.val⟩ := by
    rw [write]
    have seen := there
    simp only [PortRow.offset] at seen
    simp only [serveFrame, Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some,
      Option.getD_some, seen, Option.toList_some, PortRow.offset, Nat.add_sub_cancel_left]
    rfl
  obtain ⟨at_i, out, others⟩ := launch_beside links found unique leaves.at' after effect
  have wait : line[i]? = some (some (time, d)) := by
    unfold line waitingAt
    rw [List.getElem?_take_of_lt (List.getElem?_eq_some_iff.mp at_i).1, List.getElem?_drop, there]
  have hands := leaves.handed
  simp only [Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some, Option.getD_some,
    PortRow.offset, Nat.add_sub_cancel_left] at hands
  have owes : (switched (HostArm.pathsOf r.values.chosen)).owes k line i a := by
    rw [← leaves.parent]
    exact hands.2.2
  obtain ⟨q', started⟩ := starts_at (r := r) one (port.lined.controls _ one) credit quiet localPick at_i wait owes
  have written : res.nextState.privateState.rest.focus j = part := by
    rw [effect]
    simp only [Private.launch, layout, Model.started]
    unfold part
    rcases started with ⟨_, _, step⟩ | ⟨low, _, _, ps', lane, _, _, _, _, _, step⟩
    · erw [step]
      exact start_focus links found wait q' _
    · erw [step]
      have same := start_focus links found wait { q' with pfc := withPfc q.pfc ps' } (dequeued k.order lane)
      change SwitchArm.headers k = 0 at low
      dsimp only at same
      erw [ite_eq_left low] at same
      exact same
  refine ⟨⟨p, found, idle, .inr ⟨i, v.payload.val, v.marked, q, q', time, d, one, valid,
    at_i, wait, out, by rw [effect]; simp only [Private.launch, layout]; rfl, ?_, ?_, ?_⟩⟩, others⟩
  · change StartEffect a k line i v.payload.val d q q' (res.nextState.privateState.rest.focus j)
    rw [written]; exact started
  · rw [effect]
    have count : (PortRow.committed (ps.take j)).length = priv.before j := by simp [Private.before, layout]
    change (priv.engage j v.payload.val)[(PortRow.committed (ps.take j)).length]? = some v.payload.val
    rw [count]
    exact priv.engage_at j v.payload.val
  · refine wire_at (v := v) (due := due) (arr := arr) (next := next) links found one valid wait written ?_ ?_ ?_
    · have marked := leaves.marked
      simp only [Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some, Option.getD_some,
        PortRow.offset, Nat.add_sub_cancel_left] at marked
      exact marked
    · rw [write]; simp [serveFrame, servicePair]
    · rw [write]; simp [serveFrame, servicePair]

end DispatchProof.OnSpec
