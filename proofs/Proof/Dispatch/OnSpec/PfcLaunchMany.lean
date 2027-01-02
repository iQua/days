import Proof.Dispatch.OnSpec.PfcLaunch

/-! # Reading a ready call on a switch with indexed ports

The queue position used for the service is local to the selected
output. Its control proposal is tested against the updated row of
the whole switch. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptiveProof.Publication (publishPlan)

variable {H M A Y : Type} {r : Setting H M A Y} {s : View} {a : Raw} {m : Bool} {seq : U64}
    {res : TransitionResult Rows .switch} {ps : List PortRow} {id slot j i : Nat} {p : PortRow}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {h : model.TransitionHandler}

private theorem shared {k t : Kept} {line : List Seen} {via : HostArm.Paths}
    {q : image.SwitchQueueState} {plan : Option scalar.PfcFramePlan} {c : Option Recorded}
    (sent : c = ((disciplined via).shared t j k line i a seq).map (·.1))
    (confirmed : Confirmed via k (t.install j ((disciplined via).start k line i a)) line i a c)
    (post : ((disciplined via).start k line i a).queues = [q])
    (proposal' : proposal via k line i a = plan)
    (local' : (disciplined via).sends k line i a seq = frameOf k.net plan a seq) :
    c = (frameOf k.net (publishPlan (t.queues.set j q) plan) a seq).map (·.1) ∧
      (Routing.adaptive k.net = true → c.isSome = (publishPlan (t.queues.set j q) plan).isSome) := by
  constructor
  · rw [sent, Policy.shared, local', serviceFrame_plan]
    simp only [Kept.install, post]
  · intro on
    simpa only [Kept.install, post, proposal'] using confirmed on

theorem woke_many (links : LocalPorts r a.key.time_ns.val s ps) (pairs : PortPairs s)
    (after : Aligned res.nextState)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a m s seq rows req res) :
    Woke r s (r.values.slot a) a seq res := by
  obtain ⟨priv, ids, marks, _, _, _, _, _, _, rfl, ⟨unique, free⟩, _, _, pick⟩ := call
  have layout : priv.layout = some ps := links.layout
  let j := r.port.slot a
  simp only [Private.free, layout] at free
  obtain ⟨_, p, found, idle⟩ := free
  change ps[j]? = some p at found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨port, ⟨credit, quiet⟩, _⟩ := links.localPort j p found
  obtain ⟨q, one⟩ := port.single
  let k := priv.rest.focus j
  let line := waitingAt ps j p priv.waiting
  let rule := disciplined (HostArm.pathsOf r.values.chosen)
  have select : (r.port.select priv.layout a).pick .switch priv.rest a ids priv.waiting =
      (rule.pick k p.queue line).map (PortRow.offset ps j + ·) := by
    simp only [Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some, Option.getD_some]
    rfl
  change Woke r _ j a seq res
  dsimp only [Woke]
  rw [local_many links.layout found]
  split at pick
  · rename_i none'
    obtain ⟨_, result⟩ := pick
    have no : rule.pick k p.queue line = none := Option.map_eq_none_iff.mp (select.symm.trans none')
    have post : res.nextState.privateState.layout = some (ps.set j {p with wake := false}) := by
      rw [result]
      simp only [idleFrame, Private.spend, layout, show r.port.slot a = j from rfl, PortRow.modify_at found]
    rw [local_many post (List.getElem?_set_self inside), result]
    left
    simp only [idleFrame, Private.spend, layout]
    refine ⟨?_, no, rfl, same_interval found rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp only [localView, idle, Option.toList_none]
  rename_i pos picked
  obtain ⟨i, localPick, rfl⟩ := Option.map_eq_some_iff.mp (select.symm.trans picked)
  obtain ⟨u, due, arr, next, leaves, _, _, write⟩ := pick
  obtain ⟨time, d, there, bytes, path⟩ := leaves.packet
  let part := r.port.start .switch k line i a
  have effect : res.nextState =
      ⟨priv.launch (priv.rest.install j part) j (PortRow.offset ps j + i) u.payload.val u.seq.val u.marked [some (time, d)],
        ids.eraseIdx (PortRow.offset ps j + i), priv.engage j u.payload.val,
        priv.moveMark j (atService marks u.payload.val u.marked) u.payload.val⟩ := by
    rw [write]
    have seen := there
    simp only [PortRow.offset] at seen
    simp only [serveFrame, Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some,
      Option.getD_some, seen, Option.toList_some, PortRow.offset, Nat.add_sub_cancel_left]
    rfl
  obtain ⟨at_i, out, _⟩ := launch_beside links found unique leaves.at' after effect
  have valid := (List.getElem?_eq_some_iff.mp at_i).1
  have wait : line[i]? = some (some (time, d)) := by
    unfold line waitingAt
    rw [List.getElem?_take_of_lt valid, List.getElem?_drop, there]
  have hands := leaves.handed
  have mark := leaves.marked
  have sent := leaves.sent
  have confirm := leaves.confirmed
  have events : res.children = _ := congrArg TransitionResult.children write
  simp only [serveFrame, Model.Port.select, layout, show r.port.slot a = j from rfl, found, Option.map_some,
    Option.getD_some, PortRow.offset, Nat.add_sub_cancel_left] at hands path mark sent confirm events
  have owes : (switched (HostArm.pathsOf r.values.chosen)).owes k line i a := by
    rw [← leaves.parent]; exact hands.2.2
  obtain ⟨q', start⟩ := starts_at (r := r) one (port.lined.controls _ one) credit quiet localPick at_i wait owes
  have written : res.nextState.privateState.rest.focus j = part := by
    rw [effect]
    simp only [Private.launch, layout, Model.started]
    unfold part
    rcases start with ⟨_, _, step⟩ | ⟨low, _, _, ps', lane, _, _, _, _, _, step⟩
    · erw [step]
      exact start_focus links found wait q' _
    · erw [step]
      have same := start_focus links found wait { q' with pfc := withPfc q.pfc ps' } (dequeued k.order lane)
      change SwitchArm.headers k = 0 at low
      dsimp only at same
      erw [ite_eq_left low] at same
      exact same
  have once : p.queue.Nodup := by
    have all : ids = PortRow.waiting ps := (links.aligned ps layout).1
    rw [all, PortRow.around found] at unique
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp unique).1).2.1).1
  let c := (rule.shared priv.rest j k line i a seq).map (·.1)
  let b : Transmission := ⟨i, time, d, u, due, arr, next, c⟩
  rw [local_many out (List.getElem?_set_self inside)]
  refine .inr ⟨b, ?_, once, localPick, at_i, wait, owes, leaves.parent,
    leaves.routed.source.trans (congrArg (·.target) leaves.parent), leaves.routed.lane, bytes, path, ?_, sent, events,
    rfl, ?_, rfl, ?_, rfl, written, ?_, ?_, ?_⟩
  · simp only [localView, idle, Option.toList_none]
  · have same : ((p.queue ++ p.busy.toList).filter marks.contains).contains u.payload.val =
        marks.contains u.payload.val := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_filter]
      exact ⟨And.right, fun h => ⟨List.mem_append_left _ (List.mem_of_getElem? at_i), h⟩⟩
    change (((p.queue ++ p.busy.toList).filter marks.contains).contains u.payload.val ||
      marksLeaving rule k line i a ⟨BitVec.ofNat _ j⟩) = u.marked
    rw [same]
    exact mark
  · have bound : (PortRow.committed (ps.take j)).length ≤ priv.serving.length := by
      have size : priv.serving.length = (PortRow.committed ps).length :=
        links.serving.trans (congrArg List.length links.service)
      rw [size]
      exact (List.take_sublist j ps |>.filterMap PortRow.busy).length_le
    rw [effect]
    simp only [localView, Private.launch, Private.before, layout, Option.map_some,
      Option.getD_some, servingAt, List.take_set_of_le (Nat.le_refl _), List.append_assoc]
    rw [List.drop_left' (List.length_take_of_le bound)]
    rfl
  · have left : res.nextState.privateState.waiting = priv.waiting.eraseIdx (PortRow.offset ps j + i) := by
      rw [effect]; simp only [Private.launch, layout]; rfl
    simp only [localView, left]
    exact interval_erase found (pairs.bound links.layout j) (pairs.line links.layout found)
      (List.length_eraseIdx_of_lt valid) valid
  · rw [effect]; simp only [localView, Private.launch, layout]; rfl
  · rw [effect]; simp only [localView, Private.launch, layout]; rfl
  · intro via k' line' z plan post proposed frame
    have counted : part = rule.start k line i a := by
      change (counting r.HPCC rule).start _ _ _ _ = _
      rw [quiet]; rfl
    change Confirmed via k (priv.rest.install j part) line i a c at confirm
    change (res.nextState.privateState.rest.focus j).queues = [z] at post
    rw [written, counted] at post
    rw [counted] at confirm
    exact shared rfl confirm post proposed frame

end DispatchProof.OnSpec.Adaptive.Pause
