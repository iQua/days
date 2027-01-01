import Proof.Dispatch.OnSpec.HistoryArrival

/-! # The handoff from a port

The port uses the local scheduler index, while the LP erases at the
index translated by the sizes of the preceding queues. The reply sent
to the next LP is the one in the selected port. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly SwitchReady

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}

namespace Falcon

theorem options_bare (kept : SwitchArm.Kept) (q : List Seen) (i : Nat) (a : Raw) :
    (bare.start kept q i a).options = without kept.options q[i]?.join := by
  simp only [bare]
  split
  · rfl
  · simp only [rounds]; split <;> rfl

theorem options_draining (via : Paths) (kept : SwitchArm.Kept) (q : List Seen) (i : Nat) (a : Raw) :
    (draining via kept q i a).options = without kept.options q[i]?.join := by
  unfold draining; split <;> rfl

theorem options_start (run : Setting HeapT M A Y) (kept : SwitchArm.Kept) (q : List Seen) (i : Nat) (a : Raw) :
    (run.port.start .switch kept q i a).options = without kept.options q[i]?.join := by
  let via := pathsOf run.values.chosen
  have row : ((switched via).start kept q i a).options = without kept.options q[i]?.join := by
    simp only [switched, Policy.by]
    split
    · simp only [SwitchReady.credited]; split <;> exact options_bare ..
    simp only [controlled, Policy.by]
    split
    · split
      · exact options_draining ..
      · simp only [openRounds]; split <;> exact options_draining ..
    · simp only [trimmed]; split
      · exact options_bare ..
      · rfl
  change ((counting run.HPCC (disciplined via)).start kept q i a).options = _
  simp only [counting]; split <;> exact row

theorem options_stepped (kept : SwitchArm.Kept) (q : List Seen) (a : Raw) :
    (stepped kept q a).options = kept.options := by
  unfold SwitchArm.stepped
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

end Falcon

namespace History

variable {ps : List PortRow} {p : PortRow} {q marks : List Nat} {id j i slot : Nat}
    {priv : Private SwitchArm.Kept} {a : Raw} {v : ServiceProof.Service}
    {before after : MachineState Rows} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {mark : Bool} {d : image.PacketDescriptor} {stamp : Option Nat}

theorem spent_blocks (priv : Private SwitchArm.Kept) (j : Nat) :
    blocks (priv.spend j).layout (priv.spend j).rest = blocks priv.layout priv.rest := by
  cases eq : priv.layout with
  | none => simp only [Private.spend, eq, spent]
  | some ps =>
    simp only [Private.spend, eq]
    exact funext fun _ => blocks_same (inLine_modify (fun _ _ => Iff.rfl)) (fun _ => rfl)

theorem completed_blocks (priv : Private SwitchArm.Kept) (a : Raw) (reserve : Bool) :
    blocks (completed priv ((ports HostArm.finishing).finishAt .switch priv a) reserve a.payload.val).layout
      ((ports HostArm.finishing).finishAt .switch priv a) = blocks priv.layout priv.rest := by
  cases eq : priv.layout with
  | none =>
    simp only [Model.completed, Discipline.finishAt, eq, Option.map_none]
    exact Falcon.options_stepped priv.rest priv.serving a
  | some ps =>
    simp only [Model.completed, Discipline.finishAt, eq, Option.map_some]
    funext id
    refine blocks_same (inLine_modify (f := (·.finish reserve)) (fun _ _ => Iff.rfl)) (fun i => ?_)
    have keep (k part : SwitchArm.Kept) (j : Nat) :
        ((k.finish j part).info i).options id = (k.info i).options id := by
      unfold Kept.finish
      split <;> cases i <;> rfl
    exact keep _ _ _

theorem rows_at (before : Aligned ⟨priv, q, priv.occupied, marks⟩)
    (rest : SwitchArm.Kept) (sent : List Seen)
    (after : Aligned ⟨priv.launch rest j i v.payload.val v.seq.val v.marked sent,
      q.eraseIdx i, priv.engage j v.payload.val, marks⟩)
    (layout : priv.layout = some ps) (unique : q.Nodup) (at' : q[i]? = some v.payload.val) :
    blocks (some ps) priv.rest v.payload.val = (priv.rest.info j).options v.payload.val ∧
    j ≤ priv.rest.more.length ∧ ∃ p, ps[j]? = some p ∧ p.queue[i - PortRow.offset ps j]? = some v.payload.val := by
  obtain ⟨queue, _, size⟩ := before ps layout
  change q = PortRow.waiting ps at queue
  change priv.rest.more.length = ps.length - 1 at size
  let f := fun p : PortRow => PortRow.start p (i - PortRow.offset ps j) v.payload.val v.marked
  have edit : q.eraseIdx i = PortRow.waiting (ps.modify j f) :=
    (after _ (by simp only [Private.launch, layout]; rfl)).1
  obtain ⟨table, p, found, mem, gone⟩ := blocks_sent (k := priv.rest)
    (show v.payload.val ∈ PortRow.waiting ps by rw [← queue]; exact List.mem_of_getElem? at')
    (show v.payload.val ∉ PortRow.waiting (ps.modify j f) by rw [← edit]; exact index_at unique at')
  have := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨table, by omega, p, found, erased_at mem gone⟩

theorem hands (step : Crossing run before (switchFrame id slot a mark
      ⟨priv, q, priv.occupied, marks⟩ res) after)
    (options : run.TRIM = true) (unique : q.Nodup) (at' : q[i]? = some v.payload.val)
    (there : priv.waiting[i]? = some (some (stamp, d))) (named : d.id.val = v.payload.val)
    (picked : (run.port.select priv.layout a).pick .switch priv.rest a q priv.waiting = some i)
    (handed : (run.port.select priv.layout a).hands .switch priv.rest priv.waiting i v)
    (launched : res.nextState.privateState = priv.launch
      ((run.port.select priv.layout a).start .switch priv.rest priv.waiting i a)
      (run.port.slot a) i v.payload.val v.seq.val v.marked
      ((run.port.select priv.layout a).sends .switch priv.waiting[i]?.toList a))
    (waits : res.nextState.serviceQueue = q.eraseIdx i) :
    (∀ packet, packet ≠ v.payload.val →
      blocks res.nextState.privateState.layout res.nextState.privateState.rest packet =
        blocks priv.layout priv.rest packet) ∧
    (SackTable.carries d.kind = true → SackTable.Delivered
      (run.values.carried v.payload.val v.target.val) (blocks priv.layout priv.rest v.payload.val)) := by
  obtain ⟨left, right⟩ := sides step
  cases layout : priv.layout with
  | none =>
    rw [layout, Model.Port.select_one] at handed launched
    refine ⟨fun packet ne => ?_, handed.2.1 options (stamp, d) (by rw [there]; rfl)⟩
    rw [launched]
    simp only [Private.launch, layout, Model.started, blocks_one]
    change (run.port.start .switch priv.rest priv.waiting i a).options packet = priv.rest.options packet
    rw [Falcon.options_start, there]
    simp [without, named, ne]
  | some ps =>
    let j := run.port.slot a
    have boundary : Aligned ⟨priv.launch
        ((run.port.select priv.layout a).start .switch priv.rest priv.waiting i a)
        j i v.payload.val v.seq.val v.marked
        ((run.port.select priv.layout a).sends .switch priv.waiting[i]?.toList a),
        q.eraseIdx i, priv.engage j v.payload.val, marks⟩ := by
      intro ports
      rw [← launched, ← waits]
      exact right ports
    obtain ⟨table, fit, p, found, here⟩ := rows_at left _ _ boundary layout unique at'
    have lower : PortRow.offset ps j ≤ i := by
      rw [layout] at picked
      simp only [Model.Port.select] at picked
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp picked
      exact Nat.le_add_right ..
    let skip := PortRow.offset ps j
    let line := (priv.waiting.drop skip).take p.queue.length
    have localRead : line[i - skip]? = some (some (stamp, d)) := by
      unfold line; rw [List.getElem?_take_of_lt (List.getElem?_eq_some_iff.mp here).1,
        List.getElem?_drop, Nat.add_sub_of_le lower]
      exact there
    rw [layout] at handed launched
    simp only [Model.Port.select, show run.port.slot a = j from rfl, found, Option.map_some, Option.getD_some] at handed launched
    constructor
    · intro packet ne
      rw [launched]
      simp only [Private.launch, layout, Model.started]
      refine blocks_modified fit (fun p' found' => ?_) ?_
      · obtain rfl := Option.some.inj (found.symm.trans found')
        exact erased_other here ne
      · change (run.port.start .switch (priv.rest.focus j) line (i - skip) a).options packet = _
        rw [Falcon.options_start, localRead]
        simp [without, named, ne, Kept.focus]
    · rw [table]
      exact handed.2.1 options (stamp, d) (show line[i - skip]?.join = some _ by rw [localRead]; rfl)

end History
end DispatchProof.OnSpec
