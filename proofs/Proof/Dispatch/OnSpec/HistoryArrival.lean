import Proof.Dispatch.OnSpec.HistoryPorts
import Proof.Dispatch.OnSpec.FalconLanding

/-! # The reply row of an admitted packet

The row is visible exactly when the packet joins the queue. A drop and
a write to a neighbour's side table both leave every old lookup alone. -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive

variable {a : Raw} {ps : List PortRow} {j : Nat} {l : Landing Kept} {k part : Kept}

theorem blocks_gate (row : Option image.SackReply) (absent : a.payload.val ∉ PortRow.waiting ps)
    (within : l.port ≤ k.more.length)
    (writes : l.rest = k.install l.port part)
    (joins : l.place.isSome → a.payload.val ∈ PortRow.waiting (l.install a ps))
    (options : part.options = match l.place with
      | none => (k.focus l.port).options
      | some _ => brought (k.focus l.port).options a.payload.val row) :
    blocks (some (l.install a ps)) l.rest = match l.place with
      | none => blocks (some ps) k
      | some _ => brought (blocks (some ps) k) a.payload.val row := by
  rw [writes]
  cases place : l.place <;> rw [place] at options <;> funext id
  · exact blocks_modified within (fun _ _ => by simp only [place]) (congrFun options id)
  · change _ = if id = a.payload.val then _ else _
    split
    · rename_i eq; subst id
      have join := joins (by simp [place])
      unfold Landing.install at join ⊢
      rw [blocks_added absent join, Kept.info_install _ _ within]
      simp [options, brought]
    · rename_i off
      refine blocks_modified within (fun p _ => ?_) ?_
      · simp only [place]
        exact inserted_other off
      · simp [options, brought, off]

theorem blocks_spread {r : Row Kept} {b : Landing Kept} {rec' : SideRecords}
    (many : r.ports.length ≠ 1) (fit : j ≤ r.rest.more.length)
    (absent : a.payload.val ∉ PortRow.waiting r.ports)
    (plain : b.rest.options = (r.rest.focus j).options)
    (put : l = (b.bring a.payload.val rec').spread r j)
    (joins : l.place.isSome → a.payload.val ∈ PortRow.waiting (l.install a r.ports)) :
    blocks (some (l.install a r.ports)) l.rest = match l.place with
      | none => blocks (some r.ports) r.rest
      | some _ => brought (blocks (some r.ports) r.rest) a.payload.val rec'.sack := by
  have layout := Row.layout_some (r := r) (fun one => many ((Row.layout_length r).mp one))
  have port : l.port = j := by simp [put, Landing.spread, layout]
  refine blocks_gate (part := (b.bring a.payload.val rec').rest) _ absent (port.symm ▸ fit) ?_ joins ?_
  · rw [port, put]; simp [Landing.spread, putPort, layout]
  · rw [port, put]
    cases place : b.place <;> simp [Landing.bring, Landing.spread, place, plain]

variable {H M A Y : Type} {r : Setting H M A Y} {s t : MachineState Rows} {id slot : Nat}
    {mark : Bool} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}
    {priv : Private Kept} {q busy marks : List Nat}

theorem installsAt (step : Crossing r s (switchFrame id slot a mark input res) t)
    (call : Lands.Call r.image (landingsAt (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried r.values.slot)
      arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res priv q busy marks l) :
    blocks (priv.layout.map (l.install a)) l.rest = match l.place with
      | none => blocks priv.layout priv.rest
      | some _ => brought (blocks priv.layout priv.rest) a.payload.val (r.values.carried a.payload.val a.target.val).sack := by
  have does := call.does
  obtain ⟨before, after⟩ := sides step
  rw [call.read] at does before
  rw [call.result] at after
  change landingsAt _ _ _ _ .switch _ a seq = some l at does
  cases layout : priv.layout with
  | none =>
    rw [landingsAt_one _ _ _ _ _ _ layout] at does
    exact Falcon.installs does
  | some ps =>
    obtain ⟨queue, many, size⟩ := before ps layout
    change q = _ at queue
    simp only [landingsAt, layout] at does
    obtain ⟨p, found, does⟩ := Option.bind_eq_some_iff.mp does
    obtain ⟨b, gate, put⟩ := Option.map_eq_some_iff.mp does
    let j := landingIndex priv.rest.queues (r.values.slot a) (r.values.content a.payload.val a.target.val)
    refine blocks_spread (r := ⟨ps, priv.departed, priv.cursor, priv.rest⟩) (a := a)
      (j := j) (b := b) (rec' := r.values.carried a.payload.val a.target.val)
      many ?_ ?_ (Falcon.options_gate gate) put.symm (fun present => ?_)
    · have := (List.getElem?_eq_some_iff.mp found).1
      change priv.rest.more.length = ps.length - 1 at size
      change j < ps.length at this
      change j ≤ priv.rest.more.length
      omega
    · exact fun mem => call.absent (List.mem_append_left _ (queue.symm ▸ mem))
    · have copy : l.queue a q = PortRow.waiting (l.install a ps) :=
        (after (l.install a ps) (by simp [landed, layout]; rfl)).1
      rw [← copy]
      exact call.mem.mpr (.inl ⟨present, rfl⟩)

end DispatchProof.OnSpec.History
