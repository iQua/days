import Proof.Dispatch.AdaptiveDelivery

/-! # Names for every output port of an adaptive switch

On a fabric path a port is named by the neighbour, as in Switch.route.
A physical link outside the routing tables might be parallel to one of
those cables. Give it a distinct index beyond the fabric's host slots
so that it contributes to State.others without hiding a routed port. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime
open AdaptiveProof Completion AdaptiveArm
open RailSpec (Node)

variable {f : spray.SprayFabric} {ep : EndsOf} {s h : Nat} {l k : event.LinkId} {out : Node}

noncomputable def portName (f : spray.SprayFabric) (ep : EndsOf) (s : Nat) (l : event.LinkId) : Node :=
  if (table f ep l).1 = .switch s then (table f ep l).2
  else .host (f.host_downlink.val.length + l.val)

theorem named (row : table f ep l = (.switch s, out)) : portName f ep s l = out := by
  simp only [portName, row, ↓reduceIte]

private theorem down (row : table f ep l = (.switch s, .host h)) :
    f.host_downlink.val[h]? = some l := by
  unfold table at row
  split at row <;> split at row <;> cases row
  assumption

private theorem outside (row : (table f ep l).1 = .switch s) (x : Nat) :
    (table f ep l).2 ≠ .host (f.host_downlink.val.length + x) := by
  intro same
  have eq := down (show table f ep l = _ from Prod.ext row same)
  rw [List.getElem?_eq_none (by omega)] at eq
  cases eq

theorem name_injective (shape : Shape f) (wired : SprayProof.FabricWired f ep) (s : Nat) :
    Function.Injective (portName f ep s) := by
  intro l k eq
  unfold portName at eq
  split at eq <;> split at eq
  · rename_i here there
    cases dest : (table f ep l).2 with
    | host h =>
      have left := down (Prod.ext here dest)
      have right := down (Prod.ext there (eq.symm.trans dest))
      exact Option.some.inj (left.symm.trans right)
    | switch d =>
      exact (wiring shape wired).unique (Prod.ext here dest) (Prod.ext there (eq.symm.trans dest))
  · rename_i here _
    exact (outside here _ eq).elim
  · rename_i _ there
    exact (outside there _ eq.symm).elim
  · exact UScalar.eq_of_val_eq (Nat.add_left_cancel (Node.host.inj eq))

/-- Every hop of a decoded path lies in the restricted table. -/
theorem in_table {e : Ends} {rank : U32} {path : Trip.Path}
    (shape : Shape f) (wired : SprayProof.FabricWired f ep) (attached : Ends.attached e f)
    (pathAt : spray.decode_path_links f e.src e.dst rank = ok (some path))
    (mem : l ∈ SprayProof.decodedLinks path) : table f ep l = ep l := by
  have hs := (List.getElem?_eq_some_iff.mp attached.1).1
  have hd := (List.getElem?_eq_some_iff.mp attached.2).1
  obtain ⟨_, run, ports⟩ := SprayProof.decode_path_links_refines f ep wired e.src e.dst rank hs hd
  obtain ⟨_, run', labels⟩ := SprayProof.decode_path_links_refines f _ (wiring shape wired).wired
    e.src e.dst rank hs hd
  cases Completion.same (pathAt.symm.trans run)
  cases Completion.same (pathAt.symm.trans run')
  have eq := Option.some.inj (labels.trans ports.symm)
  exact List.map_inj_left.mp eq _ mem

theorem Passage.named_port {im : image.SimulationImage} {a : Arrival} {r r' : U32}
    {x y : Trip.Path} {j : Nat}
    (go : Passage im a r r' x y j l out) (shape : Shape a.plan.fabric) (joined : Joined im a.plan.fabric) :
    portName a.plan.fabric (endsOf im) a.node.state_slot.val l = out :=
  named ((in_table shape joined.wired go.attached go.after (List.mem_of_getElem? go.link)).trans go.physical)

end DispatchProof.OnSpec.Adaptive.Pause
