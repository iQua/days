import Proof.Local.RowsPause
import Proof.Dispatch.SwitchDrop

/-! # A dropped switch arrival consumes its own reply row at port zero -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArrive (dropRest)
open scalar.switch.TransitionState

variable {HPCC S : Bool} {R : Owed} {g k : State} {p : Packet} {i c : Usize}

@[agree] theorem hpcc_drop (O : Owing R g k) :
    Follow (Steps fun _ _ x y => Owing R x y)
      (switch_hpcc_drop g i c p) (switch_hpcc_drop k i c p) := by
  unfold switch_hpcc_drop
  walk

theorem drop_rest (O : Owing R g k) :
    Follow (Steps fun _ _ x y => Owing R x y)
      (dropRest HPCC S g i c p) (dropRest HPCC S k i c p) := by
  unfold dropRest
  walk

set_option maxHeartbeats 900000 in
/-- The first queue stores the live map even when the packet arrives at another queue. -/
@[agree] theorem drop {C : Bool} (O : Owing R g k) (own : R.port i.val p.id.val = none) :
    Follow (Steps fun _ _ x y => Owing R x y)
      (drop_arrival HPCC S C g i c p) (drop_arrival HPCC S C k i c p) := by
  rintro ⟨_, x⟩ run ⟨⟨⟩, rfl⟩
  unfold drop_arrival at run ⊢
  have next {u v : State} (E : Owing R u v) (go : dropRest HPCC S u i c p = ok (.Ok (), x)) :=
    drop_rest (HPCC := HPCC) (S := S) (i := i) (c := c) (p := p) E _ go ⟨(), rfl⟩
  cases C
  · exact next O run
  rw [ite_eq_left rfl] at run ⊢
  obtain ⟨acks, copied, run⟩ := bound run
  rw [copied, bind_ok]
  cases acks with
  | false => exact next O run
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨s, back⟩, loan, run⟩ := bound run
    obtain ⟨_, entry, _, v, _, b, eq, rfl, site, S', Q⟩ := switch_mut O.filterSwitches _ loan trivial
    cases eq
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) k.switch_states i = _ from entry, bind_ok]
    opens at run
    obtain ⟨⟨a, backQ⟩, first, run⟩ := bound run
    obtain ⟨_, other, _, _, bQ, eq, rfl, bay, _⟩ := queue_mut Q _ first trivial
    cases eq
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) v 0#usize = _ from other, bind_ok]
    opens at run
    have written (q : image.SwitchQueueState) (has : Holding (R.port i.val) (portRows q)) :
        Owing R { g with switch_states := back { s with queues := backQ q } }
          { k with switch_states := b { s with queues := bQ { q with pfc := lessControl (R.port i.val) q.pfc } } } := by
      refine .of_filters O.whole ?_ O.filterHosts (store_switch S' site rfl (give_queue Q bay rfl (fun _ => has)))
      dsimp only; rw [O.rest]
    have held := Q.has _ bay.here
    have kept := written a held
    simp only [filterLink, show (0#usize).val = 0 from rfl, ite_true]
    cases link : a.pfc with
    | none =>
      rw [link] at kept run
      exact next kept run
    | some control =>
      rw [link] at kept run
      cases control with
      | Sack port =>
        unfold portRows at held
        rw [link] at held
        dsimp only [lessControl] at run ⊢
        obtain ⟨⟨o, live⟩, remove, run⟩ := bound run
        obtain ⟨⟨o', live'⟩, removed, eq, image, has⟩ := Holding.remove (t := port.live) held own _ remove trivial
        dsimp only at eq image has
        subst o' live'
        rw [show alloc.collections.btree.map.BTreeMap.remove _ _ _ _ _ _ = _ from removed, bind_ok]
        cases o with
        | none => simp only [core.option.Option.ok_or] at run; stopped run
        | some row =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
          exact next (written { a with pfc := some (.Sack { port with live := live }) } has) run
      | _ => exact next kept run

end LocalProof.Rows
