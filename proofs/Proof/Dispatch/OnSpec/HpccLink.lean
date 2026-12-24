import Proof.Dispatch.OnSpec.HostLink

/-! # An answer to an HPCC sender, and the link of its host

The link of a host keeps the telemetry that each HPCC sender read last (`Remembers`), and the sets of the pairs that wait for the link. An answer
writes the first and takes the pair out of its set if it no longer waits (`hpcc_acked_link`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-! ## What the host keeps for the sender -/

/-- **The host keeps `old` as the last telemetry of the flow**, and `link'` is its link with `new` in the place of `old`. -/
def Remembers (link : Option image.HostPfcState) (flow : event.FlowId) (old new : alloc.vec.Vec hpcc.HpccHistoryEntry)
    (link' : Option image.HostPfcState) : Prop :=
  ∃ (l : image.HostPfcState) (extra : image.HostLinkExtra) (s : hpcc.HostHpccState) (i : Usize) (e : hpcc.HpccSenderHistory),
    let s' := { s with histories := s.histories.set i { e with entries := new } }
    link = some l ∧ link' = some { l with extra := some extra } ∧
    (l.extra = some (.Hpcc s) ∧ extra = .Hpcc s' ∨ ∃ c, l.extra = some (.CreditHpcc c s) ∧ extra = .CreditHpcc c s') ∧
    s.histories.val[i.val]? = some e ∧ e.flow = flow ∧ e.entries = old

/-- The search for the entry of a flow finds an entry of this flow. -/
theorem history_found {histories : Slice hpcc.HpccSenderHistory} {flow : event.FlowId} :
    ∀ (n : Nat) (i : Usize), histories.val.length - i.val = n → ∀ j, hpcc.history_index_loop histories flow i = ok (some j) →
      ∃ e, histories.val[j.val]? = some e ∧ e.flow = flow := by
  intro n
  induction n with
  | zero =>
    intro i left j run
    rw [hpcc.history_index_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
    rw [ite_eq_right (by omega)] at run
    cases same run
  | succ n ih =>
    intro i left j run
    rw [hpcc.history_index_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
    rw [ite_eq_left (by omega)] at run
    obtain ⟨e, read, run⟩ := bound run
    have at' : histories.val[i.val]? = some e := by
      unfold Slice.index_usize at read
      rw [Slice.getElem?_Usize_eq] at read
      split at read
      · simp at read
      · rename_i x here; rw [same read] at here; exact here
    split at run
    · rename_i mine; cases same run; exact ⟨e, at', mine⟩
    · split at run
      · cases same run
      · obtain ⟨k, next, run⟩ := bound run
        have value : k.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [next] at this
          simpa using this.2.1
        exact ih k (by omega) j run

/-- **The shipped look-up** reads this entry, and what it gives back writes it. -/
theorem remembered {link : Option image.HostPfcState} {flow : event.FlowId} {old new : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {back} (run : scalar.host.hpcc_history link flow = ok (some old, back)) : Remembers link flow old new (back (some new)) := by
  unfold scalar.host.hpcc_history at run
  rcases link with _ | ⟨x, y, _ | (_ | s | ⟨c, s⟩)⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals try cases (Prod.mk.inj (same run)).1
  all_goals
    obtain ⟨o, find, run⟩ := bound run
    cases o with
    | none => cases (Prod.mk.inj (same run)).1
    | some position =>
    obtain ⟨⟨entry, put⟩, take, run⟩ := bound run
    unfold hpcc.history_index at find
    obtain ⟨e, at', mine⟩ := history_found _ 0#usize rfl position find
    rw [show s.histories.deref.val = s.histories.val from by simp [alloc.vec.Vec.deref]] at at'
    have ⟨here, write⟩ : entry = e ∧ ∀ v, put v = s.histories.set position v := by
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
      have this := same (take.symm.trans (StoreProof.vindex_mut s.histories position inside))
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.trans value, fun v => congrFun this.2 v⟩
    have done := same run
    simp only [Prod.mk.injEq, Option.some.injEq] at done
    obtain ⟨kept, given⟩ := done
    subst here
    rw [← given]
    first
      | exact ⟨_, _, s, position, entry, rfl, by simp only [write], .inl ⟨rfl, rfl⟩, at', mine, kept⟩
      | exact ⟨_, _, s, position, entry, rfl, by simp only [write], .inr ⟨c, rfl, rfl⟩, at', mine, kept⟩

/-- **An acknowledgment or a NACK of HPCC.** The telemetry is no part of the sets. -/
theorem hpcc_acked_link {net : image.SimulationImage} {sel : Option roce_selective.HostSelectiveRoceState} {active : Prop}
    {pfc : Option image.HostPfcState} {position : Usize} {a : Raw} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {node : event.NodeId}
    {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {hops : Hops} {out : HpccReaction} (holding : Holding g q)
    (kind : g.kind = .Hpcc q) (own : g.flow = packet.flow) (step : HpccReacts node net packet header nack hops pfc position g a out) :
    Touches pfc out.pfc position (Agrees net sel active g out.generator) := by
  obtain ⟨flow, _, q0, g1, old, back, new, look, _, kind0, note, find, fed, free, _⟩ := step
  cases kind.symm.trans kind0
  obtain ⟨l, extra, _, _, _, rfl, link, _⟩ := remembered (new := new) find
  have noted := RoceProof.note_refines g node
  split at noted
  case isFalse => rw [noted] at note; simp at note
  obtain ⟨count, noted, _⟩ := noted
  have eq := same (note.symm.trans noted)
  simp only [Prod.mk.injEq, true_and] at eq
  subst eq
  obtain ⟨_, _, _, reply, state, _, _, _, _, _, ⟨_, holds, _⟩, is, still⟩ := HpccProof.feedback_refines ((holding.noted count).with old.val) fed
  have agree := reply_resting reply
  rw [← state] at agree
  have waits : Halted out.generator out.sender ↔ Halted g q ∧ parks out.generator out.sender = true := by
    rw [parks_pending _ _ new.val, still.same]
    unfold Halted; rw [still.same]; exact agree
  have class' : ∀ {cls₀}, scalar.image_flow_priority net g.flow = ok (.Ok cls₀) → flow.priority = cls₀ := fun run => by
    unfold scalar.image_flow_priority at run
    rw [own, look] at run
    simpa [core.result.Result.Insts.CoreOpsTry.branch] using run
  intro l' is'
  unfold scalar.host.unpark at free
  cases stays : parks out.generator out.sender with
  | true =>
    rw [stays] at free waits
    have eq : back (some new) = out.pfc := same free
    rw [link] at eq
    obtain rfl := Option.some.inj (eq.trans is')
    refine ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, fun _ _ _ k1 => (nomatch kind.symm.trans k1), fun q1 q2 cls₀ k1 _ _ k2 => .inl ⟨rfl, ?_⟩⟩
    cases kind.symm.trans k1
    cases is.symm.trans k2
    simpa using waits
  | false =>
    rw [stays] at free waits
    obtain ⟨l1, was, same', edit⟩ := unparked (show scalar.host.timeout.unpark (back (some new)) flow.priority position = ok out.pfc from by
      unfold scalar.host.timeout.unpark; exact free) l' is'
    obtain rfl := Option.some.inj (link.symm.trans was)
    refine ⟨l, rfl, by rw [same'], flow.priority, _, edit, fun _ _ _ k1 => (nomatch kind.symm.trans k1), fun q1 q2 cls₀ k1 _ c k2 => .inr ⟨class' c, ?_⟩⟩
    cases is.symm.trans k2
    simp [waits]

end DispatchProof.OnSpec
