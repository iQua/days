import Proof.Round.Setup.Lists
import Proof.Falcon.Ends

/-! # Finding the receiver of a Falcon timer and the sender of a BBR token in the loader

The first test looks for any Falcon table. The scan over flows then reads the
receiver in the host state of each target. Neither test reads the sender.
For BBR the test looks for any table of BBR, and the scan reads the row of each flow. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime FalconProof StoreProof
open DispatchProof.Start (same)

variable {im : image.SimulationImage} {s : image.HostState}

private theorem ends_read (h : image.HostState) :
    h.falcon = ok (endsOf h.swift_receivers) := by
  unfold image.HostState.falcon endsOf
  cases h.swift_receivers with
  | none => rfl
  | some swift => cases is : swift.falcon <;> simp [core.option.Option.as_deref, is,
      core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

theorem scans_acks (host : s ∈ im.host_states.val) {f : event.FlowId} {r : falcon.FalconReceiver}
    (got : receiverAt s.swift_receivers f = some r) : im.has_falcon = ok true := by
  have present : endsOf s.swift_receivers ≠ none := by
    intro h
    simp [receiverAt, h] at got
  obtain ⟨k, at'⟩ := List.getElem?_of_mem host
  obtain ⟨low, slot⟩ := List.getElem?_eq_some_iff.mp at'
  have loop (n : Nat) : ∀ (i : Usize), i.val ≤ k → k - i.val = n →
      im.has_falcon_loop i = ok true := by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i before left
      have inside : i.val < im.host_states.val.length := by omega
      rw [image.SimulationImage.has_falcon_loop, ite_eq_left (by simpa using inside),
        vindex _ _ inside]
      simp only [bind_ok, ends_read]
      cases seen : endsOf im.host_states.val[i.val].swift_receivers with
      | some => rfl
      | none =>
        have less : i.val < k := by
          apply lt_of_le_of_ne before
          intro eq
          have : im.host_states.val[i.val] = s := by simpa [eq] using slot
          exact present (this ▸ seen)
        have max : im.host_states.val.length ≤ Usize.max := by simp
        obtain ⟨j, step, val⟩ := succ_usize i (by omega)
        simp only [core.option.Option.is_some, step, bind_ok]
        exact ih _ (by omega) j (by omega) rfl
  exact loop _ 0#usize (by simp) rfl

open Classical in
private theorem host_test (k : model.NodeKind) :
    core.cmp.PartialEq.ne.trait_default model.NodeKind.Insts.CoreCmpPartialEqNodeKind k .Host =
      ok (decide (k ≠ .Host)) := by
  cases k <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq, model.NodeKind.read_discriminant]

/-- The ACK token is looked up by the flow number in the receiver table at `k`. -/
theorem ack_read {k : Usize} {f : event.FlowId} {q : event.PayloadId} :
    cpu.start.ack_token im k f = ok (some q) ↔
      ∃ d, im.nodes.val[k.val]? = some d ∧ d.kind = .Host ∧
        ∃ h, im.host_states.val[d.state_slot.val]? = some h ∧
        ∃ r, receiverAt h.swift_receivers f = some r ∧ r.ack_timer_payload = q := by
  classical
  simp only [cpu.start.ack_token]
  split
  · rename_i out
    simp [List.getElem?_eq_none (show im.nodes.val.length ≤ k.val by simpa using out)]
  rename_i inside
  have low : k.val < im.nodes.val.length := by simpa using inside
  rw [vindex _ _ low, List.getElem?_eq_getElem low]
  simp only [bind_ok, host_test, decide_eq_true_eq, ne_eq, ite_not, Option.some.injEq, exists_eq_left']
  split
  swap
  · rename_i other
    simp [other]
  rename_i host
  simp only [bind_ok, lift, host, true_and]
  split
  · rename_i out
    simp [List.getElem?_eq_none (show im.host_states.val.length ≤ im.nodes.val[k.val].state_slot.val by
      simpa [cast_u32] using out)]
  rename_i inside
  have slot : (UScalar.cast .Usize im.nodes.val[k.val].state_slot).val < im.host_states.val.length :=
    by simpa using inside
  rw [vindex _ _ slot]
  rw [← cast_u32 im.nodes.val[k.val].state_slot, List.getElem?_eq_getElem slot]
  simp only [bind_ok, ends_read, Option.some.injEq, exists_eq_left', receiverAt]
  cases endsOf _ with
  | none => simp
  | some e =>
    simp only [FalconProof.read, bind_ok, Option.bind_some]
    cases entry f e.receivers.entries <;> simp

/-! ## The token of departure events -/

/-- The row of a flow is in a table of BBR, so the loader scans the flows. -/
theorem scans_departures (host : s ∈ im.host_states.val) {table : image.SackHost} (mode : s.tcp_receivers = .WithSack table)
    (has : table.bbr ≠ none) : im.has_bbr = ok true := by
  obtain ⟨k, at'⟩ := List.getElem?_of_mem host
  obtain ⟨low, slot⟩ := List.getElem?_eq_some_iff.mp at'
  have loop (n : Nat) : ∀ (i : Usize), i.val ≤ k → k - i.val = n → im.has_bbr_loop i = ok true := by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i before left
      have inside : i.val < im.host_states.val.length := by omega
      have more : i.val ≠ k → (do let j ← i + 1#usize; im.has_bbr_loop j) = ok true := fun ne => by
        have max : im.host_states.val.length ≤ Usize.max := by simp
        obtain ⟨j, step, val⟩ := succ_usize i (by omega)
        rw [step, bind_ok]
        exact ih _ (by omega) j (by omega) rfl
      rw [image.SimulationImage.has_bbr_loop, ite_eq_left (by simpa using inside), vindex _ _ inside, bind_ok]
      by_cases eq : i.val = k
      · have here : im.host_states.val[i.val] = s := by simpa [eq] using slot
        obtain ⟨b, is⟩ := Option.ne_none_iff_exists'.mp has
        simp [here, image.TcpReceivers.sack, mode, is]
      · cases seen : im.host_states.val[i.val].tcp_receivers with
        | Plain _ => simp only [image.TcpReceivers.sack, seen, bind_ok]; exact more eq
        | WithSack t =>
          simp only [image.TcpReceivers.sack, seen, bind_ok]
          split
          · rfl
          · exact more eq
  exact loop _ 0#usize (by simp) rfl

/-- The scan reads the row of the flow. -/
theorem departure_read {f : event.FlowId} {q : event.PayloadId} :
    cpu.start.departure_token im f = ok (some q) ↔ ∃ row, im.bbr_sender f = ok (some row) ∧ row.token = q := by
  unfold cpu.start.departure_token
  constructor
  · intro run
    obtain ⟨o, read, run⟩ := DispatchProof.Start.bound run
    cases o with
    | none => cases same run
    | some row => exact ⟨row, read, Option.some.inj (same run)⟩
  · rintro ⟨row, read, rfl⟩
    rw [read]; simp only [bind_ok]

end SetupProof
